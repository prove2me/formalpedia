-- Prove2me | Definitions.hex_b3.hex_55.Def_WSTreewidthMWIS_4_SepBuild
-- name    : WSTreewidthMWIS_4_SepBuild
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:08:32.484498+00:00
-- url     : https://prove2.me/theorems/b3556610-e0ca-40a0-8e80-d568a19eedc3
-- title:
--   Splitting a node of the decomposition: building the child bags
-- statement:
--   Library module (part 4 of 5) supporting `WilliamsonShmoys.treewidth_mwis_ram_solver`.
--
--   It proves the specification `SplitSpec` of the procedure that refines one node of the tree decomposition. Given the vertex set owned by the node and its boundary $S$ with $|S|\le 3w+6$, the procedure finds a balanced separator $X$ with $|X|\le w+2$ using the search of part 3. Correctness of that step uses `TreewidthSeparators`. The procedure then writes the child nodes, whose boundaries are again of size at most $3w+6$. Its running time is $2^{O(w)}\,n$ under the tree-width hypothesis.
--
--   **Formalization Note.** Sorry-free; main result `WSL.Solver.splitSpec`.
-- source:
--   Williamson & Shmoys, The Design of Approximation Algorithms (Cambridge Univ. Press, 2011), Section 10.2 (Baker's technique; dynamic programming over tree decompositions of bounded treewidth), and Robertson & Seymour, Graph Minors II (J. Algorithms 7, 1986) for balanced separators of graphs of bounded tree-width.

import Definitions.hex_d1.hex_f0.Def_WSTreewidthMWIS_3_SepSearch
import Definitions.hex_15.hex_55.Def_TreewidthSeparators

-- ===== from Solutions/WS/SpSep.lean =====
section
/-! # Under the treewidth bound, the partition given by a balanced separation is accepted -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Flow Bits

/-- The mask of the positions of `S` whose entry satisfies `P`. -/
def maskOf (S : List ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  bsum (fun k => decide (P (S.getD k 0))) S.length

theorem maskOf_lt (S : List ℕ) (P : ℕ → Prop) [DecidablePred P] : maskOf S P < 2 ^ S.length :=
  bsum_lt _ _

theorem bitsFrom_maskOf (S : List ℕ) (P : ℕ → Prop) [DecidablePred P] (x : ℕ) :
    bitsFrom S (maskOf S P) 0 x ↔ x ∈ S ∧ P x := by
  unfold bitsFrom maskOf
  constructor
  · rintro ⟨k, hk, -, hx, hb⟩
    rw [testBit_bsum] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    rw [List.getD_eq_getElem _ _ hk] at hx hb
    exact ⟨hx ▸ List.getElem_mem hk, hx ▸ hb.2⟩
  · rintro ⟨hx, hp⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    refine ⟨k, hk, Nat.zero_le _, by rw [List.getD_eq_getElem _ _ hk], ?_⟩
    rw [testBit_bsum]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hk, by rw [List.getD_eq_getElem _ _ hk]; exact hp⟩

/-- A finset of vertices, as a predicate on numbers. -/
def predOf {n : ℕ} (A : Finset (Fin n)) (x : ℕ) : Prop := ∃ h : x < n, (⟨x, h⟩ : Fin n) ∈ A

instance {n : ℕ} (A : Finset (Fin n)) : DecidablePred (predOf A) := fun x => by
  unfold predOf; infer_instance

theorem countP_predOf {n : ℕ} (l : List ℕ) (hl : VList n l) (A : Finset (Fin n)) :
    l.countP (fun x => decide (predOf A x)) = (A ∩ toFin n l).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.1.filter _)]
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext y
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_map,
    Finset.mem_inter, toFin, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  unfold predOf
  constructor
  · rintro ⟨hy, h, hA⟩; exact ⟨⟨y, h⟩, ⟨hA, hy⟩, rfl⟩
  · rintro ⟨v, ⟨hA, hv⟩, rfl⟩; exact ⟨hv, v.isLt, hA⟩

theorem card_toFin {n : ℕ} (l : List ℕ) (hl : VList n l) : (toFin n l).card = l.length := by
  have := countP_predOf l hl Finset.univ
  rw [Finset.univ_inter] at this
  rw [← this, List.countP_eq_length]
  intro x hx
  simp only [decide_eq_true_eq]
  exact ⟨hl.2 x hx, Finset.mem_univ _⟩

theorem exists_good {n : ℕ} {edge : Fin n → Fin n → Bool} (w : ℕ)
    (hB : RobertsonSeymour1986.GM5.TreewidthLE (theG n edge) w)
    (own L0 : ℕ → ℕ) (S : List ℕ) (i : ℕ) (hS : VList n S) (hdisj : ∀ x ∈ S, own x ≠ i)
    (hL0 : ∀ x < n, x ∉ S → L0 x = 0) :
    ∃ a b, a < 2 ^ S.length ∧ b < 2 ^ S.length ∧ ¬ Fails n edge own L0 S (w + 1) i a b := by
  classical
  obtain ⟨Xs, A, B, hXc, hcov, dAB, dAX, dBX, hnoE, hA, hB'⟩ :=
    TW.balanced_sep (theG n edge) w hB (toFin n S)
  set T := toFin n S
  set a := maskOf S (predOf A)
  set b := maskOf S (predOf B)
  have nAB : ∀ x, predOf A x → ¬ predOf B x := fun x ⟨h, hx⟩ ⟨_, hy⟩ =>
    Finset.disjoint_left.mp dAB hx hy
  have nAX : ∀ x, predOf A x → ¬ predOf Xs x := fun x ⟨h, hx⟩ ⟨_, hy⟩ =>
    Finset.disjoint_left.mp dAX hx hy
  have nBX : ∀ x, predOf B x → ¬ predOf Xs x := fun x ⟨h, hx⟩ ⟨_, hy⟩ =>
    Finset.disjoint_left.mp dBX hx hy
  have cov : ∀ x < n, predOf A x ∨ predOf B x ∨ predOf Xs x := fun x hx => by
    rcases hcov ⟨x, hx⟩ with h | h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr (Or.inl ⟨hx, h⟩)
    · exact Or.inr (Or.inr ⟨hx, h⟩)
  have lab : ∀ x ∈ S, labAB S a b x = if predOf A x then 1 else if predOf B x then 2 else 3 := by
    intro x hx; unfold labAB; simp only [a, b, bitsFrom_maskOf, hx, true_and]
  have c1 : cnt S a b 1 = (A ∩ T).card := by
    rw [← countP_predOf S hS A]; unfold cnt; apply List.countP_congr; intro x hx
    rw [lab x hx]; simp only [decide_eq_true_eq]
    by_cases h1 : predOf A x
    · simp [h1]
    · by_cases h2 : predOf B x <;> simp [h1, h2]
  have c2 : cnt S a b 2 = (B ∩ T).card := by
    rw [← countP_predOf S hS B]; unfold cnt; apply List.countP_congr; intro x hx
    rw [lab x hx]; simp only [decide_eq_true_eq]
    by_cases h1 : predOf A x
    · simp [h1, nAB x h1]
    · by_cases h2 : predOf B x <;> simp [h1, h2]
  have c3 : cnt S a b 3 = (Xs ∩ T).card := by
    rw [← countP_predOf S hS Xs]; unfold cnt; apply List.countP_congr; intro x hx
    rw [lab x hx]; simp only [decide_eq_true_eq]
    by_cases h1 : predOf A x
    · simp [h1, nAX x h1]
    · by_cases h2 : predOf B x
      · simp [h1, h2, nBX x h2]
      · have := cov x (hS.2 x hx)
        simp only [h1, h2, false_or] at this
        simp [h1, h2, this]
  have hT : T.card = S.length := card_toFin S hS
  have hX3 : (Xs ∩ T).card ≤ Xs.card := Finset.card_le_card Finset.inter_subset_left
  refine ⟨a, b, maskOf_lt _ _, maskOf_lt _ _, ?_⟩
  rintro (h | ⟨F, hI, hv⟩)
  · exact h ⟨by rw [c1, ← hT]; exact hA, by rw [c2, ← hT]; exact hB', by rw [c3]; omega⟩
  have hpa : ∀ v < n, (netA n edge own L0 S a b i).pa v → predOf A v := by
    intro v hv h
    change labF L0 S a b v = 1 at h
    unfold labF at h
    split_ifs at h with hvS
    · rw [lab v hvS] at h; split_ifs at h with h1 h2 <;> first | exact h1 | omega
    · rw [hL0 v hv hvS] at h; omega
  have hpb : ∀ v < n, (netA n edge own L0 S a b i).pb v → ¬ predOf A v := by
    intro v hv h hA'
    change labF L0 S a b v = 2 at h
    unfold labF at h
    split_ifs at h with hvS
    · rw [lab v hvS, if_pos hA'] at h; omega
    · rw [hL0 v hv hvS] at h; omega
  have hsep : ∀ u < n, ∀ v < n, predOf A u → (netA n edge own L0 S a b i).adj u v →
      (netA n edge own L0 S a b i).inH u → (netA n edge own L0 S a b i).inH v →
      predOf A v ∨ predOf Xs v := by
    intro u hu v hv hAu hadj _ _
    change adjN n edge u v at hadj
    rcases cov v hv with h | h | h
    · exact Or.inl h
    · exfalso
      obtain ⟨_, hAu'⟩ := hAu
      obtain ⟨_, hBv⟩ := h
      exact hnoE _ hAu' _ hBv ((theG_adj n edge ⟨u, hu⟩ ⟨v, hv⟩).mpr hadj)
    · exact Or.inr h
  have key := val_le_sep hI (predOf A) (predOf Xs) hpa hpb hsep
  have hsub : ((Finset.range n).filter (fun v => F.fv v = 1 ∧ predOf Xs v ∧ ¬ predOf A v)) ⊆
      (Xs \ T).map Fin.valEmbedding := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv
    obtain ⟨hvn, hf, ⟨_, hX⟩, hnA⟩ := hv
    refine Finset.mem_map.mpr ⟨⟨v, hvn⟩, Finset.mem_sdiff.mpr ⟨hX, fun hT' => ?_⟩, rfl⟩
    have hvS : v ∈ S := by
      simp only [T, toFin, Finset.mem_filter, Finset.mem_univ, true_and] at hT'; exact hT'
    have hH := hI.inH v hvn hf
    change v < n ∧ (own v = i ∨ labF L0 S a b v = 1 ∨ labF L0 S a b v = 2) at hH
    unfold labF at hH
    rw [if_pos hvS, lab v hvS, if_neg hnA] at hH
    have hnB : ¬ predOf B v := fun h => nBX v h ⟨hvn, hX⟩
    rw [if_neg hnB] at hH
    rcases hH.2 with h | h | h
    · exact hdisj v hvS h
    · omega
    · omega
  have hc : val n F ≤ ((Xs \ T).map Fin.valEmbedding).card :=
    key.trans (Finset.card_le_card (fun v hv => hsub (by
      simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢; exact hv)))
  rw [Finset.card_map] at hc
  have := Finset.card_sdiff_add_card_inter Xs T
  rw [c3] at hv
  omega

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBuild1.lean =====
section
/-! # Building the children: pushing onto the heap, filtered copies of heap lists -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys

/-- Push the value of `x` onto the heap. -/
def hpushStmt (n x : ℕ) : Stmt := (layout n).seth vHP x ;; (layout n).incv vHP

theorem runs_hpush {n : ℕ} (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (x : ℕ) (hx : x < 101) :
    Runs (hpushStmt n x) m (fun m' k => k = 3 ∧
      Rel (layout n) ((σ.setH (σ.v vHP) (σ.v x)).setV vHP (σ.v vHP + 1)) m') := by
  have hL := layout_wf n
  unfold hpushStmt
  refine (runs_seth hL hR (nv_lt n vHP (by decide)) (nv_lt n x hx)).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_incv hL hR1 (writable n vHP (by decide) (by decide))).mono ?_
  rintro m2 _ ⟨rfl, hR2⟩
  exact ⟨rfl, by simpa [AState.setH] using hR2⟩

theorem heapList_push (σ : AState) (b L x : ℕ) :
    heapList (σ.setH (b + L) x) b (L + 1) = heapList σ b L ++ [x] := by
  unfold heapList
  rw [List.range_succ, List.map_append]
  simp only [AState.setH, List.map_cons, List.map_nil, Function.update_self]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  rw [Function.update_of_ne (by omega)]

theorem heapList_setH_ge (σ : AState) (b L p x : ℕ) (hp : b + L ≤ p) :
    heapList (σ.setH p x) b L = heapList σ b L := by
  unfold heapList
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  simp only [AState.setH]; rw [Function.update_of_ne (by omega)]

theorem take_succ_filter {l : List ℕ} {j : ℕ} (hj : j < l.length) (P : ℕ → Prop) [DecidablePred P] :
    (l.take (j + 1)).filter (fun x => decide (P x)) =
      (l.take j).filter (fun x => decide (P x)) ++ (if P (l.getD j 0) then [l.getD j 0] else []) := by
  rw [take_succ_eq hj, List.filter_append]
  generalize l.getD j 0 = y
  by_cases h : P y <;> simp [h]

/-- Variables touched by the filter loop body (besides those of the condition). -/
def FiltVar (CV : ℕ → Prop) (x : ℕ) : Prop := x = sK ∨ x = sT ∨ x = sX ∨ x = sC ∨ x = vHP ∨ CV x

def filtBody (n B : ℕ) (cond : Stmt) : Stmt :=
  let L := layout n
  L.addv sT B sK ;; L.geth sX sT ;; cond ;; .ite (L.cGt sC vZ) (hpushStmt n sX) .skip

/-- Push the entries of the heap list `[B, B + Ln)` that pass the test `cond`. -/
def filtStmt (n B Ln : ℕ) (cond : Stmt) : Stmt := (layout n).forUpA sK Ln (filtBody n B cond)

/-- The post-state of a filtered copy. -/
structure FiltPost (CV : ℕ → Prop) (σ0 σ : AState) (l : List ℕ) : Prop where
  hp : σ.v vHP = σ0.v vHP + l.length
  lst : heapList σ (σ0.v vHP) l.length = l
  low : ∀ p < σ0.v vHP, σ.h p = σ0.h p
  a : σ.a = σ0.a
  v : ∀ x, ¬ FiltVar CV x → σ.v x = σ0.v x
  r : σ.r = σ0.r
  ra : σ.ra = σ0.ra
  rh : σ.rh = σ0.rh

theorem FiltPost.refl (CV : ℕ → Prop) (σ0 : AState) : FiltPost CV σ0 σ0 [] :=
  ⟨by simp, by simp [heapList], fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩

theorem runs_filt {n : ℕ} (B Ln : ℕ) (cond : Stmt) (CV : ℕ → Prop) (P : ℕ → Prop) [DecidablePred P]
    (K : ℕ) (σ0 : AState) (m : Mem) (hR : Rel (layout n) σ0 m)
    (hB : B < 101) (hLn : Ln < 101) (hBF : ¬ FiltVar CV B) (hLF : ¬ FiltVar CV Ln)
    (hCK : ¬ CV sK) (hCX : ¬ CV sX) (hCH : ¬ CV vHP) (hCZ : ¬ CV vZ) (hZ : σ0.v vZ = 0)
    (hbelow : σ0.v B + σ0.v Ln ≤ σ0.v vHP)
    (hcond : ∀ σ m, Rel (layout n) σ m → σ.a = σ0.a → (∀ x, ¬ FiltVar CV x → σ.v x = σ0.v x) →
      σ.v sX ∈ heapList σ0 (σ0.v B) (σ0.v Ln) → Runs cond m (fun m' k => k ≤ K ∧ ∃ σ', Rel (layout n) σ' m' ∧
        Frame CV (fun _ => False) σ σ' ∧ (0 < σ'.v sC ↔ P (σ.v sX)))) :
    Runs (filtStmt n B Ln cond) m (fun m' k => k ≤ 2 + σ0.v Ln * (K + 12) ∧
      ∃ σ', Rel (layout n) σ' m' ∧
        FiltPost CV σ0 σ' ((heapList σ0 (σ0.v B) (σ0.v Ln)).filter (fun x => decide (P x)))) := by
  have hL := layout_wf n
  set src := heapList σ0 (σ0.v B) (σ0.v Ln)
  have hsrc : src.length = σ0.v Ln := heapList_length _ _ _
  set H0 := σ0.v vHP
  have nK : ¬ FiltVar CV sK → False := fun h => h (Or.inl rfl)
  refine (runs_forUpA hL sK Ln _ (fun j σ acc => acc ≤ 1 + j * (K + 12) ∧
      FiltPost CV σ0 σ ((src.take j).filter (fun x => decide (P x))))
    (fun m' k => k ≤ 2 + σ0.v Ln * (K + 12) ∧ ∃ σ', Rel (layout n) σ' m' ∧
      FiltPost CV σ0 σ' (src.filter (fun x => decide (P x)))) (σ0.v Ln)
    (writable n sK (by decide) (by decide)) (nv_lt n Ln hLn)
    (fun h => hLF (h ▸ Or.inl rfl))
    (fun j σ acc c ⟨h1, h2⟩ => ⟨h1, ⟨by simp [AState.setV, Function.update_of_ne (show vHP ≠ sK by decide), h2.hp],
      h2.lst, h2.low, h2.a, fun x hx => by
        have hxK : x ≠ sK := by rintro rfl; exact hx (Or.inl rfl)
        simp only [AState.setV]; rw [Function.update_of_ne hxK]; exact h2.v x hx,
      h2.r, h2.ra, h2.rh⟩⟩) ?_ ?_ σ0 m 0 hR rfl ⟨by omega, by simpa using FiltPost.refl CV σ0⟩).mono
    (fun m' k h => by simpa using h)
  · rintro j σ m1 acc hj hR1 hjK hLnv ⟨hacc, hP⟩
    have eB : σ.v B = σ0.v B := hP.v B hBF
    have eZ : σ.v vZ = 0 := by rw [hP.v vZ (by
      unfold FiltVar; rintro (h | h | h | h | h | h) <;> first | exact absurd h (by decide) | exact hCZ h)]; exact hZ
    unfold filtBody
    refine (runs_addv hL hR1 (writable n sT (by decide) (by decide)) (nv_lt n B hB)
      (nv_lt n sK (by decide))).then ?_
    rintro m2 _ ⟨rfl, hR2⟩
    refine (runs_geth hL hR2 (writable n sX (by decide) (by decide)) (nv_lt n sT (by decide))).then ?_
    rintro m3 _ ⟨rfl, hR3⟩
    obtain ⟨σ3, hσ3, hR3⟩ := hR3.gen
    have hx3 : σ3.v sX = src.getD j 0 := by
      rw [hσ3]; simp only [AState.setV, Function.update_self]
      rw [eB, hjK, heapList_getD _ _ _ _ (by omega), hP.low _ (by omega)]
    have hP3 : FiltPost CV σ0 σ3 ((src.take j).filter (fun x => decide (P x))) := by
      rw [hσ3]
      exact ⟨by simp [AState.setV, hP.hp], hP.lst, hP.low, hP.a, fun x hx => by
          have h1 : x ≠ sX := by rintro rfl; exact hx (Or.inr (Or.inr (Or.inl rfl)))
          have h2 : x ≠ sT := by rintro rfl; exact hx (Or.inr (Or.inl rfl))
          simp only [AState.setV]
          rw [Function.update_of_ne h1, Function.update_of_ne h2]; exact hP.v x hx,
        hP.r, hP.ra, hP.rh⟩
    have ek3 : σ3.v sK = j := by rw [hσ3]; simp [AState.setV, hjK]
    have hmem : σ3.v sX ∈ src := by
      rw [hx3, List.getD_eq_getElem _ _ (show j < src.length by omega)]; exact List.getElem_mem _
    refine (hcond σ3 m3 hR3 hP3.a hP3.v hmem).then ?_
    rintro m4 k4 ⟨hk4, σ4, hR4, hF4, hc4⟩
    rw [hx3] at hc4
    have hP4 : FiltPost CV σ0 σ4 ((src.take j).filter (fun x => decide (P x))) :=
      ⟨by rw [hF4.v vHP hCH, hP3.hp], by rw [heapList_eqh hF4.h]; exact hP3.lst,
        fun p hp => by rw [hF4.h]; exact hP3.low p hp, by rw [hF4.a_eq, hP3.a],
        fun x hx => by rw [hF4.v x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))), hP3.v x hx],
        by rw [hF4.r, hP3.r], by rw [hF4.ra, hP3.ra], by rw [hF4.rh, hP3.rh]⟩
    have ek4 : σ4.v sK = j := by rw [hF4.v sK hCK, ek3]
    have ex4 : σ4.v sX = src.getD j 0 := by rw [hF4.v sX hCX, hx3]
    have eZ4 : σ4.v vZ = 0 := by
      rw [hP4.v vZ (by
        unfold FiltVar; rintro (h | h | h | h | h | h) <;> first | exact absurd h (by decide) | exact hCZ h)]
      exact hZ
    have eL4 : σ4.v Ln = σ0.v Ln := hP4.v Ln hLF
    have hfs := take_succ_filter (show j < src.length by omega) P
    refine Runs.ite (fun hc => ?_) (fun hc => ?_)
    · rw [cGt_eval hL hR4 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), eZ4] at hc
      have hPj := hc4.mp hc
      refine (runs_hpush σ4 m4 hR4 sX (by decide)).mono ?_
      rintro m5 _ ⟨rfl, hR5⟩
      have hLH : Ln ≠ vHP := by rintro rfl; exact hLF (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      refine ⟨_, hR5, by simp [AState.setV, ek4], by simp [AState.setV, Function.update_of_ne hLH, eL4], ?_, ?_⟩
      · have : (j + 1) * (K + 12) = j * (K + 12) + (K + 12) := by ring
        omega
      · rw [hfs, if_pos hPj]
        refine ⟨by simp [AState.setV, hP4.hp]; omega, ?_, fun p hp => ?_, by simp [AState.setV, AState.setH, hP4.a],
          fun x hx => ?_, by simp [AState.setV, AState.setH, hP4.r], by simp [AState.setV, AState.setH, hP4.ra],
          by simp [AState.setV, AState.setH, hP4.rh]⟩
        · have e : (σ4.setH (σ4.v vHP) (σ4.v sX)).setV vHP (σ4.v vHP + 1) =
              (σ4.setH (H0 + ((src.take j).filter (fun x => decide (P x))).length) (σ4.v sX)).setV vHP
                (σ4.v vHP + 1) := by rw [hP4.hp]
          rw [e, List.length_append, List.length_singleton]
          have : heapList ((σ4.setH (H0 + ((src.take j).filter (fun x => decide (P x))).length)
              (σ4.v sX)).setV vHP (σ4.v vHP + 1)) H0
              (((src.take j).filter (fun x => decide (P x))).length + 1) =
              heapList (σ4.setH (H0 + ((src.take j).filter (fun x => decide (P x))).length) (σ4.v sX)) H0
              (((src.take j).filter (fun x => decide (P x))).length + 1) := rfl
          rw [this, heapList_push, hP4.lst, ex4]
        · simp only [AState.setV, AState.setH]
          rw [Function.update_of_ne (by rw [hP4.hp]; omega)]; exact hP4.low p hp
        · have hxH : x ≠ vHP := by rintro rfl; exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          simp only [AState.setV, AState.setH]
          rw [Function.update_of_ne hxH]
          exact hP4.v x hx
    · rw [cGt_eval hL hR4 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), eZ4] at hc
      have hPj : ¬ P (src.getD j 0) := fun h => hc (by have := hc4.mpr h; omega)
      refine Runs.skip ⟨σ4, hR4, ek4, eL4, ?_, ?_⟩
      · have : (j + 1) * (K + 12) = j * (K + 12) + (K + 12) := by ring
        omega
      · rw [hfs, if_neg hPj, List.append_nil]; exact hP4
  · rintro σ m1 acc hR1 _ _ ⟨hacc, hP⟩
    refine ⟨by omega, σ, hR1, ?_⟩
    rw [← hsrc, List.take_length] at hP
    exact hP

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBuild2.lean =====
section
/-! # Building the children: classifying the region `W` -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys

/-- `v` belongs to the separator `X` of the node: the first vertex of `W`, or a vertex of `W` whose
in-copy is reached but whose out-copy is not. -/
def inX (own VS : ℕ → ℕ) (n i v : ℕ) : Prop :=
  own v = i ∧ ((∀ u < v, own u ≠ i) ∨ (VS (n + v) ≠ 1 ∧ VS v = 1))

instance (own VS : ℕ → ℕ) (n i v : ℕ) : Decidable (inX own VS n i v) := by
  unfold inX; infer_instance

/-- The new owner of a vertex `v` of `W`. -/
def newOwn (own VS : ℕ → ℕ) (n i c v : ℕ) : ℕ :=
  if (∀ u < v, own u ≠ i) then i else if VS (n + v) = 1 then c else if VS v = 1 then i else c + 1

/-- The separator vertices among `[0, j)`. -/
def xList (n : ℕ) (σ0 : AState) (j : ℕ) : List ℕ :=
  (List.range j).filter (fun v => decide (inX (σ0.a aOWN) (σ0.a aVS) n (σ0.v vNI) v))

theorem xList_succ (n : ℕ) (σ0 : AState) (j : ℕ) : xList n σ0 (j + 1) = xList n σ0 j ++
    (if inX (σ0.a aOWN) (σ0.a aVS) n (σ0.v vNI) j then [j] else []) := by
  unfold xList
  rw [List.range_succ, List.filter_append]
  by_cases hx : inX (σ0.a aOWN) (σ0.a aVS) n (σ0.v vNI) j <;> simp [hx]

def ClsVar (x : ℕ) : Prop :=
  x = sV ∨ x = sY ∨ x = sC ∨ x = sB ∨ x = sE ∨ x = sD ∨ x = sU ∨ x = vHP

/-- The classification loop after `j` steps. -/
structure ClsInv (n : ℕ) (σ0 σ : AState) (j : ℕ) : Prop where
  own : ∀ v, σ.a aOWN v = if v < j ∧ σ0.a aOWN v = σ0.v vNI then
    newOwn (σ0.a aOWN) (σ0.a aVS) n (σ0.v vNI) (σ0.v sOW) v else σ0.a aOWN v
  arr : ∀ A, A ≠ aOWN → σ.a A = σ0.a A
  hp : σ.v vHP = σ0.v vHP + (xList n σ0 j).length
  lst : heapList σ (σ0.v vHP) (xList n σ0 j).length = xList n σ0 j
  low : ∀ p < σ0.v vHP, σ.h p = σ0.h p
  fst : σ.v sB = if (∃ u < j, σ0.a aOWN u = σ0.v vNI) then 1 else 0
  v : ∀ x, ¬ ClsVar x → σ.v x = σ0.v x
  r : σ.r = σ0.r
  ra : σ.ra = σ0.ra
  rh : σ.rh = σ0.rh

/-- One step of the classification, abstractly. -/
theorem ClsInv.next {n : ℕ} {σ0 σ σ' : AState} {j : ℕ} (h : ClsInv n σ0 σ j)
    (hown : ∀ v, σ'.a aOWN v = if v = j ∧ σ0.a aOWN j = σ0.v vNI then
      newOwn (σ0.a aOWN) (σ0.a aVS) n (σ0.v vNI) (σ0.v sOW) j else σ.a aOWN v)
    (harr : ∀ A, A ≠ aOWN → σ'.a A = σ.a A)
    (hheap : (inX (σ0.a aOWN) (σ0.a aVS) n (σ0.v vNI) j ∧
        σ'.h = Function.update σ.h (σ.v vHP) j ∧ σ'.v vHP = σ.v vHP + 1) ∨
      (¬ inX (σ0.a aOWN) (σ0.a aVS) n (σ0.v vNI) j ∧ σ'.h = σ.h ∧ σ'.v vHP = σ.v vHP))
    (hfst : σ'.v sB = if σ0.a aOWN j = σ0.v vNI then 1 else σ.v sB)
    (hv : ∀ x, ¬ ClsVar x → σ'.v x = σ.v x) (hr : σ'.r = σ.r) (hra : σ'.ra = σ.ra)
    (hrh : σ'.rh = σ.rh) : ClsInv n σ0 σ' (j + 1) := by
  have hfs := xList_succ n σ0 j
  refine ⟨fun v => ?_, fun A hA => by rw [harr A hA, h.arr A hA], ?_, ?_, ?_, ?_,
    fun x hx => by rw [hv x hx, h.v x hx], by rw [hr, h.r], by rw [hra, h.ra], by rw [hrh, h.rh]⟩
  · rw [hown v]
    by_cases hvj : v = j
    · subst hvj
      by_cases ho : σ0.a aOWN v = σ0.v vNI
      · rw [if_pos ⟨rfl, ho⟩, if_pos ⟨by omega, ho⟩]
      · rw [if_neg (fun h' => ho h'.2), h.own v, if_neg (fun h' => ho h'.2), if_neg (fun h' => ho h'.2)]
    · rw [if_neg (fun h' => hvj h'.1), h.own v]
      by_cases hlt : v < j
      · simp [hlt, show v < j + 1 by omega]
      · simp [hlt, show ¬ v < j + 1 by omega]
  · rw [hfs]
    rcases hheap with ⟨hx, -, hp⟩ | ⟨hx, -, hp⟩
    · rw [hp, h.hp, if_pos hx]; simp; omega
    · rw [hp, h.hp, if_neg hx]; simp
  · rw [hfs]
    rcases hheap with ⟨hx, hh, hp⟩ | ⟨hx, hh, hp⟩
    · rw [if_pos hx, List.length_append, List.length_singleton]
      have e : heapList σ' (σ0.v vHP) ((xList n σ0 j).length + 1) =
          heapList (σ.setH (σ0.v vHP + (xList n σ0 j).length) j) (σ0.v vHP)
            ((xList n σ0 j).length + 1) := by
        unfold heapList; simp only [AState.setH, hh, h.hp]
      rw [e, heapList_push, h.lst]
    · rw [if_neg hx, List.append_nil]
      rw [heapList_eqh hh]; exact h.lst
  · intro p hp
    rcases hheap with ⟨hx, hh, -⟩ | ⟨hx, hh, -⟩
    · rw [hh, Function.update_of_ne (by rw [h.hp]; omega)]; exact h.low p hp
    · rw [hh]; exact h.low p hp
  · rw [hfst]
    by_cases ho : σ0.a aOWN j = σ0.v vNI
    · rw [if_pos ho, if_pos ⟨j, by omega, ho⟩]
    · rw [if_neg ho, h.fst]
      congr 1
      apply propext
      constructor
      · rintro ⟨u, hu, hu'⟩; exact ⟨u, by omega, hu'⟩
      · rintro ⟨u, hu, hu'⟩
        refine ⟨u, ?_, hu'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h1 | h1
        · exact h1
        · subst h1; exact absurd hu' ho

theorem ClsInv.setV {n : ℕ} {σ0 σ : AState} {j : ℕ} (h : ClsInv n σ0 σ j) (x c : ℕ) (hx : ClsVar x)
    (hxH : x ≠ vHP) (hxB : x ≠ sB) : ClsInv n σ0 (σ.setV x c) j :=
  ⟨h.own, h.arr, by rw [upd_ne (Ne.symm hxH)]; exact h.hp, h.lst, h.low,
    by rw [upd_ne (Ne.symm hxB)]; exact h.fst,
    fun y hy => by rw [upd_ne (show y ≠ x by rintro rfl; exact hy hx)]; exact h.v y hy, h.r, h.ra, h.rh⟩

theorem cls_skip {n : ℕ} {σ0 σ : AState} {j : ℕ} (h : ClsInv n σ0 σ j)
    (ho : σ0.a aOWN j ≠ σ0.v vNI) : ClsInv n σ0 σ (j + 1) :=
  h.next (fun v => by rw [if_neg (fun h' => ho h'.2)]) (fun _ _ => rfl)
    (Or.inr ⟨fun h' => ho h'.1, rfl, rfl⟩) (by rw [if_neg ho]) (fun _ _ => rfl) rfl rfl rfl

theorem cls_setOwn {n : ℕ} {σ0 σ : AState} {j : ℕ} (h : ClsInv n σ0 σ j) (hj : σ.v sV = j) (y : ℕ)
    (ho : σ0.a aOWN j = σ0.v vNI) (hnx : ¬ inX (σ0.a aOWN) (σ0.a aVS) n (σ0.v vNI) j)
    (hval : σ.v y = newOwn (σ0.a aOWN) (σ0.a aVS) n (σ0.v vNI) (σ0.v sOW) j) (hB : σ.v sB = 1) :
    ClsInv n σ0 (σ.setA aOWN (σ.v sV) (σ.v y)) (j + 1) := by
  rw [hj]
  refine h.next (fun v => ?_) (fun A hA => ?_) (Or.inr ⟨hnx, rfl, rfl⟩) ?_ (fun _ _ => rfl) rfl rfl rfl
  · by_cases hv : v = j
    · subst hv; simp [AState.setA, ho, hval]
    · rw [if_neg (fun h' => hv h'.1)]; simp [AState.setA, Function.update_of_ne hv]
  · simp [AState.setA, Function.update_of_ne hA]
  · simp only [AState.setA]; rw [if_pos ho]; exact hB

theorem cls_push {n : ℕ} {σ0 σ : AState} {j : ℕ} (h : ClsInv n σ0 σ j) (hj : σ.v sV = j)
    (ho : σ0.a aOWN j = σ0.v vNI) (hx : inX (σ0.a aOWN) (σ0.a aVS) n (σ0.v vNI) j)
    (hval : newOwn (σ0.a aOWN) (σ0.a aVS) n (σ0.v vNI) (σ0.v sOW) j = σ0.v vNI) :
    ClsInv n σ0 ((((σ.setV sB 1).setH ((σ.setV sB 1).v vHP) ((σ.setV sB 1).v sV)).setV vHP
      ((σ.setV sB 1).v vHP + 1))) (j + 1) := by
  have eOj : σ.a aOWN j = σ0.a aOWN j := by rw [h.own j, if_neg (fun h' => by omega)]
  refine h.next (fun v => ?_) (fun A _ => rfl) (Or.inl ⟨hx, ?_, ?_⟩) ?_ (fun x hx' => ?_) rfl rfl rfl
  · simp only [AState.setV, AState.setH]
    by_cases hv : v = j
    · subst hv; rw [if_pos ⟨rfl, ho⟩, hval, eOj, ho]
    · rw [if_neg (fun h' => hv h'.1)]
  · simp [AState.setV, AState.setH, hj]
  · simp [AState.setV, AState.setH]
  · simp [AState.setV, AState.setH, ho]
  · have h1 : x ≠ vHP := by rintro rfl; exact hx' (by unfold ClsVar; decide)
    have h2 : x ≠ sB := by rintro rfl; exact hx' (by unfold ClsVar; decide)
    simp [AState.setV, AState.setH, Function.update_of_ne h1, Function.update_of_ne h2]

/-- Constants used by the classification. -/
structure ClsStart (n : ℕ) (σ0 : AState) : Prop where
  N : σ0.v vN = n
  Z : σ0.v vZ = 0
  T2 : σ0.v sT2 = σ0.v sOW + 1

def clsInner (n : ℕ) : Stmt :=
  let L := layout n
  L.addv sE vN sV ;; L.geta sD aVS sE ;; eqStmt n sD vONE ;;
  .ite (L.cGt sC vZ) (L.seta aOWN sV sOW)
    (L.geta sU aVS sV ;; eqStmt n sU vONE ;;
      .ite (L.cGt sC vZ) (L.setv sB 1 ;; hpushStmt n sV) (L.seta aOWN sV sT2))

theorem ClsInv.consts {n : ℕ} {σ0 σ : AState} {j : ℕ} (h : ClsInv n σ0 σ j) (hS : ClsStart n σ0) :
    σ.v vN = n ∧ σ.v vZ = 0 ∧ σ.v sOW = σ0.v sOW ∧ σ.v sT2 = σ0.v sOW + 1 ∧ σ.v vNI = σ0.v vNI ∧
      σ.a aVS = σ0.a aVS ∧ σ.a aOWN j = σ0.a aOWN j :=
  ⟨by rw [h.v vN (by unfold ClsVar; decide), hS.N], by rw [h.v vZ (by unfold ClsVar; decide), hS.Z],
    h.v sOW (by unfold ClsVar; decide), by rw [h.v sT2 (by unfold ClsVar; decide), hS.T2],
    h.v vNI (by unfold ClsVar; decide), h.arr aVS (by decide), by rw [h.own j, if_neg (fun h' => by omega)]⟩

theorem runs_clsInner {n : ℕ} (σ0 σ : AState) (m : Mem) (j : ℕ) (hS : ClsStart n σ0)
    (hR : Rel (layout n) σ m) (h : ClsInv n σ0 σ j) (hj : σ.v sV = j) (hjn : j < n)
    (ho : σ0.a aOWN j = σ0.v vNI) (hf : ∃ u < j, σ0.a aOWN u = σ0.v vNI) :
    Runs (clsInner n) m (fun m' k => k ≤ 30 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      ClsInv n σ0 σ' (j + 1) ∧ σ'.v sV = j) := by
  have hL := layout_wf n
  have nf : ¬ ∀ u < j, σ0.a aOWN u ≠ σ0.v vNI := fun h' => by
    obtain ⟨u, hu, hu'⟩ := hf; exact h' u hu hu'
  obtain ⟨eN, eZ, eO, eT, -, eVS, -⟩ := h.consts hS
  have eB : σ.v sB = 1 := by rw [h.fst, if_pos hf]
  unfold clsInner
  refine (runs_addv hL hR (writable n sE (by decide) (by decide)) (nv_lt n vN (by decide))
    (nv_lt n sV (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_geta hL hR1 (writable n sD (by decide) (by decide)) (by rw [na_layout]; decide)
    (nv_lt n sE (by decide)) (by rw [upd_eq, eN, hj, asize_hi n aVS (by decide) (by decide)]; omega)).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
  have h2 : ClsInv n σ0 σ2 j := by
    rw [hσ2]; exact ((h.setV _ _ (by unfold ClsVar; decide) (by decide) (by decide)).setV _ _
      (by unfold ClsVar; decide) (by decide) (by decide))
  have d2 : σ2.v sD = σ0.a aVS (n + j) := by
    rw [hσ2, upd_eq]; show σ.a aVS (σ.v vN + σ.v sV) = _; rw [eVS, eN, hj]
  have o2 : σ2.v vONE = 1 := hR2.one
  have j2 : σ2.v sV = j := by rw [hσ2]; simp [AState.setV, hj]
  refine (runs_eq σ2 m2 hR2 sD vONE (by decide) (by decide) (by decide) (by decide)).then ?_
  rintro m3 k3 ⟨hk3, c3, hR3, hc3⟩
  rw [d2, o2] at hc3
  have h3 := h2.setV sC c3 (by unfold ClsVar; decide) (by decide) (by decide)
  obtain ⟨-, eZ3, eO3, eT3, -, -, -⟩ := h3.consts hS
  have j3 : (σ2.setV sC c3).v sV = j := by rw [upd_ne (by decide), j2]
  have B3 : (σ2.setV sC c3).v sB = 1 := by rw [h3.fst, if_pos hf]
  refine Runs.ite (fun hc => ?_) (fun hc => ?_)
  · rw [cGt_eval hL hR3 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), eZ3, upd_eq] at hc
    have hvs : σ0.a aVS (n + j) = 1 := hc3.mp hc
    refine (runs_seta hL hR3 (by rw [na_layout]; decide) (nv_lt n sV (by decide)) (nv_lt n sOW (by decide))
      (by rw [j3, asize_OWN]; exact hjn)).mono ?_
    rintro m4 _ ⟨rfl, hR4⟩
    refine ⟨by omega, _, hR4, cls_setOwn h3 j3 sOW ho ?_ ?_ B3, by simp [AState.setA, j3, j2]⟩
    · rintro ⟨-, h' | h'⟩
      · exact nf h'
      · exact h'.1 hvs
    · rw [eO3]; unfold newOwn; rw [if_neg nf, if_pos hvs]
  · rw [cGt_eval hL hR3 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), eZ3, upd_eq] at hc
    have hvs : σ0.a aVS (n + j) ≠ 1 := fun h' => hc (hc3.mpr h')
    refine (runs_geta hL hR3 (writable n sU (by decide) (by decide)) (by rw [na_layout]; decide)
      (nv_lt n sV (by decide)) (by rw [j3, asize_hi n aVS (by decide) (by decide)]; omega)).then ?_
    rintro m4 _ ⟨rfl, hR4⟩
    obtain ⟨σ4, hσ4, hR4⟩ := hR4.gen
    have h4 : ClsInv n σ0 σ4 j := by
      rw [hσ4]; exact h3.setV _ _ (by unfold ClsVar; decide) (by decide) (by decide)
    have u4 : σ4.v sU = σ0.a aVS j := by
      rw [hσ4, upd_eq]; show σ2.a aVS ((σ2.setV sC c3).v sV) = _; rw [j3, h2.arr aVS (by decide)]
    have j4 : σ4.v sV = j := by rw [hσ4, upd_ne (by decide), j3]
    refine (runs_eq σ4 m4 hR4 sU vONE (by decide) (by decide) (by decide) (by decide)).then ?_
    rintro m5 k5 ⟨hk5, c5, hR5, hc5⟩
    have o4 : σ4.v vONE = 1 := hR4.one
    rw [u4, o4] at hc5
    have h5 := h4.setV sC c5 (by unfold ClsVar; decide) (by decide) (by decide)
    obtain ⟨-, eZ5, eO5, eT5, -, -, -⟩ := h5.consts hS
    have j5 : (σ4.setV sC c5).v sV = j := by rw [upd_ne (by decide), j4]
    have B5 : (σ4.setV sC c5).v sB = 1 := by rw [h5.fst, if_pos hf]
    refine Runs.ite (fun hc' => ?_) (fun hc' => ?_)
    · rw [cGt_eval hL hR5 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), eZ5, upd_eq] at hc'
      have hu : σ0.a aVS j = 1 := hc5.mp hc'
      refine (runs_setv hL hR5 (writable n sB (by decide) (by decide)) 1).then ?_
      rintro m6 _ ⟨rfl, hR6⟩
      refine (runs_hpush _ m6 hR6 sV (by decide)).mono ?_
      rintro m7 _ ⟨rfl, hR7⟩
      refine ⟨by omega, _, hR7, cls_push h5 j5 ho ⟨ho, Or.inr ⟨hvs, hu⟩⟩ ?_, by simp [AState.setV, j5, j4]⟩
      unfold newOwn; rw [if_neg nf, if_neg hvs, if_pos hu]
    · rw [cGt_eval hL hR5 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), eZ5, upd_eq] at hc'
      have hu : σ0.a aVS j ≠ 1 := fun h' => hc' (hc5.mpr h')
      refine (runs_seta hL hR5 (by rw [na_layout]; decide) (nv_lt n sV (by decide))
        (nv_lt n sT2 (by decide)) (by rw [j5, asize_OWN]; exact hjn)).mono ?_
      rintro m6 _ ⟨rfl, hR6⟩
      refine ⟨by omega, _, hR6, cls_setOwn h5 j5 sT2 ho ?_ ?_ B5, by simp [AState.setA, j5, j4]⟩
      · rintro ⟨-, h' | h'⟩
        · exact nf h'
        · exact hu h'.2
      · rw [eT5]; unfold newOwn; rw [if_neg nf, if_neg hvs, if_neg hu]

def clsBody (n : ℕ) : Stmt :=
  let L := layout n
  L.geta sY aOWN sV ;; eqStmt n sY vNI ;;
  .ite (L.cGt sC vZ) (.ite (L.cGt sB vZ) (clsInner n) (L.setv sB 1 ;; hpushStmt n sV)) .skip

theorem runs_clsBody {n : ℕ} (σ0 σ : AState) (m : Mem) (j : ℕ) (hS : ClsStart n σ0)
    (hR : Rel (layout n) σ m) (h : ClsInv n σ0 σ j) (hj : σ.v sV = j) (hjn : j < n) :
    Runs (clsBody n) m (fun m' k => k ≤ 45 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      ClsInv n σ0 σ' (j + 1) ∧ σ'.v sV = j) := by
  have hL := layout_wf n
  obtain ⟨eN, eZ, eO, eT, eI, eVS, eOj⟩ := h.consts hS
  unfold clsBody
  refine (runs_geta hL hR (writable n sY (by decide) (by decide)) (by rw [na_layout]; decide)
    (nv_lt n sV (by decide)) (by rw [hj, asize_OWN]; exact hjn)).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  obtain ⟨σ1, hσ1, hR1⟩ := hR1.gen
  have h1 : ClsInv n σ0 σ1 j := by rw [hσ1]; exact h.setV _ _ (by unfold ClsVar; decide) (by decide) (by decide)
  have y1 : σ1.v sY = σ0.a aOWN j := by rw [hσ1, upd_eq, hj, eOj]
  have i1 : σ1.v vNI = σ0.v vNI := by rw [hσ1, upd_ne (by decide), eI]
  have j1 : σ1.v sV = j := by rw [hσ1, upd_ne (by decide), hj]
  refine (runs_eq σ1 m1 hR1 sY vNI (by decide) (by decide) (by decide) (by decide)).then ?_
  rintro m2 k2 ⟨hk2, c2, hR2, hc2⟩
  rw [y1, i1] at hc2
  have h2 := h1.setV sC c2 (by unfold ClsVar; decide) (by decide) (by decide)
  obtain ⟨-, eZ2, -, -, -, -, -⟩ := h2.consts hS
  have j2 : (σ1.setV sC c2).v sV = j := by rw [upd_ne (by decide), j1]
  refine Runs.ite (fun hc => ?_) (fun hc => ?_)
  · rw [cGt_eval hL hR2 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), eZ2, upd_eq] at hc
    have ho : σ0.a aOWN j = σ0.v vNI := hc2.mp hc
    refine Runs.ite (fun hc' => ?_) (fun hc' => ?_)
    · rw [cGt_eval hL hR2 (nv_lt n sB (by decide)) (nv_lt n vZ (by decide)), eZ2, h2.fst] at hc'
      have hf : ∃ u < j, σ0.a aOWN u = σ0.v vNI := by
        by_contra hn; rw [if_neg hn] at hc'; omega
      refine (runs_clsInner σ0 _ m2 j hS hR2 h2 j2 hjn ho hf).mono ?_
      rintro m3 k3 ⟨hk3, σ3, hR3, h3, j3⟩
      exact ⟨by omega, σ3, hR3, h3, j3⟩
    · rw [cGt_eval hL hR2 (nv_lt n sB (by decide)) (nv_lt n vZ (by decide)), eZ2, h2.fst] at hc'
      have hf : ∀ u < j, σ0.a aOWN u ≠ σ0.v vNI := by
        intro u hu hu'; rw [if_pos ⟨u, hu, hu'⟩] at hc'; omega
      refine (runs_setv hL hR2 (writable n sB (by decide) (by decide)) 1).then ?_
      rintro m3 _ ⟨rfl, hR3⟩
      refine (runs_hpush _ m3 hR3 sV (by decide)).mono ?_
      rintro m4 _ ⟨rfl, hR4⟩
      refine ⟨by omega, _, hR4, cls_push h2 j2 ho ⟨ho, Or.inl hf⟩ ?_, by simp [AState.setV, j2, j1]⟩
      unfold newOwn; rw [if_pos hf]
  · rw [cGt_eval hL hR2 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), eZ2, upd_eq] at hc
    have ho : σ0.a aOWN j ≠ σ0.v vNI := fun h' => hc (hc2.mpr h')
    exact Runs.skip ⟨by omega, _, hR2, cls_skip h2 ho, j2⟩

def clsLoop (n : ℕ) : Stmt := (layout n).setv sB 0 ;; (layout n).forUpA sV vN (clsBody n)

theorem runs_clsLoop {n : ℕ} (σ0 : AState) (m : Mem) (hS : ClsStart n σ0) (hR : Rel (layout n) σ0 m) :
    Runs (clsLoop n) m (fun m' k => k ≤ 48 * n + 3 ∧ ∃ σ', Rel (layout n) σ' m' ∧ ClsInv n σ0 σ' n) := by
  have hL := layout_wf n
  unfold clsLoop
  refine (runs_setv hL hR (writable n sB (by decide) (by decide)) 0).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  have h0 : ClsInv n σ0 (σ0.setV sB 0) 0 :=
    ⟨fun v => by simp [AState.setV], fun A _ => rfl, by simp [AState.setV, xList],
      by simp [xList, heapList], fun _ _ => rfl, by simp [AState.setV],
      fun x hx => by rw [upd_ne (show x ≠ sB by rintro rfl; exact hx (by unfold ClsVar; decide))],
      rfl, rfl, rfl⟩
  refine (runs_forUpA hL sV vN _ (fun j σ acc => ClsInv n σ0 σ j ∧ acc ≤ 1 + 48 * j)
    (fun m' k => k ≤ 48 * n + 2 ∧ ∃ σ', Rel (layout n) σ' m' ∧ ClsInv n σ0 σ' n) n
    (writable n sV (by decide) (by decide)) (nv_lt n vN (by decide)) (by decide)
    (fun j σ acc c ⟨h1, h2⟩ => ⟨h1.setV _ _ (by unfold ClsVar; decide) (by decide) (by decide), h2⟩)
    ?_ ?_ (σ0.setV sB 0) m1 0 hR1 (by rw [upd_ne (by decide), hS.N]) ⟨h0, by omega⟩).mono ?_
  · rintro j σ m' acc hj hR' hjv hN' ⟨h1, h2⟩
    refine (runs_clsBody σ0 σ m' j hS hR' h1 hjv hj).mono ?_
    rintro m'' k ⟨hk, σ'', hR'', h1', hj'⟩
    refine ⟨σ'', hR'', hj', by rw [h1'.v vN (by unfold ClsVar; decide), hS.N], h1', by omega⟩
  · rintro σ m' acc hR' _ _ ⟨h1, h2⟩
    exact ⟨by omega, σ, hR', h1⟩
  · rintro m' k ⟨hk, σ', hR', h'⟩
    exact ⟨by omega, σ', hR', h'⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBuild3.lean =====
section
/-! # Building the children: the tests deciding membership in `S_A` and `S_B` -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys

def CVy (x : ℕ) : Prop := x = sY ∨ x = sC
def CVc (x : ℕ) : Prop := x = sC

/-- `sC > 0 ↔ VS[x] = 1 ∨ LAB[x] = 3`. -/
def condSA (n : ℕ) : Stmt :=
  let L := layout n
  L.geta sY aVS sX ;; eqStmt n sY vONE ;; .ite (L.cGt sC vZ) .skip (L.geta sY aLAB sX ;; eqStmt n sY sRCH)

/-- `sC > 0 ↔ VS[n + x] ≠ 1 ∨ LAB[x] = 3`. -/
def condSB (n : ℕ) : Stmt :=
  let L := layout n
  L.addv sY vN sX ;; L.geta sY aVS sY ;; eqStmt n sY vONE ;;
  .ite (L.cGt sC vZ) (L.geta sY aLAB sX ;; eqStmt n sY sRCH) (L.setv sC 1)

def condT (n : ℕ) : Stmt := (layout n).setv sC 1

theorem runs_condT {n : ℕ} (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) :
    Runs (condT n) m (fun m' k => k ≤ 20 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame CVc (fun _ => False) σ σ' ∧ (0 < σ'.v sC ↔ True)) := by
  have hL := layout_wf n
  refine (runs_setv hL hR (writable n sC (by decide) (by decide)) 1).mono ?_
  rintro m' _ ⟨rfl, hR'⟩
  exact ⟨by omega, _, hR', Frame.of_setV _ _ rfl, by simp⟩

theorem runs_condSA {n : ℕ} (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hZ : σ.v vZ = 0)
    (h3 : σ.v sRCH = 3) (hx : σ.v sX < n) :
    Runs (condSA n) m (fun m' k => k ≤ 20 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame CVy (fun _ => False) σ σ' ∧
      (0 < σ'.v sC ↔ (σ.a aVS (σ.v sX) = 1 ∨ σ.a aLAB (σ.v sX) = 3))) := by
  have hL := layout_wf n
  unfold condSA
  refine (runs_geta hL hR (writable n sY (by decide) (by decide)) (by rw [na_layout]; decide)
    (nv_lt n sX (by decide)) (by rw [asize_hi n aVS (by decide) (by decide)]; omega)).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_eq _ m1 hR1 sY vONE (by decide) (by decide) (by decide) (by decide)).then ?_
  rintro m2 k2 ⟨hk2, c2, hR2, hc2⟩
  have o1 : (σ.setV sY (σ.a aVS (σ.v sX))).v vONE = 1 := hR1.one
  rw [o1, upd_eq] at hc2
  have F2 : Frame CVy (fun _ => False) σ ((σ.setV sY (σ.a aVS (σ.v sX))).setV sC c2) :=
    (Frame.of_setV _ _ (Or.inl rfl)).setV _ _ (Or.inr rfl)
  refine Runs.ite (fun hc => ?_) (fun hc => ?_)
  · rw [cGt_eval hL hR2 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), upd_eq, upd_ne (by decide),
      upd_ne (by decide), hZ] at hc
    exact Runs.skip ⟨by omega, _, hR2, F2, by rw [upd_eq]; exact ⟨fun _ => Or.inl (hc2.mp hc), fun _ => hc⟩⟩
  · rw [cGt_eval hL hR2 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), upd_eq, upd_ne (by decide),
      upd_ne (by decide), hZ] at hc
    have hv : σ.a aVS (σ.v sX) ≠ 1 := fun h => hc (hc2.mpr h)
    refine (runs_geta hL hR2 (writable n sY (by decide) (by decide)) (by rw [na_layout]; decide)
      (nv_lt n sX (by decide)) (by
        rw [upd_ne (by decide), upd_ne (by decide), asize_hi n aLAB (by decide) (by decide)]; omega)).then ?_
    rintro m3 _ ⟨rfl, hR3⟩
    refine (runs_eq _ m3 hR3 sY sRCH (by decide) (by decide) (by decide) (by decide)).mono ?_
    rintro m4 k4 ⟨hk4, c4, hR4, hc4⟩
    refine ⟨by omega, _, hR4, (F2.setV _ _ (Or.inl rfl)).setV _ _ (Or.inr rfl), ?_⟩
    rw [upd_eq, hc4]
    simp only [upd_eq, upd_ne (show sRCH ≠ sY by decide), upd_ne (show sRCH ≠ sC by decide),
      upd_ne (show sX ≠ sY by decide), upd_ne (show sX ≠ sC by decide), h3]
    show σ.a aLAB (σ.v sX) = 3 ↔ _
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left hv⟩

theorem runs_condSB {n : ℕ} (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hZ : σ.v vZ = 0)
    (hN : σ.v vN = n) (h3 : σ.v sRCH = 3) (hx : σ.v sX < n) :
    Runs (condSB n) m (fun m' k => k ≤ 20 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame CVy (fun _ => False) σ σ' ∧
      (0 < σ'.v sC ↔ (σ.a aVS (n + σ.v sX) ≠ 1 ∨ σ.a aLAB (σ.v sX) = 3))) := by
  have hL := layout_wf n
  unfold condSB
  refine (runs_addv hL hR (writable n sY (by decide) (by decide)) (nv_lt n vN (by decide))
    (nv_lt n sX (by decide))).then ?_
  rintro m0 _ ⟨rfl, hR0⟩
  refine (runs_geta hL hR0 (writable n sY (by decide) (by decide)) (by rw [na_layout]; decide)
    (nv_lt n sY (by decide)) (by rw [upd_eq, hN, asize_hi n aVS (by decide) (by decide)]; omega)).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  obtain ⟨σ1, hσ1, hR1⟩ := hR1.gen
  have y1 : σ1.v sY = σ.a aVS (n + σ.v sX) := by
    rw [hσ1, upd_eq]; show σ.a aVS ((σ.setV sY (σ.v vN + σ.v sX)).v sY) = _; rw [upd_eq, hN]
  have F1 : Frame CVy (fun _ => False) σ σ1 := by
    rw [hσ1]; exact (Frame.of_setV _ _ (Or.inl rfl)).setV _ _ (Or.inl rfl)
  refine (runs_eq _ m1 hR1 sY vONE (by decide) (by decide) (by decide) (by decide)).then ?_
  rintro m2 k2 ⟨hk2, c2, hR2, hc2⟩
  have o1 : σ1.v vONE = 1 := hR1.one
  rw [o1, y1] at hc2
  have F2 : Frame CVy (fun _ => False) σ (σ1.setV sC c2) := F1.setV _ _ (Or.inr rfl)
  have x1 : σ1.v sX = σ.v sX := F1.v sX (by unfold CVy; decide)
  have a1 : σ1.a = σ.a := F1.a_eq
  refine Runs.ite (fun hc => ?_) (fun hc => ?_)
  · rw [cGt_eval hL hR2 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), upd_eq, upd_ne (by decide),
      F1.v vZ (by unfold CVy; decide), hZ] at hc
    have hv : σ.a aVS (n + σ.v sX) = 1 := hc2.mp hc
    refine (runs_geta hL hR2 (writable n sY (by decide) (by decide)) (by rw [na_layout]; decide)
      (nv_lt n sX (by decide)) (by
        rw [upd_ne (by decide), x1, asize_hi n aLAB (by decide) (by decide)]; omega)).then ?_
    rintro m3 _ ⟨rfl, hR3⟩
    refine (runs_eq _ m3 hR3 sY sRCH (by decide) (by decide) (by decide) (by decide)).mono ?_
    rintro m4 k4 ⟨hk4, c4, hR4, hc4⟩
    refine ⟨by omega, _, hR4, (F2.setV _ _ (Or.inl rfl)).setV _ _ (Or.inr rfl), ?_⟩
    rw [upd_eq, hc4]
    simp only [upd_eq, upd_ne (show sRCH ≠ sY by decide), upd_ne (show sRCH ≠ sC by decide),
      upd_ne (show sX ≠ sY by decide), upd_ne (show sX ≠ sC by decide),
      F1.v sRCH (by unfold CVy; decide), h3]
    show σ1.a aLAB (σ1.v sX) = 3 ↔ _
    rw [a1, x1]
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left (fun h' => h' hv)⟩
  · rw [cGt_eval hL hR2 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), upd_eq, upd_ne (by decide),
      F1.v vZ (by unfold CVy; decide), hZ] at hc
    have hv : σ.a aVS (n + σ.v sX) ≠ 1 := fun h => hc (hc2.mpr h)
    refine (runs_setv hL hR2 (writable n sC (by decide) (by decide)) 1).mono ?_
    rintro m3 _ ⟨rfl, hR3⟩
    exact ⟨by omega, _, hR3, F2.setV _ _ (Or.inr rfl), by simp [hv]⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBuild4.lean =====
section
/-! # Building the children: a child list `S.filter P ++ X` -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys

theorem heapList_append (σ : AState) (b L1 L2 : ℕ) :
    heapList σ b (L1 + L2) = heapList σ b L1 ++ heapList σ (b + L1) L2 := by
  unfold heapList
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp [Nat.add_assoc]

theorem heapList_low {σ σ' : AState} {b L H : ℕ} (h : ∀ p < H, σ'.h p = σ.h p) (hb : b + L ≤ H) :
    heapList σ' b L = heapList σ b L := by
  unfold heapList
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  exact h _ (by omega)

/-- Build one child list: `base := HP`, push `S.filter P`, push `X`, `len := HP - base`. -/
def listStmt (n : ℕ) (cond : Stmt) (base len : ℕ) : Stmt :=
  let L := layout n
  L.addv base vHP vZ ;; filtStmt n sSB sS cond ;; filtStmt n sA sI2 (condT n) ;; L.subv len vHP base

def LVar (base len x : ℕ) : Prop := FiltVar CVy x ∨ x = base ∨ x = len

structure ListPost (σ σ' : AState) (bv lv : ℕ) (l : List ℕ) : Prop where
  bse : σ'.v bv = σ.v vHP
  ln : σ'.v lv = l.length
  hp : σ'.v vHP = σ.v vHP + l.length
  lst : heapList σ' (σ.v vHP) l.length = l
  low : ∀ p < σ.v vHP, σ'.h p = σ.h p
  a : σ'.a = σ.a
  v : ∀ x, ¬ LVar bv lv x → σ'.v x = σ.v x
  r : σ'.r = σ.r
  ra : σ'.ra = σ.ra
  rh : σ'.rh = σ.rh

theorem runs_listStmt {n : ℕ} (cond : Stmt) (P : ℕ → Prop) [DecidablePred P] (base len : ℕ)
    (hb : base < 101) (hl : len < 101) (hb1 : 47 ≤ base) (hl1 : 47 ≤ len)
    (hbF : ¬ FiltVar CVy base) (hlF : ¬ FiltVar CVy len) (hbl : base ≠ len)
    (hbs : base ≠ sSB ∧ base ≠ sS ∧ base ≠ sA ∧ base ≠ sI2 ∧ base ≠ vZ)
    (hls : len ≠ sSB ∧ len ≠ sS ∧ len ≠ sA ∧ len ≠ sI2 ∧ len ≠ vZ)
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hZ : σ.v vZ = 0)
    (hS : σ.v sSB + σ.v sS ≤ σ.v vHP) (hX : σ.v sA + σ.v sI2 ≤ σ.v vHP)
    (hcond : ∀ σ' m', Rel (layout n) σ' m' → σ'.a = σ.a →
      (∀ x, ¬ FiltVar CVy x → x ≠ base → σ'.v x = σ.v x) →
      σ'.v sX ∈ heapList σ (σ.v sSB) (σ.v sS) → Runs cond m' (fun m'' k => k ≤ 20 ∧ ∃ σ'',
        Rel (layout n) σ'' m'' ∧ Frame CVy (fun _ => False) σ' σ'' ∧ (0 < σ''.v sC ↔ P (σ'.v sX)))) :
    Runs (listStmt n cond base len) m (fun m' k => k ≤ 6 + 32 * (σ.v sS + σ.v sI2) ∧
      ∃ σ', Rel (layout n) σ' m' ∧ ListPost σ σ' base len
        ((heapList σ (σ.v sSB) (σ.v sS)).filter (fun x => decide (P x)) ++
          heapList σ (σ.v sA) (σ.v sI2))) := by
  have hL := layout_wf n
  obtain ⟨b1, b2, b3, b4, b5⟩ := hbs
  obtain ⟨l1, l2, l3, l4, l5⟩ := hls
  unfold listStmt
  refine (runs_addv hL hR (writable n base hb1 hb) (nv_lt n vHP (by decide))
    (nv_lt n vZ (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  set σ1 := σ.setV base (σ.v vHP + σ.v vZ)
  have e1 : ∀ x, x ≠ base → σ1.v x = σ.v x := fun x hx => upd_ne hx
  have hHP1 : σ1.v vHP = σ.v vHP := e1 _ (fun h => hbF (h ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  set A := (heapList σ (σ.v sSB) (σ.v sS)).filter (fun x => decide (P x))
  refine (runs_filt sSB sS cond CVy P 20 σ1 m1 hR1 (by decide) (by decide) (by unfold FiltVar CVy; decide)
    (by unfold FiltVar CVy; decide) (by unfold CVy; decide) (by unfold CVy; decide) (by unfold CVy; decide)
    (by unfold CVy; decide) (by rw [e1 _ (Ne.symm b5), hZ]) (by rw [e1 _ (Ne.symm b1), e1 _ (Ne.symm b2), hHP1]; exact hS)
    (fun σ' m' hR' ha hv hmem => hcond σ' m' hR' ha (fun x hx hxb => by rw [hv x hx]; exact e1 x hxb)
      (by rw [e1 _ (Ne.symm b1), e1 _ (Ne.symm b2)] at hmem; exact hmem))).then ?_
  rintro m2 k2 ⟨hk2, σf1, hR2, hP1⟩
  rw [e1 _ (Ne.symm b2)] at hk2
  have hA1 : heapList σ1 (σ1.v sSB) (σ1.v sS) = heapList σ (σ.v sSB) (σ.v sS) := by
    rw [e1 _ (Ne.symm b1), e1 _ (Ne.symm b2)]; rfl
  rw [hA1] at hP1
  have cvF : ∀ x, ¬ FiltVar CVy x → ¬ FiltVar CVc x := fun x hx h => hx (by
    rcases h with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
  have nA : ¬ FiltVar CVy sA := by unfold FiltVar CVy; decide
  have nI : ¬ FiltVar CVy sI2 := by unfold FiltVar CVy; decide
  have nZ : ¬ FiltVar CVy vZ := by unfold FiltVar CVy; decide
  have fA : σf1.v sA = σ.v sA := by rw [hP1.v sA nA, e1 _ (Ne.symm b3)]
  have fI : σf1.v sI2 = σ.v sI2 := by rw [hP1.v sI2 nI, e1 _ (Ne.symm b4)]
  have fZ : σf1.v vZ = 0 := by rw [hP1.v vZ nZ, e1 _ (Ne.symm b5), hZ]
  have fH : σf1.v vHP = σ.v vHP + A.length := by rw [hP1.hp, hHP1]
  refine (runs_filt sA sI2 (condT n) CVc (fun _ => True) 20 σf1 m2 hR2 (by decide) (by decide)
    (by unfold FiltVar CVc; decide) (by unfold FiltVar CVc; decide) (by unfold CVc; decide)
    (by unfold CVc; decide) (by unfold CVc; decide) (by unfold CVc; decide) fZ
    (by rw [fA, fI, fH]; omega)
    (fun σ' m' hR' _ _ _ => runs_condT σ' m' hR')).then ?_
  rintro m3 k3 ⟨hk3, σf2, hR3, hP2⟩
  rw [fI] at hk3
  rw [fA, fI] at hP2
  have hXl : heapList σf1 (σ.v sA) (σ.v sI2) = heapList σ (σ.v sA) (σ.v sI2) := by
    rw [heapList_low hP1.low (by rw [hHP1]; exact hX)]
    unfold heapList; rfl
  rw [hXl, show (fun _ : ℕ => decide True) = (fun _ => true) from rfl, List.filter_true] at hP2
  set X := heapList σ (σ.v sA) (σ.v sI2)
  refine (runs_subv hL hR3 (writable n len hl1 hl) (nv_lt n vHP (by decide)) (nv_lt n base hb)).mono ?_
  rintro m4 _ ⟨rfl, hR4⟩
  have gB : σf2.v base = σ.v vHP := by
    rw [hP2.v base (cvF _ hbF), hP1.v base hbF]; simp [σ1, hZ]
  have hlH : len ≠ vHP := fun h => hlF (h ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have gH : σf2.v vHP = σ.v vHP + A.length + X.length := by rw [hP2.hp, fH]
  refine ⟨by omega, _, hR4, ⟨by rw [upd_ne hbl, gB], by rw [upd_eq, gH, gB]; simp; omega,
    by rw [upd_ne (Ne.symm hlH), gH]; simp; omega, ?_, fun p hp => ?_, by
      show σf2.a = σ.a; rw [hP2.a, hP1.a]; rfl, fun x hx => ?_, by
      show σf2.r = σ.r; rw [hP2.r, hP1.r]; rfl, by show σf2.ra = σ.ra; rw [hP2.ra, hP1.ra]; rfl,
      by show σf2.rh = σ.rh; rw [hP2.rh, hP1.rh]; rfl⟩⟩
  · rw [List.length_append, heapList_append]
    show heapList σf2 (σ.v vHP) A.length ++ heapList σf2 (σ.v vHP + A.length) X.length = A ++ X
    rw [heapList_low hP2.low (by rw [fH])]
    have e1' : heapList σf1 (σ.v vHP) A.length = A := by
      have := hP1.lst; rw [hHP1] at this; exact this
    rw [e1', ← fH, hP2.lst]
  · show σf2.h p = σ.h p
    rw [hP2.low p (by rw [fH]; omega), hP1.low p (by rw [hHP1]; exact hp)]; rfl
  · have hxl : x ≠ len := fun h => hx (Or.inr (Or.inr h))
    have hxb : x ≠ base := fun h => hx (Or.inr (Or.inl h))
    have hxF : ¬ FiltVar CVy x := fun h => hx (Or.inl h)
    rw [upd_ne hxl, hP2.v x (cvF _ hxF), hP1.v x hxF, e1 x hxb]

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBuild5.lean =====
section
/-! # Building the children: the classification phase -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys

def buildA (n : ℕ) : Stmt :=
  let L := layout n
  L.addv sOW vNC vZ ;; L.addv sT2 vNC vONE ;; L.setv sRCH 3 ;; L.addv sA vHP vZ ;; clsLoop n ;;
  L.subv sI2 vHP sA

def AVar (x : ℕ) : Prop := ClsVar x ∨ x = sOW ∨ x = sT2 ∨ x = sRCH ∨ x = sA ∨ x = sI2

structure APost (n : ℕ) (σb σ : AState) : Prop where
  own : ∀ v, σ.a aOWN v = if v < n ∧ σb.a aOWN v = σb.v vNI then
    newOwn (σb.a aOWN) (σb.a aVS) n (σb.v vNI) (σb.v vNC) v else σb.a aOWN v
  arr : ∀ A, A ≠ aOWN → σ.a A = σb.a A
  xa : σ.v sA = σb.v vHP
  xl : σ.v sI2 = (xList n σb n).length
  hp : σ.v vHP = σb.v vHP + (xList n σb n).length
  lst : heapList σ (σb.v vHP) (xList n σb n).length = xList n σb n
  low : ∀ p < σb.v vHP, σ.h p = σb.h p
  c : σ.v sOW = σb.v vNC
  c1 : σ.v sT2 = σb.v vNC + 1
  t3 : σ.v sRCH = 3
  v : ∀ x, ¬ AVar x → σ.v x = σb.v x
  r : σ.r = σb.r
  ra : σ.ra = σb.ra
  rh : σ.rh = σb.rh

theorem runs_buildA {n : ℕ} (σb : AState) (m : Mem) (hR : Rel (layout n) σb m) (hZ : σb.v vZ = 0)
    (hN : σb.v vN = n) :
    Runs (buildA n) m (fun m' k => k ≤ 48 * n + 12 ∧ ∃ σ', Rel (layout n) σ' m' ∧ APost n σb σ') := by
  have hL := layout_wf n
  unfold buildA
  refine (runs_addv hL hR (writable n sOW (by decide) (by decide)) (nv_lt n vNC (by decide))
    (nv_lt n vZ (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_addv hL hR1 (writable n sT2 (by decide) (by decide)) (nv_lt n vNC (by decide))
    (nv_lt n vONE (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_setv hL hR2 (writable n sRCH (by decide) (by decide)) 3).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_addv hL hR3 (writable n sA (by decide) (by decide)) (nv_lt n vHP (by decide))
    (nv_lt n vZ (by decide))).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  obtain ⟨σ0, hσ0, hR4⟩ := hR4.gen
  have o1 : σb.v vONE = 1 := hR.one
  have e0 : ∀ x, x ≠ sOW → x ≠ sT2 → x ≠ sRCH → x ≠ sA → σ0.v x = σb.v x := by
    intro x h1 h2 h3 h4; rw [hσ0, upd_ne h4, upd_ne h3, upd_ne h2, upd_ne h1]
  have a0 : σ0.a = σb.a := by rw [hσ0]; rfl
  have h0r : σ0.r = σb.r ∧ σ0.ra = σb.ra ∧ σ0.rh = σb.rh ∧ σ0.h = σb.h := by
    rw [hσ0]; exact ⟨rfl, rfl, rfl, rfl⟩
  have c0 : σ0.v sOW = σb.v vNC := by
    rw [hσ0, upd_ne (by decide), upd_ne (by decide), upd_ne (by decide), upd_eq, hZ]; simp
  have c10 : σ0.v sT2 = σb.v vNC + 1 := by
    rw [hσ0, upd_ne (by decide), upd_ne (by decide), upd_eq, upd_ne (show vNC ≠ sOW by decide),
      upd_ne (show vONE ≠ sOW by decide), o1]
  have t0 : σ0.v sRCH = 3 := by rw [hσ0, upd_ne (by decide), upd_eq]
  have x0 : σ0.v sA = σb.v vHP := by
    rw [hσ0, upd_eq, upd_ne (show vHP ≠ sRCH by decide), upd_ne (show vHP ≠ sT2 by decide),
      upd_ne (show vHP ≠ sOW by decide), upd_ne (show vZ ≠ sRCH by decide), upd_ne (show vZ ≠ sT2 by decide),
      upd_ne (show vZ ≠ sOW by decide), hZ]; simp
  have hS0 : ClsStart n σ0 := ⟨by rw [e0 vN (by decide) (by decide) (by decide) (by decide), hN],
    by rw [e0 vZ (by decide) (by decide) (by decide) (by decide), hZ], by rw [c0, c10]⟩
  have hX : xList n σ0 n = xList n σb n := by
    unfold xList; rw [a0, e0 vNI (by decide) (by decide) (by decide) (by decide)]
  have hH0 : σ0.v vHP = σb.v vHP := e0 vHP (by decide) (by decide) (by decide) (by decide)
  refine (runs_clsLoop σ0 m4 hS0 hR4).then ?_
  rintro m5 k5 ⟨hk5, σ5, hR5, h5⟩
  refine (runs_subv hL hR5 (writable n sI2 (by decide) (by decide)) (nv_lt n vHP (by decide))
    (nv_lt n sA (by decide))).mono ?_
  rintro m6 _ ⟨rfl, hR6⟩
  have nA : ∀ x, x = sOW ∨ x = sT2 ∨ x = sRCH ∨ x = sA ∨ x = vNI ∨ x = vNC → ¬ ClsVar x := by
    intro x hx; rcases hx with h | h | h | h | h | h <;> subst h <;> unfold ClsVar <;> decide
  have v5 : ∀ x, ¬ ClsVar x → σ5.v x = σ0.v x := h5.v
  have hp5 : σ5.v vHP = σb.v vHP + (xList n σb n).length := by rw [h5.hp, hX, hH0]
  have hl5 : heapList σ5 (σb.v vHP) (xList n σb n).length = xList n σb n := by
    have := h5.lst; rw [hX, hH0] at this; exact this
  refine ⟨by omega, _, hR6, ⟨fun v => ?_, fun A hA => ?_, ?_, ?_, ?_, ?_, fun p hp => ?_, ?_, ?_, ?_,
    fun x hx => ?_, ?_, ?_, ?_⟩⟩
  · show σ5.a aOWN v = _
    rw [h5.own v, a0, e0 vNI (by decide) (by decide) (by decide) (by decide), c0]
  · show σ5.a A = _; rw [h5.arr A hA, a0]
  · rw [upd_ne (by decide), v5 sA (nA _ (by simp)), x0]
  · rw [upd_eq, hp5, v5 sA (nA _ (by simp)), x0]; omega
  · rw [upd_ne (by decide), hp5]
  · exact hl5
  · show σ5.h p = σb.h p; rw [h5.low p (by rw [hH0]; exact hp), h0r.2.2.2]
  · rw [upd_ne (by decide), v5 sOW (nA _ (by simp)), c0]
  · rw [upd_ne (by decide), v5 sT2 (nA _ (by simp)), c10]
  · rw [upd_ne (by decide), v5 sRCH (nA _ (by simp)), t0]
  · have hx' : x ≠ sI2 := fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    rw [upd_ne hx', v5 x (fun h => hx (Or.inl h))]
    exact e0 x (fun h => hx (Or.inr (Or.inl h))) (fun h => hx (Or.inr (Or.inr (Or.inl h))))
      (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · show σ5.r = σb.r; rw [h5.r, h0r.1]
  · show σ5.ra = σb.ra; rw [h5.ra, h0r.2.1]
  · show σ5.rh = σb.rh; rw [h5.rh, h0r.2.2.1]

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBuild6.lean =====
section
/-! # Building the children: the whole build -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys

def buildD (n : ℕ) : Stmt :=
  let L := layout n
  L.seta aNXB vNI sA ;; L.seta aNXL vNI sI2 ;; L.seta aNSB sOW sN2 ;; L.seta aNSL sOW sR ;;
  L.seta aNSB sT2 sQH ;; L.seta aNSL sT2 sQT ;; L.seta aNCA vNI sOW ;; L.seta aNCB vNI sT2 ;;
  L.addv vNC sT2 vONE

def buildStmt (n : ℕ) : Stmt :=
  buildA n ;; listStmt n (condSA n) sN2 sR ;; listStmt n (condSB n) sQH sQT ;; buildD n

def BdVar (x : ℕ) : Prop := AVar x ∨ LVar sN2 sR x ∨ LVar sQH sQT x ∨ x = vNC

def NodeA (A : ℕ) : Prop := A = aOWN ∨ NodeArr A

/-- `P_A x`: `x` goes to `S_A`. -/
def PSA (σ : AState) (x : ℕ) : Prop := σ.a aVS x = 1 ∨ σ.a aLAB x = 3
/-- `P_B x`: `x` goes to `S_B`. -/
def PSB (n : ℕ) (σ : AState) (x : ℕ) : Prop := σ.a aVS (n + x) ≠ 1 ∨ σ.a aLAB x = 3

instance (σ : AState) : DecidablePred (PSA σ) := fun x => by unfold PSA; infer_instance
instance (n : ℕ) (σ : AState) : DecidablePred (PSB n σ) := fun x => by unfold PSB; infer_instance

def Sof (σ : AState) : List ℕ := heapList σ (σ.v sSB) (σ.v sS)
def SAof (n : ℕ) (σ : AState) : List ℕ := (Sof σ).filter (fun x => decide (PSA σ x)) ++ xList n σ n
def SBof (n : ℕ) (σ : AState) : List ℕ := (Sof σ).filter (fun x => decide (PSB n σ x)) ++ xList n σ n

structure BuildPost (n : ℕ) (σb σ : AState) : Prop where
  own : ∀ v, σ.a aOWN v = if v < n ∧ σb.a aOWN v = σb.v vNI then
    newOwn (σb.a aOWN) (σb.a aVS) n (σb.v vNI) (σb.v vNC) v else σb.a aOWN v
  arr : ∀ A, ¬ NodeA A → σ.a A = σb.a A
  nxb : ∀ j, σ.a aNXB j = if j = σb.v vNI then σb.v vHP else σb.a aNXB j
  nxl : ∀ j, σ.a aNXL j = if j = σb.v vNI then (xList n σb n).length else σb.a aNXL j
  nca : ∀ j, σ.a aNCA j = if j = σb.v vNI then σb.v vNC else σb.a aNCA j
  ncb : ∀ j, σ.a aNCB j = if j = σb.v vNI then σb.v vNC + 1 else σb.a aNCB j
  nsb : ∀ j, σ.a aNSB j = if j = σb.v vNC + 1 then σb.v vHP + (xList n σb n).length + (SAof n σb).length
    else if j = σb.v vNC then σb.v vHP + (xList n σb n).length else σb.a aNSB j
  nsl : ∀ j, σ.a aNSL j = if j = σb.v vNC + 1 then (SBof n σb).length
    else if j = σb.v vNC then (SAof n σb).length else σb.a aNSL j
  lx : heapList σ (σb.v vHP) (xList n σb n).length = xList n σb n
  la : heapList σ (σb.v vHP + (xList n σb n).length) (SAof n σb).length = SAof n σb
  lb : heapList σ (σb.v vHP + (xList n σb n).length + (SAof n σb).length) (SBof n σb).length = SBof n σb
  hp : σ.v vHP = σb.v vHP + (xList n σb n).length + (SAof n σb).length + (SBof n σb).length
  low : ∀ p < σb.v vHP, σ.h p = σb.h p
  nc : σ.v vNC = σb.v vNC + 2
  v : ∀ x, ¬ BdVar x → σ.v x = σb.v x
  r : σ.r = σb.r
  ra : σ.ra = σb.ra
  rh : σ.rh = σb.rh

@[simp] theorem asize_nodeS (n A : ℕ) (h1 : 12 ≤ A) (h2 : A ≤ 19) : (layout n).asize A = 2 * n + 2 := by
  simp only [layout, asize]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by unfold NA; omega)]
  unfold hsize
  rw [if_neg (by unfold aPATCH aPOW; omega), if_neg (by unfold aADJ aNB; omega), if_pos (Or.inl ⟨h1, h2⟩)]

structure DPost (σ σ' : AState) : Prop where
  nxb : ∀ j, σ'.a aNXB j = if j = σ.v vNI then σ.v sA else σ.a aNXB j
  nxl : ∀ j, σ'.a aNXL j = if j = σ.v vNI then σ.v sI2 else σ.a aNXL j
  nca : ∀ j, σ'.a aNCA j = if j = σ.v vNI then σ.v sOW else σ.a aNCA j
  ncb : ∀ j, σ'.a aNCB j = if j = σ.v vNI then σ.v sT2 else σ.a aNCB j
  nsb : ∀ j, σ'.a aNSB j = if j = σ.v sT2 then σ.v sQH else if j = σ.v sOW then σ.v sN2 else σ.a aNSB j
  nsl : ∀ j, σ'.a aNSL j = if j = σ.v sT2 then σ.v sQT else if j = σ.v sOW then σ.v sR else σ.a aNSL j
  arr : ∀ A, ¬ NodeArr A → σ'.a A = σ.a A
  h : σ'.h = σ.h
  v : ∀ x, x ≠ vNC → σ'.v x = σ.v x
  nc : σ'.v vNC = σ.v sT2 + 1
  r : σ'.r = σ.r
  ra : σ'.ra = σ.ra
  rh : σ'.rh = σ.rh

theorem runs_buildD {n : ℕ} (σ : AState) (m : Mem) (hR : Rel (layout n) σ m)
    (hi : σ.v vNI < 2 * n + 2) (hc : σ.v sT2 = σ.v sOW + 1) (hc2 : σ.v sT2 < 2 * n + 2) :
    Runs (buildD n) m (fun m' k => k ≤ 20 ∧ ∃ σ', Rel (layout n) σ' m' ∧ DPost σ σ') := by
  have hL := layout_wf n
  unfold buildD
  refine (runs_seta hL hR (arr_lt n _ (by decide)) (nv_lt n vNI (by decide)) (nv_lt n sA (by decide))
    (by rw [asize_nodeS n aNXB (by decide) (by decide)]; exact hi)).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_seta hL hR1 (arr_lt n _ (by decide)) (nv_lt n vNI (by decide)) (nv_lt n sI2 (by decide))
    (by rw [asize_nodeS n aNXL (by decide) (by decide)]; exact hi)).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_seta hL hR2 (arr_lt n _ (by decide)) (nv_lt n sOW (by decide)) (nv_lt n sN2 (by decide))
    (by rw [asize_nodeS n aNSB (by decide) (by decide)]; simp only [AState.setA]; omega)).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_seta hL hR3 (arr_lt n _ (by decide)) (nv_lt n sOW (by decide)) (nv_lt n sR (by decide))
    (by rw [asize_nodeS n aNSL (by decide) (by decide)]; simp only [AState.setA]; omega)).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  refine (runs_seta hL hR4 (arr_lt n _ (by decide)) (nv_lt n sT2 (by decide)) (nv_lt n sQH (by decide))
    (by rw [asize_nodeS n aNSB (by decide) (by decide)]; simp only [AState.setA]; omega)).then ?_
  rintro m5 _ ⟨rfl, hR5⟩
  refine (runs_seta hL hR5 (arr_lt n _ (by decide)) (nv_lt n sT2 (by decide)) (nv_lt n sQT (by decide))
    (by rw [asize_nodeS n aNSL (by decide) (by decide)]; simp only [AState.setA]; omega)).then ?_
  rintro m6 _ ⟨rfl, hR6⟩
  refine (runs_seta hL hR6 (arr_lt n _ (by decide)) (nv_lt n vNI (by decide)) (nv_lt n sOW (by decide))
    (by rw [asize_nodeS n aNCA (by decide) (by decide)]; simp only [AState.setA]; omega)).then ?_
  rintro m7 _ ⟨rfl, hR7⟩
  refine (runs_seta hL hR7 (arr_lt n _ (by decide)) (nv_lt n vNI (by decide)) (nv_lt n sT2 (by decide))
    (by rw [asize_nodeS n aNCB (by decide) (by decide)]; simp only [AState.setA]; omega)).then ?_
  rintro m8 _ ⟨rfl, hR8⟩
  refine (runs_addv hL hR8 (writable n vNC (by decide) (by decide)) (nv_lt n sT2 (by decide))
    (nv_lt n vONE (by decide))).mono ?_
  rintro m9 _ ⟨rfl, hR9⟩
  have o : σ.v vONE = 1 := hR.one
  refine ⟨by omega, _, hR9, ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_,
    fun A hA => ?_, rfl, fun x hx => ?_, ?_, rfl, rfl, rfl⟩⟩
  · simp (config := { decide := true }) [AState.setA, AState.setV, Function.update_apply]
  · simp (config := { decide := true }) [AState.setA, AState.setV, Function.update_apply]
  · simp (config := { decide := true }) [AState.setA, AState.setV, Function.update_apply]
  · simp (config := { decide := true }) [AState.setA, AState.setV, Function.update_apply]
  · simp (config := { decide := true }) [AState.setA, AState.setV, Function.update_apply]
  · simp (config := { decide := true }) [AState.setA, AState.setV, Function.update_apply]
  · unfold NodeArr at hA
    push Not at hA
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hA
    simp [AState.setA, AState.setV, Function.update_apply, a1, a2, a3, a4, a5, a6]
  · simp [AState.setA, AState.setV, Function.update_apply, hx]
  · simp [AState.setA, AState.setV, o]

def buildCost (n s : ℕ) : ℕ := 112 * n + 64 * s + 44

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

theorem xList_length_le (n : ℕ) (σ : AState) : (xList n σ n).length ≤ n := by
  unfold xList; exact (List.length_filter_le _ _).trans (by simp)

theorem runs_build {n : ℕ} (σb : AState) (m : Mem) (hR : Rel (layout n) σb m) (hZ : σb.v vZ = 0)
    (hN : σb.v vN = n) (hl : VList n (Sof σb)) (hS : σb.v sSB + σb.v sS ≤ σb.v vHP)
    (hi : σb.v vNI < 2 * n + 2) (hc : σb.v vNC + 2 ≤ 2 * n + 1) :
    Runs (buildStmt n) m (fun m' k => k ≤ buildCost n (σb.v sS) ∧ ∃ σ', Rel (layout n) σ' m' ∧
      BuildPost n σb σ') := by
  have hL := layout_wf n
  have hXn := xList_length_le n σb
  unfold buildStmt
  refine (runs_buildA σb m hR hZ hN).then ?_
  rintro m1 k1 ⟨hk1, σ1, hR1, h1⟩
  have nAV : ∀ x, x = vZ ∨ x = vN ∨ x = sSB ∨ x = sS ∨ x = vNI ∨ x = vNC → ¬ AVar x := by
    intro x hx; rcases hx with h | h | h | h | h | h <;> subst h <;> unfold AVar ClsVar <;> decide
  have z1 : σ1.v vZ = 0 := by rw [h1.v _ (nAV _ (by simp)), hZ]
  have sb1 : σ1.v sSB = σb.v sSB := h1.v _ (nAV _ (by simp))
  have s1 : σ1.v sS = σb.v sS := h1.v _ (nAV _ (by simp))
  have hS1 : heapList σ1 (σ1.v sSB) (σ1.v sS) = Sof σb := by
    rw [sb1, s1, heapList_low h1.low hS]; rfl
  have hX1 : heapList σ1 (σ1.v sA) (σ1.v sI2) = xList n σb n := by rw [h1.xa, h1.xl]; exact h1.lst
  have aVS1 : σ1.a aVS = σb.a aVS := h1.arr aVS (by decide)
  have aLAB1 : σ1.a aLAB = σb.a aLAB := h1.arr aLAB (by decide)
  -- the list S_A
  refine (runs_listStmt (condSA n) (PSA σb) sN2 sR (by decide) (by decide) (by decide) (by decide)
    (by unfold FiltVar CVy; decide) (by unfold FiltVar CVy; decide) (by decide)
    (by decide) (by decide) σ1 m1 hR1 z1 (by rw [sb1, s1, h1.hp]; omega)
    (by rw [h1.xa, h1.xl, h1.hp]) (fun σ' m' hR' ha hv hmem => ?_)).then ?_
  · have hx : σ'.v sX < n := by rw [hS1] at hmem; exact hl.2 _ hmem
    refine (runs_condSA σ' m' hR' (by rw [hv vZ (by unfold FiltVar CVy; decide) (by decide), z1])
      (by rw [hv sRCH (by unfold FiltVar CVy; decide) (by decide), h1.t3]) hx).mono ?_
    rintro m'' k ⟨hk, σ'', hR'', hF, hc⟩
    refine ⟨hk, σ'', hR'', hF, ?_⟩
    rw [hc, ha, aVS1, aLAB1]; rfl
  rintro m2 k2 ⟨hk2, σ2, hR2, h2⟩
  rw [hS1, hX1] at h2
  rw [s1, h1.xl] at hk2
  have nL1 : ∀ x, x = vZ ∨ x = vN ∨ x = sSB ∨ x = sS ∨ x = sA ∨ x = sI2 ∨ x = sRCH ∨ x = vNI ∨ x = vNC ∨
      x = sOW ∨ x = sT2 → ¬ LVar sN2 sR x := by
    intro x hx
    rcases hx with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> unfold LVar FiltVar CVy <;> decide
  have z2 : σ2.v vZ = 0 := by rw [h2.v _ (nL1 _ (by simp)), z1]
  have sb2 : σ2.v sSB = σb.v sSB := by rw [h2.v _ (nL1 _ (by simp)), sb1]
  have s2 : σ2.v sS = σb.v sS := by rw [h2.v _ (nL1 _ (by simp)), s1]
  have xa2 : σ2.v sA = σb.v vHP := by rw [h2.v _ (nL1 _ (by simp)), h1.xa]
  have xl2 : σ2.v sI2 = (xList n σb n).length := by rw [h2.v _ (nL1 _ (by simp)), h1.xl]
  have hS2 : heapList σ2 (σ2.v sSB) (σ2.v sS) = Sof σb := by
    rw [sb2, s2, heapList_low h2.low (by rw [h1.hp]; omega), heapList_low h1.low hS]; rfl
  have hX2 : heapList σ2 (σ2.v sA) (σ2.v sI2) = xList n σb n := by
    rw [xa2, xl2, heapList_low h2.low (by rw [h1.hp])]; exact h1.lst
  have hp2 : σ2.v vHP = σb.v vHP + (xList n σb n).length + (SAof n σb).length := by
    rw [h2.hp, h1.hp]; unfold SAof; simp only [List.length_append]
  -- the list S_B
  refine (runs_listStmt (condSB n) (PSB n σb) sQH sQT (by decide) (by decide) (by decide) (by decide)
    (by unfold FiltVar CVy; decide) (by unfold FiltVar CVy; decide) (by decide)
    (by decide) (by decide) σ2 m2 hR2 z2 (by rw [sb2, s2, hp2]; omega)
    (by rw [xa2, xl2, hp2]; omega) (fun σ' m' hR' ha hv hmem => ?_)).then ?_
  · have hx : σ'.v sX < n := by rw [hS2] at hmem; exact hl.2 _ hmem
    refine (runs_condSB σ' m' hR' (by rw [hv vZ (by unfold FiltVar CVy; decide) (by decide), z2])
      (by rw [hv vN (by unfold FiltVar CVy; decide) (by decide), h2.v _ (nL1 _ (by simp)),
        h1.v _ (nAV _ (by simp)), hN])
      (by rw [hv sRCH (by unfold FiltVar CVy; decide) (by decide), h2.v _ (nL1 _ (by simp)), h1.t3])
      hx).mono ?_
    rintro m'' k ⟨hk, σ'', hR'', hF, hc⟩
    refine ⟨hk, σ'', hR'', hF, ?_⟩
    rw [hc, ha, h2.a, aVS1, aLAB1]; rfl
  rintro m3 k3 ⟨hk3, σ3, hR3, h3⟩
  rw [hS2, hX2] at h3
  rw [s2, xl2] at hk3
  have nL2 : ∀ x, x = vNI ∨ x = vNC ∨ x = sOW ∨ x = sT2 ∨ x = sA ∨ x = sI2 ∨ x = sN2 ∨ x = sR →
      ¬ LVar sQH sQT x := by
    intro x hx
    rcases hx with h | h | h | h | h | h | h | h <;> subst h <;> unfold LVar FiltVar CVy <;> decide
  have i3 : σ3.v vNI = σb.v vNI := by
    rw [h3.v _ (nL2 _ (by simp)), h2.v _ (nL1 _ (by simp)), h1.v _ (nAV _ (by simp))]
  have c3 : σ3.v sOW = σb.v vNC := by rw [h3.v _ (nL2 _ (by simp)), h2.v _ (nL1 _ (by simp)), h1.c]
  have c13 : σ3.v sT2 = σb.v vNC + 1 := by
    rw [h3.v _ (nL2 _ (by simp)), h2.v _ (nL1 _ (by simp)), h1.c1]
  refine (runs_buildD σ3 m3 hR3 (by rw [i3]; exact hi) (by rw [c13, c3]) (by rw [c13]; omega)).mono ?_
  rintro m4 k4 ⟨hk4, σ4, hR4, h4⟩
  have a4 : ∀ A, ¬ NodeArr A → σ4.a A = σ1.a A := fun A hA => by rw [h4.arr A hA, h3.a, h2.a]
  have nNX : ∀ A, A = aNXB ∨ A = aNXL ∨ A = aNSB ∨ A = aNSL ∨ A = aNCA ∨ A = aNCB → A ≠ aOWN := by
    intro A hA; rcases hA with h | h | h | h | h | h <;> subst h <;> decide
  have hp3 : σ3.v vHP = σb.v vHP + (xList n σb n).length + (SAof n σb).length + (SBof n σb).length := by
    rw [h3.hp, hp2]; unfold SBof; simp only [List.length_append]
  refine ⟨by unfold buildCost; omega, σ4, hR4, ⟨fun v => ?_, fun A hA => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, ?_, ?_, ?_, ?_, fun p hp => ?_, ?_, fun x hx => ?_,
    ?_, ?_, ?_⟩⟩
  · rw [a4 aOWN (by unfold NodeArr; decide), h1.own v]
  · rw [a4 A (fun h => hA (Or.inr h)), h1.arr A (fun h => hA (Or.inl h))]
  · rw [h4.nxb, i3, h3.v _ (nL2 _ (by simp)), xa2, h3.a, h2.a, h1.arr _ (nNX _ (by simp))]
  · rw [h4.nxl, i3, h3.v _ (nL2 _ (by simp)), xl2, h3.a, h2.a, h1.arr _ (nNX _ (by simp))]
  · rw [h4.nca, i3, c3, h3.a, h2.a, h1.arr _ (nNX _ (by simp))]
  · rw [h4.ncb, i3, c13, h3.a, h2.a, h1.arr _ (nNX _ (by simp))]
  · rw [h4.nsb, c13, c3, h3.bse, h3.v _ (nL2 _ (by simp)), h2.bse, h3.a, h2.a,
      h1.arr _ (nNX _ (by simp)), hp2, h1.hp]
  · rw [h4.nsl, c13, c3, h3.ln, h3.v _ (nL2 _ (by simp)), h2.ln, h3.a, h2.a, h1.arr _ (nNX _ (by simp))]
    rfl
  · rw [heapList_eqh h4.h, heapList_low h3.low (by rw [hp2]; omega),
      heapList_low h2.low (by rw [h1.hp])]
    exact h1.lst
  · rw [heapList_eqh h4.h, heapList_low h3.low (by rw [hp2]),
      show σb.v vHP + (xList n σb n).length = σ1.v vHP from h1.hp.symm]
    exact h2.lst
  · rw [heapList_eqh h4.h, ← hp2]; exact h3.lst
  · rw [h4.v _ (by decide), hp3]
  · show σ4.h p = σb.h p
    rw [h4.h, h3.low p (by rw [hp2]; omega), h2.low p (by rw [h1.hp]; omega), h1.low p hp]
  · rw [h4.nc, c13]
  · have hx1 : x ≠ vNC := fun h => hx (Or.inr (Or.inr (Or.inr h)))
    rw [h4.v x hx1, h3.v x (fun h => hx (Or.inr (Or.inr (Or.inl h)))),
      h2.v x (fun h => hx (Or.inr (Or.inl h))), h1.v x (fun h => hx (Or.inl h))]
  · rw [h4.r, h3.r, h2.r, h1.r]
  · rw [h4.ra, h3.ra, h2.ra, h1.ra]
  · rw [h4.rh, h3.rh, h2.rh, h1.rh]

end Solver
end WSL
end

-- ===== from Solutions/WS/SpMath1.lean =====
section
/-! # The children form a valid split (pure combinatorics) -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys

section
variable {n : ℕ} (own VS LAB : ℕ → ℕ) (i c : ℕ)

def own' (v : ℕ) : ℕ := if v < n ∧ own v = i then newOwn own VS n i c v else own v

def xL : List ℕ := (List.range n).filter (fun v => decide (inX own VS n i v))

theorem newOwn_cases (hic : i < c) (v : ℕ) (hv : own v = i) :
    (newOwn own VS n i c v = i ∧ inX own VS n i v) ∨
    (newOwn own VS n i c v = c ∧ ¬ inX own VS n i v ∧ VS (n + v) = 1) ∨
    (newOwn own VS n i c v = c + 1 ∧ ¬ inX own VS n i v ∧ VS (n + v) ≠ 1 ∧ VS v ≠ 1) := by
  unfold newOwn inX
  by_cases h1 : ∀ u < v, own u ≠ i
  · left; rw [if_pos h1]; exact ⟨rfl, hv, Or.inl h1⟩
  · rw [if_neg h1]
    by_cases h2 : VS (n + v) = 1
    · right; left; rw [if_pos h2]; refine ⟨rfl, ?_, h2⟩
      rintro ⟨-, h | h⟩
      · exact h1 h
      · exact h.1 h2
    · rw [if_neg h2]
      by_cases h3 : VS v = 1
      · left; rw [if_pos h3]; exact ⟨rfl, hv, Or.inr ⟨h2, h3⟩⟩
      · right; right; rw [if_neg h3]; refine ⟨rfl, ?_, h2, h3⟩
        rintro ⟨-, h | h⟩
        · exact h1 h
        · exact h3 h.2

theorem mem_xL {v : ℕ} : v ∈ xL (n := n) own VS i ↔ v < n ∧ inX own VS n i v := by
  unfold xL; simp

end

theorem toFin_mem {n : ℕ} {l : List ℕ} {v : Fin n} : v ∈ toFin n l ↔ v.val ∈ l := by
  simp [toFin]

theorem splitOK_of {n : ℕ} (edge : Fin n → Fin n → Bool) (own VS LAB : ℕ → ℕ) (i c : ℕ)
    (S : List ℕ) (hic : i < c) (hown : ∀ v < n, own v < c)
    (hNode : DP.NodeOK (theG n edge) (Finset.univ.filter (fun v : Fin n => own v.val = i)) (toFin n S))
    (H : ℕ → Prop) (hW : ∀ v < n, own v = i → H v) (hSH : ∀ v ∈ S, LAB v ≠ 3 → H v)
    (hC : ∀ u < n, ∀ v < n, VS (n + u) = 1 → H u → adjN n edge u v → H v → VS v = 1) :
    DP.SplitOK (theG n edge) (Finset.univ.filter (fun v : Fin n => own v.val = i)) (toFin n S)
      (toFin n (xL (n := n) own VS i))
      (Finset.univ.filter (fun v : Fin n => own' (n := n) own VS i c v.val = c))
      (toFin n (S.filter (fun x => decide (VS x = 1 ∨ LAB x = 3)) ++ xL (n := n) own VS i))
      (Finset.univ.filter (fun v : Fin n => own' (n := n) own VS i c v.val = c + 1))
      (toFin n (S.filter (fun x => decide (VS (n + x) ≠ 1 ∨ LAB x = 3)) ++ xL (n := n) own VS i)) := by
  -- membership characterizations
  have hX : ∀ v : Fin n, v ∈ toFin n (xL (n := n) own VS i) ↔ inX own VS n i v.val := by
    intro v; rw [toFin_mem, mem_xL]; exact ⟨fun h => h.2, fun h => ⟨v.isLt, h⟩⟩
  have hO : ∀ v : Fin n, own' (n := n) own VS i c v.val =
      if own v.val = i then newOwn own VS n i c v.val else own v.val := by
    intro v; unfold own'; by_cases h : own v.val = i
    · rw [if_pos ⟨v.isLt, h⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.2), if_neg h]
  have hA : ∀ v : Fin n, own' (n := n) own VS i c v.val = c ↔
      own v.val = i ∧ ¬ inX own VS n i v.val ∧ VS (n + v.val) = 1 := by
    intro v; rw [hO v]
    by_cases h : own v.val = i
    · rw [if_pos h]
      rcases newOwn_cases own VS i c hic v.val h with ⟨e, hx⟩ | ⟨e, hx, h2⟩ | ⟨e, hx, h2, -⟩
      · rw [e]; exact ⟨fun h' => by omega, fun h' => absurd hx h'.2.1⟩
      · rw [e]; exact ⟨fun _ => ⟨h, hx, h2⟩, fun _ => rfl⟩
      · rw [e]; exact ⟨fun h' => by omega, fun h' => absurd h'.2.2 h2⟩
    · rw [if_neg h]; exact ⟨fun h' => by have := hown v.val v.isLt; omega, fun h' => absurd h'.1 h⟩
  have hB : ∀ v : Fin n, own' (n := n) own VS i c v.val = c + 1 ↔
      own v.val = i ∧ ¬ inX own VS n i v.val ∧ VS (n + v.val) ≠ 1 ∧ VS v.val ≠ 1 := by
    intro v; rw [hO v]
    by_cases h : own v.val = i
    · rw [if_pos h]
      rcases newOwn_cases own VS i c hic v.val h with ⟨e, hx⟩ | ⟨e, hx, h2⟩ | ⟨e, hx, h2, h3⟩
      · rw [e]; exact ⟨fun h' => by omega, fun h' => absurd hx h'.2.1⟩
      · rw [e]; exact ⟨fun h' => by omega, fun h' => absurd h2 h'.2.2.1⟩
      · rw [e]; exact ⟨fun _ => ⟨h, hx, h2, h3⟩, fun _ => rfl⟩
    · rw [if_neg h]; exact ⟨fun h' => by have := hown v.val v.isLt; omega, fun h' => absurd h'.1 h⟩
  have hXW : ∀ v : Fin n, inX own VS n i v.val → own v.val = i := fun v h => h.1
  have hcls : ∀ v : Fin n, own v.val = i → inX own VS n i v.val ∨
      own' (n := n) own VS i c v.val = c ∨ own' (n := n) own VS i c v.val = c + 1 := by
    intro v h
    rcases newOwn_cases own VS i c hic v.val h with ⟨-, hx⟩ | ⟨-, hx, h2⟩ | ⟨-, hx, h2, h3⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl ((hA v).mpr ⟨h, hx, h2⟩))
    · exact Or.inr (Or.inr ((hB v).mpr ⟨h, hx, h2, h3⟩))
  have adj : ∀ u v : Fin n, (theG n edge).Adj u v → adjN n edge u.val v.val :=
    fun u v h => (theG_adj n edge u v).mp h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      rcases hcls v h with h' | h' | h'
      · exact Or.inl (Or.inl ((hX v).mpr h'))
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
    · rintro ((h | h) | h)
      · exact hXW v ((hX v).mp h)
      · exact ((hA v).mp h).1
      · exact ((hB v).mp h).1
  · rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
    exact ((hA v).mp h2).2.1 ((hX v).mp h1)
  · rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
    exact ((hB v).mp h2).2.1 ((hX v).mp h1)
  · rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  · intro v hv
    rw [toFin_mem, List.mem_append, List.mem_filter] at hv
    rw [Finset.mem_union, toFin_mem, toFin_mem]
    rcases hv with ⟨h, -⟩ | h
    · exact Or.inl h
    · exact Or.inr h
  · intro v hv
    rw [toFin_mem, List.mem_append, List.mem_filter] at hv
    rw [Finset.mem_union, toFin_mem, toFin_mem]
    rcases hv with ⟨h, -⟩ | h
    · exact Or.inl h
    · exact Or.inr h
  · intro u hu v huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨hui, -, hun⟩ := (hA u).mp hu
    have hHu := hW u.val u.isLt hui
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, toFin_mem, List.mem_append, List.mem_filter,
      decide_eq_true_eq]
    rcases hNode.2 u (by simp [hui]) v huv with hv | hv
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hVS := hC u.val u.isLt v.val v.isLt hun hHu (adj u v huv) (hW v.val v.isLt hv)
      by_cases hx : inX own VS n i v.val
      · exact Or.inr (Or.inr ((mem_xL own VS i).mpr ⟨v.isLt, hx⟩))
      · left
        refine (hA v).mpr ⟨hv, hx, ?_⟩
        by_contra hn
        exact hx ⟨hv, Or.inr ⟨hn, hVS⟩⟩
    · rw [toFin_mem] at hv
      right; left
      refine ⟨hv, ?_⟩
      by_cases h3 : LAB v.val = 3
      · exact Or.inr h3
      · exact Or.inl (hC u.val u.isLt v.val v.isLt hun hHu (adj u v huv) (hSH v.val hv h3))
  · intro u hu v huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨hui, -, hun, huvs⟩ := (hB u).mp hu
    have hHu := hW u.val u.isLt hui
    have hvu : adjN n edge v.val u.val := adj v u huv.symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, toFin_mem, List.mem_append, List.mem_filter,
      decide_eq_true_eq]
    rcases hNode.2 u (by simp [hui]) v huv with hv | hv
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hcls v hv with hx | h' | h'
      · exact Or.inr (Or.inr ((mem_xL own VS i).mpr ⟨v.isLt, hx⟩))
      · exfalso
        obtain ⟨-, -, hvn⟩ := (hA v).mp h'
        exact huvs (hC v.val v.isLt u.val u.isLt hvn (hW v.val v.isLt hv) hvu hHu)
      · exact Or.inl h'
    · rw [toFin_mem] at hv
      right; left
      refine ⟨hv, ?_⟩
      by_cases h3 : LAB v.val = 3
      · exact Or.inr h3
      · left; intro hvn
        exact huvs (hC v.val v.isLt u.val u.isLt hvn (hSH v.val hv h3) hvu hHu)

end Solver
end WSL
end

-- ===== from Solutions/WS/SpMath2.lean =====
section
/-! # Sizes of the children of an accepted partition -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys Flow

theorem countP_le_or {l : List ℕ} (p q r : ℕ → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (h : ∀ x ∈ l, p x → q x ∨ r x) :
    l.countP (fun x => decide (p x)) ≤ l.countP (fun x => decide (q x)) + l.countP (fun x => decide (r x)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    by_cases hp : p a
    · rcases ha hp with hq | hr
      · simp [hp, hq]; split_ifs <;> omega
      · simp [hp, hr]; split_ifs <;> omega
    · simp [hp]; split_ifs <;> omega

theorem length_filter_range (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range n).filter (fun x => decide (p x))).length = ((Finset.range n).filter p).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  congr 1; ext x; simp

theorem countP_eq_card {n : ℕ} (l : List ℕ) (hl : VList n l) (p : ℕ → Prop) [DecidablePred p] :
    l.countP (fun x => decide (p x)) = ((Finset.range n).filter (fun x => x ∈ l ∧ p x)).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.1.filter _)]
  congr 1; ext x
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ => ⟨hl.2 x h1, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩

/-- The visited predicate on split nodes, read from `VS`. -/
def visOf (n : ℕ) (VS : ℕ → ℕ) (x : ℕ × Bool) : Prop := VS (if x.2 then n + x.1 else x.1) = 1

/-- The cut: in-copy reached, out-copy not. -/
theorem card_cut {n : ℕ} {N : Net} {F : FState} {VS : ℕ → ℕ} (hI : Inv n N F) (hC : ClosedW n N F VS) :
    ((Finset.range n).filter (fun v => VS v = 1 ∧ VS (n + v) ≠ 1)).card = val n F := by
  classical
  have key := cut_eq_val hI (visOf n VS)
    (fun v hv h1 h2 => by unfold visOf; exact hC.src v hv h1 h2)
    (fun v hv h => by unfold visOf; exact hC.snk v hv h)
    (fun x y hx hy hvx hres => by
      obtain ⟨u, b⟩ := x
      obtain ⟨v, b'⟩ := y
      unfold visOf at hvx ⊢
      simp only at hx hy hvx ⊢
      have dx : dec n (if b then n + u else u) = (u, b) := by
        unfold dec; cases b <;> simp [hx]
      have dy : dec n (if b' then n + v else v) = (v, b') := by
        unfold dec; cases b' <;> simp [hy]
      exact hC.cl _ (by split_ifs <;> omega) hvx _ (by split_ifs <;> omega) (by rw [dx, dy]; exact hres))
    (fun v hv h => hC.vH v hv h)
  rw [← key]
  congr 1
  ext v; simp [visOf]

theorem labAB_cases (S : List ℕ) (a b x : ℕ) :
    labAB S a b x = 1 ∨ labAB S a b x = 2 ∨ labAB S a b x = 3 := by
  unfold labAB; split_ifs <;> simp

theorem sizes_of {n : ℕ} (w : ℕ) (own VS LAB : ℕ → ℕ) (i : ℕ) (S : List ℕ) (hS : VList n S)
    (hdisj : ∀ x ∈ S, own x ≠ i) (a b : ℕ) (hlab : ∀ x ∈ S, LAB x = labAB S a b x)
    (hck : ChecksL S a b (w + 1)) (N : Net) (F : FState)
    (hpa : ∀ v, N.pa v ↔ LAB v = 1) (hpb : ∀ v, N.pb v ↔ LAB v = 2)
    (hinH : ∀ v < n, LAB v = 1 → N.inH v)
    (hI : Inv n N F) (hval : val n F ≤ w + 1 - cnt S a b 3) (hC : ClosedW n N F VS)
    (hsz : S.length ≤ 3 * w + 6) :
    (S.filter (fun x => decide (VS x = 1 ∨ LAB x = 3)) ++ xL (n := n) own VS i).length ≤ 3 * w + 6 ∧
    (S.filter (fun x => decide (VS (n + x) ≠ 1 ∨ LAB x = 3)) ++ xL (n := n) own VS i).length ≤ 3 * w + 6 ∧
    (xL (n := n) own VS i).length ≤ w + 2 := by
  classical
  obtain ⟨c1, c2, c3⟩ := hck
  have hY := card_cut hI hC
  set Yc : ℕ → Prop := fun v => VS v = 1 ∧ VS (n + v) ≠ 1
  -- the separator list
  have hX : (xL (n := n) own VS i).length ≤
      ((Finset.range n).filter (fun v => own v = i ∧ Yc v)).card + 1 := by
    unfold xL; rw [length_filter_range]
    have hsub : (Finset.range n).filter (fun v => inX own VS n i v) ⊆
        (Finset.range n).filter (fun v => own v = i ∧ Yc v) ∪
        (Finset.range n).filter (fun v => own v = i ∧ ∀ u < v, own u ≠ i) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hv ⊢
      obtain ⟨hvn, hvi, h | h⟩ := hv
      · exact Or.inr ⟨hvn, hvi, h⟩
      · exact Or.inl ⟨hvn, hvi, h.2, h.1⟩
    have h1 : ((Finset.range n).filter (fun v => own v = i ∧ ∀ u < v, own u ≠ i)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [Finset.mem_filter, Finset.mem_range] at hx hy
      rcases Nat.lt_trichotomy x y with h | h | h
      · exact absurd hx.2.1 (hy.2.2 x h)
      · exact h
      · exact absurd hy.2.1 (hx.2.2 y h)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  -- S ∩ Y and W ∩ Y are disjoint parts of Y
  have hSY : S.countP (fun x => decide (Yc x)) +
      ((Finset.range n).filter (fun v => own v = i ∧ Yc v)).card ≤
      ((Finset.range n).filter (fun v => VS v = 1 ∧ VS (n + v) ≠ 1)).card := by
    rw [countP_eq_card S hS, ← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      intro v hv
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hv ⊢
      rcases hv with ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
    · rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
      exact hdisj v h1.2.1 h2.2.1
  have hcnt : ∀ k, S.countP (fun x => decide (LAB x = k)) = cnt S a b k := by
    intro k; unfold cnt; apply List.countP_congr; intro x hx; rw [hlab x hx]
  have hor : ∀ k l, S.countP (fun x => decide (LAB x = k ∨ LAB x = l)) ≤ cnt S a b k + cnt S a b l := by
    intro k l; rw [← hcnt k, ← hcnt l]; exact countP_le_or _ _ _ (fun x _ h => h)
  have hA : S.countP (fun x => decide (VS x = 1 ∨ LAB x = 3)) ≤
      cnt S a b 1 + cnt S a b 3 + S.countP (fun x => decide (Yc x)) := by
    have := countP_le_or (l := S) (fun x => VS x = 1 ∨ LAB x = 3) (fun x => LAB x = 1 ∨ LAB x = 3) Yc
      (fun x hx h => by
        rcases labAB_cases S a b x with e | e | e <;> rw [← hlab x hx] at e
        · exact Or.inl (Or.inl e)
        · right
          refine ⟨h.resolve_right (by omega), hC.snk x (hS.2 x hx) ((hpb x).mpr e)⟩
        · exact Or.inl (Or.inr e))
    have := hor 1 3
    omega
  have hB : S.countP (fun x => decide (VS (n + x) ≠ 1 ∨ LAB x = 3)) ≤
      cnt S a b 2 + cnt S a b 3 + S.countP (fun x => decide (Yc x)) := by
    have := countP_le_or (l := S) (fun x => VS (n + x) ≠ 1 ∨ LAB x = 3) (fun x => LAB x = 2 ∨ LAB x = 3) Yc
      (fun x hx h => by
        rcases labAB_cases S a b x with e | e | e <;> rw [← hlab x hx] at e
        · right
          exact ⟨hC.src x (hS.2 x hx) ((hpa x).mpr e) (hinH x (hS.2 x hx) e), h.resolve_right (by omega)⟩
        · exact Or.inl (Or.inl e)
        · exact Or.inl (Or.inr e))
    have := hor 2 3
    omega
  simp only [List.length_append, ← List.countP_eq_length_filter]
  refine ⟨by omega, by omega, by omega⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/SpSplit4.lean =====
section
/-! # The separator split: setup and fallback -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys

def s0Stmt (n : ℕ) : Stmt :=
  let L := layout n
  L.geta sSB aNSB vNI ;; L.geta sS aNSL vNI ;; L.addv sW1 vW vONE ;; L.setv sGOT 0 ;;
  clrStmt n aLAB vN ;; clrStmt n aMA vN ;; clrStmt n aMB vN ;; pwStmt n ;; L.geta sPW aPW sS

def S0Var (x : ℕ) : Prop := x = sSB ∨ x = sS ∨ x = sW1 ∨ x = sGOT ∨ x = sI ∨ PwVar x ∨ x = sPW
def S0Arr (A : ℕ) : Prop := A = aLAB ∨ A = aMA ∨ A = aMB ∨ A = aPW

theorem s0Var_sp (x : ℕ) (h : S0Var x) : SpVar x := by
  rcases h with h | h | h | h | h | h | h
  · subst h; unfold SpVar; decide
  · subst h; unfold SpVar; decide
  · subst h; unfold SpVar; decide
  · subst h; unfold SpVar; decide
  · subst h; unfold SpVar; decide
  · rcases h with h | h | h <;> subst h <;> unfold SpVar <;> decide
  · subst h; unfold SpVar; decide

theorem runs_s0 {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} (σ : AState) (m : Mem)
    (hR : Rel (layout n) σ m) (hN : σ.v vN = n) (hZ : σ.v vZ = 0) (hI : σ.v vNI = i)
    (hi : i < 2 * n + 2) (hrows : RowsOK n edge σ) (hl : VList n (Slist σ i)) :
    Runs (s0Stmt n) m (fun m' k => k ≤ 15 * n + 10 * (Slist σ i).length + 20 ∧ ∃ σ0, Rel (layout n) σ0 m' ∧
      Frame S0Var S0Arr σ σ0 ∧ PStart n edge i σ0 ∧ σ0.v sGOT = 0 ∧
      σ0.v sSB = σ.a aNSB i ∧ σ0.v sS = σ.a aNSL i ∧ σ0.v sW1 = σ.v vW + 1 ∧
      (∀ x < n, σ0.a aLAB x = 0) ∧ (∀ x < n, σ0.a aMA x = 0) ∧ (∀ x < n, σ0.a aMB x = 0)) := by
  have hL := layout_wf n
  have hsn : (Slist σ i).length ≤ n := by
    have h2 : (Slist σ i).toFinset ⊆ Finset.range n := fun x hx => by
      rw [List.mem_toFinset] at hx; exact Finset.mem_range.mpr (hl.2 x hx)
    rw [← List.toFinset_card_of_nodup hl.1]
    exact (Finset.card_le_card h2).trans (by simp)
  have hlen : (Slist σ i).length = σ.a aNSL i := heapList_length _ _ _
  unfold s0Stmt
  refine (runs_geta hL hR (writable n sSB (by decide) (by decide)) (arr_lt n _ (by decide))
    (nv_lt n vNI (by decide)) (by rw [hI, asize_nodeS n aNSB (by decide) (by decide)]; exact hi)).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_geta hL hR1 (writable n sS (by decide) (by decide)) (arr_lt n _ (by decide))
    (nv_lt n vNI (by decide)) (by
      rw [upd_ne (by decide), hI, asize_nodeS n aNSL (by decide) (by decide)]; exact hi)).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_addv hL hR2 (writable n sW1 (by decide) (by decide)) (nv_lt n vW (by decide))
    (nv_lt n vONE (by decide))).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_setv hL hR3 (writable n sGOT (by decide) (by decide)) 0).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  obtain ⟨σ4, hσ4, hR4⟩ := hR4.gen
  have F4 : Frame S0Var S0Arr σ σ4 := by
    rw [hσ4]
    exact (((Frame.of_setV _ _ (Or.inl rfl)).setV _ _ (Or.inr (Or.inl rfl))).setV _ _
      (Or.inr (Or.inr (Or.inl rfl)))).setV _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have o : σ.v vONE = 1 := hR.one
  have sb4 : σ4.v sSB = σ.a aNSB i := by rw [hσ4]; simp [AState.setV, hI]
  have s4 : σ4.v sS = σ.a aNSL i := by rw [hσ4]; simp [AState.setV, hI]
  have w4 : σ4.v sW1 = σ.v vW + 1 := by rw [hσ4]; simp [AState.setV, o]
  have g4 : σ4.v sGOT = 0 := by rw [hσ4]; simp [AState.setV]
  have nS : ∀ x, ¬ S0Var x → σ4.v x = σ.v x := fun x hx => F4.v x hx
  have N4 : σ4.v vN = n := by rw [nS _ (by unfold S0Var PwVar; decide), hN]
  have Z4 : σ4.v vZ = 0 := by rw [nS _ (by unfold S0Var PwVar; decide), hZ]
  refine (runs_clr n aLAB vN (by unfold NA; decide) σ4 m4 hR4 Z4 (by decide) (by decide)
    (by rw [N4, asize_hi n aLAB (by decide) (by decide)]; omega)).then ?_
  rintro m5 k5 ⟨hk5, σ5, hR5, F5, hL5⟩
  have N5 : σ5.v vN = n := by rw [F5.v vN (by decide), N4]
  have Z5 : σ5.v vZ = 0 := by rw [F5.v vZ (by decide), Z4]
  refine (runs_clr n aMA vN (by unfold NA; decide) σ5 m5 hR5 Z5 (by decide) (by decide)
    (by rw [N5, asize_hi n aMA (by decide) (by decide)]; omega)).then ?_
  rintro m6 k6 ⟨hk6, σ6, hR6, F6, hA6⟩
  have N6 : σ6.v vN = n := by rw [F6.v vN (by decide), N5]
  have Z6 : σ6.v vZ = 0 := by rw [F6.v vZ (by decide), Z5]
  refine (runs_clr n aMB vN (by unfold NA; decide) σ6 m6 hR6 Z6 (by decide) (by decide)
    (by rw [N6, asize_hi n aMB (by decide) (by decide)]; omega)).then ?_
  rintro m7 k7 ⟨hk7, σ7, hR7, F7, hB7⟩
  have F7' : Frame S0Var S0Arr σ σ7 :=
    ((F4.trans (F5.mono (fun x h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun A h => Or.inl h))).trans
      (F6.mono (fun x h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun A h => Or.inr (Or.inl h)))).trans
      (F7.mono (fun x h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun A h => Or.inr (Or.inr (Or.inl h))))
  have nI : ∀ x, x = sS ∨ x = sSB ∨ x = sW1 ∨ x = sGOT ∨ x = vZ ∨ x = vN → x ≠ sI := by
    intro x hx; rcases hx with h | h | h | h | h | h <;> subst h <;> decide
  have s7 : σ7.v sS = σ.a aNSL i := by
    rw [F7.v _ (nI _ (by simp)), F6.v _ (nI _ (by simp)), F5.v _ (nI _ (by simp)), s4]
  have Z7 : σ7.v vZ = 0 := by rw [F7.v vZ (by decide), Z6]
  refine (runs_pw σ7 m7 hR7 Z7 (by have : σ7.v vONE = 1 := hR7.one; exact this)
    (by rw [s7, ← hlen]; exact hsn)).then ?_
  rintro m8 k8 ⟨hk8, σ8, hR8, F8, hpw8⟩
  have s8 : σ8.v sS = σ.a aNSL i := by rw [F8.v sS (by unfold PwVar; decide), s7]
  refine (runs_geta hL hR8 (writable n sPW (by decide) (by decide)) (arr_lt n _ (by decide))
    (nv_lt n sS (by decide)) (by
      rw [s8, asize_hi n aPW (by decide) (by decide), ← hlen]; omega)).mono ?_
  rintro m9 _ ⟨rfl, hR9⟩
  have F9 : Frame S0Var S0Arr σ (σ8.setV sPW (σ8.a aPW (σ8.v sS))) :=
    (F7'.trans (F8.mono (fun x h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      (fun A h => Or.inr (Or.inr (Or.inr h))))).setV _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  set σ9 := σ8.setV sPW (σ8.a aPW (σ8.v sS))
  have nP : ∀ x, x = sS ∨ x = sSB ∨ x = sW1 ∨ x = sGOT → ¬ PwVar x ∧ x ≠ sI ∧ x ≠ sPW := by
    intro x hx; rcases hx with h | h | h | h <;> subst h <;> unfold PwVar <;> decide
  have e9 : ∀ x, x = sS ∨ x = sSB ∨ x = sW1 ∨ x = sGOT → σ9.v x = σ4.v x := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := nP x hx
    rw [upd_ne h3, F8.v x h1, F7.v x h2, F6.v x h2, F5.v x h2]
  have s9 : σ9.v sS = σ.a aNSL i := by rw [e9 _ (by simp), s4]
  have sb9 : σ9.v sSB = σ.a aNSB i := by rw [e9 _ (by simp), sb4]
  have a9 : ∀ A, A ≠ aPW → σ9.a A = σ7.a A := fun A hA => F8.a A hA
  have hS9 : heapList σ9 (σ9.v sSB) (σ9.v sS) = Slist σ i := by
    rw [s9, sb9, heapList_eqh F9.h]; rfl
  have hFC : FCtx n edge i σ := ⟨hN, hZ, o, hI, hrows⟩
  have hpw9 : ∀ k ≤ σ9.v sS, σ9.a aPW k = 2 ^ k := by
    intro k hk; rw [s9] at hk; exact hpw8 k (by rw [s7]; exact hk)
  refine ⟨by rw [hlen]; omega, σ9, hR9, F9, ⟨hFC.frame' F9 s0Var_sp (fun A h => by
      rcases h with h | h | h | h <;> subst h <;> decide), hpw9, by rw [hS9]; exact hl, ?_⟩,
    by rw [e9 _ (by simp), g4], sb9, s9, by rw [e9 _ (by simp), w4], fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [upd_eq]; exact hpw9 _ le_rfl
  · rw [a9 _ (by decide), F7.a aLAB (by decide), F6.a aLAB (by decide), hL5, if_pos (by rw [N4]; exact hx)]
  · rw [a9 _ (by decide), F7.a aMA (by decide), hA6, if_pos (by rw [N5]; exact hx)]
  · rw [a9 _ (by decide), hB7, if_pos (by rw [N6]; exact hx)]

/-- Fallback: forget the reachability information. -/
def fbStmt (n : ℕ) : Stmt := (layout n).addv sN2 vN vN ;; clrStmt n aVS sN2

theorem runs_fb {n : ℕ} (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hN : σ.v vN = n)
    (hZ : σ.v vZ = 0) :
    Runs (fbStmt n) m (fun m' k => k ≤ 10 * n + 3 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame (fun x => x = sN2 ∨ x = sI) (fun A => A = aVS) σ σ' ∧ ∀ x < 2 * n, σ'.a aVS x = 0) := by
  have hL := layout_wf n
  unfold fbStmt
  refine (runs_addv hL hR (writable n sN2 (by decide) (by decide)) (nv_lt n vN (by decide))
    (nv_lt n vN (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_clr n aVS sN2 (by unfold NA; decide) _ m1 hR1 (by rw [upd_ne (by decide), hZ]) (by decide)
    (by decide) (by rw [upd_eq, hN, asize_hi n aVS (by decide) (by decide)]; omega)).mono ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, F2, hV2⟩
  refine ⟨by rw [upd_eq, hN] at hk2; omega, σ2, hR2,
    (Frame.of_setV _ _ (Or.inl rfl)).trans (F2.mono (fun x h => Or.inr h) (fun A h => h)), fun x hx => ?_⟩
  rw [hV2, if_pos (by rw [upd_eq, hN]; omega)]

end Solver
end WSL
end

-- ===== from Solutions/WS/SpSplit5.lean =====
section
/-! # The separator split: everything before the build -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys Flow

def preStmt (n : ℕ) : Stmt :=
  s0Stmt n ;; partLoop n ;; .ite ((layout n).cGt sGOT vZ) .skip (fbStmt n)

def PrVar (x : ℕ) : Prop := S0Var x ∨ SVar x ∨ x = sN2
def PrArr (A : ℕ) : Prop := S0Arr A ∨ TryArr A

def preCost (n : ℕ) (edge : Fin n → Fin n → Bool) (w s : ℕ) : ℕ :=
  15 * n + 10 * s + 20 + partCost n edge s (w + 1) + 10 * n + 6

structure PreB (n : ℕ) (edge : Fin n → Fin n → Bool) (w : ℕ) (σ σb : AState) : Prop where
  fr : Frame PrVar PrArr σ σb
  sb : σb.v sSB = σ.a aNSB (σ.v vNI)
  s : σb.v sS = σ.a aNSL (σ.v vNI)
  res : (∃ a b, ChecksL (Slist σ (σ.v vNI)) a b (w + 1) ∧
      (∀ x ∈ Slist σ (σ.v vNI), σb.a aLAB x = labAB (Slist σ (σ.v vNI)) a b x) ∧
      Flow.Inv n (netOf n edge σb (σ.v vNI)) (FS σb) ∧
      val n (FS σb) ≤ w + 1 - cnt (Slist σ (σ.v vNI)) a b 3 ∧
      ClosedW n (netOf n edge σb (σ.v vNI)) (FS σb) (σb.a aVS)) ∨
    ((∀ x < 2 * n, σb.a aVS x = 0) ∧ ¬ RobertsonSeymour1986.GM5.TreewidthLE (theG n edge) w)

theorem runs_pre {n : ℕ} {edge : Fin n → Fin n → Bool} {w i : ℕ} (σ : AState) (m : Mem)
    (hR : Rel (layout n) σ m) (hN : σ.v vN = n) (hZ : σ.v vZ = 0) (hI : σ.v vNI = i)
    (hi : i < 2 * n + 2) (hrows : RowsOK n edge σ) (hW : σ.v vW = w) (hl : VList n (Slist σ i))
    (hdisj : ∀ x ∈ Slist σ i, σ.a aOWN x ≠ i) :
    Runs (preStmt n) m (fun m' k => k ≤ preCost n edge w (Slist σ i).length ∧ ∃ σb, Rel (layout n) σb m' ∧
      PreB n edge w σ σb) := by
  have hL := layout_wf n
  have hlen : (Slist σ i).length = σ.a aNSL i := heapList_length _ _ _
  unfold preStmt
  refine (runs_s0 (edge := edge) σ m hR hN hZ hI hi hrows hl).then ?_
  rintro m1 k1 ⟨hk1, σ0, hR1, F0, hP0, g0, sb0, s0, w0, lab0, ma0, mb0⟩
  have hS0 : heapList σ0 (σ0.v sSB) (σ0.v sS) = Slist σ i := by
    rw [sb0, s0, heapList_eqh F0.h]; rfl
  rw [hW] at w0
  refine (runs_partLoop σ0 m1 hP0 hR1 g0 (fun x hx => by rw [hS0] at hx; exact ma0 x (hl.2 x hx))
    (fun x hx => by rw [hS0] at hx; exact mb0 x (hl.2 x hx))).then ?_
  rintro m2 k2 ⟨hk2, σp, hR2, hPC, hSt⟩
  rw [s0, ← hlen, w0] at hk2
  unfold PSt Good at hSt
  rw [hS0, w0] at hSt
  have Fp : Frame PrVar PrArr σ σp :=
    (F0.mono (fun x h => Or.inl h) (fun A h => Or.inl h)).trans
      (hPC.fr.mono (fun x h => Or.inr (Or.inl h)) (fun A h => Or.inr h))
  have nP : ∀ x, x = sSB ∨ x = sS ∨ x = vN ∨ x = vZ → ¬ SVar x := by
    intro x hx; rcases hx with h | h | h | h <;> subst h <;>
      unfold SVar TryVar DecVar LabVar ChkVar RoundVar BFSVar AugVar InitVar StepVar InVar OutVar
        RestVar ScanVar SBVarS <;> decide
  have sbp : σp.v sSB = σ.a aNSB (σ.v vNI) := by rw [hPC.fr.v _ (nP _ (by simp)), sb0, hI]
  have sp : σp.v sS = σ.a aNSL (σ.v vNI) := by rw [hPC.fr.v _ (nP _ (by simp)), s0, hI]
  have Zp : σp.v vZ = 0 := by rw [hPC.fr.v _ (nP _ (by simp)), hP0.fc.Z]
  have Np : σp.v vN = n := by rw [hPC.fr.v _ (nP _ (by simp)), hP0.fc.N]
  have ownp : σp.a aOWN = σ.a aOWN := by
    rw [hPC.fr.a aOWN (by unfold TryArr LabArr FlowArr BArr AugArr; decide),
      F0.a aOWN (by unfold S0Arr; decide)]
  refine Runs.ite (fun hc => ?_) (fun hc => ?_)
  · rw [cGt_eval hL hR2 (nv_lt n sGOT (by decide)) (nv_lt n vZ (by decide)), Zp] at hc
    rcases hSt with ⟨g1, a, b, hck, hlab, hI', hv, hcl⟩ | ⟨g, -⟩
    · refine Runs.skip ⟨by unfold preCost; omega, σp, hR2, ⟨Fp, sbp, sp, Or.inl ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
      all_goals first | (rw [hI]; assumption) | skip
    · omega
  · rw [cGt_eval hL hR2 (nv_lt n sGOT (by decide)) (nv_lt n vZ (by decide)), Zp] at hc
    rcases hSt with ⟨g1, -⟩ | ⟨g, hdone⟩
    · omega
    refine (runs_fb σp m2 hR2 Np Zp).mono ?_
    rintro m3 k3 ⟨hk3, σf, hR3, Ff, hVf⟩
    have nf : ∀ x, x = sSB ∨ x = sS → ¬ (x = sN2 ∨ x = sI) := by
      intro x hx; rcases hx with h | h <;> subst h <;> decide
    refine ⟨by unfold preCost; omega, σf, hR3, ⟨Fp.trans (Ff.mono (fun x h => by
        rcases h with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      (fun A h => Or.inr (Or.inr (Or.inl (Or.inl h))))),
      by rw [Ff.v _ (nf _ (by simp)), sbp], by rw [Ff.v _ (nf _ (by simp)), sp], Or.inr ⟨hVf, fun hB => ?_⟩⟩⟩
    obtain ⟨a, b, ha, hb, hnf⟩ := exists_good w hB (σ0.a aOWN) (σ0.a aLAB) (Slist σ i) i hl
      (fun x hx => by rw [F0.a aOWN (by unfold S0Arr; decide)]; exact hdisj x hx)
      (fun x hx _ => lab0 x hx)
    rw [hlen] at ha hb
    exact hnf (hdone a b (by rw [s0]; exact hb) (Or.inl (by rw [s0]; exact ha)))

end Solver
end WSL
end

-- ===== from Solutions/WS/SpSplit6.lean =====
section
/-! # The separator split: the specification -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys Flow

theorem xList_eq_xL (n : ℕ) (σ : AState) : xList n σ n = xL (n := n) (σ.a aOWN) (σ.a aVS) (σ.v vNI) := rfl

theorem vlist_xL {n : ℕ} (own VS : ℕ → ℕ) (i : ℕ) : VList n (xL (n := n) own VS i) :=
  ⟨(List.nodup_range).filter _, fun x hx => ((mem_xL own VS i).mp hx).1⟩

theorem vlist_child {n : ℕ} (own VS : ℕ → ℕ) (i : ℕ) (S : List ℕ) (hS : VList n S)
    (hdisj : ∀ x ∈ S, own x ≠ i) (p : ℕ → Bool) : VList n (S.filter p ++ xL (n := n) own VS i) := by
  refine ⟨List.Nodup.append (hS.1.filter _) (vlist_xL own VS i).1 ?_, fun x hx => ?_⟩
  · intro x hx1 hx2
    exact hdisj x (List.mem_filter.mp hx1).1 ((mem_xL own VS i).mp hx2).2.1
  · rcases List.mem_append.mp hx with h | h
    · exact hS.2 x (List.mem_filter.mp h).1
    · exact (vlist_xL own VS i).2 x h

theorem xL_ne {n : ℕ} (own VS : ℕ → ℕ) (i : ℕ) (h : ∃ v < n, own v = i) : xL (n := n) own VS i ≠ [] := by
  classical
  have h' : ∃ v, v < n ∧ own v = i := by obtain ⟨v, hv, hv'⟩ := h; exact ⟨v, hv, hv'⟩
  set v0 := Nat.find h'
  have hv0 := Nat.find_spec h'
  have hmin : ∀ u < v0, own u ≠ i := fun u hu hu' => Nat.find_min h' hu ⟨by have := hv0.1; omega, hu'⟩
  intro hnil
  have : v0 ∈ xL (n := n) own VS i := (mem_xL own VS i).mpr ⟨hv0.1, hv0.2, Or.inl hmin⟩
  rw [hnil] at this; simp at this

theorem filter_PSA (n : ℕ) (σ : AState) (S : List ℕ) :
    S.filter (fun x => decide (PSA σ x)) = S.filter (fun x => decide (σ.a aVS x = 1 ∨ σ.a aLAB x = 3)) := by
  apply List.filter_congr; intro x _; unfold PSA; rfl

theorem filter_PSB (n : ℕ) (σ : AState) (S : List ℕ) :
    S.filter (fun x => decide (PSB n σ x)) =
      S.filter (fun x => decide (σ.a aVS (n + x) ≠ 1 ∨ σ.a aLAB x = 3)) := by
  apply List.filter_congr; intro x _; unfold PSB; rfl

def splitStmt (n : ℕ) : Stmt := preStmt n ;; buildStmt n

def PFw (n : ℕ) (edge : Fin n → Fin n → Bool) (w : ℕ) (σ : AState) : Prop := RowsOK n edge σ ∧ σ.v vW = w

def splitCb (n : ℕ) (edge : Fin n → Fin n → Bool) (w s : ℕ) : ℕ := preCost n edge w s + buildCost n s

/-- The combinatorial content of the split, from the facts after the pre-phase. -/
theorem split_math {n : ℕ} {edge : Fin n → Fin n → Bool} {w : ℕ} (σ σb : AState) (i c : ℕ)
    (hpre : PreB n edge w σ σb) (hI : σ.v vNI = i) (hic : i < c) (hown : ∀ v < n, σ.a aOWN v < c)
    (hNode : DP.NodeOK (theG n edge) (ownSet n σ i) (toFin n (Slist σ i))) (hl : VList n (Slist σ i))
    (eOWN : σb.a aOWN = σ.a aOWN) :
    DP.SplitOK (theG n edge) (ownSet n σ i) (toFin n (Slist σ i))
      (toFin n (xL (n := n) (σ.a aOWN) (σb.a aVS) i))
      (Finset.univ.filter (fun v : Fin n => own' (n := n) (σ.a aOWN) (σb.a aVS) i c v.val = c))
      (toFin n ((Slist σ i).filter (fun x => decide (σb.a aVS x = 1 ∨ σb.a aLAB x = 3)) ++
        xL (n := n) (σ.a aOWN) (σb.a aVS) i))
      (Finset.univ.filter (fun v : Fin n => own' (n := n) (σ.a aOWN) (σb.a aVS) i c v.val = c + 1))
      (toFin n ((Slist σ i).filter (fun x => decide (σb.a aVS (n + x) ≠ 1 ∨ σb.a aLAB x = 3)) ++
        xL (n := n) (σ.a aOWN) (σb.a aVS) i)) ∧
    (RobertsonSeymour1986.GM5.TreewidthLE (theG n edge) w → (Slist σ i).length ≤ 3 * w + 6 →
      ((Slist σ i).filter (fun x => decide (σb.a aVS x = 1 ∨ σb.a aLAB x = 3)) ++
        xL (n := n) (σ.a aOWN) (σb.a aVS) i).length ≤ 3 * w + 6 ∧
      ((Slist σ i).filter (fun x => decide (σb.a aVS (n + x) ≠ 1 ∨ σb.a aLAB x = 3)) ++
        xL (n := n) (σ.a aOWN) (σb.a aVS) i).length ≤ 3 * w + 6 ∧
      (xL (n := n) (σ.a aOWN) (σb.a aVS) i).length ≤ w + 2) := by
  have hdisj : ∀ x ∈ Slist σ i, σ.a aOWN x ≠ i := fun x hx hx' =>
    Finset.disjoint_left.mp hNode.1 (show (⟨x, hl.2 x hx⟩ : Fin n) ∈ toFin n (Slist σ i) by
      rw [toFin_mem]; exact hx) (by simp [ownSet, hx'])
  rcases hpre.res with ⟨a, b, hck, hlab, hInv, hval, hcl⟩ | ⟨hVS, hnB⟩
  · rw [hI] at hck hlab hInv hval hcl
    set N := netOf n edge σb i
    have hH : ∀ v < n, σ.a aOWN v = i → N.inH v := fun v hv h => ⟨hv, Or.inl (by rw [eOWN]; exact h)⟩
    have hSH : ∀ v ∈ Slist σ i, σb.a aLAB v ≠ 3 → N.inH v := by
      intro v hv h3
      refine ⟨hl.2 v hv, Or.inr ?_⟩
      rw [hlab v hv] at h3 ⊢
      rcases labAB_cases (Slist σ i) a b v with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd e h3
    have hC : ∀ u < n, ∀ v < n, σb.a aVS (n + u) = 1 → N.inH u → adjN n edge u v → N.inH v →
        σb.a aVS v = 1 := by
      intro u hu v hv h1 h2 h3 h4
      refine hcl.cl (n + u) (by omega) h1 v (by omega) ?_
      have d1 : dec n (n + u) = (u, true) := by unfold dec; rw [if_neg (by omega)]; simp
      have d2 : dec n v = (v, false) := by unfold dec; rw [if_pos hv]
      rw [d1, d2]
      exact Or.inl ⟨h3, h2, h4⟩
    refine ⟨splitOK_of edge (σ.a aOWN) (σb.a aVS) (σb.a aLAB) i c (Slist σ i) hic hown hNode
      N.inH hH hSH hC, fun _ hsz => ?_⟩
    exact sizes_of w (σ.a aOWN) (σb.a aVS) (σb.a aLAB) i (Slist σ i) hl hdisj a b hlab hck N (FS σb)
      (fun v => Iff.rfl) (fun v => Iff.rfl) (fun v hv h => ⟨hv, Or.inr (Or.inl h)⟩) hInv hval hcl hsz
  · refine ⟨splitOK_of edge (σ.a aOWN) (σb.a aVS) (σb.a aLAB) i c (Slist σ i) hic hown hNode
      (fun _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial) ?_, fun hB => absurd hB hnB⟩
    intro u hu v _ h1
    rw [hVS (n + u) (by omega)] at h1
    omega

theorem tp_notP {x : ℕ} (h : TPVar x) : ¬ PrVar x := by
  rcases h with h | h | h | h | h <;> subst h <;>
    unfold PrVar S0Var PwVar SVar TryVar DecVar LabVar ChkVar RoundVar BFSVar AugVar InitVar
      StepVar InVar OutVar RestVar ScanVar SBVarS <;> decide

theorem tp_notB {x : ℕ} (h : TPVar x) : ¬ BdVar x := by
  rcases h with h | h | h | h | h <;> subst h <;> unfold BdVar AVar ClsVar LVar FiltVar CVy <;> decide

theorem tp_not {x : ℕ} (h : TPVar x) : ¬ PrVar x ∧ ¬ BdVar x := ⟨tp_notP h, tp_notB h⟩

theorem tprot_notP {A : ℕ} (h : TProt A) : ¬ PrArr A := by
  rcases h with h | h | h | h | h <;> subst h <;> unfold PrArr S0Arr TryArr LabArr FlowArr BArr AugArr <;>
    decide

theorem tprot_notN {A : ℕ} (h : TProt A) : ¬ NodeA A := by
  rcases h with h | h | h | h | h <;> subst h <;> unfold NodeA NodeArr <;> decide

theorem tprot_not {A : ℕ} (h : TProt A) : ¬ PrArr A ∧ ¬ NodeA A := ⟨tprot_notP h, tprot_notN h⟩

theorem splitSpec (n : ℕ) (edge : Fin n → Fin n → Bool) (w : ℕ) :
    SplitSpec n edge (PFw n edge w) (RobertsonSeymour1986.GM5.TreewidthLE (theG n edge) w) (3 * w + 6)
      (w + 2) (splitStmt n) (splitCb n edge w) := by
  intro σ m i c hR hPF hI hC hc2 hic hne hown hNode hl hBel hZ hN
  have hL := layout_wf n
  have hdisj : ∀ x ∈ Slist σ i, σ.a aOWN x ≠ i := fun x hx hx' =>
    Finset.disjoint_left.mp hNode.1 (show (⟨x, hl.2 x hx⟩ : Fin n) ∈ toFin n (Slist σ i) by
      rw [toFin_mem]; exact hx) (by simp [ownSet, hx'])
  unfold splitStmt
  refine (runs_pre (edge := edge) (w := w) σ m hR hN hZ hI (by omega) hPF.1 hPF.2 hl hdisj).then ?_
  rintro m1 k1 ⟨hk1, σb, hR1, hpre⟩
  have nPV : ∀ x, x = vZ ∨ x = vN ∨ x = vNI ∨ x = vNC ∨ x = vHP → ¬ PrVar x := by
    intro x hx; rcases hx with h | h | h | h | h <;> subst h <;>
      unfold PrVar S0Var PwVar SVar TryVar DecVar LabVar ChkVar RoundVar BFSVar AugVar InitVar StepVar
        InVar OutVar RestVar ScanVar SBVarS <;> decide
  have eZ : σb.v vZ = 0 := by rw [hpre.fr.v _ (nPV _ (by simp)), hZ]
  have eN : σb.v vN = n := by rw [hpre.fr.v _ (nPV _ (by simp)), hN]
  have eI : σb.v vNI = i := by rw [hpre.fr.v _ (nPV _ (by simp)), hI]
  have eC : σb.v vNC = c := by rw [hpre.fr.v _ (nPV _ (by simp)), hC]
  have eH : σb.v vHP = σ.v vHP := hpre.fr.v _ (nPV _ (by simp))
  have nPA : ∀ A, A = aOWN ∨ NodeArr A → ¬ PrArr A := by
    intro A hA
    rcases hA with h | h
    · subst h; unfold PrArr S0Arr TryArr LabArr FlowArr BArr AugArr; decide
    · rcases h with h | h | h | h | h | h <;> subst h <;>
        unfold PrArr S0Arr TryArr LabArr FlowArr BArr AugArr <;> decide
  have eOWN : σb.a aOWN = σ.a aOWN := hpre.fr.a _ (nPA _ (Or.inl rfl))
  have eNA : ∀ A, NodeArr A → σb.a A = σ.a A := fun A h => hpre.fr.a _ (nPA _ (Or.inr h))
  have eS : Sof σb = Slist σ i := by
    unfold Sof Slist; rw [hpre.sb, hpre.s, hI, heapList_eqh hpre.fr.h]
  refine (runs_build σb m1 hR1 eZ eN (by rw [eS]; exact hl)
    (by rw [hpre.sb, hpre.s, eH, hI]; exact hBel) (by rw [eI]; omega) (by rw [eC]; exact hc2)).mono ?_
  rintro m2 k2 ⟨hk2, σ', hR2, hB⟩
  rw [hpre.s, hI, ← (heapList_length σ (σ.a aNSB i) (σ.a aNSL i))] at hk2
  change k2 ≤ buildCost n (Slist σ i).length at hk2
  -- the lists
  have hX : Xlist σ' i = xL (n := n) (σ.a aOWN) (σb.a aVS) i := by
    unfold Xlist; rw [hB.nxb, hB.nxl, eI, if_pos rfl, if_pos rfl, hB.lx, xList_eq_xL, eOWN, eI]
  have hSA : Slist σ' c = (Slist σ i).filter (fun x => decide (σb.a aVS x = 1 ∨ σb.a aLAB x = 3)) ++
      xL (n := n) (σ.a aOWN) (σb.a aVS) i := by
    unfold Slist; rw [hB.nsb, hB.nsl, eC, if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl, hB.la]
    unfold SAof; rw [eS, filter_PSA n, xList_eq_xL, eOWN, eI]; rfl
  have hSB : Slist σ' (c + 1) =
      (Slist σ i).filter (fun x => decide (σb.a aVS (n + x) ≠ 1 ∨ σb.a aLAB x = 3)) ++
      xL (n := n) (σ.a aOWN) (σb.a aVS) i := by
    unfold Slist; rw [hB.nsb, hB.nsl, eC, if_pos rfl, if_pos rfl, hB.lb]
    unfold SBof; rw [eS, filter_PSB n, xList_eq_xL, eOWN, eI]; rfl
  have hOWN : ∀ v, σ'.a aOWN v = own' (n := n) (σ.a aOWN) (σb.a aVS) i c v := by
    intro v; rw [hB.own v, eOWN, eI, eC]; rfl
  have hOS : ∀ d, ownSet n σ' d = Finset.univ.filter (fun v : Fin n =>
      own' (n := n) (σ.a aOWN) (σb.a aVS) i c v.val = d) := by
    intro d; unfold ownSet; apply Finset.filter_congr; intro v _; rw [hOWN]
  obtain ⟨hsplit, hsmall⟩ := split_math σ σb i c hpre hI hic hown hNode hl eOWN
  have hHP : σ'.v vHP = σ.v vHP + (xList n σb n).length + (SAof n σb).length + (SBof n σb).length := by
    rw [hB.hp, eH]
  refine ⟨fun hBnd => by unfold splitCb; omega, σ', hR2, ⟨?_, ?_, ?_, fun x hx => ?_, ?_, fun j hj => ?_,
    fun A hA => ?_, fun j h1 h2 => ?_, fun j h1 h2 => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun v hv h => ?_, fun v hv h => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hB.nca, eI, if_pos rfl, eC]
  · rw [hB.ncb, eI, if_pos rfl, eC]
  · rw [hB.nc, eC]
  · obtain ⟨h1, h2⟩ := tp_not hx
    rw [hB.v x h2, hpre.fr.v x h1]
  · rw [hHP]; omega
  · rw [hB.low j (by rw [eH]; exact hj), hpre.fr.h]
  · obtain ⟨h1, h2⟩ := tprot_not hA
    rw [hB.arr A h2, hpre.fr.a A h1]
  · rw [hB.nsb, eC, if_neg h2, if_neg h1, eNA _ (by unfold NodeArr; simp)]
  · rw [hB.nsl, eC, if_neg h2, if_neg h1, eNA _ (by unfold NodeArr; simp)]
  · rw [hB.nxb, eI, if_neg hj, eNA _ (by unfold NodeArr; simp)]
  · rw [hB.nxl, eI, if_neg hj, eNA _ (by unfold NodeArr; simp)]
  · rw [hB.nca, eI, if_neg hj, eNA _ (by unfold NodeArr; simp)]
  · rw [hB.ncb, eI, if_neg hj, eNA _ (by unfold NodeArr; simp)]
  · unfold Below; rw [hB.nxb, hB.nxl, eI, if_pos rfl, if_pos rfl, hHP]; omega
  · unfold Below; rw [hB.nsb, hB.nsl, eC, if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl, hHP]
    omega
  · unfold Below; rw [hB.nsb, hB.nsl, eC, if_pos rfl, if_pos rfl, hHP, eH]
  · rw [hX]; exact vlist_xL _ _ _
  · rw [hSA]; exact vlist_child _ _ _ _ hl hdisj _
  · rw [hSB]; exact vlist_child _ _ _ _ hl hdisj _
  · rw [hB.own v, eOWN, eI, if_neg (fun h' => h h'.2)]
  · rw [hOWN v]; unfold own'; rw [if_pos ⟨hv, h⟩]
    rcases newOwn_cases (σ.a aOWN) (σb.a aVS) i c hic v h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  · ext v
    rw [hX, toFin_mem, mem_xL]
    simp only [ownSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hOWN]; unfold own'
    constructor
    · rintro ⟨-, hx⟩
      refine ⟨hx.1, ?_⟩
      rw [if_pos ⟨v.isLt, hx.1⟩]
      rcases newOwn_cases (σ.a aOWN) (σb.a aVS) i c hic v.val hx.1 with ⟨e, -⟩ | ⟨-, hx', -⟩ | ⟨-, hx', -⟩
      · exact e
      · exact absurd hx hx'
      · exact absurd hx hx'
    · rintro ⟨h1, h2⟩
      rw [if_pos ⟨v.isLt, h1⟩] at h2
      refine ⟨v.isLt, ?_⟩
      rcases newOwn_cases (σ.a aOWN) (σb.a aVS) i c hic v.val h1 with ⟨-, hx⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact hx
      · omega
      · omega
  · rw [hX]
    obtain ⟨v, hv⟩ := hne
    exact xL_ne _ _ _ ⟨v.val, v.isLt, by simpa [ownSet] using hv⟩
  · rw [hX, hSA, hSB, hOS, hOS]; exact hsplit
  · intro hBnd hsz
    rw [hX, hSA, hSB]; exact hsmall hBnd hsz
  · rw [hB.ra, hpre.fr.ra]
  · rw [hB.rh, hpre.fr.rh]

end Solver
end WSL
end


