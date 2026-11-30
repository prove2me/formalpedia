-- Prove2me | Definitions.hex_ff.hex_dc.Def_MTSPR_S8Y
-- name    : MTSPR_S8Y
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:34:35.808858+00:00
-- url     : https://prove2.me/theorems/ffdc7848-0aed-5cb5-8920-6b1f61ad4bd0
-- title:
--   Section 8: Lemmas 8.3, 8.8, 8.11 and 8.1 (discrete model)
-- statement:
--   Section 8 of Azarmehr–Behnezhad, *Metric TSP in Sublinear Time: Breaking Two Approximation*, in the unified discrete model of Section 8 (module `MTSPR_MATH3`). Building on the claims of `MTSPR_S8X`, the module proves:
--
--   1. **Lemma 8.8** in the model: the local-solution bound $K_P\ge w(P)-w(B\cap P)-12r+R_P-G_P$ for undamaged regular cells.
--   2. The fragment analysis of the contracted cells (Section 8.2, Claims 8.13 and 8.14 in the model).
--   3. **Lemma 8.3**: the expected total of the local solutions $K_P$ over the regular cells.
--   4. **Lemma 8.11**: the expected value $A_P-2\tau_P$ of the contracted-cell solutions.
--   5. **Lemma 8.1**: the expected objective $L-\tau$ of the algorithm is at least $K-O(D)-o(M)$.
--
--   All error terms are explicit.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8, Lemmas 8.1, 8.3, 8.8, 8.11 (pp.24-33)

import Mathlib
import Definitions.hex_e2.hex_03.Def_MTSPR_S8X

/-!
# MTSPR_S8Y

Section 8 of Azarmehr-Behnezhad in the unified discrete model: Lemma 8.8 in the model, the contracted-cell fragment analysis, Lemma 8.3, Lemma 8.11 and Lemma 8.1.
-/

set_option linter.all false

section MTSPR_S8_A_Frag

/-!
# S8, agent A: cell fragments — `A_H_le`, `sum_AP`, `tau_split`, `H_up`

Proofs (independent of the missing (unproved) lemmas of `Skeleton.lean`; in particular `A_H_le` does not use
`frag_shape`: disjointness of cell fragments is proved directly from the equivalence-class definition).
-/

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSP814 MTSP814.RTree

variable {n : ℕ} {I : Inst n} {Co : Core I}

namespace CellDec
variable (Δ : CellDec Co) (Fr : Frags I Co) (pr : Par)

/-! ## Cell fragments are equivalence classes inside `V°` -/

lemma eqvGen_Vo {a b : Fin n} (h : Relation.EqvGen (Δ.CFRel Fr pr) a b) :
    a = b ∨ (a ∈ Δ.Vo Fr pr ∧ b ∈ Δ.Vo Fr pr) := by
  induction h with
  | rel x y hxy => exact Or.inr ⟨hxy.1, hxy.2.1⟩
  | refl x => exact Or.inl rfl
  | symm x y _ ih => rcases ih with h | h
                     · exact Or.inl h.symm
                     · exact Or.inr ⟨h.2, h.1⟩
  | trans x y z _ _ ih1 ih2 =>
    rcases ih1 with rfl | h1
    · exact ih2
    · rcases ih2 with rfl | h2
      · exact Or.inr h1
      · exact Or.inr ⟨h1.1, h2.2⟩

lemma mem_cfrags {F : Finset (Fin n)} (hF : F ∈ Δ.cfrags Fr pr) :
    ∃ u ∈ Δ.Vo Fr pr, F = Δ.cfragOf Fr pr u := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hF
  exact ⟨u, hu, rfl⟩

lemma cfrag_subset_Vo (j : Δ.FIdx Fr pr) : j.1 ⊆ Δ.Vo Fr pr := by
  obtain ⟨u, hu, hj⟩ := Δ.mem_cfrags Fr pr j.2
  intro w hw
  rw [hj] at hw
  rcases Δ.eqvGen_Vo Fr pr (Finset.mem_filter.mp hw).2 with rfl | h
  · exact hu
  · exact h.2

lemma cfrag_nonempty (j : Δ.FIdx Fr pr) : j.1.Nonempty := by
  obtain ⟨u, -, hj⟩ := Δ.mem_cfrags Fr pr j.2
  exact ⟨u, by rw [hj]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl u⟩⟩

lemma cfrag_disjoint {i j : Δ.FIdx Fr pr} (hij : i ≠ j) : Disjoint i.1 j.1 := by
  obtain ⟨u, -, hi⟩ := Δ.mem_cfrags Fr pr i.2
  obtain ⟨u', -, hj⟩ := Δ.mem_cfrags Fr pr j.2
  rw [Finset.disjoint_left]
  intro w hwi hwj
  apply hij
  apply Subtype.ext
  rw [hi] at hwi ⊢; rw [hj] at hwj ⊢
  have h1 := (Finset.mem_filter.mp hwi).2
  have h2 := (Finset.mem_filter.mp hwj).2
  have huu : Relation.EqvGen (Δ.CFRel Fr pr) u u' := h1.trans _ _ _ (h2.symm _ _)
  ext z
  simp only [cfragOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => (huu.symm _ _).trans _ _ _ h, fun h => huu.trans _ _ _ h⟩

lemma FF_erase_subset (j : Δ.FIdx Fr pr) : (Δ.FF Fr pr j).erase (Δ.Fo Fr pr j) ⊆ j.1 := by
  intro y hy
  obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
  rcases Finset.mem_insert.mp hy with h | h
  · exact absurd h hne
  · exact h

/-- A cell fragment is not closed under `parR` (it lies outside `F_split ⊇ S_root`), so its top is one of
its vertices. -/
lemma ftop_mem (j : Δ.FIdx Fr pr) : Fr.ftop j.1 ∈ j.1 := by
  have hex : ∃ v ∈ j.1, Fr.parR v ∉ j.1 := by
    by_contra hcon
    push Not at hcon
    have key : ∀ k, ∀ v, Fr.rank v = k → v ∈ j.1 → False := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro v hvk hv
        have hvo := Δ.cfrag_subset_Vo Fr pr j hv
        have hvs : v ∉ MTSPFR.Fsplit Fr.parR Fr.Sroot Fr.Ssplit := (Finset.mem_filter.mp hvo).2.1
        by_cases hR : v ∈ Fr.Sroot
        · exact hvs (by unfold MTSPFR.Fsplit; exact Finset.mem_union_left _ hR)
        · exact ih _ (hvk ▸ Fr.hrank v hR) (Fr.parR v) rfl (hcon v hv)
    obtain ⟨v, hv⟩ := Δ.cfrag_nonempty Fr pr j
    exact key _ v rfl hv
  unfold Frags.ftop
  rw [dif_pos hex]
  exact hex.choose_spec.1

lemma fcell_contracted (j : Δ.FIdx Fr pr) : Δ.Contracted pr (Δ.fcell Fr pr j) :=
  (Finset.mem_filter.mp (Δ.cfrag_subset_Vo Fr pr j (Δ.ftop_mem Fr pr j))).2.2.1

lemma H_subset_nr : Δ.H pr ⊆ I.nr := by
  intro x hx
  simp only [H, Finset.mem_union] at hx
  rcases hx with ((h | h) | h) | h <;> exact Finset.filter_subset _ _ h

end CellDec

section Contracted
variable (Cm : Cmp I Co) (Fr : Frags I Co) (pr : Par) (Δ : CellDec Co)

lemma d_nonneg (x y : Fin n) : 0 ≤ I.d x y := by
  have h := I.hd.2.2 x y x
  rw [(I.hd.1 x x).mpr rfl, I.symm y x] at h
  linarith

/-- `A_H ≤ M`. -/
theorem A_H_le_pf (hσ : 0 < pr.σ) (t : Δ.FIdx Fr pr → Fin n → ℝ)
    (ht : ∀ j, MTSP811.AdmissibleR I.T I.d (Δ.FF Fr pr j) (Δ.Fo Fr pr j) pr.lam Co.r (t j)) :
    ∑ j, ∑ x ∈ Δ.H pr, pr.σ * (MTSP811.discretize pr.σ (t j) x : ℝ) ≤ I.M := by
  rw [Finset.sum_comm]
  -- per edge, at most one fragment contributes, and it contributes at most `w_T`
  have hle : ∀ j x, x ≠ I.T.root → pr.σ * (MTSP811.discretize pr.σ (t j) x : ℝ) ≤ t j x := by
    intro j x hx
    have h0 := ((ht j).2.1 x hx).1
    have := Nat.floor_le (div_nonneg h0 hσ.le)
    unfold MTSP811.discretize
    calc pr.σ * (⌊t j x / pr.σ⌋₊ : ℝ) ≤ pr.σ * (t j x / pr.σ) := mul_le_mul_of_nonneg_left this hσ.le
      _ = t j x := by field_simp
  have hzero : ∀ j x, x ∉ (Δ.FF Fr pr j).erase (Δ.Fo Fr pr j) →
      pr.σ * (MTSP811.discretize pr.σ (t j) x : ℝ) = 0 := by
    intro j x hx
    unfold MTSP811.discretize
    rw [(ht j).1 x hx]; simp
  have hx : ∀ x ∈ Δ.H pr, ∑ j, pr.σ * (MTSP811.discretize pr.σ (t j) x : ℝ) ≤ I.d x (I.T.par x) := by
    intro x hxH
    have hxr : x ≠ I.T.root := Finset.ne_of_mem_erase (Δ.H_subset_nr pr hxH)
    by_cases hex : ∃ j, x ∈ (Δ.FF Fr pr j).erase (Δ.Fo Fr pr j)
    · obtain ⟨j0, hj0⟩ := hex
      rw [Finset.sum_eq_single j0]
      · exact (hle j0 x hxr).trans ((ht j0).2.1 x hxr).2
      · intro j _ hj
        refine hzero j x fun hxj => ?_
        exact Finset.disjoint_left.mp (Δ.cfrag_disjoint Fr pr hj) (Δ.FF_erase_subset Fr pr j hxj)
          (Δ.FF_erase_subset Fr pr j0 hj0)
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hex
      rw [Finset.sum_eq_zero fun j _ => hzero j x (hex j)]
      exact d_nonneg _ _
  refine (Finset.sum_le_sum hx).trans ?_
  refine le_trans ?_ (sum_wT_le I)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Δ.H_subset_nr pr) fun x _ _ => d_nonneg _ _

/-- `Σ_{contracted} A_P = A`. -/
theorem sum_AP_pf (t : Δ.FIdx Fr pr → Fin n → ℝ) :
    ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.AP Fr pr t P =
      ∑ j, ∑ x, pr.σ * (MTSP811.discretize pr.σ (t j) x : ℝ) := by
  unfold CellDec.AP
  exact Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Δ.fcell_contracted Fr pr j⟩) _

/-- `Σ_{contracted} τ_P ≤ τ`. -/
theorem tau_split_pf (hσ : 0 < pr.σ) (t : Δ.FIdx Fr pr → Fin n → ℝ) :
    ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.tauP Fr pr t P ≤ Δ.tauAll Fr pr t := by
  set N : Δ.FIdx Fr pr → Fin n → ℕ := fun j => MTSP811.discretize pr.σ (t j)
  set Cov := {y | MTSP811.IsFracCover I.T I.d pr.σ (Δ.FF Fr pr) (Δ.Fo Fr pr) N y}
  -- every global cover restricts to a cover of each cell
  have key : ∀ y ∈ Cov, ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.tauP Fr pr t P ≤
      pr.σ * ∑ s ∈ allSegs N, y s := by
    intro y hy
    have hP : ∀ P, Δ.tauP Fr pr t P ≤
        pr.σ * ∑ j ∈ Finset.univ.filter (fun j => Δ.fcell Fr pr j = P), ∑ p ∈ segsOf (N j), y (j, p) := by
      intro P
      set yP : {j : Δ.FIdx Fr pr // Δ.fcell Fr pr j = P} × Fin n × ℕ → ℝ := fun s => y (s.1.1, s.2)
      have hcov : MTSP811.IsFracCover I.T I.d pr.σ (fun j => Δ.FF Fr pr j.1) (fun j => Δ.Fo Fr pr j.1)
          (fun j => N j.1) yP := by
        refine ⟨fun s => hy.1 _, fun s hs s' hs' hc => ?_⟩
        refine hy.2 (s.1.1, s.2) (by have h0 := mem_allSegs.mp hs; rw [mem_allSegs]; exact h0) (s'.1.1, s'.2)
          (by have h0 := mem_allSegs.mp hs'; rw [mem_allSegs]; exact h0) ?_
        obtain ⟨hne, rest⟩ := hc
        exact ⟨fun h => hne (Subtype.ext h), rest⟩
      have h1 := MTSP811.tau_le hσ.le hcov
      unfold CellDec.tauP
      refine h1.trans (le_of_eq ?_)
      congr 1
      rw [sum_allSegs]
      exact (Finset.sum_subtype _ (fun j => by simp) (fun j => ∑ p ∈ segsOf (N j), y (j, p))).symm
    refine (Finset.sum_le_sum fun P _ => hP P).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, sum_allSegs]
    congr 1
    exact Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Δ.fcell_contracted Fr pr j⟩) _
  have hne : ((fun y => ∑ s ∈ allSegs N, y s) '' Cov).Nonempty :=
    ⟨_, fun _ => 1, ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ _ _ => by norm_num⟩, rfl⟩
  have h : (∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.tauP Fr pr t P) / pr.σ ≤
      sInf ((fun y => ∑ s ∈ allSegs N, y s) '' Cov) := by
    refine le_csInf hne ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [div_le_iff₀' hσ]
    exact key y hy
  unfold CellDec.tauAll MTSP811.tau
  calc _ = pr.σ * ((∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.tauP Fr pr t P) / pr.σ) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hσ.le

end Contracted

end MTSPS8

end MTSPR_S8_A_Frag

section MTSPR_S8_C_S813

/-!
# S8, agent C: Claim 8.13 with shared fragment roots (edge-set form, orientation-free)

`MTSP813.claim_8_13` assumes pairwise disjoint fragment vertex sets.  Here only the sets `F j \ {o j}` are
pairwise disjoint (fragments may share their roots, and a root may even be a non-root vertex of another
fragment).  The endpoint corrections are charged only for crossing pairs `(v, x)` with `v ≠ o j` (for `v = o j`
the path from `v` to the root is empty, so no correction is needed).  Then every tree edge `{a, b}` is charged
by fragment `j` at most `[a ∈ F j \ {o j}] + [b ∈ F j \ {o j}]` times, hence at most twice in total.

Nothing here uses the orientation of the tree: the statement is about an arbitrary spanning tree `E` and
arbitrary roots `o j ∈ F j` (used for the generalization to arbitrary fragment roots as well).
-/

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSPS8C
open MetricTSPSublinear MTSP813

variable {n : ℕ}

/-- Crossing pairs `(v, x)` of `F` (tree edge, `v ∈ F`, `x ∉ F`) with `v ≠ o`. -/
noncomputable def crossPairsR (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) (o : Fin n) :
    Finset (Fin n × Fin n) :=
  (crossPairs E F).filter (fun p => p.1 ≠ o)

lemma pathEdges_self (E : Finset (Sym2 (Fin n))) (u : Fin n) : pathEdges E u u = ∅ := by
  ext e
  simp only [mem_pathEdges, Finset.notMem_empty, iff_false, not_and, not_not]
  intro _
  exact SimpleGraph.Reachable.refl _

lemma treeDist_self (E : Finset (Sym2 (Fin n))) (f : Sym2 (Fin n) → ℝ) (u : Fin n) :
    treeDist E f u u = 0 := by
  unfold treeDist; rw [pathEdges_self]; simp

/-- **Per-fragment construction** (proof of Claim 8.13), charging only crossing pairs with `v ≠ o`. -/
lemma fragment_bound_R (d : Fin n → Fin n → ℝ) (hsymm : ∀ u v, d u v = d v u)
    (E : Finset (Sym2 (Fin n))) (hT : (graphOf E).IsTree)
    (U : Sym2 (Fin n) → ℝ) (hU : ∀ e ∈ E, 0 ≤ U e ∧ U e ≤ DoublingMST.edgeCost d e)
    (hUd : ∀ u v, treeDist E U u v ≤ d u v)
    (F : Finset (Fin n)) (o : Fin n) (H : Finset (Sym2 (Fin n))) (lam r : ℝ) (hlam : 1 ≤ lam)
    (hH2 : ∀ b c, s(b, c) ∈ E → b ∈ F → c ∉ F → pathEdges E b o ⊆ H)
    (hH3 : ∀ v ∈ F, ∃ a ∈ F, pathEdges E a o ⊆ H ∧ treeDist E U v a ≤ r)
    (t : Sym2 (Fin n) → ℝ) (ht : Admissible d E F o lam r t) :
    ∃ t', Admissible d E F o lam r t' ∧
      (∑ e ∈ E, (if e ∈ insideEdges E F ∧ e ∉ H then DoublingMST.edgeCost d e else 0))
        + (1 - 1 / lam) * ∑ e ∈ E ∩ H, t e
        - (∑ e ∈ E, (if e ∈ insideEdges E F then DoublingMST.edgeCost d e - U e else 0)
          + ∑ p ∈ crossPairsR E F o, (DoublingMST.edgeCost d s(p.1, p.2) - U s(p.1, p.2)))
        ≤ ∑ e ∈ E, t' e := by
  obtain ⟨htsupp, htw, _htdom, htout, htdep⟩ := ht
  set w := DoublingMST.edgeCost d with hw
  set I := insideEdges E F with hI
  set κ := 1 - 1 / lam with hκ
  have hlam0 : 0 < lam := by linarith
  have hκ0 : 0 ≤ κ := by
    rw [hκ, sub_nonneg, div_le_one hlam0]; exact hlam
  have hκ1 : κ ≤ 1 := by
    rw [hκ]; have : 0 ≤ 1 / lam := by positivity
    linarith
  have hIE : ∀ {e}, e ∈ I → e ∈ E := fun he => insideEdges_subset E F he
  have ht0 : ∀ e, 0 ≤ t e := by
    intro e
    by_cases he : e ∈ I
    · exact (htw e (hIE he)).1
    · rw [htsupp e he]
  -- step 1: clamp
  let c : Sym2 (Fin n) → ℝ := fun e => if e ∈ I then min (t e) (U e) else 0
  have hc0 : ∀ e, 0 ≤ c e := by
    intro e; simp only [c]; split_ifs with he
    · exact le_min (ht0 e) (hU e (hIE he)).1
    · exact le_rfl
  have hct : ∀ e, c e ≤ t e := by
    intro e; simp only [c]; split_ifs with he
    · exact min_le_left _ _
    · exact ht0 e
  have hcU : ∀ e ∈ I, c e ≤ U e := by
    intro e he; simp only [c, if_pos he]; exact min_le_right _ _
  -- step 2: path corrections (only for crossing pairs with `v ≠ o`)
  obtain ⟨s, hs0, hsc, hsK, hcost⟩ := correct_all c hc0 (fun p => pathEdges E p.1 o)
    (fun p => U s(p.1, p.2)) (crossPairsR E F o)
    (fun p hp => (hU _ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1).1)
  -- steps 3–4: scale inside H, restore `U` outside H
  let t' : Sym2 (Fin n) → ℝ := fun e => if e ∈ I then (if e ∈ H then κ * s e else U e) else 0
  have ht'0 : ∀ e, 0 ≤ t' e := by
    intro e; simp only [t']; split_ifs with h1 h2
    · exact mul_nonneg hκ0 (hs0 e)
    · exact (hU e (hIE h1)).1
    · exact le_rfl
  have ht'U : ∀ e ∈ E, t' e ≤ U e := by
    intro e heE; simp only [t']; split_ifs with h1 h2
    · calc κ * s e ≤ s e := mul_le_of_le_one_left (hs0 e) hκ1
        _ ≤ c e := hsc e
        _ ≤ U e := hcU e h1
    · exact le_rfl
    · exact (hU e heE).1
  have ht's : ∀ e ∈ H, t' e ≤ s e := by
    intro e heH; simp only [t']; split_ifs with h1
    · exact mul_le_of_le_one_left (hs0 e) hκ1
    · exact hs0 e
  have ht't : ∀ e ∈ H, t' e ≤ κ * t e := by
    intro e heH; simp only [t']; split_ifs with h1
    · exact mul_le_mul_of_nonneg_left ((hsc e).trans (hct e)) hκ0
    · exact mul_nonneg hκ0 (ht0 e)
  refine ⟨t', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro e he; exact if_neg he
  · intro e he; exact ⟨ht'0 e, (ht'U e he).trans (hU e he).2⟩
  · intro u _ v _
    exact (treeDist_mono E ht'U u v).trans (hUd u v)
  · -- (ii)
    intro v hv x hx
    obtain ⟨b, c', hb, hc', hbcE, hineq⟩ := exit_bound hT F hv hx U (fun e he => (hU e he).1)
    have h1 := treeDist_triangle E t' (fun e _ => ht'0 e) v b o
    have h2 := treeDist_mono E ht'U v b
    have h3 : treeDist E t' b o ≤ U s(b, c') := by
      by_cases hbo : b = o
      · rw [hbo, treeDist_self]; rw [hbo] at hbcE; exact (hU _ hbcE).1
      have hmem : (b, c') ∈ crossPairsR E F o :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbcE, hb, hc'⟩, hbo⟩
      refine le_trans ?_ (hsK (b, c') hmem)
      exact Finset.sum_le_sum (fun e he => ht's e (hH2 b c' hbcE hb hc' he))
    linarith [hUd v x]
  · -- (iii)
    intro v hv
    obtain ⟨a, ha, haH, hva⟩ := hH3 v hv
    have h1 := treeDist_triangle E t' (fun e _ => ht'0 e) v a o
    have h2 := treeDist_mono E ht'U v a
    have h3 : treeDist E t' a o ≤ κ * treeDist E t a o := by
      unfold treeDist; rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun e he => ht't e (haH he))
    have h4 : κ * treeDist E t a o ≤ κ * (lam * r) := mul_le_mul_of_nonneg_left (htdep a ha) hκ0
    have h5 : κ * (lam * r) = lam * r - r := by
      rw [hκ]; field_simp
    linarith
  · -- weight accounting
    have hcross : ∑ e, (c e - s e) ≤
        ∑ p ∈ crossPairsR E F o, (w s(p.1, p.2) - U s(p.1, p.2)) := by
      refine hcost.trans (Finset.sum_le_sum (fun p hp => ?_))
      obtain ⟨-, hpE, hp1, hp2⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      refine max_le (sub_nonneg.mpr (hU _ hpE).2) ?_
      have h1 : ∑ e ∈ pathEdges E p.1 o, c e ≤ treeDist E t p.1 o :=
        Finset.sum_le_sum (fun e _ => hct e)
      have h2 := htout p.1 hp1 p.2 hp2
      have h3 : w s(p.1, p.2) = d p.1 p.2 := edgeCost_mk d hsymm _ _
      linarith
    have hEH : ∑ e ∈ E ∩ H, t e = ∑ e ∈ E, (if e ∈ H then t e else 0) := by
      rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
    have hcs : ∑ e ∈ E, (if e ∈ H then c e - s e else 0) ≤ ∑ e, (c e - s e) := by
      refine (Finset.sum_le_sum (fun e _ => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
          (fun e _ _ => sub_nonneg.mpr (hsc e)))
      split_ifs
      · exact le_rfl
      · exact sub_nonneg.mpr (hsc e)
    have hper : ∀ e ∈ E, (if e ∈ I ∧ e ∉ H then w e else 0) + κ * (if e ∈ H then t e else 0)
        - (if e ∈ I then w e - U e else 0) - (if e ∈ H then c e - s e else 0) ≤ t' e := by
      intro e heE
      have hsce := hsc e
      have hs0e := hs0 e
      by_cases hIe : e ∈ I
      · have hce : c e = min (t e) (U e) := by simp only [c, if_pos hIe]
        have htw' := htw e heE
        have hUe := hU e heE
        by_cases hHe : e ∈ H
        · have ht'e : t' e = κ * s e := by simp only [t', if_pos hIe, if_pos hHe]
          have p1 : κ * (t e - c e) ≤ t e - c e :=
            mul_le_of_le_one_left (by rw [hce]; exact sub_nonneg.mpr (min_le_left _ _)) hκ1
          have p2 : 0 ≤ (1 - κ) * (c e - s e) := mul_nonneg (by linarith) (by linarith)
          have p3 : t e - c e ≤ w e - U e := by
            rw [hce]; rcases min_choice (t e) (U e) with h | h <;> rw [h] <;> linarith
          simp only [hIe, hHe, not_true_eq_false, and_false, if_false, if_true]
          rw [ht'e]; nlinarith
        · have ht'e : t' e = U e := by simp only [t', if_pos hIe, if_neg hHe]
          simp only [hIe, hHe, not_false_eq_true, and_self, if_false, if_true]
          rw [ht'e]; linarith
      · have ht'e : t' e = 0 := by simp only [t', if_neg hIe]
        have hce : c e = 0 := by simp only [c, if_neg hIe]
        have hte : t e = 0 := htsupp e hIe
        simp only [hIe, false_and, if_false, ht'e, hce, hte]
        split_ifs <;> linarith
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      at hsum
    rw [hEH]
    linarith

lemma crossPairsR_injOn (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) (o : Fin n) :
    Set.InjOn (fun p : Fin n × Fin n => s(p.1, p.2)) (crossPairsR E F o) :=
  (crossPairs_injOn E F).mono (fun _ hp => (Finset.mem_filter.mp hp).1)

/-- **Charging with shared roots**: each non-loop tree edge is charged at most twice. -/
lemma charge_le_two_R {ι : Type*} [Fintype ι] (F : ι → Finset (Fin n)) (o : ι → Fin n)
    (hF : Pairwise fun j k => Disjoint ((F j).erase (o j)) ((F k).erase (o k)))
    (E : Finset (Sym2 (Fin n))) (a b : Fin n) (hab : a ≠ b) :
    ∑ j, ((if s(a, b) ∈ insideEdges E (F j) then (1 : ℝ) else 0) +
      (if s(a, b) ∈ (crossPairsR E (F j) (o j)).image (fun p => s(p.1, p.2)) then 1 else 0)) ≤ 2 := by
  have key : ∀ j, (if s(a, b) ∈ insideEdges E (F j) then (1 : ℝ) else 0) +
      (if s(a, b) ∈ (crossPairsR E (F j) (o j)).image (fun p => s(p.1, p.2)) then 1 else 0) ≤
      (if a ∈ (F j).erase (o j) then 1 else 0) + (if b ∈ (F j).erase (o j) then 1 else 0) := by
    intro j
    by_cases h1 : s(a, b) ∈ insideEdges E (F j)
    · have hz := (Finset.mem_filter.mp h1).2
      have ha : a ∈ F j := hz a (Sym2.mem_mk_left a b)
      have hb : b ∈ F j := hz b (Sym2.mem_mk_right a b)
      have h2 : s(a, b) ∉ (crossPairsR E (F j) (o j)).image (fun p => s(p.1, p.2)) := by
        intro hm
        obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hm
        obtain ⟨-, -, -, hp2⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
        exact hp2 (hz p.2 (hpe ▸ Sym2.mem_mk_right p.1 p.2))
      rw [if_pos h1, if_neg h2]
      by_cases hao : a = o j
      · have hbo : b ≠ o j := fun h => hab (hao.trans h.symm)
        rw [if_pos (Finset.mem_erase.mpr ⟨hbo, hb⟩)]
        split_ifs <;> norm_num
      · rw [if_pos (Finset.mem_erase.mpr ⟨hao, ha⟩)]
        split_ifs <;> norm_num
    · rw [if_neg h1]
      by_cases h2 : s(a, b) ∈ (crossPairsR E (F j) (o j)).image (fun p => s(p.1, p.2))
      · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp h2
        obtain ⟨hp0, hpo⟩ := Finset.mem_filter.mp hp
        obtain ⟨-, -, hp1, -⟩ := Finset.mem_filter.mp hp0
        have hmem : p.1 ∈ s(a, b) := hpe ▸ Sym2.mem_mk_left p.1 p.2
        rw [if_pos h2]
        rcases Sym2.mem_iff.mp hmem with h | h
        · have haF : a ∈ (F j).erase (o j) := by
            rw [← h]; exact Finset.mem_erase.mpr ⟨hpo, hp1⟩
          rw [if_pos haF]; split_ifs <;> norm_num
        · have hbF : b ∈ (F j).erase (o j) := by
            rw [← h]; exact Finset.mem_erase.mpr ⟨hpo, hp1⟩
          rw [if_pos hbF]; split_ifs <;> norm_num
      · rw [if_neg h2]; split_ifs <;> norm_num
  calc _ ≤ ∑ j, ((if a ∈ (F j).erase (o j) then (1 : ℝ) else 0) +
          (if b ∈ (F j).erase (o j) then 1 else 0)) :=
        Finset.sum_le_sum (fun j _ => key j)
    _ = ∑ j, (if a ∈ (F j).erase (o j) then (1 : ℝ) else 0) +
          ∑ j, (if b ∈ (F j).erase (o j) then (1 : ℝ) else 0) := Finset.sum_add_distrib
    _ ≤ 1 + 1 := add_le_add (sum_indicator_le_one (fun j => (F j).erase (o j)) hF a)
          (sum_indicator_le_one (fun j => (F j).erase (o j)) hF b)
    _ = 2 := by norm_num

/-- **Claim 8.13 with shared roots** (edge-set form): as `MTSP813.claim_8_13`, with `hF` weakened to pairwise
disjointness of the sets `F j \ {o j}`, for a loop-free tree edge set. -/
theorem claim_8_13_shared {ι : Type*} [Fintype ι] (d : Fin n → Fin n → ℝ) (hsymm : ∀ u v, d u v = d v u)
    (E : Finset (Sym2 (Fin n))) (hT : (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsTree)
    (hloop : ∀ a, s(a, a) ∉ E)
    (U : Sym2 (Fin n) → ℝ) (hU : ∀ e ∈ E, 0 ≤ U e ∧ U e ≤ DoublingMST.edgeCost d e)
    (hUd : ∀ u v, treeDist E U u v ≤ d u v)
    (F : ι → Finset (Fin n)) (o : ι → Fin n)
    (hF : Pairwise fun j k => Disjoint ((F j).erase (o j)) ((F k).erase (o k)))
    (H : Finset (Sym2 (Fin n))) (lam r : ℝ) (hlam : 1 ≤ lam)
    (hH1 : ∀ e ∈ E, e ∉ H → ∃ j, ∀ z ∈ e, z ∈ F j)
    (hH2 : ∀ j b c, s(b, c) ∈ E → b ∈ F j → c ∉ F j → pathEdges E b (o j) ⊆ H)
    (hH3 : ∀ j, ∀ v ∈ F j, ∃ a ∈ F j, pathEdges E a (o j) ⊆ H ∧ treeDist E U v a ≤ r)
    (t : ι → Sym2 (Fin n) → ℝ) (ht : ∀ j, Admissible d E (F j) (o j) lam r (t j))
    (hopt : ∀ j t', Admissible d E (F j) (o j) lam r t' → ∑ e ∈ E, t' e ≤ ∑ e ∈ E, t j e) :
    ∑ e ∈ E \ H, DoublingMST.edgeCost d e + (1 - 1 / lam) * ∑ j, ∑ e ∈ E ∩ H, t j e
      - 2 * ∑ e ∈ E, (DoublingMST.edgeCost d e - U e)
      ≤ ∑ j, ∑ e ∈ E, t j e := by
  set w := DoublingMST.edgeCost d with hw
  choose t' ht'adm ht'bd using fun j =>
    fragment_bound_R d hsymm E hT U hU hUd (F j) (o j) H lam r hlam (hH2 j) (hH3 j) (t j) (ht j)
  have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (ht'bd j).trans (hopt j _ (ht'adm j)))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have hw0 : ∀ e ∈ E, 0 ≤ w e := fun e he => (hU e he).1.trans (hU e he).2
  have hg0 : ∀ e ∈ E, 0 ≤ w e - U e := fun e he => sub_nonneg.mpr (hU e he).2
  have hA : ∑ e ∈ E \ H, w e ≤
      ∑ j, ∑ e ∈ E, (if e ∈ insideEdges E (F j) ∧ e ∉ H then w e else 0) := by
    rw [Finset.sdiff_eq_filter, Finset.sum_filter, Finset.sum_comm]
    refine Finset.sum_le_sum (fun e he => ?_)
    by_cases hH : e ∈ H
    · rw [if_neg (not_not.mpr hH)]
      exact Finset.sum_nonneg (fun j _ => ite_nonneg (hw0 e he) le_rfl)
    · rw [if_pos hH]
      obtain ⟨j0, hj0⟩ := hH1 e he hH
      have hin : e ∈ insideEdges E (F j0) := Finset.mem_filter.mpr ⟨he, hj0⟩
      have := Finset.single_le_sum (f := fun j => if e ∈ insideEdges E (F j) ∧ e ∉ H then w e else 0)
        (fun j _ => ite_nonneg (hw0 e he) le_rfl) (Finset.mem_univ j0)
      refine le_trans (le_of_eq ?_) this
      simp only [hin, hH, not_false_eq_true, and_self, if_true]
  have hC : ∑ j, (∑ e ∈ E, (if e ∈ insideEdges E (F j) then w e - U e else 0)
      + ∑ p ∈ crossPairsR E (F j) (o j), (w s(p.1, p.2) - U s(p.1, p.2))) ≤
        2 * ∑ e ∈ E, (w e - U e) := by
    have hCj : ∀ j, ∑ e ∈ E, (if e ∈ insideEdges E (F j) then w e - U e else 0)
        + ∑ p ∈ crossPairsR E (F j) (o j), (w s(p.1, p.2) - U s(p.1, p.2)) =
        ∑ e ∈ E, ((if e ∈ insideEdges E (F j) then (1 : ℝ) else 0) +
          (if e ∈ (crossPairsR E (F j) (o j)).image (fun p => s(p.1, p.2)) then 1 else 0)) *
            (w e - U e) := by
      intro j
      have himg : (crossPairsR E (F j) (o j)).image (fun p => s(p.1, p.2)) ⊆ E := by
        intro e he
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
      have hsimg : ∑ e ∈ (crossPairsR E (F j) (o j)).image (fun p => s(p.1, p.2)), (w e - U e) =
          ∑ e ∈ E, (if e ∈ (crossPairsR E (F j) (o j)).image (fun p => s(p.1, p.2))
            then w e - U e else 0) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr himg]
      rw [← Finset.sum_image (f := fun e => w e - U e) (crossPairsR_injOn E (F j) (o j)), hsimg,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split_ifs <;> ring
    simp_rw [hCj]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum (fun e he => ?_)
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hg0 e he)
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := by rintro rfl; exact hloop a he
      exact charge_le_two_R F o hF E a b hab
  linarith

end MTSPS8C

end MTSPR_S8_C_S813

section MTSPR_S8_C_S814

/-!
# S8, agent C: Claim 8.14 with shared fragment roots

`MTSP814.claim_8_14` assumes pairwise disjoint fragment vertex sets.  Here only the sets `F j \ {o j}` are
pairwise disjoint.  This alone is **not enough** (see `C_SCounter.lean`: a fragment hanging from a non-root
vertex `b` of another fragment, with its top edge outside `H`, breaks Claim 8.14 and Lemma 8.11).  The extra
hypothesis `hHroot` says: if the root `o i` of fragment `i` is a non-root vertex of another fragment, then the
top edges of `i` (the edges `x ∈ F i` with `par x = o i`) lie in `H`.  In the model this holds because such
a top edge joins two different cells (crossing edge, in `Zc`) or lies in `T⟨S ∪ N⟩`.

Changes w.r.t. `MTSP814.claim_8_14`:
* boundary children `z` with `par z = o j` need no endpoint correction (the path is empty), so the boundary
  sets `K j` are taken with `par z ≠ o j`, which makes them pairwise disjoint;
* the attachment point of `u ∈ F j \ {o j}` is not a non-root vertex of another fragment (`att_not_mem_sh`,
  uses `hHroot`); if it is the root of the other fragment, the exit bound is trivial (`exit_le_sh`);
* conflicts only involve vertices `u ≠ o j`, `v ≠ o j'`, for which the path argument goes through.
-/

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSPS8C
open MTSP814 MTSP814.RTree

variable {V ι : Type*} [Fintype V] [Fintype ι]

section Frag

variable {T : RTree V} {F : ι → Finset V} {o : ι → V} {H : Finset V}

lemma mem_H_of_exit_sh (hFo : ∀ j, ∀ x ∈ F j, T.IsAnc (o j) x)
    (hH2 : ∀ j z, z ∉ F j → T.par z ∈ F j → T.up (o j) (T.par z) ⊆ H) {i : ι} {y v : V}
    (hy : y ∈ F i) (hyo : y ≠ o i) (hv : v ∉ (F i).erase (o i)) (h : T.IsAnc y v) : y ∈ H := by
  by_cases hvo : v = o i
  · subst hvo; exact absurd (isAnc_antisymm h (hFo i y hy)) hyo
  · exact mem_H_of_exit hFo hH2 hy hyo (fun h' => hv (Finset.mem_erase.mpr ⟨hvo, h'⟩)) h

/-- Exit bound, also for the root of the fragment as the outside point. -/
lemma exit_le_sh (hFpar : ∀ j, ∀ x ∈ F j, x ≠ o j → T.par x ∈ F j)
    (hFo : ∀ j, ∀ x ∈ F j, T.IsAnc (o j) x) (ho : ∀ j, o j ∈ F j) (j : ι) (m c : V → ℕ)
    (hcm : ∀ x ∈ F j, x ≠ o j → c x ≤ m x)
    (hcb : ∀ z, z ∉ F j → T.par z ∈ F j → ∑ y ∈ T.up (o j) (T.par z), c y ≤ m z)
    {v x : V} (hv : v ∈ F j) (hx : x ∉ (F j).erase (o j)) : ∑ y ∈ T.up (o j) v, c y ≤ T.dist m v x := by
  by_cases hxo : x = o j
  · subst hxo
    have hQ := up_sub_frag hFpar hFo j v hv
    unfold RTree.dist
    rw [symmDiff_of_ge (anc_mono (hFo j v hv))]
    exact Finset.sum_le_sum fun y hy => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.mp (hQ hy); exact hcm y h2 h1
  · exact exit_le hFpar hFo ho j m c hcm hcb hv (fun h => hx (Finset.mem_erase.mpr ⟨hxo, h⟩))

/-- The tree path from `u ∈ F j \ {o j}` to `v ∈ F j' \ {o j'}` (`j ≠ j'`) passes through the attachment
point of `u`. -/
lemma path_through_att_sh (hFo : ∀ j, ∀ x ∈ F j, T.IsAnc (o j) x)
    (hF : Pairwise fun i j => Disjoint ((F i).erase (o i)) ((F j).erase (o j)))
    (hH1 : ∀ x, x ≠ T.root → x ∉ H → ∃ j, x ∈ F j ∧ x ≠ o j)
    (hH2 : ∀ j z, z ∉ F j → T.par z ∈ F j → T.up (o j) (T.par z) ⊆ H) {j j' : ι} (hjj : j ≠ j')
    {u v : V} (hu : u ∈ (F j).erase (o j)) (hv : v ∈ (F j').erase (o j')) (m : V → ℕ) :
    ∑ y ∈ T.up (T.att H u) u, m y + T.dist m v (T.att H u) ≤ T.dist m u v := by
  set a := T.att H u
  have hau : T.IsAnc a u := att_isAnc H u
  have key : ∀ y ∈ T.up a u, y ∉ T.anc v := by
    intro y hy hyv
    have hyH := not_mem_of_mem_up_att hy
    obtain ⟨hyroot, hyu, -⟩ := mem_up.mp hy
    obtain ⟨i, hyi, hyo⟩ := hH1 y hyroot hyH
    by_cases hui : u ∈ (F i).erase (o i)
    · have hij : i = j := by
        by_contra h; exact Finset.disjoint_left.mp (hF h) hui hu
      have hvi : v ∉ (F i).erase (o i) := by
        rw [hij]; exact fun h => Finset.disjoint_left.mp (hF hjj) h hv
      exact hyH (mem_H_of_exit_sh hFo hH2 hyi hyo hvi (mem_anc.mp hyv).2)
    · exact hyH (mem_H_of_exit_sh hFo hH2 hyi hyo hui hyu)
  unfold RTree.dist
  have hdisj : Disjoint (T.up a u) (symmDiff (T.anc v) (T.anc a)) := by
    rw [Finset.disjoint_left]; intro y hy hy'
    rw [Finset.mem_symmDiff] at hy'
    rcases hy' with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact key y hy h1
    · exact (Finset.mem_sdiff.mp hy).2 h1
  rw [← Finset.sum_union hdisj]
  apply Finset.sum_le_sum_of_subset
  intro y hy
  rw [Finset.mem_symmDiff]
  rcases Finset.mem_union.mp hy with hy | hy
  · left; exact ⟨(Finset.mem_sdiff.mp hy).1, key y hy⟩
  · rw [Finset.mem_symmDiff] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; exact ⟨h1, fun h => key y (Finset.mem_sdiff.mpr ⟨h, h2⟩) h1⟩
    · left; exact ⟨anc_mono hau h1, h2⟩

/-- The attachment point of `u ∈ F j \ {o j}` is not a non-root vertex of any other fragment. -/
lemma att_not_mem_sh (hFpar : ∀ j, ∀ x ∈ F j, x ≠ o j → T.par x ∈ F j)
    (hFo : ∀ j, ∀ x ∈ F j, T.IsAnc (o j) x)
    (hF : Pairwise fun i j => Disjoint ((F i).erase (o i)) ((F j).erase (o j)))
    (hH1 : ∀ x, x ≠ T.root → x ∉ H → ∃ j, x ∈ F j ∧ x ≠ o j)
    (hHroot : ∀ i j, i ≠ j → o i ∈ (F j).erase (o j) → ∀ x ∈ F i, x ≠ o i → T.par x = o i → x ∈ H)
    {j j' : ι} (hjj : j ≠ j') {u : V} (hu : u ∈ (F j).erase (o j)) :
    T.att H u ∉ (F j').erase (o j') := by
  intro ha
  obtain ⟨hao, haF⟩ := Finset.mem_erase.mp ha
  have huj' : u ∉ (F j').erase (o j') := fun h => Finset.disjoint_left.mp (hF hjj) hu h
  have huF : u ∉ F j' := by
    intro h
    have huo : u = o j' := by
      by_contra h'; exact huj' (Finset.mem_erase.mpr ⟨h', h⟩)
    apply hao
    exact isAnc_antisymm (huo ▸ att_isAnc H u) (hFo j' _ haF)
  obtain ⟨z, hzu, hzF, hpz, hapz⟩ := first_entry (F j') haF huF (att_isAnc H u)
  have hzroot : z ≠ T.root := by intro h; subst h; rw [T.par_root] at hpz; exact hzF hpz
  have hzup : z ∈ T.up (T.att H u) u := mem_up.mpr ⟨hzroot, hzu, fun h =>
    hzroot (eq_root_of_isAnc_par (isAnc_trans h hapz))⟩
  have hzH := not_mem_of_mem_up_att hzup
  obtain ⟨i, hzi, hzo⟩ := hH1 z hzroot hzH
  have hpi := hFpar i z hzi hzo
  have hij' : i ≠ j' := by rintro rfl; exact hzF hzi
  have hpo' : T.par z ≠ o j' := by
    intro h
    apply hao
    exact isAnc_antisymm (h ▸ hapz) (hFo j' _ haF)
  have hpo : T.par z = o i := by
    by_contra h
    exact Finset.disjoint_left.mp (hF hij') (Finset.mem_erase.mpr ⟨h, hpi⟩)
      (Finset.mem_erase.mpr ⟨hpo', hpz⟩)
  exact hzH (hHroot i j' hij' (hpo ▸ Finset.mem_erase.mpr ⟨hpo', hpz⟩) z hzi hzo hpo)

end Frag

/-- **Claim 8.14 with shared roots**: as `MTSP814.claim_8_14`, with `hF` weakened to pairwise disjointness of
`F j \ {o j}` and the extra hypothesis `hHroot`. -/
theorem claim_8_14_shared (T : RTree V) (d : V → V → ℝ) (hsymm : ∀ u v, d u v = d v u)
    (w : V → ℝ) (hw : ∀ x, x ≠ T.root → w x = d x (T.par x))
    (σ : ℝ) (hσ : 0 < σ) (m : V → ℕ)
    (hUw : ∀ x, x ≠ T.root → σ * m x ≤ w x)
    (hUd : ∀ u v, σ * (T.dist m u v : ℝ) ≤ d u v)
    (F : ι → Finset V) (o : ι → V)
    (hF : Pairwise fun i j => Disjoint ((F i).erase (o i)) ((F j).erase (o j)))
    (ho : ∀ j, o j ∈ F j) (hFpar : ∀ j, ∀ x ∈ F j, x ≠ o j → T.par x ∈ F j)
    (hFo : ∀ j, ∀ x ∈ F j, T.IsAnc (o j) x)
    (H : Finset V) (hHup : ∀ x ∈ H, T.par x ≠ T.root → T.par x ∈ H)
    (hH1 : ∀ x, x ≠ T.root → x ∉ H → ∃ j, x ∈ F j ∧ x ≠ o j)
    (hH2 : ∀ j z, z ∉ F j → T.par z ∈ F j → T.up (o j) (T.par z) ⊆ H)
    (hHroot : ∀ i j, i ≠ j → o i ∈ (F j).erase (o j) → ∀ x ∈ F i, x ≠ o i → T.par x = o i → x ∈ H)
    (N : ι → V → ℕ) (hN0 : ∀ j x, (x ∈ F j → x = o j) → N j x = 0)
    (htw : ∀ j x, x ≠ T.root → σ * N j x ≤ w x)
    (hadm : ∀ j, ∀ v ∈ F j, ∀ x ∉ F j, σ * ((∑ y ∈ T.up (o j) v, N j y : ℕ) : ℝ) ≤ d v x) :
    ∃ y : ι × V × ℕ → ℝ, (∀ s, 0 ≤ y s ∧ y s ≤ 1) ∧
      (∀ s ∈ allSegs N, ∀ s' ∈ allSegs N, Conflict T d σ F o N s s' → 1 ≤ y s + y s') ∧
      σ * ∑ s ∈ allSegs N, y s ≤
        (∑ j, ∑ x ∈ H, σ * N j x) / 2 + 3 * ∑ x ∈ Finset.univ.erase T.root, (w x - σ * m x) := by
  set g : V → ℝ := fun x => w x - σ * m x with hg
  set G := ∑ x ∈ Finset.univ.erase T.root, g x with hG
  have hg0 : ∀ x ∈ Finset.univ.erase T.root, 0 ≤ g x := fun x hx => by
    simp only [hg]; linarith [hUw x (Finset.ne_of_mem_erase hx)]
  -- fragment edges and boundary children
  set E : ι → Finset V := fun j => (F j).erase (o j) with hE
  set K : ι → Finset V := fun j => Finset.univ.filter (fun z => z ∉ F j ∧ T.par z ∈ F j ∧ T.par z ≠ o j)
    with hK
  have hEdisj : Pairwise fun i j => Disjoint (E i) (E j) := fun i j h => hF h
  have hEsub : ∀ j, E j ⊆ Finset.univ.erase T.root := fun j x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨ne_root_of_mem hFo h2 h1, Finset.mem_univ _⟩
  have hKdisj : Pairwise fun i j => Disjoint (K i) (K j) := by
    intro i j h; rw [Finset.disjoint_left]; intro z hi hj
    obtain ⟨-, -, hi1, hi2⟩ := Finset.mem_filter.mp hi
    obtain ⟨-, -, hj1, hj2⟩ := Finset.mem_filter.mp hj
    exact Finset.disjoint_left.mp (hF h) (Finset.mem_erase.mpr ⟨hi2, hi1⟩) (Finset.mem_erase.mpr ⟨hj2, hj1⟩)
  have hKsub : ∀ j, K j ⊆ Finset.univ.erase T.root := fun j z hz => by
    obtain ⟨-, h1, h2, -⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
    rw [h, T.par_root] at h2; rw [h] at h1; exact h1 h2
  -- the corrected (clamped and endpoint-corrected) shortenings
  have hcex : ∀ j, ∃ c : V → ℕ, (∀ x, c x ≤ min (N j x) (m x)) ∧
      (∀ z ∈ K j, ∑ y ∈ T.up (o j) (T.par z), c y ≤ m z) ∧
      ∑ x, min (N j x) (m x) ≤
        ∑ x, c x + ∑ z ∈ K j, (∑ y ∈ T.up (o j) (T.par z), min (N j y) (m y) - m z) :=
    fun j => correct_all_nat _ _ _ _
  choose c hcle hcb hccost using hcex
  -- clamping cost
  have r1 : ∀ j, σ * ((∑ x, (N j x - min (N j x) (m x)) : ℕ) : ℝ) ≤ ∑ x ∈ E j, g x := by
    intro j
    rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (E j))]
    · refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hx
      have hxr := ne_root_of_mem hFo h2 h1
      exact clamp_le _ _ (htw j x hxr) (hUw x hxr)
    · intro x _ hx
      have : N j x = 0 := hN0 j x (fun hxF => by
        by_contra h; exact hx (Finset.mem_erase.mpr ⟨h, hxF⟩))
      simp [this]
  -- endpoint-correction cost
  have r2 : ∀ j, σ * ((∑ z ∈ K j, (∑ y ∈ T.up (o j) (T.par z), min (N j y) (m y) - m z) : ℕ) : ℝ)
      ≤ ∑ z ∈ K j, g z := by
    intro j
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    obtain ⟨-, hzF, hbF, -⟩ := Finset.mem_filter.mp hz
    have hzr : z ≠ T.root := Finset.ne_of_mem_erase (hKsub j hz)
    refine cast_sub_le _ _ ?_ (hUw z hzr)
    have h1 : ((∑ y ∈ T.up (o j) (T.par z), min (N j y) (m y) : ℕ) : ℝ) ≤
        ((∑ y ∈ T.up (o j) (T.par z), N j y : ℕ) : ℝ) := by
      exact_mod_cast Finset.sum_le_sum fun y _ => min_le_left _ _
    have h2 := hadm j (T.par z) hbF z hzF
    rw [hsymm, ← hw z hzr] at h2
    nlinarith
  refine ⟨coverY T H F o N c m, ?_, ?_, ?_⟩
  · intro s; simp only [coverY]; split_ifs <;> norm_num
  · -- the cover property
    have core : ∀ s s' : ι × V × ℕ, Conflict T d σ F o N s s' → s.2.1 ∉ H →
        ¬ InD2 T H F N m s → ¬ InD1 T F o N c s' → False := by
      rintro ⟨j, x, k⟩ ⟨j', x', k'⟩ ⟨hne, u, hu, v, hv, hxu, hxv, hlt⟩ hxH hn2 hn1
      have hne : j ≠ j' := hne
      have hu : u ∈ F j := hu
      have hv : v ∈ F j' := hv
      have hxu : x ∈ T.up (o j) u := hxu
      have hxv : x' ∈ T.up (o j') v := hxv
      have hu' : u ∈ (F j).erase (o j) := Finset.mem_erase.mpr ⟨by
        rintro rfl; rw [up_self] at hxu; simp at hxu, hu⟩
      have hv' : v ∈ (F j').erase (o j') := Finset.mem_erase.mpr ⟨by
        rintro rfl; rw [up_self] at hxv; simp at hxv, hv⟩
      have hxH : x ∉ H := hxH
      have hlt : d u v < σ * ((T.segIdx (N j) u x k + T.segIdx (N j') v x' k' : ℕ) : ℝ) := hlt
      have hxa : x ∈ T.up (T.att H u) u := mem_up_att hHup hxu hxH
      have h2 : T.segIdx (N j) u x k ≤ ∑ y ∈ T.up (T.att H u) u, min (N j y) (m y) := by
        by_contra h; push Not at h; exact hn2 ⟨u, hu, hxa, h⟩
      have h1 : T.segIdx (N j') v x' k' ≤ ∑ y ∈ T.up (o j') v, c j' y := by
        by_contra h; push Not at h; exact hn1 ⟨v, hv, hxv, h⟩
      have haF : T.att H u ∉ (F j').erase (o j') := att_not_mem_sh hFpar hFo hF hH1 hHroot hne hu'
      have hexit := exit_le_sh hFpar hFo ho j' m (c j')
        (fun x _ _ => (hcle j' x).trans (min_le_right _ _))
        (fun z hz1 hz2 => by
          by_cases hzo : T.par z = o j'
          · rw [hzo, up_self]; simp
          · exact hcb j' z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1, hz2, hzo⟩)) hv haF
      have hpath := path_through_att_sh hFo hF hH1 hH2 hne hu' hv' m
      have hmin : ∑ y ∈ T.up (T.att H u) u, min (N j y) (m y) ≤ ∑ y ∈ T.up (T.att H u) u, m y :=
        Finset.sum_le_sum (fun _ _ => min_le_right _ _)
      have htot : T.segIdx (N j) u x k + T.segIdx (N j') v x' k' ≤ T.dist m u v := by omega
      have h3 := hUd u v
      have h4 : σ * ((T.segIdx (N j) u x k + T.segIdx (N j') v x' k' : ℕ) : ℝ) ≤
          σ * (T.dist m u v : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast htot) hσ.le
      linarith
    have hy0 : ∀ s, 0 ≤ coverY T H F o N c m s := by
      intro s; simp only [coverY]; split_ifs <;> norm_num
    intro s _ s' _ hconf
    by_cases h1 : InD1 T F o N c s ∨ InD2 T H F N m s
    · have : coverY T H F o N c m s = 1 := by simp only [coverY, if_pos h1]
      linarith [hy0 s']
    by_cases h2 : InD1 T F o N c s' ∨ InD2 T H F N m s'
    · have : coverY T H F o N c m s' = 1 := by simp only [coverY, if_pos h2]
      linarith [hy0 s]
    obtain ⟨h1a, h1b⟩ := not_or.mp h1
    obtain ⟨h2a, h2b⟩ := not_or.mp h2
    by_cases hH : s.2.1 ∈ H ∧ s'.2.1 ∈ H
    · have e1 : coverY T H F o N c m s = 1 / 2 := by simp only [coverY, if_neg h1, if_pos hH.1]
      have e2 : coverY T H F o N c m s' = 1 / 2 := by simp only [coverY, if_neg h2, if_pos hH.2]
      rw [e1, e2]; norm_num
    · exfalso
      rcases not_and_or.mp hH with hx | hx
      · exact core s s' hconf hx h1b h2a
      · exact core s' s (conflict_symm hsymm hconf) hx h2b h1a
  · -- the cost
    have hpt : ∀ s, coverY T H F o N c m s ≤ (if InD1 T F o N c s then (1 : ℝ) else 0) +
        (if InD2 T H F N m s then (1 : ℝ) else 0) + (if s.2.1 ∈ H then (1 : ℝ) else 0) / 2 := by
      intro s
      by_cases a : InD1 T F o N c s <;> by_cases b : InD2 T H F N m s <;> by_cases e : s.2.1 ∈ H <;>
        norm_num [coverY, a, b, e]
    have hsum : ∑ s ∈ allSegs N, coverY T H F o N c m s ≤
        ∑ s ∈ allSegs N, (if InD1 T F o N c s then (1 : ℝ) else 0) +
        ∑ s ∈ allSegs N, (if InD2 T H F N m s then (1 : ℝ) else 0) +
        (∑ s ∈ allSegs N, (if s.2.1 ∈ H then (1 : ℝ) else 0)) / 2 := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun s _ => hpt s)
    -- first deletion set
    have hD1 : σ * ∑ s ∈ allSegs N, (if InD1 T F o N c s then (1 : ℝ) else 0) ≤ 2 * G := by
      rw [sum_allSegs, Finset.mul_sum]
      have hj : ∀ j, σ * ∑ p ∈ segsOf (N j), (if InD1 T F o N c (j, p) then (1 : ℝ) else 0) ≤
          ∑ x ∈ E j, g x + ∑ z ∈ K j, g z := by
        intro j
        rw [Finset.sum_boole]
        have hU : ((segsOf (N j)).filter fun p => InD1 T F o N c (j, p)).card ≤
            ∑ x ∈ (F j).biUnion (T.up (o j)), (N j x - c j x) := by
          convert union_bound (o j) (F j) (hFo j) (N j) (c j)
            (fun x => (hcle j x).trans (min_le_left _ _)) using 3
          exact Iff.rfl
        have hX : ∑ x ∈ (F j).biUnion (T.up (o j)), (N j x - c j x) ≤ ∑ x, (N j x - c j x) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have e1 : ∑ x, (N j x - c j x) + ∑ x, c j x = ∑ x, N j x := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ =>
            Nat.sub_add_cancel ((hcle j x).trans (min_le_left _ _))
        have e2 : ∑ x, (N j x - min (N j x) (m x)) + ∑ x, min (N j x) (m x) = ∑ x, N j x := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (min_le_left _ _)
        have hcnt : ((segsOf (N j)).filter fun p => InD1 T F o N c (j, p)).card ≤
            ∑ x, (N j x - min (N j x) (m x)) +
              ∑ z ∈ K j, (∑ y ∈ T.up (o j) (T.par z), min (N j y) (m y) - m z) := by
          have := hccost j
          omega
        calc σ * (((segsOf (N j)).filter fun p => InD1 T F o N c (j, p)).card : ℝ)
            ≤ σ * ((∑ x, (N j x - min (N j x) (m x)) +
              ∑ z ∈ K j, (∑ y ∈ T.up (o j) (T.par z), min (N j y) (m y) - m z) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hcnt) hσ.le
          _ = σ * ((∑ x, (N j x - min (N j x) (m x)) : ℕ) : ℝ) +
              σ * ((∑ z ∈ K j, (∑ y ∈ T.up (o j) (T.par z), min (N j y) (m y) - m z) : ℕ) : ℝ) := by
              push_cast; ring
          _ ≤ _ := add_le_add (r1 j) (r2 j)
      calc ∑ j, σ * ∑ p ∈ segsOf (N j), (if InD1 T F o N c (j, p) then (1 : ℝ) else 0)
          ≤ ∑ j, (∑ x ∈ E j, g x + ∑ z ∈ K j, g z) := Finset.sum_le_sum fun j _ => hj j
        _ = ∑ j, ∑ x ∈ E j, g x + ∑ j, ∑ z ∈ K j, g z := Finset.sum_add_distrib
        _ ≤ G + G := add_le_add (sum_disj_le g _ hEdisj hEsub hg0) (sum_disj_le g _ hKdisj hKsub hg0)
        _ = 2 * G := by ring
    -- second deletion set
    have hD2 : σ * ∑ s ∈ allSegs N, (if InD2 T H F N m s then (1 : ℝ) else 0) ≤ G := by
      rw [sum_allSegs, Finset.mul_sum]
      set Y := Finset.univ.filter (fun x => x ∉ H ∧ x ≠ T.root) with hY
      have hj : ∀ j, σ * ∑ p ∈ segsOf (N j), (if InD2 T H F N m (j, p) then (1 : ℝ) else 0) ≤
          ∑ x ∈ E j, g x := by
        intro j
        rw [Finset.sum_boole]
        set Dr : V → Finset (V × ℕ) := fun r => (segsOf (N j)).filter fun p =>
          ∃ u ∈ (F j).filter (fun u => T.att H u = r), p.1 ∈ T.up r u ∧
            ∑ y ∈ T.up r u, (fun x => min (N j x) (m x)) y < T.segIdx (N j) u p.1 p.2 with hDr
        have hsub : ((segsOf (N j)).filter fun p => InD2 T H F N m (j, p)) ⊆
            Finset.univ.biUnion Dr := by
          intro p hp
          obtain ⟨hp1, u, hu, hxu, hlt⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_biUnion.mpr ⟨T.att H u, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨hp1, u, Finset.mem_filter.mpr ⟨hu, rfl⟩, hxu, hlt⟩⟩
        have hr : ∀ r, (Dr r).card ≤
            ∑ x ∈ Y.filter (fun x => T.att H x = r), (N j x - min (N j x) (m x)) := by
          intro r
          refine (union_bound r ((F j).filter (fun u => T.att H u = r)) (fun u hu => ?_) (N j)
            (fun x => min (N j x) (m x)) (fun x => min_le_left _ _)).trans ?_
          · rw [← (Finset.mem_filter.mp hu).2]; exact att_isAnc H u
          apply Finset.sum_le_sum_of_subset
          intro x hx
          obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
          obtain ⟨-, hur⟩ := Finset.mem_filter.mp hu
          subst hur
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            not_mem_of_mem_up_att hxu, (mem_up.mp hxu).1⟩, ?_⟩
          obtain ⟨hrx, -, -, hxu'⟩ := isAnc_of_mem_up (att_isAnc H u) hxu
          exact att_unique hrx (att_mem H u) (fun y hy => not_mem_of_mem_up_att (up_mono _ hxu' hy))
        have hfib : ∑ r, ∑ x ∈ Y.filter (fun x => T.att H x = r), (N j x - min (N j x) (m x)) =
            ∑ x ∈ Y, (N j x - min (N j x) (m x)) := Finset.sum_fiberwise _ _ _
        have hcnt : ((segsOf (N j)).filter fun p => InD2 T H F N m (j, p)).card ≤
            ∑ x, (N j x - min (N j x) (m x)) :=
          ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
            (((Finset.sum_le_sum fun r _ => hr r).trans hfib.le).trans
              (Finset.sum_le_sum_of_subset (Finset.subset_univ Y)))
        exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hcnt) hσ.le).trans (r1 j)
      exact (Finset.sum_le_sum fun j _ => hj j).trans (sum_disj_le g _ hEdisj hEsub hg0)
    -- segments in `H`
    have hHsum : σ * ∑ s ∈ allSegs N, (if s.2.1 ∈ H then (1 : ℝ) else 0) =
        ∑ j, ∑ x ∈ H, σ * N j x := by
      rw [sum_allSegs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [segsOf, sum_segsOn, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.subset_univ H)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp [hx]
      · intro x _ hx
        simp [hx]
    calc σ * ∑ s ∈ allSegs N, coverY T H F o N c m s
        ≤ σ * (∑ s ∈ allSegs N, (if InD1 T F o N c s then (1 : ℝ) else 0) +
          ∑ s ∈ allSegs N, (if InD2 T H F N m s then (1 : ℝ) else 0) +
          (∑ s ∈ allSegs N, (if s.2.1 ∈ H then (1 : ℝ) else 0)) / 2) :=
          mul_le_mul_of_nonneg_left hsum hσ.le
      _ = σ * ∑ s ∈ allSegs N, (if InD1 T F o N c s then (1 : ℝ) else 0) +
          σ * ∑ s ∈ allSegs N, (if InD2 T H F N m s then (1 : ℝ) else 0) +
          (σ * ∑ s ∈ allSegs N, (if s.2.1 ∈ H then (1 : ℝ) else 0)) / 2 := by ring
      _ ≤ _ := by rw [hHsum]; linarith

end MTSPS8C

end MTSPR_S8_C_S814

section MTSPR_S8_C_S811

/-!
# S8, agent C: Lemma 8.11 with shared fragment roots

`lemma_8_11_shared_pf`: `MTSP811.lemma_8_11` with `hF` weakened to pairwise disjointness of `F j \ {o j}`
(fragments may share roots) **plus the hypothesis `hHroot`**: if the root `o i` of fragment `i` is a non-root
vertex of another fragment `j`, then the top edges of `i` (`x ∈ F i`, `x ≠ o i`, `par x = o i`) are in `H`.

The statement of `Skeleton.lemma_8_11_shared` (without `hHroot`) is **false**: see
`Solutions/S8/C_SCounter.lean` (`lemma_8_11_shared_false`).  In the model `hHroot` holds: if `o i ∈ C j`
(`C j` a cell fragment, `j ≠ i`), then `o i` and the top of `i` lie in different cells (same cell would put them
into the same cell fragment), so the top edge of `i` is crossing (in `Zc`) or in `T⟨S ∪ N⟩`.

Proof: Claim 8.13 via `MTSPS8C.claim_8_13_shared` (crossing pairs charged only for `v ≠ o`, at most 2 charges
per edge — the designer's belief is correct), Claim 8.14 via `MTSPS8C.claim_8_14_shared`, combination as in
`MTSP811.lemma_8_11_of_cover`.
-/

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP811
open MetricTSPSublinear MTSP814 MTSP814.RTree

variable {n : ℕ} {ι : Type*} [Fintype ι]

theorem lemma_8_11_shared_of_cover (T : RTree (Fin n)) (d : Fin n → Fin n → ℝ) (hsymm : ∀ u v, d u v = d v u)
    (σ : ℝ) (hσ : 0 < σ) (m : Fin n → ℕ)
    (hUw : ∀ x, x ≠ T.root → σ * m x ≤ d x (T.par x))
    (hUd : ∀ u v, σ * (T.dist m u v : ℝ) ≤ d u v)
    (F : ι → Finset (Fin n)) (o : ι → Fin n)
    (hF : Pairwise fun i j => Disjoint ((F i).erase (o i)) ((F j).erase (o j)))
    (ho : ∀ j, o j ∈ F j) (hFpar : ∀ j, ∀ x ∈ F j, x ≠ o j → T.par x ∈ F j)
    (hFo : ∀ j, ∀ x ∈ F j, T.IsAnc (o j) x)
    (H : Finset (Fin n)) (hHup : ∀ x ∈ H, T.par x ≠ T.root → T.par x ∈ H)
    (hH1 : ∀ x, x ≠ T.root → x ∉ H → ∃ j, x ∈ F j ∧ x ≠ o j)
    (hH2 : ∀ j z, z ∉ F j → T.par z ∈ F j → T.up (o j) (T.par z) ⊆ H)
    (hHroot : ∀ i j, i ≠ j → o i ∈ (F j).erase (o j) → ∀ x ∈ F i, x ≠ o i → T.par x = o i → x ∈ H)
    (lam r : ℝ) (hlam : 1 ≤ lam)
    (hH3 : ∀ j, ∀ v ∈ F j, ∃ a ∈ F j, T.up (o j) a ⊆ H ∧ σ * (T.dist m v a : ℝ) ≤ r)
    (t : ι → Fin n → ℝ) (ht : ∀ j, AdmissibleR T d (F j) (o j) lam r (t j))
    (hopt : ∀ j t', AdmissibleR T d (F j) (o j) lam r t' →
      ∑ x ∈ Finset.univ.erase T.root, t' x ≤ ∑ x ∈ Finset.univ.erase T.root, t j x)
    (τ : ℝ) (hτ : ∀ y, IsFracCover T d σ F o (fun j => discretize σ (t j)) y →
      τ ≤ σ * ∑ s ∈ allSegs (fun j => discretize σ (t j)), y s) :
    ∑ x ∈ (Finset.univ.erase T.root) \ H, d x (T.par x)
        - 8 * ∑ x ∈ Finset.univ.erase T.root, (d x (T.par x) - σ * m x)
        - (∑ j, ∑ x ∈ H, σ * (discretize σ (t j) x : ℝ)) / lam
        - ((n - 1 : ℕ) : ℝ) * σ
      ≤ ∑ j, ∑ x, σ * (discretize σ (t j) x : ℝ) - 2 * τ := by
  set N : ι → Fin n → ℕ := fun j => discretize σ (t j) with hNdef
  set nr := Finset.univ.erase T.root with hnr
  set E := edges T with hE
  set HE := H.image (edgeOf T) with hHE
  set U : Sym2 (Fin n) → ℝ := liftE T (fun x => σ * m x) with hUdef
  have hinj := edgeOf_injective (T := T)
  have hloop : ∀ a, s(a, a) ∉ E := by
    intro a ha
    obtain ⟨x, hx, hxe⟩ := mem_edges.mp ha
    rcases Sym2.eq_iff.mp hxe with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact par_ne_self hx (h2.trans h1.symm)
    · exact par_ne_self hx (h2.trans h1.symm)
  have ht0 : ∀ j x, 0 ≤ t j x := fun j x => adm_nonneg (hFo j) (ht j) x
  have hNle : ∀ j x, σ * (N j x : ℝ) ≤ t j x := fun j x => disc_le hσ (ht0 j x)
  have hmemH : ∀ x, edgeOf T x ∈ HE ↔ x ∈ H := fun x => by
    rw [hHE, Finset.mem_image]
    exact ⟨fun ⟨y, hy, he⟩ => hinj he ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  ------------------------------------------------------------------ Claim 8.13
  have h813 := MTSPS8C.claim_8_13_shared d hsymm E (isTree_edges T) hloop U
    (by
      intro e he
      obtain ⟨x, hx, rfl⟩ := mem_edges.mp he
      rw [hUdef, liftE_edgeOf _ hx, edgeCost_edgeOf d hsymm]
      exact ⟨mul_nonneg hσ.le (Nat.cast_nonneg _), hUw x hx⟩)
    (by intro u v; rw [hUdef, treeDist_liftE, dist_cast]; exact hUd u v)
    F o hF HE lam r hlam
    (by
      intro e he heH
      obtain ⟨x, hx, rfl⟩ := mem_edges.mp he
      obtain ⟨j, hxj, hxo⟩ := hH1 x hx (fun h => heH ((hmemH x).mpr h))
      refine ⟨j, fun z hz => ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hxj
      · exact hFpar j _ hxj hxo)
    (by
      intro j b c hbc hb hc
      obtain ⟨x, hx, hxe⟩ := mem_edges.mp hbc
      rcases Sym2.eq_iff.mp hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hxo : x = o j := by
          by_contra h; exact hc (hFpar j x hb h)
        subst hxo
        rw [pathEdges_eq, symmDiff_self, Finset.bot_eq_empty, Finset.image_empty]
        exact Finset.empty_subset _
      · rw [pathEdges_eq, symmDiff_anc_eq_up (hFo j _ hb)]
        intro e he
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
        exact (hmemH y).mpr (hH2 j x hc hb hy))
    (by
      intro j v hv
      obtain ⟨a, ha, haH, hva⟩ := hH3 j v hv
      refine ⟨a, ha, ?_, ?_⟩
      · rw [pathEdges_eq, symmDiff_anc_eq_up (hFo j _ ha)]
        intro e he
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
        exact (hmemH y).mpr (haH hy)
      · rw [hUdef, treeDist_liftE, dist_cast]; exact hva)
    (fun j => liftE T (t j)) (fun j => adm_lift d hsymm (hFpar j) (hFo j) (ht j))
    (by
      intro j t' ht'
      have := hopt j _ (adm_restrict d hsymm (hFpar j) (hFo j) ht')
      rw [sum_edges, sum_edges]
      refine this.trans (le_of_eq (Finset.sum_congr rfl fun x hx => ?_))
      exact (liftE_edgeOf _ (Finset.ne_of_mem_erase hx)).symm)
  -- translate Claim 8.13 to vertex-indexed sums
  have eW : ∑ e ∈ E \ HE, DoublingMST.edgeCost d e = ∑ x ∈ nr \ H, d x (T.par x) := by
    rw [hE, edges, hHE, ← Finset.image_sdiff _ _ hinj, Finset.sum_image (fun a _ b _ h => hinj h)]
    exact Finset.sum_congr rfl fun x _ => edgeCost_edgeOf d hsymm x
  have eA : ∀ j, ∑ e ∈ E ∩ HE, liftE T (t j) e = ∑ x ∈ nr ∩ H, t j x := by
    intro j
    rw [hE, edges, hHE, ← Finset.image_inter _ _ hinj, Finset.sum_image (fun a _ b _ h => hinj h)]
    exact Finset.sum_congr rfl fun x hx =>
      liftE_edgeOf _ (Finset.ne_of_mem_erase (Finset.mem_inter.mp hx).1)
  have eD : ∑ e ∈ E, (DoublingMST.edgeCost d e - U e) = ∑ x ∈ nr, (d x (T.par x) - σ * m x) := by
    rw [hE, sum_edges]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [edgeCost_edgeOf d hsymm, hUdef, liftE_edgeOf _ (Finset.ne_of_mem_erase hx)]
  have eT : ∀ j, ∑ e ∈ E, liftE T (t j) e = ∑ x ∈ nr, t j x := by
    intro j
    rw [hE, sum_edges]
    exact Finset.sum_congr rfl fun x hx => liftE_edgeOf _ (Finset.ne_of_mem_erase hx)
  simp only [eA, eT] at h813
  rw [eW, eD] at h813
  ------------------------------------------------------------------ Claim 8.14
  obtain ⟨y, hy01, hycov, hycost⟩ := MTSPS8C.claim_8_14_shared T d hsymm (fun x => d x (T.par x)) (fun _ _ => rfl)
    σ hσ m hUw hUd F o (by convert hF) ho hFpar hFo H hHup hH1 hH2 (by convert hHroot) N
    (by
      intro j x hx
      have : t j x = 0 := (ht j).1 x (fun h => by
        obtain ⟨h1, h2⟩ := Finset.mem_erase.mp h; exact h1 (hx h2))
      simp [hNdef, discretize, this])
    (fun j x _ => (hNle j x).trans ((ht j).2.1 x ‹_›).2)
    (by
      intro j v hv x hx
      have h1 := (ht j).2.2.2.1 v hv x hx
      rw [distR_up _ (hFo j v hv)] at h1
      refine le_trans ?_ h1
      rw [Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => hNle j y)
  have hτy := hτ y ⟨hy01, hycov⟩
  ------------------------------------------------------------------ rounding
  have hround : ∀ j, ∑ x, t j x - ∑ x, σ * (N j x : ℝ) ≤ ∑ _x ∈ (F j).erase (o j), σ := by
    intro j
    rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ((F j).erase (o j)))]
    · refine Finset.sum_le_sum fun x _ => ?_
      have := lt_disc hσ (t j x)
      simp only [hNdef, discretize]
      linarith
    · intro x _ hx
      have : t j x = 0 := (ht j).1 x hx
      simp [hNdef, discretize, this]
  have hcount : ∑ j, ∑ _x ∈ (F j).erase (o j), σ ≤ ((n - 1 : ℕ) : ℝ) * σ := by
    have h := sum_disj_le (fun _ => σ) nr
      (fun i j hij => hF hij)
      (fun j x hx => by
        obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_erase.mpr ⟨ne_root_of_mem (hFo) h2 h1, Finset.mem_univ _⟩)
      (fun _ _ => hσ.le)
    refine h.trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hnr, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hnrT : ∀ j, ∑ x ∈ nr, t j x = ∑ x, t j x := fun j =>
    Finset.sum_erase _ ((ht j).1 _ (root_not_mem_erase (hFo j)))
  have hAH : ∀ j, ∑ x ∈ H, σ * (N j x : ℝ) ≤ ∑ x ∈ nr ∩ H, t j x := by
    intro j
    rw [← Finset.sum_subset (Finset.inter_subset_right (s₁ := nr) (s₂ := H))]
    · exact Finset.sum_le_sum fun x _ => hNle j x
    · intro x hxH hx
      have hxr : x = T.root := by
        by_contra h; exact hx (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩, hxH⟩)
      have : t j x = 0 := hxr ▸ (ht j).1 _ (root_not_mem_erase (hFo j))
      simp [hNdef, discretize, this]
  ------------------------------------------------------------------ combine
  set AHd := ∑ j, ∑ x ∈ H, σ * (N j x : ℝ)
  set AHr := ∑ j, ∑ x ∈ nr ∩ H, t j x
  set D := ∑ x ∈ nr, (d x (T.par x) - σ * m x)
  have hlam0 : 0 < lam := by linarith
  have hκ0 : 0 ≤ 1 - 1 / lam := by
    rw [sub_nonneg, div_le_one hlam0]; exact hlam
  have hA : AHd ≤ AHr := Finset.sum_le_sum fun j _ => hAH j
  have hκA : (1 - 1 / lam) * AHd ≤ (1 - 1 / lam) * AHr := mul_le_mul_of_nonneg_left hA hκ0
  have hκe : (1 - 1 / lam) * AHd = AHd - AHd / lam := by ring
  have hR : ∑ j, ∑ x, t j x - ∑ j, ∑ x, σ * (N j x : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * σ := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum fun j _ => hround j).trans hcount
  have hTT : ∑ j, ∑ x ∈ nr, t j x = ∑ j, ∑ x, t j x := Finset.sum_congr rfl fun j _ => hnrT j
  have hy' : σ * ∑ s ∈ allSegs N, y s ≤ AHd / 2 + 3 * D := by
    refine hycost.trans (le_of_eq ?_)
    congr 2
    exact Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun _ _ => rfl
  linarith


end MTSP811

namespace MTSPS8

/-- **Lemma 8.11 with shared fragment roots** (corrected form of `Skeleton.lemma_8_11_shared`: the extra
hypothesis `hHroot` is needed, see `C_SCounter.lean`). -/
theorem lemma_8_11_shared_pf {n : ℕ} {ι : Type*} [Fintype ι] (T : MTSP814.RTree (Fin n))
    (d : Fin n → Fin n → ℝ)
    (hsymm : ∀ u v, d u v = d v u)
    (σ : ℝ) (hσ : 0 < σ) (m : Fin n → ℕ)
    (hUw : ∀ x, x ≠ T.root → σ * m x ≤ d x (T.par x))
    (hUd : ∀ u v, σ * (T.dist m u v : ℝ) ≤ d u v)
    (F : ι → Finset (Fin n)) (o : ι → Fin n)
    (hF : Pairwise fun i j => Disjoint ((F i).erase (o i)) ((F j).erase (o j)))
    (ho : ∀ j, o j ∈ F j) (hFpar : ∀ j, ∀ x ∈ F j, x ≠ o j → T.par x ∈ F j)
    (hFo : ∀ j, ∀ x ∈ F j, T.IsAnc (o j) x)
    (H : Finset (Fin n)) (hHup : ∀ x ∈ H, T.par x ≠ T.root → T.par x ∈ H)
    (hH1 : ∀ x, x ≠ T.root → x ∉ H → ∃ j, x ∈ F j ∧ x ≠ o j)
    (hH2 : ∀ j z, z ∉ F j → T.par z ∈ F j → T.up (o j) (T.par z) ⊆ H)
    (hHroot : ∀ i j, i ≠ j → o i ∈ (F j).erase (o j) → ∀ x ∈ F i, x ≠ o i → T.par x = o i → x ∈ H)
    (lam r : ℝ) (hlam : 1 ≤ lam)
    (hH3 : ∀ j, ∀ v ∈ F j, ∃ a ∈ F j, T.up (o j) a ⊆ H ∧ σ * (T.dist m v a : ℝ) ≤ r)
    (t : ι → Fin n → ℝ) (ht : ∀ j, MTSP811.AdmissibleR T d (F j) (o j) lam r (t j))
    (hopt : ∀ j t', MTSP811.AdmissibleR T d (F j) (o j) lam r t' →
      ∑ x ∈ Finset.univ.erase T.root, t' x ≤ ∑ x ∈ Finset.univ.erase T.root, t j x) :
    ∑ x ∈ (Finset.univ.erase T.root) \ H, d x (T.par x)
        - 8 * ∑ x ∈ Finset.univ.erase T.root, (d x (T.par x) - σ * m x)
        - (∑ j, ∑ x ∈ H, σ * (MTSP811.discretize σ (t j) x : ℝ)) / lam
        - ((n - 1 : ℕ) : ℝ) * σ
      ≤ ∑ j, ∑ x, σ * (MTSP811.discretize σ (t j) x : ℝ)
        - 2 * MTSP811.tau T d σ F o (fun j => MTSP811.discretize σ (t j)) :=
  MTSP811.lemma_8_11_shared_of_cover T d hsymm σ hσ m hUw hUd F o hF ho hFpar hFo H hHup hH1 hH2 hHroot
    lam r hlam hH3 t ht hopt _ (fun _ hy => MTSP811.tau_le hσ.le hy)

end MTSPS8

end MTSPR_S8_C_S811

section MTSPR_S8_F_Frag

/-!
# S8, agent F: shape of the cell fragments, the set `H`, and Lemma 8.11 per decomposition

Proofs (independent of the unproved placeholder lemmas of `Skeleton.lean`), under the same statements, named `<name>_pf`:
`fsplit_core`, `frag_shape`, `H_hH1`, `H_hH2`, `H_hH3`, `H_weight`.

Additionally:
* `hHroot_model`: the extra hypothesis `hHroot` of the corrected Lemma 8.11 (`lemma_8_11_shared_pf`,
  `C_S811.lean`) holds for the model's cell fragments and `H` (if the root `o_i` of a fragment lies in another
  fragment, then the top edge of `i` is not inside one cell, so it is crossing or in `T⟨S ∪ N⟩`);
* `lemma_8_11_det_fixed`: the statement of `Skeleton.lemma_8_11_det`, proved from `lemma_8_11_shared_pf`.

Key facts used:
* `F_split ⊆ T⟨S⟩` (`fsplit_core_pf`): the `F_root`-path from a point of `S_split` to its root in `S_root` is a
  path of distinct vertices along `T`-edges, so each of its edges separates its two ends;
* on `V°` the `F_root`-parent is the `T`-parent (`hcompat`), so a cell fragment is a `T`-subtree hanging from its
  unique top vertex;
* an edge `x ∉ H` is hanging, not crossing, in `V°` (`notH_Vo`, `notH_cell`); a hanging edge above a vertex of
  another cell is in `Z_c` (`mem_Zc_of_cell_ne`).
-/

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSP814 MTSP814.RTree

variable {n : ℕ} {I : Inst n} {Co : Core I}

/-! ## 1. `F_split ⊆ T⟨S⟩` -/

/-- A tree edge is a parent edge in one of the two directions. -/
lemma fr_tedge {a b : Fin n} (h : s(a, b) ∈ I.E) : I.T.par a = b ∨ I.T.par b = a := by
  rw [← I.hTE] at h
  obtain ⟨x, -, hx⟩ := MTSP811.mem_edges.mp h
  rcases Sym2.eq_iff.mp hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; rfl
  · right; rfl

section FsplitCore
variable (Cm : Cmp I Co) (Fr : Frags I Co) (pr : Par)

/-- `F_split ⊆ T⟨S⟩` (paths of `F_root ⊆ T` between points of `S_base ⊆ S`). -/
theorem fsplit_core_pf (v : Fin n) (hv : v ∈ MTSPFR.Fsplit Fr.parR Fr.Sroot Fr.Ssplit) :
    Co.CoreVertex v := by
  by_cases hvS : v ∈ Co.S
  · exact Or.inl hvS
  right
  have hRS : ∀ z ∈ Fr.Sroot, z ∈ Co.S := fun z hz => Fr.hbase (Finset.mem_union_left _ hz)
  unfold MTSPFR.Fsplit at hv
  rcases Finset.mem_union.mp hv with hv | hv
  · exact absurd (hRS v hv) hvS
  obtain ⟨x, hxS, k, hk⟩ := (Finset.mem_filter.mp hv).2
  have hxS' : x ∈ Co.S := Fr.hbase (Finset.mem_union_right _ hxS)
  obtain ⟨w, hwdef, hwsucc⟩ : ∃ w : ℕ → Fin n, (∀ i, w i = Fr.parR^[i] x) ∧
      ∀ i, w (i + 1) = Fr.parR (w i) :=
    ⟨fun i => Fr.parR^[i] x, fun _ => rfl, fun i => Function.iterate_succ_apply' _ _ _⟩
  have hex : ∃ K, w K ∈ Fr.Sroot := by
    obtain ⟨K, hK⟩ := MTSPFR.reach_root Fr.parR Fr.rank Fr.Sroot Fr.hrank x
    exact ⟨K, by rw [hwdef]; exact hK⟩
  set K := Nat.find hex with hKdef
  have hK : w K ∈ Fr.Sroot := Nat.find_spec hex
  have hlt : ∀ i < K, w i ∉ Fr.Sroot := fun i hi => Nat.find_min hex hi
  have hrk : ∀ i j, i < j → j ≤ K → Fr.rank (w j) < Fr.rank (w i) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; rw [hwsucc]; exact Fr.hrank _ (hlt i (by omega))
    | succ j hij ih =>
      intro hj
      rw [hwsucc]
      exact (Fr.hrank _ (hlt j (by omega))).trans (ih (by omega))
  have hinj : ∀ i j, i ≤ K → j ≤ K → w i = w j → i = j := by
    intro i j hi hj h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · have := hrk i j h' hj; rw [h] at this; exact lt_irrefl _ this
    · have := hrk j i h' hi; rw [h] at this; exact lt_irrefl _ this
  have hstay : ∀ d, w (K + d) = w K := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => rw [← add_assoc, hwsucc, ih, Fr.hR _ hK]
  have hvk : w k = v := by rw [hwdef]; exact hk
  have hkK : k < K := by
    by_contra h
    push Not at h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact hvS (hRS _ (by rw [← hvk, hstay]; exact hK))
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hvS (by rw [← hvk, hwdef]; exact hxS')
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  -- the `F_root`-edge entering `v`, oriented in `T`
  obtain ⟨p, q, hpq, hpar⟩ : ∃ p q, ((p = k' ∧ q = k' + 1) ∨ (p = k' + 1 ∧ q = k')) ∧
      I.T.par (w p) = w q := by
    have he := fr_tedge (I := I) (Fr.hsubT _ (hlt k' (by omega)))
    rw [← hwsucc] at he
    rcases he with h | h
    · exact ⟨k', k' + 1, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨k' + 1, k', Or.inr ⟨rfl, rfl⟩, h⟩
  have hpK : p ≤ K := by omega
  have hqK : q ≤ K := by omega
  set y := w p with hydef
  have hyr : y ≠ I.T.root := by
    intro e
    have : w p = w q := by rw [← hpar, ← hydef, e, I.T.par_root]
    have := hinj p q hpK hqK this
    omega
  -- along the path, `IsAnc y ·` changes only at the edge `y`
  have hstep : ∀ i, i < K → i ≠ k' → (I.T.IsAnc y (w i) ↔ I.T.IsAnc y (w (i + 1))) := by
    intro i hi hik
    have he := fr_tedge (I := I) (Fr.hsubT _ (hlt i hi))
    rw [← hwsucc] at he
    rcases he with h | h
    · have hyi : w i ≠ y := by
        intro e
        have h1 : p = i := hinj p i hpK (by omega) e.symm
        have h2 : q = i + 1 := hinj q (i + 1) hqK (by omega) (by rw [← hpar, ← e, h])
        omega
      rw [← h]; exact MTSP811.isAnc_iff_par hyi
    · have hyi : w (i + 1) ≠ y := by
        intro e
        have h1 : p = i + 1 := hinj p (i + 1) hpK (by omega) e.symm
        have h2 : q = i := hinj q i hqK (by omega) (by rw [← hpar, ← e, h])
        omega
      rw [← h]; exact (MTSP811.isAnc_iff_par hyi).symm
  have hflip : I.T.IsAnc y (w k') ↔ ¬ I.T.IsAnc y (w (k' + 1)) := by
    have hyy : I.T.IsAnc y (w p) := isAnc_refl _
    have hyq : ¬ I.T.IsAnc y (w q) := by
      rw [← hpar]; exact MTSP811.not_isAnc_par hyr
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => hyq, fun _ => hyy⟩
    · exact ⟨fun h => absurd h hyq, fun h => absurd hyy h⟩
  have hchain : ∀ i j, i ≤ j → j ≤ K → (k' < i ∨ j ≤ k') →
      (I.T.IsAnc y (w i) ↔ I.T.IsAnc y (w j)) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _ _; exact Iff.rfl
    | succ j hij ih =>
      intro hjK hside
      exact (ih (by omega) (by omega)).trans (hstep j (by omega) (by omega))
  have h0 := hchain 0 k' (Nat.zero_le _) (by omega) (Or.inr le_rfl)
  have h1 := hchain (k' + 1) K (by omega) le_rfl (Or.inl (by omega))
  have hx0 : w 0 = x := by rw [hwdef]; rfl
  rw [hx0] at h0
  have hsd : y ∈ symmDiff (I.T.anc x) (I.T.anc (w K)) := by
    rw [Finset.mem_symmDiff, mem_anc, mem_anc]
    by_cases hyx : I.T.IsAnc y x
    · left
      exact ⟨⟨hyr, hyx⟩, fun h => (hflip.mp (h0.mp hyx)) (h1.mpr h.2)⟩
    · right
      refine ⟨⟨hyr, ?_⟩, fun h => hyx h.2⟩
      by_contra hyK
      exact hyx (h0.mpr (hflip.mpr fun h => hyK (h1.mp h)))
  refine ⟨MTSP811.edgeOf I.T y, Finset.mem_filter.mpr ⟨I.hTE ▸ MTSP811.edgeOf_mem hyr, x, hxS', w K,
    hRS _ hK, ?_⟩, ?_⟩
  · rw [← I.hTE, MTSP811.pathEdges_eq]
    exact Finset.mem_image_of_mem _ hsd
  · show v ∈ s(y, I.T.par y)
    rw [hydef, hpar, ← hvk]
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Sym2.mem_mk_right _ _
    · exact Sym2.mem_mk_left _ _

end FsplitCore

/-- Vertices of `T⟨S⟩` are vertices of `T⟨S ∪ N⟩`. -/
lemma fr_core_hull {x : Fin n} (hx : Co.CoreVertex x) : x ∈ Co.hullV ∨ x = I.T.root := by
  by_cases hxr : x = I.T.root
  · exact Or.inr hxr
  left
  rcases hx with hxS | ⟨e, he, hxe⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxr, Finset.mem_univ _⟩,
      mem_hull_of_anc root_mem_SN (Finset.mem_union_left _ hxS) (mem_anc.mpr ⟨hxr, isAnc_refl x⟩)⟩
  · have heE : e ∈ MTSP811.edges I.T := I.hTE ▸ Finset.filter_subset _ _ he
    obtain ⟨y, hy, rfl⟩ := MTSP811.mem_edges.mp heE
    have hyH : y ∈ Co.hullV := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩,
      hull_mono (I := I) Finset.subset_union_left he⟩
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact hyH
    · exact hullV_up hyH hxr

/-- An ancestor (≠ root) of a vertex of `T⟨S ∪ N⟩` is in `T⟨S ∪ N⟩`. -/
lemma fr_hullV_anc {x y : Fin n} (hy : y ∈ Co.hullV) (hxy : I.T.IsAnc x y) (hx : x ≠ I.T.root) :
    x ∈ Co.hullV :=
  mem_of_upClosed (fun _ hz hp => hullV_up hz hp) hy hxy hx

/-! ## 2. Cell fragments -/

namespace CellDec
variable (Δ : CellDec Co) (Fr : Frags I Co) (pr : Par)

lemma Vo_notFsplit {v : Fin n} (hv : v ∈ Δ.Vo Fr pr) :
    v ∉ MTSPFR.Fsplit Fr.parR Fr.Sroot Fr.Ssplit := (Finset.mem_filter.mp hv).2.1

lemma Vo_par {v : Fin n} (hv : v ∈ Δ.Vo Fr pr) : Fr.parR v = I.T.par v :=
  Fr.hcompat v (Δ.Vo_notFsplit Fr pr hv)

lemma Vo_ne_root {v : Fin n} (hv : v ∈ Δ.Vo Fr pr) : v ≠ I.T.root := by
  rintro rfl
  have hvF := Δ.Vo_notFsplit Fr pr hv
  have hR : I.T.root ∉ Fr.Sroot := fun h => hvF (Finset.mem_union_left _ h)
  have := Fr.hrank _ hR
  rw [Fr.hcompat _ hvF, I.T.par_root] at this
  exact lt_irrefl _ this

lemma cfrag_eqv (j : Δ.FIdx Fr pr) {a b : Fin n} (ha : a ∈ j.1) (hb : b ∈ j.1) :
    Relation.EqvGen (Δ.CFRel Fr pr) a b := by
  obtain ⟨u, -, hj⟩ := Δ.mem_cfrags Fr pr j.2
  rw [hj] at ha hb
  exact ((Finset.mem_filter.mp ha).2.symm _ _).trans _ _ _ (Finset.mem_filter.mp hb).2

lemma cfrag_closed (j : Δ.FIdx Fr pr) {a b : Fin n} (ha : a ∈ j.1)
    (h : Δ.CFRel Fr pr a b ∨ Δ.CFRel Fr pr b a) : b ∈ j.1 := by
  obtain ⟨u, -, hj⟩ := Δ.mem_cfrags Fr pr j.2
  rw [hj] at ha ⊢
  have h1 := (Finset.mem_filter.mp ha).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases h with h | h
  · exact h1.trans _ _ _ (Relation.EqvGen.rel _ _ h)
  · exact h1.trans _ _ _ ((Relation.EqvGen.rel _ _ h).symm _ _)

lemma ftop_par_not_mem (j : Δ.FIdx Fr pr) : Fr.parR (Fr.ftop j.1) ∉ j.1 := by
  by_cases hex : ∃ v ∈ j.1, Fr.parR v ∉ j.1
  · unfold Frags.ftop; rw [dif_pos hex]; exact hex.choose_spec.2
  · exfalso
    have h := Δ.ftop_mem Fr pr j
    unfold Frags.ftop at h; rw [dif_neg hex] at h
    exact Δ.Vo_ne_root Fr pr (Δ.cfrag_subset_Vo Fr pr j h) rfl

/-- `IsAnc v ·` is constant on an equivalence class, if `v` has no `CFRel`-parent. -/
lemma isAnc_iff_of_eqv {v : Fin n} (hv : ∀ b, ¬ Δ.CFRel Fr pr v b) {x y : Fin n}
    (h : Relation.EqvGen (Δ.CFRel Fr pr) x y) : I.T.IsAnc v x ↔ I.T.IsAnc v y := by
  induction h with
  | rel a b hab =>
    have hav : a ≠ v := by rintro rfl; exact hv b hab
    have hp : I.T.par a = b := (Δ.Vo_par Fr pr hab.1).symm.trans hab.2.2.2
    rw [← hp]; exact MTSP811.isAnc_iff_par hav
  | refl => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

lemma no_rel_of_top (j : Δ.FIdx Fr pr) {v : Fin n} (hv : v ∈ j.1) (hp : Fr.parR v ∉ j.1) :
    ∀ b, ¬ Δ.CFRel Fr pr v b := by
  intro b hb
  have hbj := Δ.cfrag_closed Fr pr j hv (Or.inl hb)
  rw [← hb.2.2.2] at hbj
  exact hp hbj

/-- Every vertex of a fragment lies below each top-like vertex. -/
lemma anc_of_top (j : Δ.FIdx Fr pr) {v w : Fin n} (hv : v ∈ j.1) (hp : Fr.parR v ∉ j.1) (hw : w ∈ j.1) :
    I.T.IsAnc v w :=
  (Δ.isAnc_iff_of_eqv Fr pr (Δ.no_rel_of_top Fr pr j hv hp) (Δ.cfrag_eqv Fr pr j hv hw)).mp (isAnc_refl v)

lemma ftop_anc (j : Δ.FIdx Fr pr) {w : Fin n} (hw : w ∈ j.1) : I.T.IsAnc (Fr.ftop j.1) w :=
  Δ.anc_of_top Fr pr j (Δ.ftop_mem Fr pr j) (Δ.ftop_par_not_mem Fr pr j) hw

/-- The top vertex is unique. -/
lemma top_unique (j : Δ.FIdx Fr pr) {v : Fin n} (hv : v ∈ j.1) (hp : Fr.parR v ∉ j.1) :
    v = Fr.ftop j.1 :=
  isAnc_antisymm (Δ.anc_of_top Fr pr j hv hp (Δ.ftop_mem Fr pr j)) (Δ.ftop_anc Fr pr j hv)

lemma par_mem_of_ne_top (j : Δ.FIdx Fr pr) {v : Fin n} (hv : v ∈ j.1) (hne : v ≠ Fr.ftop j.1) :
    I.T.par v ∈ j.1 := by
  by_contra h
  rw [← Δ.Vo_par Fr pr (Δ.cfrag_subset_Vo Fr pr j hv)] at h
  exact hne (Δ.top_unique Fr pr j hv h)

lemma Fo_eq (j : Δ.FIdx Fr pr) : Δ.Fo Fr pr j = I.T.par (Fr.ftop j.1) :=
  Δ.Vo_par Fr pr (Δ.cfrag_subset_Vo Fr pr j (Δ.ftop_mem Fr pr j))

lemma Fo_not_mem (j : Δ.FIdx Fr pr) : Δ.Fo Fr pr j ∉ j.1 := Δ.ftop_par_not_mem Fr pr j

lemma root_not_mem (j : Δ.FIdx Fr pr) : I.T.root ∉ j.1 := fun h =>
  Δ.Vo_ne_root Fr pr (Δ.cfrag_subset_Vo Fr pr j h) rfl

lemma mem_of_mem_FF (j : Δ.FIdx Fr pr) {x : Fin n} (hx : x ∈ Δ.FF Fr pr j) (hne : x ≠ Δ.Fo Fr pr j) :
    x ∈ j.1 :=
  (Finset.mem_insert.mp hx).resolve_left hne

end CellDec

section Contracted
variable (Cm : Cmp I Co) (Fr : Frags I Co) (pr : Par) (Δ : CellDec Co)

/-- Shape of the cell fragments for `L811`. -/
theorem frag_shape_pf :
    (Pairwise fun i j : Δ.FIdx Fr pr => Disjoint ((Δ.FF Fr pr i).erase (Δ.Fo Fr pr i))
      ((Δ.FF Fr pr j).erase (Δ.Fo Fr pr j))) ∧
    (∀ j, Δ.Fo Fr pr j ∈ Δ.FF Fr pr j) ∧
    (∀ j, ∀ x ∈ Δ.FF Fr pr j, x ≠ Δ.Fo Fr pr j → I.T.par x ∈ Δ.FF Fr pr j) ∧
    (∀ j, ∀ x ∈ Δ.FF Fr pr j, I.T.IsAnc (Δ.Fo Fr pr j) x) := by
  refine ⟨fun i j hij => ?_, fun j => Finset.mem_insert_self _ _, fun j x hx hne => ?_, fun j x hx => ?_⟩
  · exact Finset.disjoint_of_subset_left (Δ.FF_erase_subset Fr pr i)
      (Finset.disjoint_of_subset_right (Δ.FF_erase_subset Fr pr j) (Δ.cfrag_disjoint Fr pr hij))
  · have hxj := Δ.mem_of_mem_FF Fr pr j hx hne
    by_cases ht : x = Fr.ftop j.1
    · rw [ht, ← Δ.Fo_eq Fr pr j]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Δ.par_mem_of_ne_top Fr pr j hxj ht)
  · by_cases hne : x = Δ.Fo Fr pr j
    · rw [hne]; exact isAnc_refl _
    · rw [Δ.Fo_eq Fr pr j]
      exact isAnc_trans (isAnc_par _) (Δ.ftop_anc Fr pr j (Δ.mem_of_mem_FF Fr pr j hx hne))

/-! ## 3. The set `H` -/

lemma hullV_sub_H {x : Fin n} (hx : x ∈ Co.hullV) : x ∈ Δ.H pr :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))

lemma Zc_sub_H {x : Fin n} (hx : x ∈ Δ.Zc) : x ∈ Δ.H pr :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))

lemma Zg'_sub_H {x : Fin n} (hx : x ∈ Δ.Zg' pr) : x ∈ Δ.H pr :=
  Finset.mem_union_left _ (Finset.mem_union_right _ hx)

lemma Zreg_sub_H {x : Fin n} (hx : x ∈ Δ.Zreg pr) : x ∈ Δ.H pr :=
  Finset.mem_union_right _ hx

lemma mem_nr {x : Fin n} (hx : x ≠ I.T.root) : x ∈ I.nr := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩

/-- A hanging edge above a vertex of another cell is zeroed by the crossing modification. -/
lemma mem_Zc_of_cell_ne {x v : Fin n} (hx : x ≠ I.T.root) (hxH : x ∉ Co.hullV) (hxv : I.T.IsAnc x v)
    (hc : Δ.cellOf v ≠ Δ.cellOf x) : x ∈ Δ.Zc := by
  have key : ∀ u, I.T.IsAnc x u → Δ.cellOf u ≠ Δ.cellOf x →
      ∃ y, I.T.IsAnc x y ∧ Δ.cellOf y ≠ Δ.cellOf (I.T.par y) := by
    refine up_induction x (fun h => absurd rfl h) ?_
    intro u hxu _ ih hu
    by_cases hp : Δ.cellOf u = Δ.cellOf (I.T.par u)
    · exact ih (hp ▸ hu)
    · exact ⟨u, hxu, hp⟩
  obtain ⟨y, hxy, hy⟩ := key v hxv hc
  have hyr : y ≠ I.T.root := by
    rintro rfl; exact hx (eq_root_of_isAnc_root hxy)
  have hyH : y ∉ Co.hullV := fun h => hxH (fr_hullV_anc h hxy hx)
  refine Finset.mem_filter.mpr ⟨mem_nr hx, y, ⟨⟨hyr, hyH⟩, hy⟩, mem_up.mpr ⟨hx, hxy, fun h => ?_⟩⟩
  rcases att_mem (T := I.T) Co.hullV y with h' | h'
  · exact hxH (fr_hullV_anc h' h hx)
  · rw [Core.att, h'] at h; exact hx (eq_root_of_isAnc_root h)

lemma notH_hullV {x : Fin n} (hxH : x ∉ Δ.H pr) : x ∉ Co.hullV := fun h => hxH (hullV_sub_H pr Δ h)

/-- An edge outside `H` is not crossing. -/
lemma notH_cell {x : Fin n} (hx : x ≠ I.T.root) (hxH : x ∉ Δ.H pr) :
    Δ.cellOf x = Δ.cellOf (I.T.par x) := by
  by_contra h
  exact hxH (Zc_sub_H pr Δ (Finset.mem_filter.mpr ⟨mem_nr hx, x, ⟨⟨hx, notH_hullV pr Δ hxH⟩, h⟩,
    self_mem_up_att hx (notH_hullV pr Δ hxH)⟩))

/-- An edge outside `H` is a vertex of `V°`. -/
lemma notH_Vo {x : Fin n} (hx : x ≠ I.T.root) (hxH : x ∉ Δ.H pr) : x ∈ Δ.Vo Fr pr := by
  have hxh := notH_hullV pr Δ hxH
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hF => ?_, ?_, fun hg => ?_⟩
  · rcases fr_core_hull (fsplit_core_pf Fr x hF) with h | h
    · exact hxh h
    · exact hx h
  · by_contra hc
    exact hxH (Zreg_sub_H pr Δ (Finset.mem_filter.mpr ⟨mem_nr hx, x, hc, self_mem_up_att hx hxh⟩))
  · exact hxH (Zg'_sub_H pr Δ (Finset.mem_filter.mpr ⟨mem_nr hx, x, hg, Or.inr ⟨⟨hx, hxh⟩, Or.inl rfl⟩⟩))

/-- An edge outside `H` whose parent is in `V°` is a fragment edge. -/
lemma notH_rel {x : Fin n} (hx : x ≠ I.T.root) (hxH : x ∉ Δ.H pr) (hp : I.T.par x ∈ Δ.Vo Fr pr) :
    Δ.CFRel Fr pr x (I.T.par x) := by
  have hxV := notH_Vo Fr pr Δ hx hxH
  exact ⟨hxV, hp, Subtype.ext (notH_cell pr Δ hx hxH), Δ.Vo_par Fr pr hxV⟩

/-- **(hH1)** every edge outside `H` is an edge of a cell fragment. -/
theorem H_hH1_pf : ∀ x, x ≠ I.T.root → x ∉ Δ.H pr → ∃ j, x ∈ Δ.FF Fr pr j ∧ x ≠ Δ.Fo Fr pr j := by
  intro x hx hxH
  have hxV := notH_Vo Fr pr Δ hx hxH
  let j : Δ.FIdx Fr pr := ⟨Δ.cfragOf Fr pr x, Finset.mem_image_of_mem _ hxV⟩
  have hxj : x ∈ j.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl x⟩
  exact ⟨j, Finset.mem_insert_of_mem hxj, fun h => Δ.Fo_not_mem Fr pr j (h ▸ hxj)⟩

/-- **(hH2)** boundary children of a fragment hang below `H`-paths to its root. -/
theorem H_hH2_pf : ∀ j z, z ∉ Δ.FF Fr pr j → I.T.par z ∈ Δ.FF Fr pr j →
    I.T.up (Δ.Fo Fr pr j) (I.T.par z) ⊆ Δ.H pr := by
  intro j z hz hpz
  by_cases ho : I.T.par z = Δ.Fo Fr pr j
  · rw [ho, up_self]; exact Finset.empty_subset _
  have hpj := Δ.mem_of_mem_FF Fr pr j hpz ho
  have hpr : I.T.par z ≠ I.T.root := fun h => Δ.root_not_mem Fr pr j (h ▸ hpj)
  have hzr : z ≠ I.T.root := by
    rintro rfl; rw [I.T.par_root] at hpr; exact hpr rfl
  have hzH : z ∈ Δ.H pr := by
    by_contra hzH
    have hrel := notH_rel Fr pr Δ hzr hzH (Δ.cfrag_subset_Vo Fr pr j hpj)
    exact hz (Finset.mem_insert_of_mem (Δ.cfrag_closed Fr pr j hpj (Or.inr hrel)))
  have hpH := H_up_pf pr Δ z hzH hpr
  intro y hy
  rw [mem_up] at hy
  exact mem_of_upClosed (H_up_pf pr Δ) hpH hy.2.1 hy.1

/-- **`hHroot`** (the extra hypothesis of the corrected Lemma 8.11) holds in the model: if the root of a
fragment `i` is a non-root vertex of another fragment, the top edges of `i` are in `H`. -/
theorem hHroot_model : ∀ i j : Δ.FIdx Fr pr, i ≠ j → Δ.Fo Fr pr i ∈ (Δ.FF Fr pr j).erase (Δ.Fo Fr pr j) →
    ∀ x ∈ Δ.FF Fr pr i, x ≠ Δ.Fo Fr pr i → I.T.par x = Δ.Fo Fr pr i → x ∈ Δ.H pr := by
  intro i j _ hoj x hx hxo hpx
  have hxi := Δ.mem_of_mem_FF Fr pr i hx hxo
  have hoV : Δ.Fo Fr pr i ∈ Δ.Vo Fr pr := Δ.cfrag_subset_Vo Fr pr j (Δ.FF_erase_subset Fr pr j hoj)
  by_contra hxH
  have hxr : x ≠ I.T.root := fun h => Δ.root_not_mem Fr pr i (h ▸ hxi)
  have hrel := notH_rel Fr pr Δ hxr hxH (hpx ▸ hoV)
  have := Δ.cfrag_closed Fr pr i hxi (Or.inl hrel)
  rw [hpx] at this
  exact Δ.Fo_not_mem Fr pr i this

/-- Ancestors of a fragment vertex up to the root stay in the fragment. -/
lemma FF_anc (j : Δ.FIdx Fr pr) : ∀ w ∈ Δ.FF Fr pr j, ∀ y, I.T.IsAnc y w →
    I.T.IsAnc (Δ.Fo Fr pr j) y → y ∈ Δ.FF Fr pr j := by
  obtain ⟨-, ho, hpar, -⟩ := frag_shape_pf Fr pr Δ
  intro w hw y ⟨k, hk⟩ hoy
  induction k generalizing w with
  | zero => simp only [Function.iterate_zero, id_eq] at hk; exact hk ▸ hw
  | succ k ih =>
    by_cases hwo : w = Δ.Fo Fr pr j
    · have hyo : I.T.IsAnc y (Δ.Fo Fr pr j) := ⟨k + 1, hwo ▸ hk⟩
      rw [isAnc_antisymm hyo hoy]; exact ho j
    · exact ih (I.T.par w) (hpar j w hw hwo) (isAnc_par_of_succ hk)

/-- **(hH3)** every fragment vertex is within `U`-distance `r` of a fragment vertex whose path to the root
lies in `H`. -/
theorem H_hH3_pf : ∀ j, ∀ v ∈ Δ.FF Fr pr j, ∃ a ∈ Δ.FF Fr pr j, I.T.up (Δ.Fo Fr pr j) a ⊆ Δ.H pr ∧
    pr.σ * (I.T.dist (Cm.Udisc pr.σ) v a : ℝ) ≤ Co.r := by
  intro j v hv
  set o := Δ.Fo Fr pr j with hodef
  set H' := insert o (Δ.H pr) with hH'
  obtain ⟨a, hadef⟩ : ∃ a, a = I.T.att H' v := ⟨_, rfl⟩
  have hav : I.T.IsAnc a v := hadef ▸ att_isAnc _ _
  have hamem : a ∈ H' ∨ a = I.T.root := hadef ▸ att_mem _ _
  have hov : I.T.IsAnc o v := (frag_shape_pf Fr pr Δ).2.2.2 j v hv
  have hpath : ∀ y ∈ I.T.up a v, y ∉ H' := fun y hy => not_mem_of_mem_up_att (hadef ▸ hy)
  have hoa : I.T.IsAnc o a := by
    rcases isAnc_total hov hav with h | h
    · exact h
    · by_contra hne
      have hor : o ≠ I.T.root := by
        intro e; apply hne; rw [e]; exact isAnc_root a
      exact hpath o (mem_up.mpr ⟨hor, hov, hne⟩) (Finset.mem_insert_self _ _)
  refine ⟨a, FF_anc Fr pr Δ j v hv a hav hoa, ?_, ?_⟩
  · intro y hy
    obtain ⟨hyr, hya, -⟩ := mem_up.mp hy
    rcases hamem with h | h
    · rcases Finset.mem_insert.mp h with h | h
      · rw [h, up_self] at hy; exact absurd hy (Finset.notMem_empty _)
      · exact mem_of_upClosed (H_up_pf pr Δ) h hya hyr
    · rw [h] at hya; exact absurd (eq_root_of_isAnc_root hya) hyr
  · have hset : ∀ y, ((y ∈ I.T.anc v ∧ y ∉ I.T.anc a) ∨ (y ∈ I.T.anc a ∧ y ∉ I.T.anc v)) ↔
        y ∈ I.T.up a v := by
      intro y
      rw [mem_anc, mem_anc, mem_up]
      constructor
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨h1, h2, fun h => h3 ⟨h1, h⟩⟩
        · exact absurd ⟨h1, isAnc_trans h2 hav⟩ h3
      · rintro ⟨h1, h2, h3⟩
        exact Or.inl ⟨⟨h1, h2⟩, fun h => h3 h.2⟩
    have hdist : (I.T.dist (Cm.Udisc pr.σ) v a : ℝ) = ∑ y ∈ I.T.up a v, (Cm.Udisc pr.σ y : ℝ) := by
      unfold RTree.dist
      rw [Nat.cast_sum]
      refine Finset.sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl
      exact (@Finset.mem_symmDiff _ (fun a b => Classical.propDecidable (a = b)) _ _ _).trans (hset y)
    rw [hdist, Finset.mul_sum]
    have hfl : ∀ y ∈ I.T.up a v, pr.σ * (Cm.Udisc pr.σ y : ℝ) ≤ Cm.ws y := by
      intro y hy
      have hσ : 0 ≤ pr.σ ∨ pr.σ < 0 := le_or_gt 0 pr.σ
      have h0 := (ws_bounds Cm y (mem_up.mp hy).1).1
      unfold Cmp.Udisc
      rcases hσ with hσ | hσ
      · rcases hσ.lt_or_eq with hσ | hσ
        · have := Nat.floor_le (div_nonneg h0 hσ.le)
          calc pr.σ * (⌊Cm.ws y / pr.σ⌋₊ : ℝ) ≤ pr.σ * (Cm.ws y / pr.σ) :=
                mul_le_mul_of_nonneg_left this hσ.le
            _ = Cm.ws y := by field_simp
        · rw [← hσ]; simpa using h0
      · have : Cm.ws y / pr.σ ≤ 0 := div_nonpos_of_nonneg_of_nonpos h0 hσ.le
        rw [Nat.floor_eq_zero.mpr (by linarith)]; simpa using h0
    have hsub : I.T.up a v ⊆ I.T.up (Co.att v) v := by
      intro y hy
      have hyH : y ∉ Co.hullV := fun h => hpath y hy (Finset.mem_insert_of_mem (hullV_sub_H pr Δ h))
      obtain ⟨hyr, hyv, -⟩ := mem_up.mp hy
      refine mem_up.mpr ⟨hyr, hyv, fun h => ?_⟩
      rcases att_mem (T := I.T) Co.hullV v with h' | h'
      · exact hyH (fr_hullV_anc h' h hyr)
      · rw [Core.att, h'] at h; exact hyr (eq_root_of_isAnc_root h)
    calc ∑ y ∈ I.T.up a v, pr.σ * (Cm.Udisc pr.σ y : ℝ) ≤ ∑ y ∈ I.T.up a v, Cm.ws y :=
          Finset.sum_le_sum hfl
      _ ≤ ∑ y ∈ I.T.up (Co.att v) v, Cm.ws y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun y hy _ =>
            (ws_bounds Cm y (mem_up.mp hy).1).1
      _ ≤ Co.r := height_le_pf Cm v

/-- Characterisation of the edges outside `H`. -/
lemma notH_iff {x : Fin n} (hx : x ∈ I.nr) :
    x ∉ Δ.H pr ↔ (Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∉ Δ.Zg' pr ∧ Δ.Contracted pr (Δ.cell x)) := by
  have hxr : x ≠ I.T.root := Finset.ne_of_mem_erase hx
  constructor
  · intro hxH
    refine ⟨⟨hxr, notH_hullV pr Δ hxH⟩, fun h => hxH (Zc_sub_H pr Δ h), fun h => hxH (Zg'_sub_H pr Δ h),
      ?_⟩
    by_contra hc
    exact hxH (Zreg_sub_H pr Δ (Finset.mem_filter.mpr
      ⟨hx, x, hc, self_mem_up_att hxr (notH_hullV pr Δ hxH)⟩))
  · rintro ⟨⟨-, hxh⟩, hzc, hzg, hc⟩ hxH
    simp only [CellDec.H, Finset.mem_union] at hxH
    rcases hxH with ((h | h) | h) | h
    · exact hxh h
    · exact hzc h
    · exact hzg h
    · obtain ⟨-, v, hv, hxv⟩ := Finset.mem_filter.mp h
      have hxv' : I.T.IsAnc x v := (mem_up.mp hxv).2.1
      have hne : Δ.cellOf v ≠ Δ.cellOf x := by
        intro e
        apply hv
        have : Δ.cell v = Δ.cell x := Subtype.ext e
        rw [this]; exact hc
      exact hzc (mem_Zc_of_cell_ne Δ hxr hxh hxv' hne)

/-- **(hH0)** `w_{T*}(T \ H) = Σ_{contracted} (R_P − G_P)`. -/
theorem H_weight_pf : ∑ x ∈ I.nr \ Δ.H pr, Cm.ws x =
    ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), (Δ.RP Cm P - Δ.GPcon pr Cm P) := by
  have hRG : ∀ P, Δ.RP Cm P - Δ.GPcon pr Cm P = ∑ x ∈ I.nr,
      if (Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∉ Δ.Zg' pr) ∧ Δ.cell x = P then Cm.ws x else 0 := by
    intro P
    unfold CellDec.RP CellDec.GPcon
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : Co.Hanging x <;> by_cases h2 : x ∈ Δ.Zc <;> by_cases h3 : x ∈ Δ.Zg' pr <;>
      by_cases h4 : Δ.cell x = P <;> simp [h1, h2, h3, h4]
  simp_rw [hRG]
  rw [Finset.sum_comm]
  rw [Finset.sdiff_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hiff := notH_iff pr Δ hx
  by_cases hc : Δ.Contracted pr (Δ.cell x)
  · rw [Finset.sum_eq_single_of_mem (Δ.cell x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      (fun P _ hP => if_neg (by rintro ⟨-, hP'⟩; exact hP hP'.symm))]
    by_cases hA : Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∉ Δ.Zg' pr
    · rw [if_pos (show (Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∉ Δ.Zg' pr) ∧ Δ.cell x = Δ.cell x from ⟨hA, rfl⟩),
        if_pos (show x ∉ Δ.H pr from hiff.mpr ⟨hA.1, hA.2.1, hA.2.2, hc⟩)]
    · rw [if_neg (show ¬ ((Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∉ Δ.Zg' pr) ∧ Δ.cell x = Δ.cell x) from
          fun h => hA h.1),
        if_neg (show ¬ (x ∉ Δ.H pr) from fun h => hA ⟨(hiff.mp h).1, (hiff.mp h).2.1, (hiff.mp h).2.2.1⟩)]
  · rw [Finset.sum_eq_zero (fun P hP => if_neg (by
        rintro ⟨-, hP'⟩; exact hc (hP' ▸ (Finset.mem_filter.mp hP).2))),
      if_neg (show ¬ (x ∉ Δ.H pr) from fun h => hc (hiff.mp h).2.2.2)]

end Contracted

/-! ## 4. Lemma 8.11 per decomposition, from the corrected shared-root Lemma 8.11 -/

section Contracted2
variable (Cm : Cmp I Co) (Fr : Frags I Co) (pr : Par)

/-- **Lemma 8.11, per decomposition** (the statement of `Skeleton.lemma_8_11_det`), proved from
`lemma_8_11_shared_pf` (with `hHroot_model`) instead of the false `Skeleton.lemma_8_11_shared`. -/
theorem lemma_8_11_det_fixed (Δ : CellDec Co) (hσ : 0 < pr.σ) (hlam : 1 ≤ pr.lam)
    (t : Δ.FIdx Fr pr → Fin n → ℝ)
    (ht : ∀ j, MTSP811.AdmissibleR I.T I.d (Δ.FF Fr pr j) (Δ.Fo Fr pr j) pr.lam Co.r (t j))
    (hopt : ∀ j t', MTSP811.AdmissibleR I.T I.d (Δ.FF Fr pr j) (Δ.Fo Fr pr j) pr.lam Co.r t' →
      ∑ x ∈ Finset.univ.erase I.T.root, t' x ≤ ∑ x ∈ Finset.univ.erase I.T.root, t j x) :
    ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), (Δ.RP Cm P - Δ.GPcon pr Cm P) -
        8 * (I.M - Cm.wTot) - I.M / pr.lam - 9 * n * pr.σ ≤
      ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), (Δ.AP Fr pr t P - 2 * Δ.tauP Fr pr t P) := by
  obtain ⟨hF, ho, hFpar, hFo⟩ := frag_shape_pf Fr pr Δ
  obtain ⟨hUw, hUd⟩ := U_dominated Cm pr hσ
  have h := lemma_8_11_shared_pf I.T I.d I.symm pr.σ hσ (Cm.Udisc pr.σ) hUw hUd (Δ.FF Fr pr)
    (Δ.Fo Fr pr) hF ho hFpar hFo (Δ.H pr) (H_up_pf pr Δ) (H_hH1_pf Fr pr Δ) (H_hH2_pf Fr pr Δ)
    (hHroot_model Fr pr Δ) pr.lam Co.r hlam (H_hH3_pf Cm Fr pr Δ) t ht hopt
  have hW : ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), (Δ.RP Cm P - Δ.GPcon pr Cm P) ≤
      ∑ x ∈ (Finset.univ.erase I.T.root) \ Δ.H pr, I.d x (I.T.par x) := by
    rw [← H_weight_pf Cm pr Δ]
    exact Finset.sum_le_sum fun x hx =>
      ws_le_wT Cm x (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hx).1)
  have hD := D_U_le Cm pr hσ
  have hA := A_H_le_pf Fr pr Δ hσ t ht
  have hA0 : 0 ≤ ∑ j, ∑ x ∈ Δ.H pr, pr.σ * (MTSP811.discretize pr.σ (t j) x : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg hσ.le (Nat.cast_nonneg _)
  have hlam0 : 0 < pr.lam := by linarith
  have hAl : (∑ j, ∑ x ∈ Δ.H pr, pr.σ * (MTSP811.discretize pr.σ (t j) x : ℝ)) / pr.lam ≤ I.M / pr.lam :=
    div_le_div_of_nonneg_right hA hlam0.le
  have hsA := sum_AP_pf Fr pr Δ t
  have hsT := tau_split_pf Fr pr Δ hσ t
  have hn1 : ((n - 1 : ℕ) : ℝ) * pr.σ ≤ n * pr.σ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hσ.le
  have e : ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), (Δ.AP Fr pr t P - 2 * Δ.tauP Fr pr t P) =
      ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.AP Fr pr t P -
        2 * ∑ P ∈ Finset.univ.filter (fun P => Δ.Contracted pr P), Δ.tauP Fr pr t P := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [e, hsA]
  simp only [Inst.nr] at hD
  simp only [CellDec.tauAll] at hsT
  nlinarith

end Contracted2

end MTSPS8

end MTSPR_S8_F_Frag

section MTSPR_S8_E_L88

/-!
# S8, agent E: Lemma 8.8 in the model

`lemma_8_8_model_pf` (same statement as `Skeleton.lemma_8_8_model`): for an undamaged regular cell `P`,
`K_P ≥ w(P) − w(B ∩ P) − 12 r + R_P − G_P`, by instantiating `MTSPRC.lemma_8_8`:

* spine: the interval `W = C.path p₁ p₂` (nodes `0..L`), `a = pathA C`, `b = pathA C*` (`C*` = `Cb`, the
  core graph with the `C*`-weights);
* hanging forest: the surviving edges `Surv P` (nodes `L+1..L+|Surv P|`, ordered by `T`-depth); the parent
  of the node of `y` is the node of `par y` if it survives, otherwise the spine node of the clamped image
  `proj (q (att y))` of the attachment point;
* `ev v` = node of `v` if `v` survives, else the spine node of `proj (q (att v))`;
* guard segments: `g₁` = last spine index within `6r` of `p₁`, `g₂` = first spine index within `6r` of `p₂`.
-/

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSP814 MTSP814.RTree

variable {n : ℕ} {I : Inst n} {Co : Core I}

namespace E88

/-! ## Depth-ordered indexing of the surviving edges -/

/-- Sorting key: `T`-depth first. -/
noncomputable def key (I : Inst n) (y : Fin n) : ℕ := y.val + (I.T.anc y).card * n

lemma anc_eq_insert {y : Fin n} (hy : y ≠ I.T.root) :
    I.T.anc y = insert y (I.T.anc (I.T.par y)) := by
  ext x
  rw [Finset.mem_insert, mem_anc, mem_anc]
  constructor
  · rintro ⟨hx, h⟩
    rcases isAnc_cases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ⟨hx, h⟩
  · rintro (rfl | ⟨hx, h⟩)
    · exact ⟨hy, isAnc_refl _⟩
    · exact ⟨hx, isAnc_of_par h⟩

lemma not_mem_anc_par {y : Fin n} (hy : y ≠ I.T.root) : y ∉ I.T.anc (I.T.par y) := by
  rw [mem_anc]; rintro ⟨-, h⟩; exact hy (eq_root_of_isAnc_par h)

lemma card_anc_par {y : Fin n} (hy : y ≠ I.T.root) :
    (I.T.anc y).card = (I.T.anc (I.T.par y)).card + 1 := by
  rw [anc_eq_insert hy, Finset.card_insert_of_notMem (not_mem_anc_par hy)]

lemma key_par_lt {y : Fin n} (hy : y ≠ I.T.root) : key I (I.T.par y) < key I y := by
  unfold key
  rw [card_anc_par hy, Nat.succ_mul]
  have := (I.T.par y).isLt
  omega

lemma key_inj {y z : Fin n} (h : key I y = key I z) : y = z := by
  have h1 : key I y % n = y.val := by
    unfold key; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.isLt]
  have h2 : key I z % n = z.val := by
    unfold key; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt z.isLt]
  exact Fin.ext (by rw [← h1, ← h2, h])

section Defs
variable (Cm : Cmp I Co) (pr : Par) (Δ : CellDec Co) (P : Δ.Idx) (p₁ p₂ : Fin Co.m)

/-- Rank of `y` among the surviving edges. -/
noncomputable def rk (y : Fin n) : ℕ := ((Δ.Surv pr P).filter (fun z => key I z < key I y)).card

/-- Number of surviving edges. -/
noncomputable def kS : ℕ := (Δ.Surv pr P).card

/-- Spine length. -/
noncomputable def LL (Co : Core I) (p₁ p₂ : Fin Co.m) : ℕ := (Co.C.path p₁ p₂).length

/-- `N`: the local tree lives on `Fin (N + 1)`. -/
noncomputable def NN : ℕ := LL Co p₁ p₂ + kS pr Δ P

/-- Node of a surviving edge. -/
noncomputable def nd (y : Fin n) : Fin (NN pr Δ P p₁ p₂ + 1) :=
  ⟨min (LL Co p₁ p₂ + 1 + rk pr Δ P y) (NN pr Δ P p₁ p₂), Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Spine node `i`. -/
noncomputable def sn (i : ℕ) : Fin (NN pr Δ P p₁ p₂ + 1) :=
  ⟨min i (NN pr Δ P p₁ p₂), Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Spine index of the clamped image of `x`. -/
noncomputable def sig (x : Fin n) : ℕ :=
  if h : ∃ i, i ≤ LL Co p₁ p₂ ∧ (Co.C.path p₁ p₂).getVert i = MTSPGL.proj Co.C Δ.nodes P (Co.q x)
  then h.choose else 0

/-- Spine index of `q v`. -/
noncomputable def posA (Co : Core I) (p₁ p₂ : Fin Co.m) (v : Fin n) : ℕ :=
  if h : ∃ i, i ≤ LL Co p₁ p₂ ∧ (Co.C.path p₁ p₂).getVert i = Co.q v then h.choose else 0

/-- Decoding a hanging node. -/
noncomputable def dec (z : Fin (NN pr Δ P p₁ p₂ + 1)) : Fin n :=
  if h : ∃ y ∈ Δ.Surv pr P, nd pr Δ P p₁ p₂ y = z then h.choose else I.T.root

/-- The parent array of the local tree. -/
noncomputable def parA (z : Fin (NN pr Δ P p₁ p₂ + 1)) : Fin (NN pr Δ P p₁ p₂ + 1) :=
  if z.val = 0 then 0
  else if h : z.val ≤ LL Co p₁ p₂ then ⟨z.val - 1, by omega⟩
  else if I.T.par (dec pr Δ P p₁ p₂ z) ∈ Δ.Surv pr P then nd pr Δ P p₁ p₂ (I.T.par (dec pr Δ P p₁ p₂ z))
  else sn pr Δ P p₁ p₂ (sig Δ P p₁ p₂ (Co.att (dec pr Δ P p₁ p₂ z)))

/-- Hanging weights. -/
noncomputable def hwA (z : Fin (NN pr Δ P p₁ p₂ + 1)) : ℝ :=
  if LL Co p₁ p₂ < z.val then Cm.ws (dec pr Δ P p₁ p₂ z) else 0

/-- Placement of the points. -/
noncomputable def evA (v : Fin n) : Fin (NN pr Δ P p₁ p₂ + 1) :=
  if v ∈ Δ.Surv pr P then nd pr Δ P p₁ p₂ v else sn pr Δ P p₁ p₂ (sig Δ P p₁ p₂ (Co.att v))

end Defs

section Index
variable (pr : Par) (Δ : CellDec Co) (P : Δ.Idx) (p₁ p₂ : Fin Co.m)

lemma Surv_ne_root {y : Fin n} (hy : y ∈ Δ.Surv pr P) : y ≠ I.T.root :=
  ((mem_Surv Δ pr P).mp hy).1

lemma rk_lt_of_key {y y' : Fin n} (hy' : y' ∈ Δ.Surv pr P) (h : key I y' < key I y) :
    rk pr Δ P y' < rk pr Δ P y := by
  unfold rk
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨y', ?_, ?_⟩)
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans h⟩
  · exact Finset.mem_filter.mpr ⟨hy', h⟩
  · rw [Finset.mem_filter]; exact fun h' => lt_irrefl _ h'.2

lemma rk_lt_kS {y : Fin n} (hy : y ∈ Δ.Surv pr P) : rk pr Δ P y < kS pr Δ P := by
  unfold rk kS
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨y, hy, ?_⟩)
  rw [Finset.mem_filter]; exact fun h' => lt_irrefl _ h'.2

lemma rk_inj {y z : Fin n} (hy : y ∈ Δ.Surv pr P) (hz : z ∈ Δ.Surv pr P)
    (h : rk pr Δ P y = rk pr Δ P z) : y = z := by
  rcases lt_trichotomy (key I y) (key I z) with h' | h' | h'
  · exact absurd h (rk_lt_of_key pr Δ P hy h').ne
  · exact key_inj h'
  · exact absurd h.symm (rk_lt_of_key pr Δ P hz h').ne

lemma NN_eq : NN pr Δ P p₁ p₂ = LL Co p₁ p₂ + kS pr Δ P := rfl

lemma nd_val {y : Fin n} (hy : y ∈ Δ.Surv pr P) :
    (nd pr Δ P p₁ p₂ y).val = LL Co p₁ p₂ + 1 + rk pr Δ P y := by
  have := rk_lt_kS pr Δ P hy
  have := NN_eq pr Δ P p₁ p₂
  show min (LL Co p₁ p₂ + 1 + rk pr Δ P y) (NN pr Δ P p₁ p₂) = _
  omega

lemma nd_inj {y z : Fin n} (hy : y ∈ Δ.Surv pr P) (hz : z ∈ Δ.Surv pr P)
    (h : nd pr Δ P p₁ p₂ y = nd pr Δ P p₁ p₂ z) : y = z := by
  have h' := congrArg Fin.val h
  rw [nd_val pr Δ P p₁ p₂ hy, nd_val pr Δ P p₁ p₂ hz] at h'
  exact rk_inj pr Δ P hy hz (by omega)

lemma sn_val {i : ℕ} (hi : i ≤ LL Co p₁ p₂) : (sn pr Δ P p₁ p₂ i).val = i := by
  have := NN_eq pr Δ P p₁ p₂
  show min i (NN pr Δ P p₁ p₂) = i
  omega

lemma sn_le (i : ℕ) : (sn pr Δ P p₁ p₂ i).val ≤ i := by
  show min i (NN pr Δ P p₁ p₂) ≤ i
  omega

lemma sig_spec (hne : (Δ.nodes P).Nonempty)
    (hI : Δ.nodes P = (Co.C.path p₁ p₂).support.toFinset) (x : Fin n) :
    sig Δ P p₁ p₂ x ≤ LL Co p₁ p₂ ∧
      (Co.C.path p₁ p₂).getVert (sig Δ P p₁ p₂ x) = MTSPGL.proj Co.C Δ.nodes P (Co.q x) := by
  have hm := MTSPGL.proj_mem Co.C Δ.nodes hne (Co.q x)
  rw [hI, List.mem_toFinset] at hm
  have h : ∃ i, i ≤ LL Co p₁ p₂ ∧ (Co.C.path p₁ p₂).getVert i = MTSPGL.proj Co.C Δ.nodes P (Co.q x) :=
    MTSPRC.exists_pos Co.C p₁ p₂ hm
  unfold sig; rw [dif_pos h]; exact h.choose_spec

lemma sig_le (x : Fin n) : sig Δ P p₁ p₂ x ≤ LL Co p₁ p₂ := by
  unfold sig; split_ifs with h
  · exact h.choose_spec.1
  · exact Nat.zero_le _

lemma posA_spec (hI : Δ.nodes P = (Co.C.path p₁ p₂).support.toFinset) {v : Fin n}
    (hv : Δ.cell v = P) :
    posA Co p₁ p₂ v ≤ LL Co p₁ p₂ ∧ (Co.C.path p₁ p₂).getVert (posA Co p₁ p₂ v) = Co.q v := by
  have hm : Co.q v ∈ (Co.C.path p₁ p₂).support := by
    have := Δ.hcell' v; rw [hv, hI, List.mem_toFinset] at this; exact this
  have h : ∃ i, i ≤ LL Co p₁ p₂ ∧ (Co.C.path p₁ p₂).getVert i = Co.q v :=
    MTSPRC.exists_pos Co.C p₁ p₂ hm
  unfold posA; rw [dif_pos h]; exact h.choose_spec

lemma exists_nd {z : Fin (NN pr Δ P p₁ p₂ + 1)} (hz : LL Co p₁ p₂ < z.val) :
    ∃ y ∈ Δ.Surv pr P, nd pr Δ P p₁ p₂ y = z := by
  have himg : (Δ.Surv pr P).image (rk pr Δ P) = Finset.range (kS pr Δ P) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (rk_lt_kS pr Δ P hy)
    · rw [Finset.card_range, Finset.card_image_of_injOn (fun y hy z hz h => rk_inj pr Δ P hy hz h)]
      rfl
  have hzl := z.isLt
  have := NN_eq pr Δ P p₁ p₂
  have : z.val - LL Co p₁ p₂ - 1 ∈ Finset.range (kS pr Δ P) := Finset.mem_range.mpr (by omega)
  rw [← himg] at this
  obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp this
  refine ⟨y, hy, Fin.ext ?_⟩
  rw [nd_val pr Δ P p₁ p₂ hy]
  omega

lemma dec_nd {y : Fin n} (hy : y ∈ Δ.Surv pr P) : dec pr Δ P p₁ p₂ (nd pr Δ P p₁ p₂ y) = y := by
  have h : ∃ y' ∈ Δ.Surv pr P, nd pr Δ P p₁ p₂ y' = nd pr Δ P p₁ p₂ y := ⟨y, hy, rfl⟩
  unfold dec; rw [dif_pos h]
  exact nd_inj pr Δ P p₁ p₂ h.choose_spec.1 hy h.choose_spec.2

lemma dec_spec {z : Fin (NN pr Δ P p₁ p₂ + 1)} (hz : LL Co p₁ p₂ < z.val) :
    dec pr Δ P p₁ p₂ z ∈ Δ.Surv pr P ∧ nd pr Δ P p₁ p₂ (dec pr Δ P p₁ p₂ z) = z := by
  obtain ⟨y, hy, rfl⟩ := exists_nd pr Δ P p₁ p₂ hz
  rw [dec_nd pr Δ P p₁ p₂ hy]; exact ⟨hy, rfl⟩

lemma nd_gt {y : Fin n} (hy : y ∈ Δ.Surv pr P) : LL Co p₁ p₂ < (nd pr Δ P p₁ p₂ y).val := by
  rw [nd_val pr Δ P p₁ p₂ hy]; omega

lemma nd_lt_nd {y y' : Fin n} (hy' : y' ∈ Δ.Surv pr P) (hy : y ∈ Δ.Surv pr P)
    (h : key I y' < key I y) : nd pr Δ P p₁ p₂ y' < nd pr Δ P p₁ p₂ y := by
  rw [Fin.lt_def, nd_val pr Δ P p₁ p₂ hy, nd_val pr Δ P p₁ p₂ hy']
  have := rk_lt_of_key pr Δ P hy' h
  omega

lemma parA_nd {y : Fin n} (hy : y ∈ Δ.Surv pr P) :
    parA pr Δ P p₁ p₂ (nd pr Δ P p₁ p₂ y) =
      if I.T.par y ∈ Δ.Surv pr P then nd pr Δ P p₁ p₂ (I.T.par y)
      else sn pr Δ P p₁ p₂ (sig Δ P p₁ p₂ (Co.att y)) := by
  have h := nd_gt pr Δ P p₁ p₂ hy
  unfold parA
  rw [if_neg (by omega), dif_neg (by omega), dec_nd pr Δ P p₁ p₂ hy]

lemma hparA : ∀ x, x ≠ 0 → parA pr Δ P p₁ p₂ x < x := by
  intro x hx
  have hx0 : x.val ≠ 0 := fun h => hx (Fin.ext h)
  by_cases hL : x.val ≤ LL Co p₁ p₂
  · unfold parA
    rw [if_neg hx0, dif_pos hL, Fin.lt_def]
    simp only
    omega
  · push Not at hL
    obtain ⟨hy, hnd⟩ := dec_spec pr Δ P p₁ p₂ hL
    set y := dec pr Δ P p₁ p₂ x
    rw [← hnd, parA_nd pr Δ P p₁ p₂ hy]
    split_ifs with hp
    · exact nd_lt_nd pr Δ P p₁ p₂ hp hy (key_par_lt (Surv_ne_root pr Δ P hy))
    · rw [Fin.lt_def]
      have := sn_le pr Δ P p₁ p₂ (sig Δ P p₁ p₂ (Co.att y))
      have := sig_le Δ P p₁ p₂ (Co.att y)
      have := nd_gt pr Δ P p₁ p₂ hy
      omega

lemma hspineA : ∀ z : Fin (NN pr Δ P p₁ p₂ + 1), z ≠ 0 → z.val ≤ LL Co p₁ p₂ →
    (parA pr Δ P p₁ p₂ z).val + 1 = z.val := by
  intro z hz hL
  have hz0 : z.val ≠ 0 := fun h => hz (Fin.ext h)
  unfold parA
  rw [if_neg hz0, dif_pos hL]
  simp only
  omega

end Index

/-! ## Attachment points along hanging edges -/

lemma att_par {y : Fin n} (hy : y ≠ I.T.root) (hyH : y ∉ Co.hullV) :
    Co.att y = Co.att (I.T.par y) := by
  unfold Core.att
  set r := I.T.att Co.hullV (I.T.par y)
  have hr : I.T.IsAnc r y := isAnc_of_par (att_isAnc _ _)
  have hyr : y ≠ r := by
    intro e
    rcases att_mem (T := I.T) Co.hullV (I.T.par y) with h | h
    · exact hyH (e ▸ h)
    · exact hy (e.trans h)
  refine att_unique hr (att_mem _ _) ?_
  intro z hz
  rw [mem_up] at hz
  rcases isAnc_cases hz.2.1 with rfl | h
  · exact hyH
  · exact not_mem_of_mem_up_att (mem_up.mpr ⟨hz.1, h, hz.2.2⟩)

/-! ## The hanging forest: feet, hanging sets, weights -/

section Tree
variable (Cm : Cmp I Co) (pr : Par) (Δ : CellDec Co) (P : Δ.Idx) (p₁ p₂ : Fin Co.m)

lemma SA_insert {y : Fin n} (hy : y ∈ Δ.Surv pr P) :
    Δ.SA pr P y = insert y (Δ.SA pr P (I.T.par y)) := by
  ext z
  rw [Finset.mem_insert, mem_SA, mem_SA, anc_eq_insert (Surv_ne_root pr Δ P hy), Finset.mem_insert]
  constructor
  · rintro ⟨rfl | h, hz⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h, hz⟩
  · rintro (rfl | ⟨h, hz⟩)
    · exact ⟨Or.inl rfl, hy⟩
    · exact ⟨Or.inr h, hz⟩

lemma SA_par_empty {y : Fin n} (hy : y ∈ Δ.Surv pr P) (hp : I.T.par y ∉ Δ.Surv pr P) :
    Δ.SA pr P (I.T.par y) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
  rw [mem_SA, mem_anc] at hz
  exact hp (Surv_convex Δ pr P hy hz.2 (isAnc_par y) hz.1.2)

lemma SA_sub_Surv (v : Fin n) : Δ.SA pr P v ⊆ Δ.Surv pr P := fun _ h => ((mem_SA Δ pr P).mp h).2

lemma hang_step {x : Fin (NN pr Δ P p₁ p₂ + 1)} (hx0 : x ≠ 0) (hL : LL Co p₁ p₂ < x.val) :
    MTSPRC.hang (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂) x =
      insert x (MTSPRC.hang (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂)
        (parA pr Δ P p₁ p₂ x)) := by
  unfold MTSPRC.hang
  rw [MTSPCC.anc_of_ne _ _ hx0, List.toFinset_cons, Finset.filter_insert, if_pos hL]

lemma nd_ne_zero {y : Fin n} (hy : y ∈ Δ.Surv pr P) : nd pr Δ P p₁ p₂ y ≠ 0 := by
  intro h
  have := nd_gt pr Δ P p₁ p₂ hy
  rw [h, Fin.val_zero] at this
  omega

lemma sn_le_L (i : ℕ) (hi : i ≤ LL Co p₁ p₂) : (sn pr Δ P p₁ p₂ i).val ≤ LL Co p₁ p₂ :=
  (sn_le pr Δ P p₁ p₂ i).trans hi

lemma foot_nd_aux : ∀ k, ∀ y, y ∈ Δ.Surv pr P → (I.T.anc y).card = k →
    MTSPRC.foot (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂) (nd pr Δ P p₁ p₂ y) =
      sn pr Δ P p₁ p₂ (sig Δ P p₁ p₂ (Co.att y)) ∧
    MTSPRC.hang (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂) (nd pr Δ P p₁ p₂ y) =
      (Δ.SA pr P y).image (nd pr Δ P p₁ p₂) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro y hy hk
    have hyr := Surv_ne_root pr Δ P hy
    have hyH : y ∉ Co.hullV := ((mem_Surv Δ pr P).mp hy).2.1.2
    have hgt := nd_gt pr Δ P p₁ p₂ hy
    rw [MTSPRC.foot_of_lt _ _ _ hgt, hang_step pr Δ P p₁ p₂ (nd_ne_zero pr Δ P p₁ p₂ hy) hgt,
      parA_nd pr Δ P p₁ p₂ hy, SA_insert pr Δ P hy, Finset.image_insert]
    by_cases hp : I.T.par y ∈ Δ.Surv pr P
    · rw [if_pos hp]
      obtain ⟨h1, h2⟩ := ih _ (by rw [← hk, card_anc_par hyr]; omega) (I.T.par y) hp rfl
      rw [h1, h2, ← att_par hyr hyH]
      exact ⟨rfl, rfl⟩
    · rw [if_neg hp, SA_par_empty pr Δ P hy hp, Finset.image_empty,
        MTSPRC.hang_of_le _ _ _ (sn_le_L pr Δ P p₁ p₂ _ (sig_le Δ P p₁ p₂ _)),
        MTSPRC.foot_of_le _ _ _ (sn_le_L pr Δ P p₁ p₂ _ (sig_le Δ P p₁ p₂ _))]
      exact ⟨rfl, rfl⟩

lemma foot_ev (v : Fin n) :
    MTSPRC.foot (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂) (evA pr Δ P p₁ p₂ v) =
      sn pr Δ P p₁ p₂ (sig Δ P p₁ p₂ (Co.att v)) := by
  unfold evA
  split_ifs with h
  · exact (foot_nd_aux pr Δ P p₁ p₂ _ v h rfl).1
  · exact MTSPRC.foot_of_le _ _ _ (sn_le_L pr Δ P p₁ p₂ _ (sig_le Δ P p₁ p₂ _))

lemma hang_ev {v : Fin n} (hv : Δ.cell v = P) :
    MTSPRC.hang (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂) (evA pr Δ P p₁ p₂ v) =
      (Δ.SA pr P v).image (nd pr Δ P p₁ p₂) := by
  unfold evA
  split_ifs with h
  · exact (foot_nd_aux pr Δ P p₁ p₂ _ v h rfl).2
  · rw [MTSPRC.hang_of_le _ _ _ (sn_le_L pr Δ P p₁ p₂ _ (sig_le Δ P p₁ p₂ _)),
      SA_eq_empty_of_not_mem Δ pr P hv h, Finset.image_empty]

lemma hw_nd {y : Fin n} (hy : y ∈ Δ.Surv pr P) :
    hwA Cm pr Δ P p₁ p₂ (nd pr Δ P p₁ p₂ y) = Cm.ws y := by
  unfold hwA; rw [if_pos (nd_gt pr Δ P p₁ p₂ hy), dec_nd pr Δ P p₁ p₂ hy]

lemma sum_image_nd {A : Finset (Fin n)} (hA : A ⊆ Δ.Surv pr P) :
    ∑ z ∈ A.image (nd pr Δ P p₁ p₂), hwA Cm pr Δ P p₁ p₂ z = ∑ y ∈ A, Cm.ws y := by
  rw [Finset.sum_image (fun y hy z hz h => nd_inj pr Δ P p₁ p₂ (hA hy) (hA hz) h)]
  exact Finset.sum_congr rfl fun y hy => hw_nd Cm pr Δ P p₁ p₂ (hA hy)

lemma symmDiff_image_nd {A B : Finset (Fin n)} (hA : A ⊆ Δ.Surv pr P) (hB : B ⊆ Δ.Surv pr P) :
    symmDiff (A.image (nd pr Δ P p₁ p₂)) (B.image (nd pr Δ P p₁ p₂)) =
      (symmDiff A B).image (nd pr Δ P p₁ p₂) := by
  ext z
  simp only [Finset.mem_symmDiff, Finset.mem_image]
  constructor
  · rintro (⟨⟨y, hyA, rfl⟩, hn⟩ | ⟨⟨y, hyB, rfl⟩, hn⟩)
    · exact ⟨y, Or.inl ⟨hyA, fun hyB => hn ⟨y, hyB, rfl⟩⟩, rfl⟩
    · exact ⟨y, Or.inr ⟨hyB, fun hyA => hn ⟨y, hyA, rfl⟩⟩, rfl⟩
  · rintro ⟨y, (⟨hyA, hyB⟩ | ⟨hyB, hyA⟩), rfl⟩
    · refine Or.inl ⟨⟨y, hyA, rfl⟩, ?_⟩
      rintro ⟨y', hy'B, he⟩
      exact hyB (nd_inj pr Δ P p₁ p₂ (hB hy'B) (hA hyA) he ▸ hy'B)
    · refine Or.inr ⟨⟨y, hyB, rfl⟩, ?_⟩
      rintro ⟨y', hy'A, he⟩
      exact hyA (nd_inj pr Δ P p₁ p₂ (hA hy'A) (hB hyB) he ▸ hy'A)

lemma sum_hang_ev {u v : Fin n} (hu : Δ.cell u = P) (hv : Δ.cell v = P) :
    ∑ z ∈ symmDiff
        (MTSPRC.hang (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂) (evA pr Δ P p₁ p₂ u))
        (MTSPRC.hang (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂) (evA pr Δ P p₁ p₂ v)),
        hwA Cm pr Δ P p₁ p₂ z =
      ∑ y ∈ symmDiff (Δ.SA pr P u) (Δ.SA pr P v), Cm.ws y := by
  rw [hang_ev pr Δ P p₁ p₂ hu, hang_ev pr Δ P p₁ p₂ hv,
    symmDiff_image_nd pr Δ P p₁ p₂ (SA_sub_Surv pr Δ P u) (SA_sub_Surv pr Δ P v)]
  refine sum_image_nd Cm pr Δ P p₁ p₂ (fun y hy => ?_)
  rcases Finset.mem_symmDiff.mp hy with h | h
  · exact SA_sub_Surv pr Δ P u h.1
  · exact SA_sub_Surv pr Δ P v h.1

lemma depth_ev {v : Fin n} (hv : Δ.cell v = P) :
    MTSPRC.depth (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) (LL Co p₁ p₂) (hwA Cm pr Δ P p₁ p₂)
      (evA pr Δ P p₁ p₂ v) = ∑ y ∈ Δ.SA pr P v, Cm.ws y := by
  unfold MTSPRC.depth
  rw [hang_ev pr Δ P p₁ p₂ hv]
  exact sum_image_nd Cm pr Δ P p₁ p₂ (SA_sub_Surv pr Δ P v)

lemma sum_hanging :
    ∑ z ∈ Finset.univ.filter (fun z : Fin (NN pr Δ P p₁ p₂ + 1) => LL Co p₁ p₂ < z.val),
      hwA Cm pr Δ P p₁ p₂ z = ∑ y ∈ Δ.Surv pr P, Cm.ws y := by
  have : Finset.univ.filter (fun z : Fin (NN pr Δ P p₁ p₂ + 1) => LL Co p₁ p₂ < z.val) =
      (Δ.Surv pr P).image (nd pr Δ P p₁ p₂) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact exists_nd pr Δ P p₁ p₂ h
    · rintro ⟨y, hy, rfl⟩; exact nd_gt pr Δ P p₁ p₂ hy
  rw [this]
  exact sum_image_nd Cm pr Δ P p₁ p₂ (subset_refl _)

lemma hw_nonneg (z : Fin (NN pr Δ P p₁ p₂ + 1)) : 0 ≤ hwA Cm pr Δ P p₁ p₂ z := by
  unfold hwA
  split_ifs with h
  · exact ws_nonneg' Cm (Surv_ne_root pr Δ P (dec_spec pr Δ P p₁ p₂ h).1)
  · exact le_refl 0

end Tree

/-! ## The spine: `C*`-distances, clamping, guard segments -/

/-- The core tree with the `C*`-weights (same graph, same paths). -/
noncomputable def Cb (Cm : Cmp I Co) : WeightedTree (Fin Co.m) :=
  MTSPAL.reweight Co.C Cm.Cs.w (fun e he => Cm.Cs.w_nonneg e (by rw [Cm.hCsG]; exact he))

section Spine
variable (Cm : Cmp I Co) (pr : Par) (Δ : CellDec Co) (P : Δ.Idx) (p₁ p₂ : Fin Co.m)

lemma Cs_dist_eq (x y : Fin Co.m) : Cm.Cs.dist x y = (Cb Cm).dist x y := by
  rw [MTSPAL.dist_eq_Pk, MTSPAL.dist_eq_Pk]
  have : MTSPAL.Pk Cm.Cs x y = MTSPAL.Pk (Cb Cm) x y := by
    ext f
    rw [MTSPAL.mem_Pk, MTSPAL.mem_Pk]
    show f ∈ Cm.Cs.G.edgeSet ∧ ¬ (Cm.Cs.G.deleteEdges {f}).Reachable x y ↔
      f ∈ Co.C.G.edgeSet ∧ ¬ (Co.C.G.deleteEdges {f}).Reachable x y
    rw [Cm.hCsG]
  rw [this]; rfl

lemma Cb_dist_proj (hne : (Δ.nodes P).Nonempty) (x y : Fin Co.m) :
    (Cb Cm).dist (MTSPGL.proj Co.C Δ.nodes P x) (MTSPGL.proj Co.C Δ.nodes P y) ≤ (Cb Cm).dist x y := by
  rw [MTSPAL.dist_eq_Pk, MTSPAL.dist_eq_Pk]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun f hf _ =>
    (Cb Cm).w_nonneg f (mem_edgeFinset.mp (MTSPAL.Pk_subset _ _ _ hf)))
  intro f hf
  rw [MTSPAL.mem_Pk] at hf ⊢
  refine ⟨hf.1, ?_⟩
  have h1 : f ∈ (Co.C.path (MTSPGL.proj Co.C Δ.nodes P x) (MTSPGL.proj Co.C Δ.nodes P y)).edges :=
    (MTSPAL.WT.mem_path_edges Co.C _ _ f).mpr hf.2
  exact (MTSPAL.WT.mem_path_edges Co.C x y f).mp
    (MTSPGL.path_proj Co.C Δ.nodes Δ.hconn' hne x y h1).2

lemma hN : (Co.C.path p₁ p₂).length ≤ NN pr Δ P p₁ p₂ := Nat.le_add_right _ _

lemma Cb_dist_spine {i : ℕ} (hi : i ≤ LL Co p₁ p₂) :
    (Cb Cm).dist ((Co.C.path p₁ p₂).getVert i) p₁ =
      MTSPRC.ps (MTSPRC.pathA (Cb Cm) p₁ p₂ (NN pr Δ P p₁ p₂)) i :=
  (MTSPRC.interval_dists (Cb Cm) p₁ p₂ (hN pr Δ P p₁ p₂)).1 i hi

lemma abs_ps_le {i j : ℕ} (hi : i ≤ LL Co p₁ p₂) (hj : j ≤ LL Co p₁ p₂) :
    |MTSPRC.ps (MTSPRC.pathA (Cb Cm) p₁ p₂ (NN pr Δ P p₁ p₂)) i -
      MTSPRC.ps (MTSPRC.pathA (Cb Cm) p₁ p₂ (NN pr Δ P p₁ p₂)) j| ≤
      (Cb Cm).dist ((Co.C.path p₁ p₂).getVert i) ((Co.C.path p₁ p₂).getVert j) := by
  rw [← Cb_dist_spine Cm pr Δ P p₁ p₂ hi, ← Cb_dist_spine Cm pr Δ P p₁ p₂ hj]
  have t1 := wt_dist_triangle (Cb Cm) ((Co.C.path p₁ p₂).getVert i) ((Co.C.path p₁ p₂).getVert j) p₁
  have t2 := wt_dist_triangle (Cb Cm) ((Co.C.path p₁ p₂).getVert j) ((Co.C.path p₁ p₂).getVert i) p₁
  have hc := MTSPAL.WT.dist_comm (Cb Cm) ((Co.C.path p₁ p₂).getVert j) ((Co.C.path p₁ p₂).getVert i)
  rw [abs_le]; constructor <;> linarith

/-- Spine weights are the weights of the path edges. -/
lemma pathA_eq (K : WeightedTree (Fin Co.m)) (N : ℕ) (z : Fin (N + 1)) (h0 : 0 < z.val)
    (hz : z.val ≤ (K.path p₁ p₂).length) :
    MTSPRC.pathA K p₁ p₂ N z = K.w s((K.path p₁ p₂).getVert (z.val - 1), (K.path p₁ p₂).getVert z.val) := by
  unfold MTSPRC.pathA
  rw [dif_pos ⟨h0, by rw [MTSPRC.length_pathW]; exact hz⟩]
  simp only [MTSPRC.pathW, List.getElem_map]
  rw [Walk.darts_getElem_eq_getVert]
  simp only
  congr 3
  omega

lemma pathA_out (K : WeightedTree (Fin Co.m)) (N : ℕ) (z : Fin (N + 1))
    (h : ¬ (0 < z.val ∧ z.val ≤ (K.path p₁ p₂).length)) : MTSPRC.pathA K p₁ p₂ N z = 0 := by
  unfold MTSPRC.pathA
  rw [dif_neg (by rw [MTSPRC.length_pathW]; exact h)]

lemma hba (z : Fin (NN pr Δ P p₁ p₂ + 1)) :
    MTSPRC.pathA (Cb Cm) p₁ p₂ (NN pr Δ P p₁ p₂) z ≤ MTSPRC.pathA Co.C p₁ p₂ (NN pr Δ P p₁ p₂) z := by
  by_cases h : 0 < z.val ∧ z.val ≤ (Co.C.path p₁ p₂).length
  · rw [pathA_eq p₁ p₂ (Cb Cm) _ z h.1 h.2, pathA_eq p₁ p₂ Co.C _ z h.1 h.2]
    have hadj : Co.C.G.Adj ((Co.C.path p₁ p₂).getVert (z.val - 1)) ((Co.C.path p₁ p₂).getVert z.val) := by
      have := (Co.C.path p₁ p₂).adj_getVert_succ (i := z.val - 1) (by omega)
      rwa [show z.val - 1 + 1 = z.val by omega] at this
    exact Cm.hCsle _ hadj
  · rw [pathA_out p₁ p₂ (Cb Cm) _ z h, pathA_out p₁ p₂ Co.C _ z h]

/-- The edge `z` of the spine. -/
noncomputable def eW (z : Fin (NN pr Δ P p₁ p₂ + 1)) : Sym2 (Fin Co.m) :=
  s((Co.C.path p₁ p₂).getVert (z.val - 1), (Co.C.path p₁ p₂).getVert z.val)

lemma b_eq {z : Fin (NN pr Δ P p₁ p₂ + 1)} (hz : z ∈ MTSPRC.sp (NN pr Δ P p₁ p₂) (LL Co p₁ p₂)) :
    MTSPRC.pathA (Cb Cm) p₁ p₂ (NN pr Δ P p₁ p₂) z = Cm.Cs.w (eW pr Δ P p₁ p₂ z) := by
  rw [MTSPRC.mem_sp] at hz
  exact pathA_eq p₁ p₂ (Cb Cm) _ z hz.1 hz.2

lemma inside_mem_edges (hI : Δ.nodes P = (Co.C.path p₁ p₂).support.toFinset) {x y : Fin Co.m}
    (hg : Co.C.G.Adj x y) (hin : MTSPGL.Inside Δ.nodes P s(x, y)) :
    s(x, y) ∈ (Co.C.path p₁ p₂).edges := by
  have hx := hin x (Sym2.mem_mk_left x y)
  have hy := hin y (Sym2.mem_mk_right x y)
  rw [hI, List.mem_toFinset] at hx hy
  by_contra hne
  have reach : ∀ z ∈ (Co.C.path p₁ p₂).support, (Co.C.G.deleteEdges {s(x, y)}).Reachable p₁ z := by
    intro z hz
    exact ⟨((Co.C.path p₁ p₂).takeUntil z hz).toDeleteEdge s(x, y)
      (fun h => hne ((Co.C.path p₁ p₂).edges_takeUntil_subset_edges hz h))⟩
  exact MTSPGL.not_reach_of_adj Co.C.isTree.isAcyclic hg ((reach x hx).symm.trans (reach y hy))

lemma mem_edges_getVert {f : Sym2 (Fin Co.m)} (hf : f ∈ (Co.C.path p₁ p₂).edges) :
    ∃ i, i < LL Co p₁ p₂ ∧ f = s((Co.C.path p₁ p₂).getVert i, (Co.C.path p₁ p₂).getVert (i + 1)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  refine ⟨i, by rw [Walk.length_edges] at hi; exact hi, ?_⟩
  exact Walk.getElem_edges hi

/-- Guard segment at `p₁` = the spine edges `1..g₁`. -/
lemma guardSeg_sub₁ (hI : Δ.nodes P = (Co.C.path p₁ p₂).support.toFinset) (g : ℕ)
    (hg : ∀ i, i ≤ LL Co p₁ p₂ → MTSPRC.ps (MTSPRC.pathA Co.C p₁ p₂ (NN pr Δ P p₁ p₂)) i ≤ 6 * Co.r →
      i ≤ g) :
    Δ.guardSeg P p₁ ⊆ (MTSPRC.sp (NN pr Δ P p₁ p₂) (min g (LL Co p₁ p₂))).image (eW pr Δ P p₁ p₂) := by
  intro f hf
  unfold CellDec.guardSeg at hf
  rw [Finset.mem_filter, mem_edgeFinset] at hf
  obtain ⟨hfE, hin, hd⟩ := hf
  induction f with
  | _ x y =>
    obtain ⟨i, hi, he⟩ := mem_edges_getVert p₁ p₂ (inside_mem_edges Δ P p₁ p₂ hI hfE hin)
    have hd' := hd ((Co.C.path p₁ p₂).getVert (i + 1)) (by rw [he]; exact Sym2.mem_mk_right _ _)
    rw [(MTSPRC.interval_dists Co.C p₁ p₂ (hN pr Δ P p₁ p₂)).1 (i + 1) hi] at hd'
    have hig := hg (i + 1) hi hd'
    refine Finset.mem_image.mpr ⟨⟨i + 1, by have := hN pr Δ P p₁ p₂; unfold LL at hi; omega⟩, ?_, ?_⟩
    · rw [MTSPRC.mem_sp]; simp only; omega
    · rw [he]; unfold eW; simp only [Nat.add_sub_cancel]

/-- Guard segment at `p₂` = the spine edges `g₂+1..L`. -/
lemma guardSeg_sub₂ (hI : Δ.nodes P = (Co.C.path p₁ p₂).support.toFinset) (g : ℕ)
    (hg : ∀ i, i ≤ LL Co p₁ p₂ →
      MTSPRC.ps (MTSPRC.pathA Co.C p₁ p₂ (NN pr Δ P p₁ p₂)) (LL Co p₁ p₂) -
        MTSPRC.ps (MTSPRC.pathA Co.C p₁ p₂ (NN pr Δ P p₁ p₂)) i ≤ 6 * Co.r → g ≤ i) :
    Δ.guardSeg P p₂ ⊆ (MTSPRC.sp (NN pr Δ P p₁ p₂) (LL Co p₁ p₂) \ MTSPRC.sp (NN pr Δ P p₁ p₂) g).image
      (eW pr Δ P p₁ p₂) := by
  intro f hf
  unfold CellDec.guardSeg at hf
  rw [Finset.mem_filter, mem_edgeFinset] at hf
  obtain ⟨hfE, hin, hd⟩ := hf
  induction f with
  | _ x y =>
    obtain ⟨i, hi, he⟩ := mem_edges_getVert p₁ p₂ (inside_mem_edges Δ P p₁ p₂ hI hfE hin)
    have hd' := hd ((Co.C.path p₁ p₂).getVert i) (by rw [he]; exact Sym2.mem_mk_left _ _)
    rw [(MTSPRC.interval_dists Co.C p₁ p₂ (hN pr Δ P p₁ p₂)).2.1 i hi.le] at hd'
    have hig := hg i hi.le hd'
    refine Finset.mem_image.mpr ⟨⟨i + 1, by have := hN pr Δ P p₁ p₂; unfold LL at hi; omega⟩, ?_, ?_⟩
    · rw [Finset.mem_sdiff, MTSPRC.mem_sp, MTSPRC.mem_sp]; simp only; omega
    · rw [he]; unfold eW; simp only [Nat.add_sub_cancel]

lemma eW_nonneg {z : Fin (NN pr Δ P p₁ p₂ + 1)} (hz : z ∈ MTSPRC.sp (NN pr Δ P p₁ p₂) (LL Co p₁ p₂)) :
    0 ≤ Cm.Cs.w (eW pr Δ P p₁ p₂ z) := by
  have hz' := MTSPRC.mem_sp.mp hz
  have hadj : Co.C.G.Adj ((Co.C.path p₁ p₂).getVert (z.val - 1)) ((Co.C.path p₁ p₂).getVert z.val) := by
    have := (Co.C.path p₁ p₂).adj_getVert_succ (i := z.val - 1) (by unfold LL at hz'; omega)
    rwa [show z.val - 1 + 1 = z.val by omega] at this
  exact Cm.Cs.w_nonneg _ (by rw [Cm.hCsG]; exact hadj)

lemma sum_image_eW_le (A : Finset (Fin (NN pr Δ P p₁ p₂ + 1))) (hA : A ⊆ MTSPRC.sp (NN pr Δ P p₁ p₂) (LL Co p₁ p₂)) :
    ∑ f ∈ A.image (eW pr Δ P p₁ p₂), Cm.Cs.w f ≤
      ∑ z ∈ A, MTSPRC.pathA (Cb Cm) p₁ p₂ (NN pr Δ P p₁ p₂) z := by
  refine (Finset.sum_image_le_of_nonneg (fun f hf => ?_)).trans (le_of_eq ?_)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hf
    exact eW_nonneg Cm pr Δ P p₁ p₂ (hA hz)
  · exact Finset.sum_congr rfl fun z hz => (b_eq Cm pr Δ P p₁ p₂ (hA hz)).symm

end Spine

/-! ## Domination -/

section Dom
variable (Cm : Cmp I Co) (pr : Par) (Δ : CellDec Co) (P : Δ.Idx)

lemma treeDist_att (v : Fin n) : treeDist I.E Cm.wS (Co.att v) v = ∑ y ∈ I.T.up (Co.att v) v, Cm.ws y := by
  rw [treeDist_wS, symmDiff_comm]
  unfold Core.att
  rw [MTSP811.symmDiff_anc_eq_up (att_isAnc _ _)]

lemma key_ineq (u v : Fin n) :
    ∑ y ∈ symmDiff (Δ.SA pr P u) (Δ.SA pr P v), Cm.ws y + treeDist I.E Cm.wS (Co.att u) (Co.att v) ≤
      treeDist I.E Cm.wS u v := by
  have hdisj : Disjoint (symmDiff (Δ.SA pr P u) (Δ.SA pr P v))
      (symmDiff (I.T.anc (Co.att u)) (I.T.anc (Co.att v))) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    have hS : y ∈ Δ.Surv pr P := by
      rcases Finset.mem_symmDiff.mp hy with h | h
      · exact SA_sub_Surv pr Δ P u h.1
      · exact SA_sub_Surv pr Δ P v h.1
    have hH : y ∈ Co.hullV := by
      rcases Finset.mem_symmDiff.mp hy' with h | h
      · exact anc_att_hullV h.1
      · exact anc_att_hullV h.1
    exact ((mem_Surv Δ pr P).mp hS).2.1.2 hH
  rw [treeDist_wS, treeDist_wS, ← Finset.sum_union hdisj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun y hy _ => ws_nonneg' Cm (MTSP811.mem_symmDiff_ne_root hy))
  intro y hy
  rcases Finset.mem_union.mp hy with h | h
  · simp only [Finset.mem_symmDiff, mem_SA] at h ⊢
    tauto
  · have side : ∀ a b : Fin n, y ∈ I.T.anc (Co.att a) → y ∉ I.T.anc (Co.att b) →
        y ∈ I.T.anc a ∧ y ∉ I.T.anc b := by
      intro a b ha hb
      refine ⟨anc_mono (att_isAnc _ _) ha, fun hb' => hb ?_⟩
      have hyH := anc_att_hullV ha
      by_contra hn
      exact not_mem_of_mem_up_att (T := I.T) (mem_up.mpr ⟨(mem_anc.mp hb').1, (mem_anc.mp hb').2,
        fun h => hn (mem_anc.mpr ⟨(mem_anc.mp hb').1, h⟩)⟩) hyH
    rcases Finset.mem_symmDiff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Finset.mem_symmDiff.mpr (Or.inl (side u v h1 h2))
    · exact Finset.mem_symmDiff.mpr (Or.inr (side v u h1 h2))

end Dom

end E88

open E88 in
/-- **Lemma 8.8 in the model** (same statement as `Skeleton.lemma_8_8_model`): for an undamaged regular
cell, `K_P ≥ w(P) − w(B ∩ P) − 12 r + R_P − G_P`.  Instantiation of `MTSPRC.lemma_8_8`. -/
theorem lemma_8_8_model_pf (Cm : Cmp I Co) (pr : Par) (Δ : CellDec Co) (P : Δ.Idx)
    (hP : ¬ Δ.Contracted pr P) (hund : ¬ Δ.Damaged pr Cm P) (_hok : ∃ δ, ParOK Co pr δ) (KP : ℝ)
    (hKP : Δ.IsKPBound P KP) :
    Δ.wP P - Δ.wBP Cm P - 12 * Co.r + (Δ.RP Cm P - Δ.GPreg pr Cm P) ≤ KP := by
  obtain ⟨p₁, p₂, hne, hI, hp₁, hp₂, hports⟩ := Δ.interval_of_not_buffer P (fun hb => hP (Or.inl hb))
  have hI' : Δ.nodes P = (Co.C.path p₁ p₂).support.toFinset := hI
  have hPne : (Δ.nodes P).Nonempty :=
    ⟨p₁, by rw [hI', List.mem_toFinset]; exact Walk.start_mem_support _⟩
  have hr : 0 ≤ Co.r := Co.hr.le
  set L := LL Co p₁ p₂ with hLdef
  set N := NN pr Δ P p₁ p₂ with hNdef
  have hL : L ≤ N := Nat.le_add_right _ _
  have hLN : (Co.C.path p₁ p₂).length ≤ N := hL
  set a := MTSPRC.pathA Co.C p₁ p₂ N with ha
  set b := MTSPRC.pathA (Cb Cm) p₁ p₂ N with hb
  have ha0 : ∀ z, 0 ≤ a z := MTSPRC.pathA_nonneg Co.C p₁ p₂ N
  have hb0 : ∀ z, 0 ≤ b z := MTSPRC.pathA_nonneg (Cb Cm) p₁ p₂ N
  set g₁ := Nat.findGreatest (fun i => MTSPRC.ps a i ≤ 6 * Co.r) L with hg₁def
  have hex : ∃ i, MTSPRC.ps a L - MTSPRC.ps a i ≤ 6 * Co.r := ⟨L, by rw [sub_self]; positivity⟩
  set g₂ := Nat.find hex with hg₂def
  have hg₁ : g₁ ≤ L := Nat.findGreatest_le L
  have hg₂ : g₂ ≤ L := Nat.find_min' hex (by rw [sub_self]; positivity)
  have hlen₁ : MTSPRC.ps a g₁ ≤ 6 * Co.r := by
    have := Nat.findGreatest_spec (P := fun i => MTSPRC.ps a i ≤ 6 * Co.r) (Nat.zero_le L)
      (by simp [MTSPRC.ps, MTSPRC.sp_zero]; positivity)
    exact this
  have hlen₂ : MTSPRC.ps a L - MTSPRC.ps a g₂ ≤ 6 * Co.r := Nat.find_spec hex
  -- positions of the points
  have hposs : ∀ v, Δ.cell v = P → posA Co p₁ p₂ v ≤ (Co.C.path p₁ p₂).length ∧
      (Co.C.path p₁ p₂).getVert (posA Co p₁ p₂ v) = Co.q v := fun v hv => posA_spec Δ P p₁ p₂ hI' hv
  obtain ⟨hK₁, hK₂, hK₁₂⟩ := MTSPRC.interval_hK Co.C p₁ p₂ hLN Co.q (fun v => Δ.cell v = P)
    (posA Co p₁ p₂) hposs
  -- undamagedness
  have hundp : ∀ p, Δ.Port P p → 3 * Co.r ≤ ∑ f ∈ Δ.guardSeg P p, Cm.Cs.w f := by
    intro p hp
    by_contra h
    exact hund ⟨hP, p, hp, lt_of_not_ge h⟩
  have hund₁ : 3 * Co.r ≤ MTSPRC.ps b g₁ := by
    refine (hundp p₁ hp₁).trans ?_
    have hsub := guardSeg_sub₁ pr Δ P p₁ p₂ hI' g₁ (fun i hi h => Nat.le_findGreatest hi h)
    rw [min_eq_left hg₁] at hsub
    have hsp : MTSPRC.sp N g₁ ⊆ MTSPRC.sp N L := MTSPRC.sp_mono hg₁
    calc ∑ f ∈ Δ.guardSeg P p₁, Cm.Cs.w f
        ≤ ∑ f ∈ (MTSPRC.sp N g₁).image (eW pr Δ P p₁ p₂), Cm.Cs.w f := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f hf _ => ?_)
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hf
          exact eW_nonneg Cm pr Δ P p₁ p₂ (hsp hz)
      _ ≤ ∑ z ∈ MTSPRC.sp N g₁, b z := sum_image_eW_le Cm pr Δ P p₁ p₂ _ hsp
      _ = MTSPRC.ps b g₁ := rfl
  have hund₂ : 3 * Co.r ≤ MTSPRC.ps b L - MTSPRC.ps b g₂ := by
    refine (hundp p₂ hp₂).trans ?_
    have hsub := guardSeg_sub₂ pr Δ P p₁ p₂ hI' g₂ (fun i _ h => Nat.find_min' hex h)
    have hsp : MTSPRC.sp N L \ MTSPRC.sp N g₂ ⊆ MTSPRC.sp N L := Finset.sdiff_subset
    calc ∑ f ∈ Δ.guardSeg P p₂, Cm.Cs.w f
        ≤ ∑ f ∈ (MTSPRC.sp N L \ MTSPRC.sp N g₂).image (eW pr Δ P p₁ p₂), Cm.Cs.w f := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f hf _ => ?_)
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hf
          exact eW_nonneg Cm pr Δ P p₁ p₂ (hsp hz)
      _ ≤ ∑ z ∈ MTSPRC.sp N L \ MTSPRC.sp N g₂, b z := sum_image_eW_le Cm pr Δ P p₁ p₂ _ hsp
      _ = MTSPRC.ps b L - MTSPRC.ps b g₂ := MTSPRC.sum_sp_sdiff b hg₂
  -- clamped attachment points
  have hclamp : ∀ x y : Fin n, |MTSPRC.ps b (sig Δ P p₁ p₂ x) - MTSPRC.ps b (sig Δ P p₁ p₂ y)| ≤
      Cm.Cs.dist (Co.q x) (Co.q y) := by
    intro x y
    obtain ⟨hx1, hx2⟩ := sig_spec Δ P p₁ p₂ hPne hI' x
    obtain ⟨hy1, hy2⟩ := sig_spec Δ P p₁ p₂ hPne hI' y
    refine (abs_ps_le Cm pr Δ P p₁ p₂ hx1 hy1).trans ?_
    rw [hx2, hy2, Cs_dist_eq]
    exact Cb_dist_proj Cm Δ P hPne _ _
  have hfoot : ∀ v, (MTSPRC.foot (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) L (evA pr Δ P p₁ p₂ v)).val =
      sig Δ P p₁ p₂ (Co.att v) := by
    intro v
    rw [foot_ev, sn_val pr Δ P p₁ p₂ (sig_le Δ P p₁ p₂ _)]
  -- the hypotheses of `MTSPRC.lemma_8_8`
  have halign : ∀ v, Δ.cell v = P →
      |MTSPRC.ps b (MTSPRC.foot (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) L (evA pr Δ P p₁ p₂ v)).val -
        MTSPRC.ps b (posA Co p₁ p₂ v)| ≤ Co.r := by
    intro v hv
    rw [hfoot]
    obtain ⟨hx1, hx2⟩ := sig_spec Δ P p₁ p₂ hPne hI' (Co.att v)
    obtain ⟨hv1, hv2⟩ := posA_spec Δ P p₁ p₂ hI' hv
    have hqv : Co.q v ∈ Δ.nodes P := hv ▸ Δ.hcell' v
    refine (abs_ps_le Cm pr Δ P p₁ p₂ hx1 hv1).trans ?_
    rw [hx2, hv2, ← MTSPGL.proj_of_mem Co.C Δ.nodes Δ.hconn' hqv]
    refine (Cb_dist_proj Cm Δ P hPne _ _).trans ?_
    rw [← Cs_dist_eq]
    refine (Cm.hdomC _ _).trans ?_
    rw [treeDist_att]
    exact height_le_pf Cm v
  have hdepth : ∀ v, Δ.cell v = P →
      MTSPRC.depth (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) L (hwA Cm pr Δ P p₁ p₂)
        (evA pr Δ P p₁ p₂ v) ≤ Co.r := by
    intro v hv
    rw [depth_ev Cm pr Δ P p₁ p₂ hv]
    exact sum_SA_le_r Δ pr P Cm v
  have hguard : ∀ v, Δ.cell v = P →
      (MTSPRC.ps a (posA Co p₁ p₂ v) ≤ 6 * Co.r ∨
        MTSPRC.ps a L - MTSPRC.ps a (posA Co p₁ p₂ v) ≤ 6 * Co.r) →
      MTSPRC.depth (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) L (hwA Cm pr Δ P p₁ p₂)
        (evA pr Δ P p₁ p₂ v) = 0 := by
    intro v hv hg
    rw [depth_ev Cm pr Δ P p₁ p₂ hv]
    have hgr : Δ.GuardedReg pr v := by
      refine ⟨by rw [hv]; exact hP, ?_⟩
      rw [hv]
      rcases hg with h | h
      · exact ⟨p₁, hp₁, by rw [hK₁ v hv]; exact h⟩
      · exact ⟨p₂, hp₂, by rw [hK₂ v hv]; exact h⟩
    rw [SA_eq_empty_of_guarded Δ pr P hgr, Finset.sum_empty]
  have hdom : ∀ u v, Δ.cell u = P → Δ.cell v = P →
      ∑ z ∈ symmDiff
          (MTSPRC.hang (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) L (evA pr Δ P p₁ p₂ u))
          (MTSPRC.hang (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) L (evA pr Δ P p₁ p₂ v)),
          hwA Cm pr Δ P p₁ p₂ z +
        |MTSPRC.ps b (MTSPRC.foot (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) L (evA pr Δ P p₁ p₂ u)).val -
          MTSPRC.ps b (MTSPRC.foot (parA pr Δ P p₁ p₂) (hparA pr Δ P p₁ p₂) L
            (evA pr Δ P p₁ p₂ v)).val| ≤ I.d u v := by
    intro u v hu hv
    rw [sum_hang_ev Cm pr Δ P p₁ p₂ hu hv, hfoot, hfoot]
    have h1 := hclamp (Co.att u) (Co.att v)
    rw [align_SN_pf Cm (Co.att u) (Co.att v) (att_mem (T := I.T) Co.hullV u).symm
      (att_mem (T := I.T) Co.hullV v).symm] at h1
    have h2 := key_ineq Cm pr Δ P u v
    have h3 := Cm.hS.2 u v
    linarith
  have hleafH : ∀ x : Fin (N + 1), L < x.val → (∀ z, z ≠ 0 → parA pr Δ P p₁ p₂ z ≠ x) →
      ∃ v, Δ.cell v = P ∧ evA pr Δ P p₁ p₂ v = x := by
    intro x hx _
    obtain ⟨hy, hnd⟩ := dec_spec pr Δ P p₁ p₂ hx
    refine ⟨dec pr Δ P p₁ p₂ x, ((mem_Surv Δ pr P).mp hy).2.2.2.2, ?_⟩
    unfold evA
    rw [if_pos hy, hnd]
  have key := (MTSPRC.lemma_8_8 L b (hwA Cm pr Δ P p₁ p₂) g₁ g₂ (parA pr Δ P p₁ p₂)
    (hparA pr Δ P p₁ p₂) hb0 (hw_nonneg Cm pr Δ P p₁ p₂) hL (hspineA pr Δ P p₁ p₂) I.d Co.C Co.q
    Δ.nodes Δ.cell P p₁ p₂ hp₁ hp₂ hne hports a (hba Cm pr Δ P p₁ p₂) Co.r hr hg₁ hg₂ hlen₁ hlen₂
    hund₁ hund₂ (evA pr Δ P p₁ p₂) (posA Co p₁ p₂) hK₁ hK₂ hK₁₂ (fun v hv => (hposs v hv).1)
    halign hdepth hguard hdom hleafH).2.2 KP hKP
  -- identify the two sides
  have hW : Δ.wP P - Δ.wBP Cm P = MTSPRC.ps b L := by
    have e1 : Δ.wP P - Δ.wBP Cm P = MTSPRC.cellWeight (Cb Cm) Δ.nodes P := by
      unfold CellDec.wP CellDec.wBP MTSPRC.cellWeight
      rw [Finset.sum_sub_distrib, sub_sub_cancel]
      rfl
    rw [e1, MTSPRC.cellWeight_interval (Cb Cm) Δ.nodes (P := P) (p₁ := p₁) (p₂ := p₂) hI']
    exact (MTSPRC.interval_dists (Cb Cm) p₁ p₂ hLN).2.2
  rw [sum_hanging Cm pr Δ P p₁ p₂] at key
  rw [RP_sub_GP_eq Δ pr P Cm, hW]
  linarith

end MTSPS8

end MTSPR_S8_E_L88

section MTSPR_S8_Final

/-!
# Section 8: Lemma 8.1 without Skeleton sorries

Replays the assembly proofs of `Skeleton.lean` (`claim_8_2`, `lemma_8_3_det`, `lemma_8_3`,
`lemma_8_11_model`, `lemma_8_1`, `lemma_8_1_K`), substituting the proved `_pf` versions of the missing
lemmas, `claim_8_7_pf` fed with `claim_8_6_pf`, and `lemma_8_11_det_fixed` (which avoids the false
`Skeleton.lemma_8_11_shared`).
-/

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8
open SimpleGraph TreeCoverLB MetricTSPSublinear

variable {n : ℕ} {I : Inst n} {Co : Core I}

theorem claim_8_2_final (Cm : Cmp I Co) {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co)
    {ℓ δ βbuf κ : ℝ} (hPD : PortDensity Co dec ℓ δ βbuf κ) (hℓ : 0 < ℓ) (hδ : 0 ≤ δ) :
    Cm.wTot - ∑ f ∈ Co.C.G.edgeFinset, Cm.Cs.w f - Co.r * (3 * I.M / ℓ + n * δ) ≤
      avg (fun ω => ∑ P, (dec ω).RP Cm P) := by
  have h1 : ∀ ω, Cm.wTot - ∑ f ∈ Co.C.G.edgeFinset, Cm.Cs.w f -
      Co.r * (((I.nr.filter (dec ω).Crossing).card : ℝ)) ≤ ∑ P, (dec ω).RP Cm P :=
    fun ω => claim_8_2_det_pf Cm (dec ω)
  have h2 := avg_mono h1
  rw [avg_sub, avg_const, avg_smul] at h2
  have h3 := claim_8_2_prob_pf dec hPD hℓ hδ
  have hr := Co.hr.le
  nlinarith

section Regular
variable (Cm : Cmp I Co) (pr : Par)

theorem lemma_8_3_det_final (Δ : CellDec Co) (hok : ∃ δ, ParOK Co pr δ) (KP : Δ.Idx → ℝ)
    (hKP : ∀ P, ¬ Δ.Contracted pr P → Δ.IsKPBound P (KP P)) :
    ∑ P ∈ Finset.univ.filter (fun P => ¬ Δ.Contracted pr P),
        (Δ.wP P - Δ.wBP Cm P + (Δ.RP Cm P - Δ.GPreg pr Cm P)) -
      12 * Co.r * ((Finset.univ.filter (fun P => ¬ Δ.Contracted pr P)).card : ℝ) -
      ∑ P ∈ Finset.univ.filter (fun P => Δ.Damaged pr Cm P), (Δ.RP Cm P - Δ.GPreg pr Cm P) ≤
    ∑ P ∈ Finset.univ.filter (fun P => ¬ Δ.Contracted pr P), KP P := by
  set Reg := Finset.univ.filter (fun P => ¬ Δ.Contracted pr P) with hReg
  have hdam : Reg.filter (fun P => Δ.Damaged pr Cm P) = Finset.univ.filter (fun P => Δ.Damaged pr Cm P) := by
    ext P; simp only [Reg, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have e1 : ∑ P ∈ Finset.univ.filter (fun P => Δ.Damaged pr Cm P), (Δ.RP Cm P - Δ.GPreg pr Cm P) =
      ∑ P ∈ Reg, (if Δ.Damaged pr Cm P then Δ.RP Cm P - Δ.GPreg pr Cm P else 0) := by
    rw [← hdam, Finset.sum_filter]
  have e2 : 12 * Co.r * (Reg.card : ℝ) = ∑ P ∈ Reg, 12 * Co.r := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [e1, e2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun P hP => ?_
  have hPc := (Finset.mem_filter.mp hP).2
  have hKPP := hKP P hPc
  have hr : 0 ≤ Co.r := Co.hr.le
  by_cases hd : Δ.Damaged pr Cm P
  · rw [if_pos hd]
    have h1 := KP_ge_wP Δ P (fun hb => hPc (Or.inl hb)) (KP P) hKPP
    have h2 := wBP_nonneg Cm Δ P
    linarith
  · rw [if_neg hd]
    have := lemma_8_8_model_pf Cm pr Δ P hPc hd hok (KP P) hKPP
    linarith

theorem lemma_8_3_final {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co) {δ βbuf κ : ℝ}
    (hPD : PortDensity Co dec pr.ℓ δ βbuf κ) (hok : ParOK Co pr δ)
    (KP : ∀ ω, (dec ω).Idx → ℝ)
    (hKP : ∀ ω P, ¬ (dec ω).Contracted pr P → (dec ω).IsKPBound P (KP ω P)) :
    avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P),
        ((dec ω).wP P - (dec ω).wBP Cm P + (dec ω).RP Cm P)) -
      pr.Q * cDam Co.r pr.ℓ δ Co.μ * Cm.wB - 12 * Co.r * (cutLP I.d Co.S / pr.ℓ + κ) -
      n * Co.r * (36 * Co.r / pr.ℓ + δ) ≤
    avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P), KP ω P) := by
  have hr : 0 ≤ Co.r := Co.hr.le
  have hcount : ∀ ω, ((Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P)).card : ℝ) ≤
      cutLP I.d Co.S / pr.ℓ + κ := by
    intro ω
    refine le_trans ?_ (hPD.int_count ω)
    refine Nat.cast_le.mpr (Finset.card_le_card fun P hP => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, CellDec.Contracted, not_or] at hP ⊢
    exact hP.1
  have hdet : ∀ ω,
      ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P),
          ((dec ω).wP P - (dec ω).wBP Cm P + (dec ω).RP Cm P) -
        ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P), (dec ω).GPreg pr Cm P -
        12 * Co.r * (cutLP I.d Co.S / pr.ℓ + κ) -
        ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Damaged pr Cm P),
          ((dec ω).RP Cm P - (dec ω).GPreg pr Cm P) ≤
      ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P), KP ω P := by
    intro ω
    have h := lemma_8_3_det_final Cm pr (dec ω) ⟨δ, hok⟩ (KP ω) (hKP ω)
    have hc := mul_le_mul_of_nonneg_left (hcount ω) (by linarith : (0 : ℝ) ≤ 12 * Co.r)
    have e : ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P),
        ((dec ω).wP P - (dec ω).wBP Cm P + ((dec ω).RP Cm P - (dec ω).GPreg pr Cm P)) =
        ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P),
          ((dec ω).wP P - (dec ω).wBP Cm P + (dec ω).RP Cm P) -
        ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P), (dec ω).GPreg pr Cm P := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [e] at h
    linarith
  have ha := avg_mono hdet
  simp only [avg_sub, avg_const] at ha
  have h84 := claim_8_4_pf Cm pr dec hPD hok
  have h87 := claim_8_7_pf Cm pr (fun Δ P hP => claim_8_6_pf Cm pr Δ P hP) dec hPD hok
  linarith

end Regular

section Contracted2
variable (Cm : Cmp I Co) (Fr : Frags I Co) (pr : Par)

theorem lemma_8_11_model_final {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co) {δ βbuf κ : ℝ}
    (hPD : PortDensity Co dec pr.ℓ δ βbuf κ) (hok : ParOK Co pr δ)
    (t : ∀ ω, (dec ω).FIdx Fr pr → Fin n → ℝ)
    (ht : ∀ ω j, MTSP811.AdmissibleR I.T I.d ((dec ω).FF Fr pr j) ((dec ω).Fo Fr pr j) pr.lam Co.r (t ω j))
    (hopt : ∀ ω j t', MTSP811.AdmissibleR I.T I.d ((dec ω).FF Fr pr j) ((dec ω).Fo Fr pr j) pr.lam Co.r t' →
      ∑ x ∈ Finset.univ.erase I.T.root, t' x ≤ ∑ x ∈ Finset.univ.erase I.T.root, t ω j x) :
    avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).RP Cm P) -
        8 * (I.M - Cm.wTot) - I.M / pr.lam - 9 * n * pr.σ -
        3 * n * Co.r * (6 * pr.lam * Co.r / pr.ℓ + δ) ≤
      avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P),
        ((dec ω).AP Fr pr (t ω) P - 2 * (dec ω).tauP Fr pr (t ω) P)) := by
  have hdet : ∀ ω,
      ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).RP Cm P -
        ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).GPcon pr Cm P -
        (8 * (I.M - Cm.wTot) + I.M / pr.lam + 9 * n * pr.σ) ≤
      ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P),
        ((dec ω).AP Fr pr (t ω) P - 2 * (dec ω).tauP Fr pr (t ω) P) := by
    intro ω
    have h := lemma_8_11_det_fixed Cm Fr pr (dec ω) hok.hσ hok.hlam (t ω) (ht ω) (hopt ω)
    rw [Finset.sum_sub_distrib] at h
    linarith
  have ha := avg_mono hdet
  simp only [avg_sub, avg_const] at ha
  have h812 := claim_8_12_pf Cm pr dec hPD hok
  linarith

end Contracted2

theorem lemma_8_1_final (Cm : Cmp I Co) (Fr : Frags I Co) (pr : Par) {δ βbuf κ : ℝ} (hok : ParOK Co pr δ)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co) (hPD : PortDensity Co dec pr.ℓ δ βbuf κ)
    (KP : ∀ ω, (dec ω).Idx → ℝ)
    (hKP : ∀ ω P, ¬ (dec ω).Contracted pr P → (dec ω).IsKPBound P (KP ω P))
    (t : ∀ ω, (dec ω).FIdx Fr pr → Fin n → ℝ)
    (ht : ∀ ω j, MTSP811.AdmissibleR I.T I.d ((dec ω).FF Fr pr j) ((dec ω).Fo Fr pr j) pr.lam Co.r (t ω j))
    (hopt : ∀ ω j t', MTSP811.AdmissibleR I.T I.d ((dec ω).FF Fr pr j) ((dec ω).Fo Fr pr j) pr.lam Co.r t' →
      ∑ x ∈ Finset.univ.erase I.T.root, t' x ≤ ∑ x ∈ Finset.univ.erase I.T.root, t ω j x) :
    Cm.wTot - 8 * (I.M - Cm.wTot) - pr.Q * cDam Co.r pr.ℓ δ Co.μ * Cm.wB - 2 * I.M / pr.Q -
        I.M / pr.lam - 9 * n * pr.σ -
        errBudget n I.M (cutLP I.d Co.S) Co.r pr.ℓ pr.lam pr.na δ βbuf κ ≤
      avg (fun ω => (dec ω).Lobj Fr pr (KP ω) (t ω)) := by
  have h83 := lemma_8_3_final Cm pr dec hPD hok KP hKP
  have h811 := lemma_8_11_model_final Cm Fr pr dec hPD hok t ht hopt
  have h82 := claim_8_2_final Cm dec hPD hok.hℓ hok.hδ
  -- per decomposition: regular core weight and the split of `Σ_P R_P`
  have hdet : ∀ ω,
      ∑ P, (dec ω).RP Cm P + (∑ f ∈ Co.C.G.edgeFinset, Cm.Cs.w f -
        (2 * I.M / pr.Q + βbuf + n * pr.ℓ / pr.na)) ≤
      ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P),
          ((dec ω).wP P - (dec ω).wBP Cm P + (dec ω).RP Cm P) +
        ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).RP Cm P := by
    intro ω
    obtain ⟨hw, hb⟩ := sum_cells Cm (dec ω)
    have h15 := claim_8_15_pf pr hok dec hPD ω
    have hsplitR := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun P => (dec ω).Contracted pr P) (fun P => (dec ω).RP Cm P)
    have hsplitW := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun P => (dec ω).Contracted pr P) (fun P => (dec ω).wP P - (dec ω).wBP Cm P)
    have hcB : 0 ≤ ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).wBP Cm P :=
      Finset.sum_nonneg fun P _ => wBP_nonneg Cm (dec ω) P
    have hw2 : ∑ P, ((dec ω).wP P - (dec ω).wBP Cm P) =
        ∑ f ∈ Co.C.G.edgeFinset, Co.C.w f - Cm.wB := by
      rw [Finset.sum_sub_distrib, hw, hb]
    have hcon : ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P),
        ((dec ω).wP P - (dec ω).wBP Cm P) =
        ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).wP P -
          ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P), (dec ω).wBP Cm P :=
      Finset.sum_sub_distrib _ _
    have hreg : ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P),
        ((dec ω).wP P - (dec ω).wBP Cm P + (dec ω).RP Cm P) =
        ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P), ((dec ω).wP P - (dec ω).wBP Cm P) +
          ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P), (dec ω).RP Cm P :=
      Finset.sum_add_distrib
    rw [hw2, hcon] at hsplitW
    rw [hreg]
    unfold Cmp.wB at hsplitW
    linarith
  have ha := avg_mono hdet
  rw [avg_add, avg_const, avg_add] at ha
  have hL : ∀ ω, (dec ω).Lobj Fr pr (KP ω) (t ω) =
      ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P), KP ω P +
        ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P),
          ((dec ω).AP Fr pr (t ω) P - 2 * (dec ω).tauP Fr pr (t ω) P) := fun ω => rfl
  simp only [hL]
  rw [avg_add]
  unfold errBudget
  have hr : 0 ≤ Co.r := Co.hr.le
  linarith

theorem lemma_8_1_K_final (Cm : Cmp I Co) (Fr : Frags I Co) (pr : Par) {δ βbuf κ : ℝ} (hok : ParOK Co pr δ)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → CellDec Co) (hPD : PortDensity Co dec pr.ℓ δ βbuf κ)
    (KP : ∀ ω, (dec ω).Idx → ℝ)
    (hKP : ∀ ω P, ¬ (dec ω).Contracted pr P → (dec ω).IsKPBound P (KP ω P))
    (t : ∀ ω, (dec ω).FIdx Fr pr → Fin n → ℝ)
    (ht : ∀ ω j, MTSP811.AdmissibleR I.T I.d ((dec ω).FF Fr pr j) ((dec ω).Fo Fr pr j) pr.lam Co.r (t ω j))
    (hopt : ∀ ω j t', MTSP811.AdmissibleR I.T I.d ((dec ω).FF Fr pr j) ((dec ω).Fo Fr pr j) pr.lam Co.r t' →
      ∑ x ∈ Finset.univ.erase I.T.root, t' x ≤ ∑ x ∈ Finset.univ.erase I.T.root, t ω j x) :
    I.Kv - 107 * I.D - 18 * Co.θ - pr.Q * cDam Co.r pr.ℓ δ Co.μ * (6 * I.D + Co.θ) - 2 * I.M / pr.Q -
        I.M / pr.lam - 9 * n * pr.σ -
        errBudget n I.M (cutLP I.d Co.S) Co.r pr.ℓ pr.lam pr.na δ βbuf κ ≤
      avg (fun ω => (dec ω).Lobj Fr pr (KP ω) (t ω)) := by
  have h := lemma_8_1_final Cm Fr pr hok dec hPD KP hKP t ht hopt
  have hcD : 0 ≤ cDam Co.r pr.ℓ δ Co.μ := by
    unfold cDam
    have := hok.hμ; have := hok.hℓ; have := hok.hδ; have := Co.hr
    positivity
  have hQ := hok.hQ.le
  have hB : Cm.wB ≤ 6 * I.D + Co.θ := Cm.hB
  have hQB : pr.Q * cDam Co.r pr.ℓ δ Co.μ * Cm.wB ≤ pr.Q * cDam Co.r pr.ℓ δ Co.μ * (6 * I.D + Co.θ) :=
    mul_le_mul_of_nonneg_left hB (mul_nonneg hQ hcD)
  have hT : I.Kv - 11 * I.D - 2 * Co.θ ≤ Cm.wTot := by
    have h1 := Cm.h1w; have h2 := Cm.hT1S
    rw [Finset.sum_sub_distrib] at h2
    unfold Cmp.wTot; linarith
  have hM : I.M = I.Kv + I.D := by unfold Inst.D; ring
  nlinarith

end MTSPS8

end MTSPR_S8_Final


