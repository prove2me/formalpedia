-- Prove2me | solution 1 for MSTCuts2027.Parallel.dac_shared_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:20:44.510628+00:00
-- url     : https://prove2.me/submissions/43163d83-ad89-4a00-b041-2013f7298d8d

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
import Theorems.hex_bb.hex_88.Thm_MSTCuts2027_Parallel_Impl_prune_node_spec
import Theorems.hex_e5.hex_11.Thm_MSTCuts2027_Parallel_Impl_prune_one_spec
import Theorems.hex_c7.hex_67.Thm_MSTCuts2027_Parallel_Impl_assign_node_spec

open MSTCuts2027.Parallel Prog

namespace SharedAux
open MSTCuts2027.Parallel.Impl

private theorem word_mem_assignCells {n x a : ℕ} {B : Finset (Fin n)} (hx : x < n)
    (h : Loc.word a ∈ assignCells n x B) : 1 ≤ a ∧ a < 1 + n * n := by
  obtain ⟨e, -, h⟩ := h
  rcases h with h | h | h | h <;> simp only [Loc.word.injEq, reduceCtorEq] at h
  · subst h; exact ⟨one_le_tableAddr _ _, tableAddr_lt hx e.2⟩
  · subst h; exact ⟨one_le_tableAddr _ _, tableAddr_lt e.2 hx⟩

private theorem tree_notin {n x a : ℕ} {B : Finset (Fin n)} (hx : x < n) (ha : treeBase n ≤ a) :
    Loc.word a ∉ assignCells n x B := fun h => by
  have := word_mem_assignCells hx h; have := table_lt_treeBase (n := n); omega

private theorem cut_notin {n x a : ℕ} {B : Finset (Fin n)} (hx : x < n) (ha : cutBase n ≤ a) :
    Loc.word a ∉ assignCells n x B := fun h => by
  have := word_mem_assignCells hx h; have := table_lt_treeBase (n := n)
  have := treeBase_le_cutBase (n := n); omega

private theorem zero_notin {n x : ℕ} {B : Finset (Fin n)} (hx : x < n) :
    Loc.word 0 ∉ assignCells n x B := fun h => by
  have := word_mem_assignCells hx h; omega

private theorem table_notin {n : ℕ} {x u v : Fin n} {B : Finset (Fin n)} (hu : u ∈ B) (hv : v ∈ B)
    (hx : x ∉ B) : Loc.word (tableAddr n u v) ∉ assignCells n x B := by
  rintro ⟨e, he, h⟩
  rcases h with h | h | h | h <;> simp only [Loc.word.injEq, reduceCtorEq] at h
  · have := tableAddr_inj v.2 e.2 h
    exact hx (by rw [show x = u from Fin.ext this.1.symm]; exact hu)
  · have := tableAddr_inj v.2 x.2 h
    exact hx (by rw [show x = v from Fin.ext this.2.symm]; exact hv)

private theorem lam_notin {n : ℕ} {x u v : Fin n} {B : Finset (Fin n)} (hu : u ∈ B) (hv : v ∈ B)
    (hx : x ∉ B) : Loc.real (lamAddr n u v) ∉ assignCells n x B := by
  rintro ⟨e, he, h⟩
  rcases h with h | h | h | h <;> simp only [Loc.real.injEq, reduceCtorEq] at h
  · have := lamAddr_inj v.2 e.2 h
    exact hx (by rw [show x = u from Fin.ext this.1.symm]; exact hu)
  · have := lamAddr_inj v.2 x.2 h
    exact hx (by rw [show x = v from Fin.ext this.2.symm]; exact hv)

private theorem wr_disj {n x l j i' e w' e' : ℕ} (hx : x < n) (he : e < n) (hw' : w' < n) (he' : e' < n)
    (h2 : e ≠ w') (hxe : x ≠ e) (hxw' : x ≠ w') (hxe' : x ≠ e') :
    Disjoint (assignNodeWrites n x e) (assignNodeReads n x l j i' w' e') := by
  rw [Finset.disjoint_left]
  intro ℓ h1 h2'
  simp only [assignNodeWrites, assignNodeReads, Finset.mem_insert, Finset.mem_singleton] at h1 h2'
  have b1 := tableAddr_lt hx he; have b2 := tableAddr_lt he hx
  have t0 := table_lt_treeBase (n := n)
  have q1 := treeAddr_ge (n := n) x l j (2*i'); have q2 := treeAddr_ge (n := n) x l j (2*i'+1)
  have q3 := treeAddr_ge (n := n) x l (j+1) i'
  have o1 := one_le_tableAddr (n:=n) x e; have o2 := one_le_tableAddr (n:=n) e x
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2' with h | h | h | h | h | h | h | h <;>
    simp only [Loc.word.injEq, Loc.real.injEq, reduceCtorEq] at h <;>
    first | omega | (have := tableAddr_inj (by omega) (by omega) h; omega) |
      (have := lamAddr_inj (by omega) (by omega) h; omega)

private theorem ww_disj {n x e e' : ℕ} (hx : x < n) (he : e < n) (he' : e' < n)
    (h1 : e ≠ e') (hxe : x ≠ e) (hxe' : x ≠ e') :
    Disjoint (assignNodeWrites n x e) (assignNodeWrites n x e') := by
  rw [Finset.disjoint_left]
  intro ℓ h1' h2'
  simp only [assignNodeWrites, Finset.mem_insert, Finset.mem_singleton] at h1' h2'
  rcases h1' with rfl | rfl | rfl | rfl <;> rcases h2' with h | h | h | h <;>
    simp only [Loc.word.injEq, Loc.real.injEq, reduceCtorEq] at h <;>
    first | omega | (have := tableAddr_inj (by omega) (by omega) h; omega) |
      (have := lamAddr_inj (by omega) (by omega) h; omega)

private theorem lt_wm {n : ℕ} (P : Oracle ℝ n) {k : ℕ} (h : k ≤ n + 2) : k ≤ (machine P).wordMax := by
  show k ≤ wordBound n
  unfold wordBound
  calc k ≤ n + 2 := by omega
    _ ≤ (n + 2) ^ 6 := Nat.le_self_pow (by norm_num) _


private theorem node_finish' {n : ℕ} (P : Oracle ℝ n) {σ σ1 : Store ℝ} {x : Fin n}
    {l : ℕ} {L : List (Fin n)} (hx : x ∉ L)
    (hag : ∀ a, Loc.word a ∉ assignCells n x L.toFinset → σ1.mem a = σ.mem a)
    (hσ1 : IsReady n σ1) {j i : ℕ} (hl : l < n) (hj : j + 1 < n) (hi : 2 * i + 1 < n)
    (w e : Fin n) (hwL : w ∈ L) (heL : e ∈ L) (hwe : w ≠ e)
    (hwj : σ.mem (treeAddr n x l (j + 1) i) = ((w : ℕ) : ℤ))
    (hch : (σ.mem (treeAddr n x l j (2 * i)) = ((w : ℕ) : ℤ) ∧
        σ.mem (treeAddr n x l j (2 * i + 1)) = ((e : ℕ) : ℤ)) ∨
      (σ.mem (treeAddr n x l j (2 * i)) = ((e : ℕ) : ℤ) ∧
        σ.mem (treeAddr n x l j (2 * i + 1)) = ((w : ℕ) : ℤ)))
    (vars : ℕ → ℤ)
    (hv0 : vars 0 = ((x : ℕ) : ℤ)) (hv1 : vars 1 = (l : ℤ)) (hv2 : vars 2 = (j : ℤ))
    (hv4 : vars 4 = (i : ℤ)) :
    ∃ o, Runs (machine P) algorithms
        (.call pAssignNode [.var 0, .var 1, .var 2, .var 4]) σ1 vars o ∧
      o.writes = assignNodeWrites n x e ∧ o.reads ⊆ assignNodeReads n x l j i w e ∧
      o.work ≤ 21 ∧ o.depth ≤ 21 := by
  have hxn := x.2; have hwn := w.2; have hen := e.2
  have hxw' : (x : ℕ) ≠ w := fun h => hx (by rw [show x = w from Fin.ext h]; exact hwL)
  have hxe' : (x : ℕ) ≠ e := fun h => hx (by rw [show x = e from Fin.ext h]; exact heL)
  have hwe' : (w : ℕ) ≠ e := fun h => hwe (Fin.ext h)
  have htr : ∀ j' i', σ1.mem (treeAddr n x l j' i') = σ.mem (treeAddr n x l j' i') :=
    fun j' i' => hag _ (tree_notin hxn (treeAddr_ge _ _ _ _))
  obtain ⟨o, ho, -, -, hrd, hwr, hwk, hdp⟩ := assign_node_spec n P σ1 x l j i w e hσ1 hxn hl hj
    hi hwn hen hxw' hxe' hwe' (by rw [htr]; exact hwj) (by rw [htr, htr]; exact hch)
  have hev : EvalListTo (machine P) σ1 vars [.var 0, .var 1, .var 2, .var 4]
      [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (i : ℤ)] ∅ := by
    refine evalListTo_cons (evalTo_natVar hv0 ?_) (evalListTo_cons (evalTo_natVar hv1 ?_)
      (evalListTo_cons (evalTo_natVar hv2 ?_) (evalListTo_cons (evalTo_natVar hv4 ?_)
        evalListTo_nil)))
    all_goals exact lt_wm P (by omega)
  obtain ⟨o', ho', hq⟩ := spec_call_halts (Q := fun o' => o'.writes = assignNodeWrites n x e ∧
      o'.reads ⊆ assignNodeReads n x l j i w e ∧ o'.work ≤ 21 ∧ o'.depth ≤ 21) hev ⟨o, ho, rfl⟩ (by
    rintro o'' rfl r hr
    have hr0 : r = ∅ := Finset.subset_empty.1 hr
    subst hr0
    exact ⟨hwr, by simpa using hrd, by dsimp only; omega, by dsimp only; omega⟩)
  exact ⟨o', ho', hq⟩

theorem node_data' {n : ℕ} {σ : Store ℝ} {x : Fin n} {l : ℕ}
    {L : List (Fin n)} (hL : L.Nodup) (htree : IsRecursionTree σ.mem x l L)
    {j i : ℕ} (hj : j < Nat.clog 2 L.length)
    (hi : 2 * i + 1 < roundSize L.length j) :
    ∃ (w e : Fin n) (ke kw : ℕ), ((ke = 2 * i ∧ kw = 2 * i + 1) ∨ (ke = 2 * i + 1 ∧ kw = 2 * i)) ∧
      w ∈ L ∧ e ∈ L ∧ w ≠ e ∧ σ.mem (treeAddr n x l (j + 1) i) = ((w : ℕ) : ℤ) ∧
      σ.mem (treeAddr n x l j ke) = ((e : ℕ) : ℤ) ∧ σ.mem (treeAddr n x l j kw) = ((w : ℕ) : ℤ) := by
  have hJ := le_refl (Nat.clog 2 L.length)
  obtain ⟨u, v, p, hu, hv, hp, hw⟩ := (htree.2 j hj).1 i hi
  have hne := tree_entries_ne htree hJ hL (le_of_lt hj) (by omega : 2 * i < _) hi
    (by omega : 2 * i ≠ 2 * i + 1)
  rw [hu, hv] at hne
  have huv : u ≠ v := fun h => hne (by rw [h])
  obtain ⟨u', hu'L, hu'⟩ := tree_entry_mem htree hJ (le_of_lt hj)
    (by omega : 2 * i < roundSize L.length j)
  obtain ⟨v', hv'L, hv'⟩ := tree_entry_mem htree hJ (le_of_lt hj) hi
  have huL : u ∈ L := by
    have : u = u' := Fin.ext (by rw [hu] at hu'; exact_mod_cast hu')
    rw [this]; exact hu'L
  have hvL : v ∈ L := by
    have : v = v' := Fin.ext (by rw [hv] at hv'; exact_mod_cast hv')
    rw [this]; exact hv'L
  rcases survivor_cases σ.mem p x u v with hs | hs
  · rw [hs] at hw
    exact ⟨u, v, 2 * i + 1, 2 * i, Or.inr ⟨rfl, rfl⟩, huL, hvL, huv, hw, hv, hu⟩
  · rw [hs] at hw
    exact ⟨v, u, 2 * i, 2 * i + 1, Or.inl ⟨rfl, rfl⟩, hvL, huL, huv.symm, hw, hu, hv⟩

private theorem sum_work_le (G : ℕ → Outcome ℝ) (B : ℕ) : ∀ m, (∀ i < m, (G i).work ≤ B) →
    (((List.range m).map G).map Outcome.work).sum ≤ m * B := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    rw [List.range_succ]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    rw [Nat.succ_mul]; omega


theorem loop_main' {n : ℕ} (P : Oracle ℝ n) (σ : Store ℝ) (x : Fin n)
    (l : ℕ) (L : List (Fin n)) (hσ : IsReady n σ) (hLne : L ≠ [])
    (hL : L.Nodup) (hln : l + L.length ≤ n) (hx : x ∉ L)
    (htree : IsRecursionTree σ.mem x l L) :
    ∀ k j, Nat.clog 2 L.length - j = k → j ≤ Nat.clog 2 L.length →
    ∃ o, Halts (machine P) algorithms Prog.pAssignLoop
        [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (roundSize L.length j : ℤ)] σ o ∧
      (∀ ℓ ∈ o.writes, ℓ ∈ assignCells n x L.toFinset) ∧
      (∀ ℓ ∈ o.reads, ℓ = Loc.word 0 ∨ ℓ ∈ treeCells n x l ∨
        ℓ ∈ tableCells n {x} L.toFinset ∨ ℓ ∈ tableCells n L.toFinset L.toFinset ∨
        ℓ ∈ lamCells n {x} L.toFinset ∨ ℓ ∈ lamCells n L.toFinset L.toFinset) ∧
      o.work ≤ 24 * roundSize L.length j ∧ o.depth ≤ 24 * (Nat.clog 2 L.length - j + 1) := by
  have hs1 : 1 ≤ L.length := by
    rcases L with _ | ⟨a, L⟩
    · exact absurd rfl hLne
    · simp
  have hxn := x.2
  have hl : l < n := by omega
  have hsn : L.length ≤ n := by omega
  have hclog : Nat.clog 2 L.length < n := clog_lt_of_le hsn (by omega)
  have hxL : ∀ y ∈ L, (x : ℕ) ≠ y := fun y hy h => hx (by rw [show x = y from Fin.ext h]; exact hy)
  intro k
  induction k with
  | zero =>
    intro j hk hj
    have hjc : j = Nat.clog 2 L.length := by omega
    subst hjc
    have hc : roundSize L.length (Nat.clog 2 L.length) = 1 := roundSize_clog hs1
    apply spec_of_halts (body := assignLoopBody) rfl
    have hcond := evalTo_le (S := ∅) (evalTo_natVar (M := machine P) (σ := σ)
      (vars := frame [((x : ℕ) : ℤ), (l : ℤ), (Nat.clog 2 L.length : ℤ),
        (roundSize L.length (Nat.clog 2 L.length) : ℤ)]) (i := 3) rfl (lt_wm P (by omega)))
      (evalTo_natConst 1 (lt_wm P (by omega)))
    refine spec_ite hcond ?_
    rw [if_pos (by rw [hc]; simp)]
    refine spec_skip ?_
    intro r hr
    rw [Finset.subset_empty.1 hr]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ℓ hℓ; simp at hℓ
    · intro ℓ hℓ; simp at hℓ
    · dsimp only; omega
    · dsimp only; omega
  | succ k ih =>
    intro j hk hj
    have hjc : j < Nat.clog 2 L.length := by omega
    have hc1' : 1 < roundSize L.length j := one_lt_roundSize hs1 hjc
    have hcs' : roundSize L.length j ≤ L.length := roundSize_le_self _ j
    have hcarry0 := (htree.2 j hjc).2
    generalize hc_def : roundSize L.length j = c at hc1' hcs' hcarry0 ⊢
    have hc' : roundSize L.length (j + 1) = (c + 1) / 2 := by rw [← hc_def]; rfl
    obtain ⟨o1, hH1, hW1, hR1, hwk1, hdp1⟩ := ih (j + 1) (by omega) (by omega)
    have hag : ∀ a, Loc.word a ∉ assignCells n x L.toFinset → o1.store.mem a = σ.mem a :=
      fun a ha => hH1.frame_mem (fun h => ha (hW1 _ h))
    have hσ1 : IsReady n o1.store := isReady_of_halts hσ hH1 (fun h => zero_notin hxn (hW1 _ h))
    have hent : ∀ p q, p < c → q < c → p ≠ q →
        σ.mem (treeAddr n x l j p) ≠ σ.mem (treeAddr n x l j q) :=
      fun p q hp hq hpq => tree_entries_ne htree le_rfl hL (le_of_lt hjc) (by omega) (by omega) hpq
    have hnd : ∀ i, ∃ (w e : Fin n) (ke kw : ℕ) (o : Outcome ℝ), 2 * i + 1 < c →
        (((ke = 2 * i ∧ kw = 2 * i + 1) ∨ (ke = 2 * i + 1 ∧ kw = 2 * i)) ∧ w ∈ L ∧ e ∈ L ∧
        w ≠ e ∧ σ.mem (treeAddr n x l (j + 1) i) = ((w : ℕ) : ℤ) ∧
        σ.mem (treeAddr n x l j ke) = ((e : ℕ) : ℤ) ∧
        σ.mem (treeAddr n x l j kw) = ((w : ℕ) : ℤ) ∧
        Runs (machine P) algorithms (.call pAssignNode [.var 0, .var 1, .var 2, .var 4]) o1.store
          (Function.update (frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)]) 4
            (((0 : ℕ) : ℤ) + (i : ℤ))) o ∧
        o.writes = assignNodeWrites n x e ∧ o.reads ⊆ assignNodeReads n x l j i w e ∧
        o.work ≤ 21 ∧ o.depth ≤ 21) := by
      intro i
      by_cases hi : 2 * i + 1 < c
      · obtain ⟨w, e, ke, kw, hk, hwL, heL, hwe, hwj, hke, hkw⟩ :=
          node_data' hL htree hjc (by rw [hc_def]; exact hi)
        obtain ⟨o, ho, hrest⟩ := node_finish' P hx hag hσ1 hl (by omega) (by omega) w e
          hwL heL hwe hwj (by
            rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨hke, hkw⟩
            · exact Or.inl ⟨hkw, hke⟩)
          (Function.update (frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)]) 4
            (((0 : ℕ) : ℤ) + (i : ℤ))) (by simp [frame]) (by simp [frame])
          (by simp [frame]) (by simp)
        exact ⟨w, e, ke, kw, o, fun _ => ⟨hk, hwL, heL, hwe, hwj, hke, hkw, ho, hrest⟩⟩
      · exact ⟨x, x, 0, 0, ⟨σ, fun _ => 0, ∅, ∅, 0, 0⟩, fun h => absurd h hi⟩
    choose W E KE KW G hG using hnd
    have hcomp : ((List.range (c / 2)).map G).Pairwise Compatible := by
      rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem ?_
      intro a b ha hb hab
      rw [List.mem_range] at ha hb
      obtain ⟨hka, hwLa, heLa, -, -, hkea, hkwa, -, hwra, hrda, -⟩ := hG a (by omega)
      obtain ⟨hkb, hwLb, heLb, -, -, hkeb, hkwb, -, hwrb, hrdb, -⟩ := hG b (by omega)
      have d1 : ((E a : Fin n) : ℕ) ≠ E b := fun h => hent (KE a) (KE b) (by omega) (by omega)
        (by omega) (by rw [hkea, hkeb, h])
      have d2 : ((E a : Fin n) : ℕ) ≠ W b := fun h => hent (KE a) (KW b) (by omega) (by omega)
        (by omega) (by rw [hkea, hkwb, h])
      have d3 : ((E b : Fin n) : ℕ) ≠ W a := fun h => hent (KE b) (KW a) (by omega) (by omega)
        (by omega) (by rw [hkeb, hkwa, h])
      refine ⟨?_, ?_, ?_⟩
      · rw [hwra, hwrb]
        exact ww_disj hxn (E a).2 (E b).2 d1 (hxL _ heLa) (hxL _ heLb)
      · rw [hwra]
        exact Disjoint.mono_right hrdb (wr_disj hxn (E a).2 (W b).2 (E b).2 d2 (hxL _ heLa)
          (hxL _ hwLb) (hxL _ heLb))
      · rw [hwrb]
        exact Disjoint.mono_left hrda (wr_disj hxn (E b).2 (W a).2 (E a).2 d3 (hxL _ heLb)
          (hxL _ hwLa) (hxL _ heLa)).symm
    have hdisj := compatible_pairwise_disjoint hcomp
    have hmemouts : ∀ o ∈ (List.range (c / 2)).map G, ∃ i < c / 2, o = G i := by
      intro o ho
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ho
      exact ⟨i, List.mem_range.1 hi, rfl⟩
    have hv3 : frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)] 3 = (c : ℤ) := rfl
    apply spec_of_halts (body := assignLoopBody) rfl
    have hcond := evalTo_le (S := ∅) (evalTo_natVar (M := machine P) (σ := σ) hv3
      (lt_wm P (by omega))) (evalTo_natConst 1 (lt_wm P (by omega)))
    refine spec_ite hcond ?_
    have h0 : (if (c : ℤ) ≤ ((1 : ℕ) : ℤ) then (1 : ℤ) else 0) = 0 := if_neg (by push_cast; omega)
    rw [h0, if_neg (by simp)]
    have hargs : EvalListTo (machine P) σ (frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)])
        [.var 0, .var 1, .var 2 + 1, (.var 3 + 1) / 2]
        [((x : ℕ) : ℤ), (l : ℤ), ((j + 1 : ℕ) : ℤ), ((roundSize L.length (j + 1) : ℕ) : ℤ)] ∅ := by
      rw [hc']
      exact evalListTo_cons (evalTo_natVar rfl (lt_wm P (by omega)))
        (evalListTo_cons (evalTo_natVar rfl (lt_wm P (by omega)))
          (evalListTo_cons (evalTo_natAdd (evalTo_natVar rfl (lt_wm P (by omega)))
            (evalTo_natConst 1 (lt_wm P (by omega))) (lt_wm P (by omega)))
            (evalListTo_cons (evalTo_natDiv (evalTo_natAdd (evalTo_natVar rfl (lt_wm P (by omega)))
              (evalTo_natConst 1 (lt_wm P (by omega))) (lt_wm P (by omega)))
              (evalTo_natConst 2 (lt_wm P (by omega))) (lt_wm P (by omega))) evalListTo_nil)))
    refine spec_seq (spec_call_halts hargs ⟨o1, hH1, rfl⟩ ?_)
    rintro _ rfl r1 hr1
    obtain rfl := Finset.subset_empty.1 hr1
    dsimp only
    have hlo : EvalTo (machine P) o1.store (frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)])
        0 ((0 : ℕ) : ℤ) ∅ := evalTo_natConst 0 (lt_wm P (by omega))
    have hhi : EvalTo (machine P) o1.store (frame [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (c : ℤ)])
        (.var 3 / 2) ((c / 2 : ℕ) : ℤ) ∅ :=
      evalTo_natDiv (evalTo_natVar hv3 (lt_wm P (by omega))) (evalTo_natConst 2 (lt_wm P (by omega)))
        (lt_wm P (by omega))
    have hm : (((c / 2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)).toNat = c / 2 := by
      simp only [Nat.cast_zero, sub_zero, Int.toNat_natCast]
    refine spec_parFor hlo hhi G ?_ (by rw [hm]; exact hcomp) ?_
    · rw [hm]
      intro i hi
      exact (hG i (by omega)).2.2.2.2.2.2.2.1
    rw [hm]
    intro r2 hr2 r0 hr0
    obtain rfl := Finset.subset_empty.1 hr2
    obtain rfl := Finset.subset_empty.1 hr0
    simp only [parOutcome]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ℓ hℓ
      rcases Finset.mem_union.1 hℓ with h | h
      · exact hW1 _ h
      · rcases (mem_foldl_union Outcome.writes ℓ _ _).1 h with h | ⟨o, ho, h⟩
        · simp at h
        · obtain ⟨i, hi, rfl⟩ := hmemouts o ho
          obtain ⟨-, -, heL, -, -, -, -, -, hwr, -⟩ := hG i (by omega)
          rw [hwr] at h
          simp only [assignNodeWrites, Finset.mem_insert, Finset.mem_singleton] at h
          exact ⟨E i, List.mem_toFinset.2 heL, h⟩
    · intro ℓ hℓ
      simp only [Finset.empty_union, Finset.mem_union] at hℓ
      rcases hℓ with h | h
      · exact hR1 _ h
      · rcases (mem_foldl_union Outcome.reads ℓ _ _).1 h with h | ⟨o, ho, h⟩
        · simp at h
        · obtain ⟨i, hi, rfl⟩ := hmemouts o ho
          obtain ⟨-, hwL, heL, -, -, -, -, -, -, hrd, -⟩ := hG i (by omega)
          have h' := hrd h
          simp only [assignNodeReads, Finset.mem_insert, Finset.mem_singleton] at h'
          rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · left; rfl
          · right; left; exact ⟨j, by omega, 2 * i, by omega, rfl⟩
          · right; left; exact ⟨j, by omega, 2 * i + 1, by omega, rfl⟩
          · right; left; exact ⟨j + 1, by omega, i, by omega, rfl⟩
          · right; right; left
            exact ⟨x, Finset.mem_singleton_self _, W i, List.mem_toFinset.2 hwL, rfl⟩
          · right; right; right; left
            exact ⟨W i, List.mem_toFinset.2 hwL, E i, List.mem_toFinset.2 heL, rfl⟩
          · right; right; right; right; left
            exact ⟨x, Finset.mem_singleton_self _, W i, List.mem_toFinset.2 hwL, rfl⟩
          · right; right; right; right; right
            exact ⟨W i, List.mem_toFinset.2 hwL, E i, List.mem_toFinset.2 heL, rfl⟩
    · have hsum := sum_work_le G 21 (c / 2) (fun i hi => (hG i (by omega)).2.2.2.2.2.2.2.2.2.2.1)
      rw [hc'] at hwk1
      have : (c + 1) / 2 + c / 2 = c := by omega
      have : 1 ≤ c / 2 := by omega
      nlinarith
    · have hmax : List.foldr max 0 (List.map Outcome.depth (List.map G (List.range (c / 2)))) ≤ 21 := by
        refine foldr_max_le (fun t ht => ?_)
        simp only [List.mem_map, List.mem_range] at ht
        obtain ⟨o, ⟨i, hi, rfl⟩, rfl⟩ := ht
        exact (hG i (by omega)).2.2.2.2.2.2.2.2.2.2.2
      omega


theorem roundsBase_le_wordBound (n : ℕ) : roundsBase n ≤ wordBound n := by
  unfold wordBound
  apply pow6_bound
  unfold roundsBase cutBase treeBase
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  nlinarith [hq]

theorem prune_node_data {n : ℕ} {F : Finset (Fin n) → ℝ} (P : Oracle ℝ n) {L : List (Fin n)}
    {x : Fin n} {l : ℕ} (hLne : L ≠ []) (hL : L.Nodup) (hln : l + L.length ≤ n) {τ : Store ℝ}
    (hτ : IsReady n τ) (hT : TableOK F τ L.toFinset) {j i : ℕ} (hj : j < Nat.clog 2 L.length)
    (hi : 2 * i + 1 < roundSize L.length j) (htr : TreeUpTo τ.mem x l L j) :
    ∃ (u v : Fin n) (p : ℕ) (o : Outcome ℝ),
      τ.mem (treeAddr n x l j (2 * i)) = ((u : ℕ) : ℤ) ∧
      τ.mem (treeAddr n x l j (2 * i + 1)) = ((v : ℕ) : ℤ) ∧
      τ.mem (tableAddr n u v) = (p : ℤ) ∧ cutBase n ≤ p ∧
      Halts (machine P) algorithms Prog.pPruneNode
        [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (i : ℤ)] τ o ∧
      o.work ≤ 10 ∧ o.depth ≤ 10 ∧
      o.reads ⊆ pruneNodeReads n x l j i u v p ∧
      o.writes = {Loc.word (treeAddr n x l (j + 1) i)} := by
  have hs1 : 1 ≤ L.length := List.length_pos_iff.2 hLne
  have hl : l < n := by omega
  have hsn : L.length ≤ n := by omega
  have hclog : Nat.clog 2 L.length < n := clog_lt_of_le hsn (by omega)
  have hrs := roundSize_le_self L.length j
  obtain ⟨u, huL, hu⟩ := tree_entry_mem htr (le_of_lt hj) le_rfl
    (show 2 * i < roundSize L.length j by omega)
  obtain ⟨v, hvL, hv⟩ := tree_entry_mem htr (le_of_lt hj) le_rfl hi
  have hne := tree_entries_ne htr (le_of_lt hj) hL le_rfl
    (show 2 * i < roundSize L.length j by omega) hi (by omega : 2 * i ≠ 2 * i + 1)
  have huv : u ≠ v := fun h => hne (by rw [hu, hv, h])
  obtain ⟨p, h1, h2, h3, -⟩ := hT u (List.mem_toFinset.2 huL) v (List.mem_toFinset.2 hvL) huv
  have hpW : p + n ≤ wordBound n := le_trans h3 (roundsBase_le_wordBound n)
  obtain ⟨o, ho, -, hrd, hwr, hwk, hdp⟩ := Impl.prune_node_spec n P τ x l j i u v p hτ x.2 hl
    (by omega) (by omega) u.2 v.2 hu hv h1 hpW
  exact ⟨u, v, p, o, hu, hv, h1, h2, ho, hwk, hdp, hrd, hwr⟩

theorem prune_wr {n x l j i i' u v p : ℕ} (hl : l < n) (hj : j + 1 < n) (hi : i < n)
    (hi' : 2 * i' + 1 < n) (hii : i ≠ i') (hx : x < n) (hu : u < n) (hv : v < n)
    (hp : cutBase n ≤ p) :
    Loc.word (treeAddr n x l (j + 1) i) ∉ pruneNodeReads n x l j i' u v p := by
  intro h
  simp only [pruneNodeReads, Finset.mem_insert, Finset.mem_singleton, Loc.word.injEq] at h
  have t1 := treeAddr_ge (n := n) x l (j + 1) i
  have t2 := treeAddr_lt (n := n) hx hl hj hi
  have t3 := table_lt_treeBase (n := n)
  have t4 := tableAddr_lt hu hv
  rcases h with h | h | h | h | h | h | h
  · omega
  · have := treeAddr_inj hl hj hi hl (by omega) (by omega) h; omega
  · have := treeAddr_inj hl hj hi hl (by omega) (by omega) h; omega
  · omega
  · omega
  · omega
  · have := treeAddr_inj hl hj hi hl hj (by omega) h; omega

theorem pw_disj {n : ℕ} {x x' : Fin n} {l : ℕ} (hl : l < n) (hxx : x ≠ x') {ℓ : Loc}
    (h : ℓ ∈ treeCells n x l ∨ ℓ = Loc.word (roundsAddr n x l))
    (h' : ℓ ∈ treeCells n x' l ∨ ℓ = Loc.word (roundsAddr n x' l)) : False := by
  have c1 := cutBase_le_roundsBase (n := n)
  rcases h with ⟨j, hj, i, hi, rfl⟩ | rfl <;> rcases h' with ⟨j', hj', i', hi', h⟩ | h <;>
    simp only [Loc.word.injEq] at h
  · exact hxx (Fin.ext (treeAddr_inj hl hj hi hl hj' hi' h).1)
  · have := treeAddr_lt (n := n) x.2 hl hj hi; have := roundsAddr_ge (n := n) (x' : ℕ) l; omega
  · have := treeAddr_lt (n := n) x'.2 hl hj' hi'; have := roundsAddr_ge (n := n) (x : ℕ) l; omega
  · exact hxx (Fin.ext (roundsAddr_inj hl hl h).1)

theorem pr_disj {n : ℕ} {F : Finset (Fin n) → ℝ} {τ : Store ℝ} {L : List (Fin n)}
    {x x' : Fin n} {l : ℕ} (hT : TableOK F τ L.toFinset) (hl : l < n) (hxx : x ≠ x') {ℓ : Loc}
    (h : ℓ ∈ treeCells n x l ∨ ℓ = Loc.word (roundsAddr n x l))
    (h' : ℓ ∈ SharedLoc n ∨ ℓ ∈ treeCells n x' l ∨ ℓ ∈ tableCells n L.toFinset L.toFinset ∨
      ℓ ∈ ptrCells n τ.mem L.toFinset) : False := by
  have hA : ∃ a, ℓ = Loc.word a ∧ treeBase n ≤ a ∧ (a < cutBase n ∨ roundsBase n ≤ a) := by
    rcases h with ⟨j, hj, i, hi, rfl⟩ | rfl
    · exact ⟨_, rfl, treeAddr_ge _ _ _ _, Or.inl (treeAddr_lt x.2 hl hj hi)⟩
    · exact ⟨_, rfl, le_trans treeBase_le_cutBase (le_trans cutBase_le_roundsBase
        (roundsAddr_ge _ _)), Or.inr (roundsAddr_ge _ _)⟩
  obtain ⟨a, ha, ha1, ha2⟩ := hA
  have c0 := table_lt_treeBase (n := n)
  have c1 := treeBase_le_cutBase (n := n)
  rcases h' with hs | ht | htb | hp
  · subst ha
    rcases hs with h2 | ⟨k, hk, h2⟩ <;> simp only [Loc.word.injEq] at h2
    · omega
    · have := ordAddr_lt (n := n) hk; omega
  · exact pw_disj hl hxx h (Or.inl ht)
  · subst ha
    obtain ⟨u, -, v, -, h2⟩ := htb
    simp only [Loc.word.injEq] at h2
    have := tableAddr_lt u.2 v.2; omega
  · subst ha
    obtain ⟨u, hu, v, hv, huv, w, hw, h2⟩ := hp
    obtain ⟨p, e1, e2, e3, -⟩ := hT u hu v hv huv
    rw [e1, Int.toNat_natCast] at h2
    simp only [Loc.word.injEq] at h2
    omega

theorem assign_node_full {n : ℕ} (P : Oracle ℝ n) {τ : Store ℝ} {x : Fin n} {l : ℕ}
    {L : List (Fin n)} (hτ : IsReady n τ) (hLne : L ≠ []) (hL : L.Nodup) (hln : l + L.length ≤ n)
    (hx : x ∉ L) (htree : IsRecursionTree τ.mem x l L) {j i : ℕ} (hj : j < Nat.clog 2 L.length)
    (hi : 2 * i + 1 < roundSize L.length j) :
    ∃ (w e : Fin n) (ke kw : ℕ) (o : Outcome ℝ),
      ((ke = 2 * i ∧ kw = 2 * i + 1) ∨ (ke = 2 * i + 1 ∧ kw = 2 * i)) ∧ w ∈ L ∧ e ∈ L ∧
      τ.mem (treeAddr n x l (j + 1) i) = ((w : ℕ) : ℤ) ∧
      τ.mem (treeAddr n x l j ke) = ((e : ℕ) : ℤ) ∧ τ.mem (treeAddr n x l j kw) = ((w : ℕ) : ℤ) ∧
      Halts (machine P) algorithms Prog.pAssignNode
        [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (i : ℤ)] τ o ∧
      o.reads ⊆ assignNodeReads n x l j i w e ∧ o.writes = assignNodeWrites n x e ∧
      o.work ≤ 20 ∧ o.depth ≤ 20 := by
  have hs1 : 1 ≤ L.length := List.length_pos_iff.2 hLne
  have hl : l < n := by omega
  have hsn : L.length ≤ n := by omega
  have hclog : Nat.clog 2 L.length < n := clog_lt_of_le hsn (by omega)
  have hrs := roundSize_le_self L.length j
  obtain ⟨w, e, ke, kw, hk, hwL, heL, hwe, hwj, hke, hkw⟩ := node_data' hL htree hj hi
  have hxw' : (x : ℕ) ≠ w := fun h => hx (by rw [show x = w from Fin.ext h]; exact hwL)
  have hxe' : (x : ℕ) ≠ e := fun h => hx (by rw [show x = e from Fin.ext h]; exact heL)
  have hwe' : (w : ℕ) ≠ e := fun h => hwe (Fin.ext h)
  obtain ⟨o, ho, -, -, hrd, hwr, hwk, hdp⟩ := Impl.assign_node_spec n P τ x l j i w e hτ x.2 hl
    (by omega) (by omega) w.2 e.2 hxw' hxe' hwe' hwj (by
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨hke, hkw⟩
      · exact Or.inl ⟨hkw, hke⟩)
  exact ⟨w, e, ke, kw, o, hk, hwL, heL, hwj, hke, hkw, ho, hrd, hwr, hwk, hdp⟩

theorem aw_ar_disj {n : ℕ} {x x' : Fin n} {l : ℕ} {L : List (Fin n)} (hx : x ∉ L) (hx' : x' ∉ L)
    (hxx : x ≠ x') {ℓ : Loc} (h : ℓ ∈ assignCells n x L.toFinset)
    (h' : ℓ = Loc.word 0 ∨ ℓ ∈ treeCells n x' l ∨
        ℓ ∈ tableCells n {x'} L.toFinset ∨ ℓ ∈ tableCells n L.toFinset L.toFinset ∨
        ℓ ∈ lamCells n {x'} L.toFinset ∨ ℓ ∈ lamCells n L.toFinset L.toFinset) : False := by
  have hxL : ∀ y ∈ L.toFinset, (x : ℕ) ≠ y := fun y hy h =>
    hx (by rw [show x = y from Fin.ext h]; exact List.mem_toFinset.1 hy)
  have hx'L : ∀ y ∈ L.toFinset, (x' : ℕ) ≠ y := fun y hy h =>
    hx' (by rw [show x' = y from Fin.ext h]; exact List.mem_toFinset.1 hy)
  have hxx' : (x : ℕ) ≠ x' := fun h => hxx (Fin.ext h)
  have c0 := table_lt_treeBase (n := n)
  have hxn := x.2; have hxn' := x'.2
  obtain ⟨e, he, h⟩ := h
  have := hxL e he; have := hx'L e he; have hen := e.2
  rcases h with rfl | rfl | rfl | rfl <;>
    rcases h' with h2 | ⟨j, hj, i, hi, h2⟩ | ⟨u, hu, v, hv, h2⟩ | ⟨u, hu, v, hv, h2⟩ |
      ⟨u, hu, v, hv, h2⟩ | ⟨u, hu, v, hv, h2⟩ <;>
    simp only [Loc.word.injEq, Loc.real.injEq, reduceCtorEq] at h2
  all_goals
    try have := congrArg Fin.val (Finset.mem_singleton.1 hu)
    try have := hxL _ hu
    try have := hx'L _ hu
    try have := hxL _ hv
    try have := hx'L _ hv
    try have := u.2
    try have := v.2
    try have := treeAddr_ge (n := n) (x' : ℕ) l j i
    try have := tableAddr_lt (n := n) x.2 e.2
    try have := tableAddr_lt (n := n) e.2 x.2
    try have := one_le_tableAddr (n := n) (x : ℕ) e
    try have := one_le_tableAddr (n := n) (e : ℕ) x
  all_goals first
    | omega
    | (have := tableAddr_inj (by omega) (by omega) h2; omega)
    | (have := lamAddr_inj (by omega) (by omega) h2; omega)

theorem aw_aw_disj {n : ℕ} {x x' : Fin n} {L : List (Fin n)} (hx : x ∉ L) (hx' : x' ∉ L)
    (hxx : x ≠ x') {ℓ : Loc} (h : ℓ ∈ assignCells n x L.toFinset)
    (h' : ℓ ∈ assignCells n x' L.toFinset) : False := by
  have hxL : ∀ y ∈ L.toFinset, (x : ℕ) ≠ y := fun y hy h =>
    hx (by rw [show x = y from Fin.ext h]; exact List.mem_toFinset.1 hy)
  have hx'L : ∀ y ∈ L.toFinset, (x' : ℕ) ≠ y := fun y hy h =>
    hx' (by rw [show x' = y from Fin.ext h]; exact List.mem_toFinset.1 hy)
  have hxx' : (x : ℕ) ≠ x' := fun h => hxx (Fin.ext h)
  have hxn := x.2; have hxn' := x'.2
  obtain ⟨e, he, h⟩ := h
  obtain ⟨e', he', h'⟩ := h'
  have := hxL e he; have := hx'L e he; have := hxL e' he'; have := hx'L e' he'
  have := e.2; have := e'.2
  rcases h with rfl | rfl | rfl | rfl <;> rcases h' with h2 | h2 | h2 | h2 <;>
    simp only [Loc.word.injEq, Loc.real.injEq, reduceCtorEq] at h2
  all_goals first
    | omega
    | (have := tableAddr_inj (by omega) (by omega) h2; omega)
    | (have := lamAddr_inj (by omega) (by omega) h2; omega)


end SharedAux

theorem solution :
    ∃ c : ℕ, ∀ (n : ℕ) (F : Finset (Fin n) → ℝ), IsSymmetricCutFunction F →
      ∀ (P : Oracle ℝ n) (l : ℕ) (L : List (Fin n)) (x : Fin n),
        L ≠ [] → L.Nodup → l + L.length ≤ n → x ∉ L →
        -- `DACPruneEdges`
        (∀ τ : Store ℝ, IsReady n τ → TableOK F τ L.toFinset →
          -- properties 1 and 3: a node of round `j` costs `O(1)` and uses only round `j` of `T(x)`
          (∀ j i, j < Nat.clog 2 L.length → 2 * i + 1 < roundSize L.length j →
            TreeUpTo τ.mem x l L j →
            ∃ (u v : Fin n) (p : ℕ) (o : Outcome ℝ),
              τ.mem (treeAddr n x l j (2 * i)) = ((u : ℕ) : ℤ) ∧
              τ.mem (treeAddr n x l j (2 * i + 1)) = ((v : ℕ) : ℤ) ∧
              τ.mem (tableAddr n u v) = (p : ℤ) ∧
              Halts (machine P) algorithms Prog.pPruneNode
                [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (i : ℤ)] τ o ∧
              o.work ≤ c ∧ o.depth ≤ c ∧
              o.reads ⊆ pruneNodeReads n x l j i u v p ∧
              o.writes = {Loc.word (treeAddr n x l (j + 1) i)}) ∧
          -- property 2: nodes of one round are independent
          (∀ j i i', j < Nat.clog 2 L.length → 2 * i + 1 < roundSize L.length j →
            2 * i' + 1 < roundSize L.length j → i ≠ i' → TreeUpTo τ.mem x l L j →
            ∀ o o' : Outcome ℝ,
              Halts (machine P) algorithms Prog.pPruneNode
                [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (i : ℤ)] τ o →
              Halts (machine P) algorithms Prog.pPruneNode
                [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (i' : ℤ)] τ o' →
              Compatible o o') ∧
          -- properties 4 and 5, given the vertex array
          (OrdOK τ l L →
            (∃ o : Outcome ℝ,
              Halts (machine P) algorithms Prog.pPruneOne
                [((x : ℕ) : ℤ), (l : ℤ), (L.length : ℤ)] τ o ∧
              o.work ≤ c * L.length ∧ o.depth ≤ c * (Nat.clog 2 L.length + 1) ∧
              o.store.mem (roundsAddr n x l) = (Nat.clog 2 L.length : ℤ)) ∧
            ∀ (x' : Fin n), x' ∉ L → x' ≠ x → ∀ o o' : Outcome ℝ,
              Halts (machine P) algorithms Prog.pPruneOne
                [((x : ℕ) : ℤ), (l : ℤ), (L.length : ℤ)] τ o →
              Halts (machine P) algorithms Prog.pPruneOne
                [((x' : ℕ) : ℤ), (l : ℤ), (L.length : ℤ)] τ o' →
              Compatible o o')) ∧
        -- `DACAssignMincut`
        (∀ τ : Store ℝ, IsReady n τ → IsRecursionTree τ.mem x l L →
          -- properties 1 and 3: a node costs `O(1)`, and uses only itself, its children and the
          -- pointer of the edge it stores, which the level above determined
          (∀ j i, j < Nat.clog 2 L.length → 2 * i + 1 < roundSize L.length j →
            ∃ (w e : Fin n) (o : Outcome ℝ),
              τ.mem (treeAddr n x l (j + 1) i) = ((w : ℕ) : ℤ) ∧
              ((τ.mem (treeAddr n x l j (2 * i)) = ((w : ℕ) : ℤ) ∧
                  τ.mem (treeAddr n x l j (2 * i + 1)) = ((e : ℕ) : ℤ)) ∨
               (τ.mem (treeAddr n x l j (2 * i)) = ((e : ℕ) : ℤ) ∧
                  τ.mem (treeAddr n x l j (2 * i + 1)) = ((w : ℕ) : ℤ))) ∧
              Halts (machine P) algorithms Prog.pAssignNode
                [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (i : ℤ)] τ o ∧
              o.work ≤ c ∧ o.depth ≤ c ∧
              o.reads ⊆ assignNodeReads n x l j i w e ∧
              o.writes = assignNodeWrites n x e) ∧
          -- property 2: nodes of one round are independent
          (∀ j i i', j < Nat.clog 2 L.length → 2 * i + 1 < roundSize L.length j →
            2 * i' + 1 < roundSize L.length j → i ≠ i' →
            ∀ o o' : Outcome ℝ,
              Halts (machine P) algorithms Prog.pAssignNode
                [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (i : ℤ)] τ o →
              Halts (machine P) algorithms Prog.pAssignNode
                [((x : ℕ) : ℤ), (l : ℤ), (j : ℤ), (i' : ℤ)] τ o' →
              Compatible o o') ∧
          -- property 4
          (∃ o : Outcome ℝ,
            Halts (machine P) algorithms Prog.pAssignLoop
              [((x : ℕ) : ℤ), (l : ℤ), 0, (L.length : ℤ)] τ o ∧
            o.work ≤ c * L.length ∧ o.depth ≤ c * (Nat.clog 2 L.length + 1)) ∧
          -- property 5
          (∀ (x' : Fin n), x' ∉ L → x' ≠ x → IsRecursionTree τ.mem x' l L →
            ∀ o o' : Outcome ℝ,
              Halts (machine P) algorithms Prog.pAssignLoop
                [((x : ℕ) : ℤ), (l : ℤ), 0, (L.length : ℤ)] τ o →
              Halts (machine P) algorithms Prog.pAssignLoop
                [((x' : ℕ) : ℤ), (l : ℤ), 0, (L.length : ℤ)] τ o' →
              Compatible o o')) := by
  obtain ⟨c1, hc1⟩ := Impl.prune_one_spec
  refine ⟨c1 + 24, ?_⟩
  intro n F hF P l L x hLne hL hln hx
  have hs1 : 1 ≤ L.length := List.length_pos_iff.2 hLne
  have hl : l < n := by omega
  have hsn : L.length ≤ n := by omega
  have hclog : Nat.clog 2 L.length < n := clog_lt_of_le hsn (by omega)
  have hxL : ∀ y ∈ L, (x : ℕ) ≠ y := fun y hy h => hx (by rw [show x = y from Fin.ext h]; exact hy)
  refine ⟨?_, ?_⟩
  · intro τ hτ hT
    refine ⟨?_, ?_, ?_⟩
    · intro j i hj hi htr
      obtain ⟨u, v, p, o, hu, hv, h1, -, ho, hwk, hdp, hrd, hwr⟩ :=
        SharedAux.prune_node_data P hLne hL hln hτ hT hj hi htr
      exact ⟨u, v, p, o, hu, hv, h1, ho, by omega, by omega, hrd, hwr⟩
    · intro j i i' hj hi hi' hii htr o o' ho ho'
      obtain ⟨u, v, p, o1, -, -, -, hp, ho1, -, -, hrd, hwr⟩ :=
        SharedAux.prune_node_data P hLne hL hln hτ hT hj hi htr
      obtain ⟨u', v', p', o2, -, -, -, hp', ho2, -, -, hrd', hwr'⟩ :=
        SharedAux.prune_node_data P hLne hL hln hτ hT hj hi' htr
      rw [ho.det ho1, ho'.det ho2]
      have hrs := roundSize_le_self L.length j
      have hj1 : j + 1 < n := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hwr, hwr', Finset.disjoint_singleton]
        intro h
        simp only [Loc.word.injEq] at h
        have := treeAddr_inj hl hj1 (by omega) hl hj1 (by omega) h
        omega
      · rw [hwr, Finset.disjoint_singleton_left]
        intro h
        exact SharedAux.prune_wr hl hj1 (by omega) (by omega) hii x.2 u'.2 v'.2 hp' (hrd' h)
      · rw [hwr', Finset.disjoint_singleton_right]
        intro h
        exact SharedAux.prune_wr hl hj1 (by omega) (by omega) (Ne.symm hii) x.2 u.2 v.2 hp (hrd h)
    · intro hO
      have hptr : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∃ p : ℕ, τ.mem (tableAddr n u v) = (p : ℤ) ∧
          cutBase n ≤ p ∧ p + n ≤ roundsBase n := by
        intro u hu v hv huv
        obtain ⟨p, h1, h2, h3, -⟩ := hT u (List.mem_toFinset.2 hu) v (List.mem_toFinset.2 hv) huv
        exact ⟨p, h1, h2, h3⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨o, hH, -, hrounds, -, -, hwork, hdepth⟩ := hc1 n P τ x l L hτ hLne hO hx hptr
        exact ⟨o, hH, le_trans hwork (Nat.mul_le_mul_right _ (by omega)),
          le_trans hdepth (Nat.mul_le_mul_right _ (by omega)), hrounds⟩
      · intro x' hx' hxx o o' ho ho'
        obtain ⟨o1, hH1, -, -, hw1, hr1, -, -⟩ := hc1 n P τ x l L hτ hLne hO hx hptr
        obtain ⟨o2, hH2, -, -, hw2, hr2, -, -⟩ := hc1 n P τ x' l L hτ hLne hO hx' hptr
        rw [ho.det hH1, ho'.det hH2]
        exact ⟨Finset.disjoint_left.2 fun ℓ h1 h2 =>
            SharedAux.pw_disj hl (Ne.symm hxx) (hw1 _ h1) (hw2 _ h2),
          Finset.disjoint_left.2 fun ℓ h1 h2 =>
            SharedAux.pr_disj hT hl (Ne.symm hxx) (hw1 _ h1) (hr2 _ h2),
          Finset.disjoint_left.2 fun ℓ h1 h2 =>
            SharedAux.pr_disj hT hl hxx (hw2 _ h2) (hr1 _ h1)⟩
  · intro τ hτ htree
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j i hj hi
      obtain ⟨w, e, ke, kw, o, hk, -, -, hwj, hke, hkw, ho, hrd, hwr, hwk, hdp⟩ :=
        SharedAux.assign_node_full P hτ hLne hL hln hx htree hj hi
      refine ⟨w, e, o, hwj, ?_, ho, by omega, by omega, hrd, hwr⟩
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨hke, hkw⟩
      · exact Or.inl ⟨hkw, hke⟩
    · intro j i i' hj hi hi' hii o o' ho ho'
      obtain ⟨w, e, ke, kw, o1, hk, hwL, heL, -, hke, hkw, ho1, hrd, hwr, -⟩ :=
        SharedAux.assign_node_full P hτ hLne hL hln hx htree hj hi
      obtain ⟨w', e', ke', kw', o2, hk', hwL', heL', -, hke', hkw', ho2, hrd', hwr', -⟩ :=
        SharedAux.assign_node_full P hτ hLne hL hln hx htree hj hi'
      rw [ho.det ho1, ho'.det ho2]
      have hent : ∀ p q, p < roundSize L.length j → q < roundSize L.length j → p ≠ q →
          τ.mem (treeAddr n x l j p) ≠ τ.mem (treeAddr n x l j q) :=
        fun p q hp hq hpq => tree_entries_ne htree le_rfl hL (le_of_lt hj) hp hq hpq
      have d1 : (e : ℕ) ≠ e' := fun h => hent ke ke' (by omega) (by omega) (by omega)
        (by rw [hke, hke', h])
      have d2 : (e : ℕ) ≠ w' := fun h => hent ke kw' (by omega) (by omega) (by omega)
        (by rw [hke, hkw', h])
      have d3 : (e' : ℕ) ≠ w := fun h => hent ke' kw (by omega) (by omega) (by omega)
        (by rw [hke', hkw, h])
      refine ⟨?_, ?_, ?_⟩
      · rw [hwr, hwr']
        exact SharedAux.ww_disj x.2 e.2 e'.2 d1 (hxL _ heL) (hxL _ heL')
      · rw [hwr]
        exact Disjoint.mono_right hrd' (SharedAux.wr_disj x.2 e.2 w'.2 e'.2 d2 (hxL _ heL)
          (hxL _ hwL') (hxL _ heL'))
      · rw [hwr']
        exact Disjoint.mono_left hrd (SharedAux.wr_disj x.2 e'.2 w.2 e.2 d3 (hxL _ heL')
          (hxL _ hwL) (hxL _ heL)).symm
    · obtain ⟨o, hH, -, -, hwk, hdp⟩ :=
        SharedAux.loop_main' P τ x l L hτ hLne hL hln hx htree _ 0 rfl (Nat.zero_le _)
      refine ⟨o, hH, le_trans hwk (Nat.mul_le_mul_right _ (by omega)),
        le_trans hdp (Nat.mul_le_mul_right _ (by omega))⟩
    · intro x' hx' hxx htree' o o' ho ho'
      obtain ⟨o1, hH1, hw1, hr1, -, -⟩ :=
        SharedAux.loop_main' P τ x l L hτ hLne hL hln hx htree _ 0 rfl (Nat.zero_le _)
      obtain ⟨o2, hH2, hw2, hr2, -, -⟩ :=
        SharedAux.loop_main' P τ x' l L hτ hLne hL hln hx' htree' _ 0 rfl (Nat.zero_le _)
      rw [ho.det hH1, ho'.det hH2]
      exact ⟨Finset.disjoint_left.2 fun ℓ h1 h2 =>
          SharedAux.aw_aw_disj hx hx' (Ne.symm hxx) (hw1 _ h1) (hw2 _ h2),
        Finset.disjoint_left.2 fun ℓ h1 h2 =>
          SharedAux.aw_ar_disj hx hx' (Ne.symm hxx) (hw1 _ h1) (hr2 _ h2),
        Finset.disjoint_left.2 fun ℓ h1 h2 =>
          SharedAux.aw_ar_disj hx' hx hxx (hw2 _ h2) (hr1 _ h1)⟩
