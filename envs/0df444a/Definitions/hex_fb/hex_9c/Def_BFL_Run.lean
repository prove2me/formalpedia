-- Prove2me | Definitions.hex_fb.hex_9c.Def_BFL_Run
-- name    : BFL_Run
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T22:39:14.751267+00:00
-- url     : https://prove2.me/theorems/fb9ca3e9-c2c5-574c-82ab-95a516067e47
-- title:
--   Execution-level lemmas for the batched random-order marginal Meyerson algorithm
-- statement:
--   Support library for the batched random-order execution of the marginal Meyerson algorithm (Grandoni–Leonardi–Russo, *Metric Facility Location under Batched Random Order*, §2 and §4): facts about the **whole execution** on an indexed instance, where batch order $\sigma$ and in-batch shuffle $\tau$ are uniform permutations and the lotteries $U=(U_v^{(j)})$ are i.i.d. uniform.
--
--   It collects, with proofs:
--
--   1. the processing order: arrival keys $(\sigma(\text{batch}(v)),\tau(v))$ are distinct, and their comparison inside and across batches;
--   2. the open set $F_{<k}$ after processing exactly the clients with key below $k$: $F_v=F_{<\mathrm{key}(v)}$, $F_v^+=F_{<\mathrm{key}(v)+1}$, monotonicity in $k$ ("facilities are only added"), dependence only on the set and relative order of the earlier clients, and only on their lotteries;
--   3. $\mathrm{cost}(v)$ is the one-step cost at $F_v$;
--   4. measurability in $U$ of all quantities of the execution;
--   5. properties of the expectation $\mathbb E$ over $(\sigma,\tau,U)$: monotonicity (also almost surely), additivity, linearity over finite sums, constants, invariance under $\tau\mapsto\tau\pi$;
--   6. the **fresh-lottery principle**: conditionally on the history before client $v$, its lottery vector is still uniform and independent, i.e. $\mathbb E[g(F_v,U_v)]=\mathbb E\big[\int g(F_v,u)\,du\big]$.
--
--   **Formalization Note** All statements live in the namespace `BatchedFacilityLocation.Nonuniform.Lib`; the library imports the single-client library `BFL_Step`.
-- source:
--   Grandoni, Leonardi, Russo, Metric Facility Location under Batched Random Order, STOC 2027 submission #212, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/212.pdf, Section 2 (p. 7, batched random order) and Section 4.2-4.4 (conditioning on the history H_v, p. 15-22)

import Mathlib
import Definitions.hex_50.hex_6e.Def_BFL_Step
open MeasureTheory
open scoped ENNReal
namespace BatchedFacilityLocation.Nonuniform.Lib
noncomputable section
open Classical
variable {S : Type*} [Fintype S] [MetricSpace S]
set_option linter.unusedSectionVars false
section RunGeneral
variable {ι : Type*} [DecidableEq ι] (tb : TieBreak S) (f : S → ℝ) (site : ι → S)
theorem runFrom_append (lot : ι → Lev f → ℝ) (L₁ L₂ : List ι) (st : RunState ι S) :
    runFrom tb f site lot (L₁ ++ L₂) st =
      runFrom tb f site lot L₂ (runFrom tb f site lot L₁ st) := by
  induction L₁ generalizing st with
  | nil => rfl
  | cons a L ih => simp only [List.cons_append, runFrom]; exact ih _
theorem runFrom_F_subset (lot : ι → Lev f → ℝ) (L : List ι) (st : RunState ι S) :
    st.F ⊆ (runFrom tb f site lot L st).F := by
  induction L generalizing st with
  | nil => exact subset_refl _
  | cons a L ih =>
    simp only [runFrom]
    exact (subset_Fplus tb f st.F (site a) (lot a)).trans
      (ih ⟨Fplus tb f st.F (site a) (lot a), Function.update st.pre a st.F,
        Function.update st.cost a (stepCost tb f st.F (site a) (lot a))⟩)
theorem runFrom_not_mem (lot : ι → Lev f → ℝ) (L : List ι) (st : RunState ι S) (j : ι)
    (hj : j ∉ L) :
    (runFrom tb f site lot L st).pre j = st.pre j ∧
      (runFrom tb f site lot L st).cost j = st.cost j := by
  induction L generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons a L ih =>
    simp only [List.mem_cons, not_or] at hj
    simp only [runFrom]
    obtain ⟨h1, h2⟩ := ih _ hj.2
    rw [h1, h2]
    exact ⟨Function.update_of_ne hj.1 _ _, Function.update_of_ne hj.1 _ _⟩
theorem runFrom_split (lot : ι → Lev f → ℝ) (L A B : List ι) (i : ι) (h : L = A ++ i :: B)
    (hB : i ∉ B) (st : RunState ι S) :
    (runFrom tb f site lot L st).pre i = (runFrom tb f site lot A st).F ∧
      (runFrom tb f site lot L st).cost i =
        stepCost tb f (runFrom tb f site lot A st).F (site i) (lot i) := by
  subst h
  rw [runFrom_append]
  simp only [runFrom]
  obtain ⟨h1, h2⟩ := runFrom_not_mem tb f site lot B _ i hB
  rw [h1, h2]
  exact ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩
theorem runFrom_congr_lot (lot lot' : ι → Lev f → ℝ) (L : List ι)
    (h : ∀ j ∈ L, lot j = lot' j) (st : RunState ι S) :
    runFrom tb f site lot L st = runFrom tb f site lot' L st := by
  induction L generalizing st with
  | nil => rfl
  | cons a L ih =>
    simp only [runFrom]
    rw [h a (List.mem_cons_self ..)]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _
end RunGeneral
section Sorted
variable {ι : Type*}
theorem split_sorted (k : ι → ℕ) {L : List ι} (hL : L.Pairwise (fun a b => k a < k b))
    {i : ι} (hi : i ∈ L) :
    ∃ B, L = L.filter (fun j => decide (k j < k i)) ++ i :: B ∧ i ∉ B ∧ ∀ b ∈ B, k i < k b := by
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    by_cases hai : a = i
    · subst hai
      refine ⟨L, ?_, fun h => lt_irrefl _ (hL.1 a h), hL.1⟩
      have : L.filter (fun j => decide (k j < k a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb; have := hL.1 b hb; simp; omega
      simp [this]
    · have hi' : i ∈ L := by
        rcases List.mem_cons.1 hi with h | h
        · exact absurd h.symm hai
        · exact h
      obtain ⟨B, hB1, hB2, hB3⟩ := ih hL.2 hi'
      refine ⟨B, ?_, hB2, hB3⟩
      have hlt : k a < k i := hL.1 i hi'
      rw [List.filter_cons_of_pos (by simpa using hlt), List.cons_append, ← hB1]
theorem filter_prefix_sorted (k : ι → ℕ) {L : List ι} (hL : L.Pairwise (fun a b => k a < k b))
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ∃ R, L.filter (fun j => decide (k j < k₂)) = L.filter (fun j => decide (k j < k₁)) ++ R := by
  induction L with
  | nil => exact ⟨[], by simp⟩
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    by_cases ha : k a < k₁
    · obtain ⟨R, hR⟩ := ih hL.2
      refine ⟨R, ?_⟩
      rw [List.filter_cons_of_pos (by simp; omega), List.filter_cons_of_pos (by simpa using ha), hR]
      rfl
    · refine ⟨(a :: L).filter (fun j => decide (k j < k₂)), ?_⟩
      have : (a :: L).filter (fun j => decide (k j < k₁)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        rcases List.mem_cons.1 hb with hb | hb
        · subst hb; simpa using ha
        · have := hL.1 b hb; simp; omega
      rw [this]; rfl
end Sorted
theorem arrivalKey_mod (I : Instance S) (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (i : Fin I.n) : arrivalKey I σ τ i % I.n = (τ i).val := by
  unfold arrivalKey
  rw [Nat.mul_comm, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (τ i).isLt
theorem arrivalKey_injective (I : Instance S) (σ : Equiv.Perm (Fin I.B))
    (τ : Equiv.Perm (Fin I.n)) : Function.Injective (arrivalKey I σ τ) := by
  intro i j h
  have h1 := arrivalKey_mod I σ τ i
  have h2 := arrivalKey_mod I σ τ j
  rw [h] at h1
  exact τ.injective (Fin.ext (h1.symm.trans h2))
theorem arrivalKey_lt_same_batch (I : Instance S) (σ : Equiv.Perm (Fin I.B))
    (τ : Equiv.Perm (Fin I.n)) {i j : Fin I.n} (h : I.batch i = I.batch j) :
    arrivalKey I σ τ i < arrivalKey I σ τ j ↔ τ i < τ j := by
  unfold arrivalKey
  rw [h, Fin.lt_def]
  generalize (σ (I.batch j)).val * I.n = m
  omega
private theorem key_lt_of_lt {a b x y n : ℕ} (hab : a < b) (hx : x < n) :
    a * n + x < b * n + y := by
  have : (a + 1) * n ≤ b * n := Nat.mul_le_mul_right _ hab
  rw [Nat.add_mul, one_mul] at this
  omega
theorem arrivalKey_lt_diff_batch (I : Instance S) (σ : Equiv.Perm (Fin I.B))
    (τ : Equiv.Perm (Fin I.n)) {i j : Fin I.n} (h : I.batch i ≠ I.batch j) :
    arrivalKey I σ τ i < arrivalKey I σ τ j ↔ σ (I.batch i) < σ (I.batch j) := by
  unfold arrivalKey
  constructor
  · intro hk
    rcases lt_trichotomy (σ (I.batch i)) (σ (I.batch j)) with h1 | h1 | h1
    · exact h1
    · exact absurd (σ.injective h1) h
    · have := key_lt_of_lt (y := (τ i).val) (Fin.lt_def.1 h1) (τ j).isLt
      omega
  · intro h1
    exact key_lt_of_lt (Fin.lt_def.1 h1) (τ i).isLt
theorem order_perm (I : Instance S) (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n)) :
    (order I σ τ).Perm (List.finRange I.n) := List.mergeSort_perm _ _
theorem mem_order (I : Instance S) (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (i : Fin I.n) : i ∈ order I σ τ :=
  (order_perm I σ τ).mem_iff.2 (List.mem_finRange i)
theorem order_pairwise (I : Instance S) (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n)) :
    (order I σ τ).Pairwise (fun i j => arrivalKey I σ τ i < arrivalKey I σ τ j) := by
  have h1 : (order I σ τ).Pairwise
      (fun i j => decide (arrivalKey I σ τ i ≤ arrivalKey I σ τ j) = true) :=
    List.pairwise_mergeSort (fun a b c hab hbc => by simp at *; omega)
      (fun a b => by simp; omega) _
  have h2 : (order I σ τ).Nodup := (order_perm I σ τ).nodup_iff.2 (List.nodup_finRange _)
  refine (h1.and h2).imp ?_
  rintro a b ⟨hab, hne⟩
  simp at hab
  exact lt_of_le_of_ne hab (fun h => hne (arrivalKey_injective I σ τ h))
variable (tb : TieBreak S) (f : S → ℝ) (I : Instance S)
def Fbefore (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n)) (U : Fin I.n → Lev f → ℝ)
    (k : ℕ) : Finset S :=
  (run tb f I.loc U ((order I σ τ).filter (fun j => decide (arrivalKey I σ τ j < k)))).F
theorem Fpre_cost_eq (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (U : Fin I.n → Lev f → ℝ) (i : Fin I.n) :
    Fpre tb f I σ τ U i = Fbefore tb f I σ τ U (arrivalKey I σ τ i) ∧
      cost tb f I σ τ U i =
        stepCost tb f (Fbefore tb f I σ τ U (arrivalKey I σ τ i)) (I.loc i) (U i) := by
  obtain ⟨B, hB1, hB2, -⟩ := split_sorted (arrivalKey I σ τ) (order_pairwise I σ τ)
    (mem_order I σ τ i)
  exact runFrom_split tb f I.loc U _ _ B i hB1 hB2 _
theorem Fpre_eq_Fbefore (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (U : Fin I.n → Lev f → ℝ) (i : Fin I.n) :
    Fpre tb f I σ τ U i = Fbefore tb f I σ τ U (arrivalKey I σ τ i) :=
  (Fpre_cost_eq tb f I σ τ U i).1
theorem cost_eq (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (U : Fin I.n → Lev f → ℝ) (i : Fin I.n) :
    cost tb f I σ τ U i = stepCost tb f (Fpre tb f I σ τ U i) (I.loc i) (U i) := by
  rw [(Fpre_cost_eq tb f I σ τ U i).2, Fpre_eq_Fbefore]
theorem Fplus_Fpre_eq_Fbefore (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (U : Fin I.n → Lev f → ℝ) (i : Fin I.n) :
    Fplus tb f (Fpre tb f I σ τ U i) (I.loc i) (U i) =
      Fbefore tb f I σ τ U (arrivalKey I σ τ i + 1) := by
  obtain ⟨B, hB1, hB2, hB3⟩ := split_sorted (arrivalKey I σ τ) (order_pairwise I σ τ)
    (mem_order I σ τ i)
  rw [Fpre_eq_Fbefore]
  unfold Fbefore
  set A := (order I σ τ).filter (fun j => decide (arrivalKey I σ τ j < arrivalKey I σ τ i))
  have hA : A.filter (fun j => decide (arrivalKey I σ τ j < arrivalKey I σ τ i + 1)) = A := by
    rw [List.filter_eq_self]
    intro a ha
    have := (List.mem_filter.1 ha).2
    simp at this ⊢; omega
  have hBf : B.filter (fun j => decide (arrivalKey I σ τ j < arrivalKey I σ τ i + 1)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro b hb; have := hB3 b hb; simp; omega
  have : (order I σ τ).filter (fun j => decide (arrivalKey I σ τ j < arrivalKey I σ τ i + 1)) =
      A ++ [i] := by
    conv_lhs => rw [hB1]
    rw [List.filter_append, hA, List.filter_cons_of_pos (by simp), hBf]
  rw [this]
  unfold run
  rw [runFrom_append]
  rfl
theorem Fbefore_mono (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (U : Fin I.n → Lev f → ℝ) {k k' : ℕ} (h : k ≤ k') :
    Fbefore tb f I σ τ U k ⊆ Fbefore tb f I σ τ U k' := by
  obtain ⟨R, hR⟩ := filter_prefix_sorted (arrivalKey I σ τ) (order_pairwise I σ τ) h
  unfold Fbefore run
  rw [hR, runFrom_append]
  exact runFrom_F_subset tb f _ _ _ _
theorem Fbefore_congr (σ σ' : Equiv.Perm (Fin I.B)) (τ τ' : Equiv.Perm (Fin I.n))
    (U : Fin I.n → Lev f → ℝ) (k k' : ℕ)
    (h1 : ∀ j, arrivalKey I σ τ j < k ↔ arrivalKey I σ' τ' j < k')
    (h2 : ∀ j j', arrivalKey I σ τ j < k → arrivalKey I σ τ j' < k →
      (arrivalKey I σ τ j < arrivalKey I σ τ j' ↔ arrivalKey I σ' τ' j < arrivalKey I σ' τ' j')) :
    Fbefore tb f I σ τ U k = Fbefore tb f I σ' τ' U k' := by
  unfold Fbefore
  congr 2
  set L1 := (order I σ τ).filter (fun j => decide (arrivalKey I σ τ j < k))
  set L2 := (order I σ' τ').filter (fun j => decide (arrivalKey I σ' τ' j < k'))
  have p1 : L1.Pairwise (fun a b => arrivalKey I σ τ a < arrivalKey I σ τ b) :=
    (order_pairwise I σ τ).filter _
  have p2' : L2.Pairwise (fun a b => arrivalKey I σ' τ' a < arrivalKey I σ' τ' b) :=
    (order_pairwise I σ' τ').filter _
  have m1 : ∀ j, j ∈ L1 ↔ arrivalKey I σ τ j < k := by
    intro j; simp [L1, mem_order]
  have m2 : ∀ j, j ∈ L2 ↔ arrivalKey I σ' τ' j < k' := by
    intro j; simp [L2, mem_order]
  have p2 : L2.Pairwise (fun a b => arrivalKey I σ τ a < arrivalKey I σ τ b) := by
    refine p2'.imp_of_mem ?_
    intro a b ha hb hab
    have ha' := (h1 a).2 ((m2 a).1 ha)
    have hb' := (h1 b).2 ((m2 b).1 hb)
    exact (h2 a b ha' hb').2 hab
  have hperm : L1.Perm L2 := by
    rw [List.perm_ext_iff_of_nodup (p1.imp (fun h e => by subst e; exact lt_irrefl _ h))
      (p2.imp (fun h e => by subst e; exact lt_irrefl _ h))]
    intro j; rw [m1, m2, h1]
  exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd (hab.trans hba) (lt_irrefl _))
    p1 p2 hperm
theorem Fbefore_indep (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (U U' : Fin I.n → Lev f → ℝ) (k : ℕ) (h : ∀ j, arrivalKey I σ τ j < k → U j = U' j) :
    Fbefore tb f I σ τ U k = Fbefore tb f I σ τ U' k := by
  unfold Fbefore run
  rw [runFrom_congr_lot tb f I.loc U U']
  intro j hj
  exact h j (by simpa using (List.mem_filter.1 hj).2)
theorem Fplus_subset_Fpre (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (U : Fin I.n → Lev f → ℝ) {i j : Fin I.n} (h : arrivalKey I σ τ i < arrivalKey I σ τ j) :
    Fplus tb f (Fpre tb f I σ τ U i) (I.loc i) (U i) ⊆ Fpre tb f I σ τ U j := by
  rw [Fplus_Fpre_eq_Fbefore, Fpre_eq_Fbefore]
  exact Fbefore_mono tb f I σ τ U h
theorem Fpre_mono (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (U : Fin I.n → Lev f → ℝ) {i j : Fin I.n} (h : arrivalKey I σ τ i < arrivalKey I σ τ j) :
    Fpre tb f I σ τ U i ⊆ Fpre tb f I σ τ U j :=
  (subset_Fplus tb f _ _ _).trans (Fplus_subset_Fpre tb f I σ τ U h)
theorem Fbefore_zero (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (U : Fin I.n → Lev f → ℝ) : Fbefore tb f I σ τ U 0 = ∅ := by
  unfold Fbefore
  have : (order I σ τ).filter (fun j => decide (arrivalKey I σ τ j < 0)) = [] := by
    rw [List.filter_eq_nil_iff]; intro a _; simp
  rw [this]; rfl
section Meas
variable {X : Type*} [MeasurableSpace X]
theorem measurable_comp_fiber {α : Type*} [Fintype α] (H : X → α)
    (hH : ∀ a, MeasurableSet {x | H x = a}) (g : α → X → ℝ≥0∞) (hg : ∀ a, Measurable (g a)) :
    Measurable (fun x => g (H x) x) := by
  have : (fun x => g (H x) x) = fun x => ∑ a, Set.indicator {x | H x = a} (g a) x := by
    funext x
    rw [Finset.sum_eq_single (H x)]
    · simp [Set.indicator]
    · intro b _ hb; simp [Set.indicator, Ne.symm hb]
    · simp
  rw [this]
  exact Finset.measurable_sum _ (fun a _ => (hg a).indicator (hH a))
theorem measurableSet_comp_fiber {α : Type*} [Fintype α] (H : X → α)
    (hH : ∀ a, MeasurableSet {x | H x = a}) (P : α → X → Prop)
    (hP : ∀ a, MeasurableSet {x | P a x}) : MeasurableSet {x | P (H x) x} := by
  have : {x | P (H x) x} = ⋃ a, {x | H x = a} ∩ {x | P a x} := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨H x, rfl, h⟩, fun ⟨a, ha, h⟩ => ha ▸ h⟩
  rw [this]
  exact MeasurableSet.iUnion (fun a => (hH a).inter (hP a))
end Meas
theorem measurableSet_runFrom_F {ι : Type*} [DecidableEq ι] [Fintype ι] (site : ι → S)
    (L : List ι) (st : RunState ι S) (G : Finset S) :
    MeasurableSet {U : ι → Lev f → ℝ | (runFrom tb f site U L st).F = G} := by
  induction L using List.reverseRecOn generalizing G with
  | nil => exact MeasurableSet.const (st.F = G)
  | append_singleton L a ih =>
    have : {U : ι → Lev f → ℝ | (runFrom tb f site U (L ++ [a]) st).F = G} =
        {U | Fplus tb f (runFrom tb f site U L st).F (site a) (U a) = G} := by
      ext U; simp only [Set.mem_setOf_eq, runFrom_append]; rfl
    rw [this]
    exact measurableSet_comp_fiber (fun U => (runFrom tb f site U L st).F) ih
      (fun F U => Fplus tb f F (site a) (U a) = G)
      (fun F => (measurable_Fplus_eq tb f F (site a) G).preimage (measurable_pi_apply a))
theorem measurableSet_Fbefore_eq (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (k : ℕ) (F : Finset S) :
    MeasurableSet {U : Fin I.n → Lev f → ℝ | Fbefore tb f I σ τ U k = F} :=
  measurableSet_runFrom_F tb f I.loc _ _ F
theorem measurable_Fbefore_comp (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (k : ℕ) (g : Finset S → (Fin I.n → Lev f → ℝ) → ℝ≥0∞) (hg : ∀ F, Measurable (g F)) :
    Measurable (fun U => g (Fbefore tb f I σ τ U k) U) :=
  measurable_comp_fiber _ (measurableSet_Fbefore_eq tb f I σ τ k) g hg
theorem measurable_Fpre_comp (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (i : Fin I.n) (g : Finset S → (Fin I.n → Lev f → ℝ) → ℝ≥0∞) (hg : ∀ F, Measurable (g F)) :
    Measurable (fun U => g (Fpre tb f I σ τ U i) U) := by
  simp_rw [Fpre_eq_Fbefore]
  exact measurable_Fbefore_comp tb f I σ τ _ g hg
theorem measurableSet_Fpre_comp (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (i : Fin I.n) (P : Finset S → (Fin I.n → Lev f → ℝ) → Prop)
    (hP : ∀ F, MeasurableSet {U | P F U}) :
    MeasurableSet {U | P (Fpre tb f I σ τ U i) U} := by
  simp_rw [Fpre_eq_Fbefore]
  exact measurableSet_comp_fiber _ (measurableSet_Fbefore_eq tb f I σ τ _) P hP
theorem measurable_cost (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n)) (i : Fin I.n) :
    Measurable (fun U => cost tb f I σ τ U i) := by
  simp_rw [cost_eq]
  exact measurable_Fpre_comp tb f I σ τ i (fun F U => stepCost tb f F (I.loc i) (U i))
    (fun F => (measurable_stepCost tb f F (I.loc i)).comp (measurable_pi_apply i))
theorem measurable_Y (c : S) (σ : Equiv.Perm (Fin I.B)) (τ : Equiv.Perm (Fin I.n))
    (i : Fin I.n) : Measurable (fun U => Y tb f I c σ τ U i) :=
  measurable_Fpre_comp tb f I σ τ i (fun F U => Ystep f c F (I.loc i) (U i))
    (fun F => (measurable_Ystep f c F (I.loc i)).comp (measurable_pi_apply i))
theorem measurableSet_certified (c : S) (σ : Equiv.Perm (Fin I.B))
    (τ : Equiv.Perm (Fin I.n)) (i : Fin I.n) (t : Lev f) :
    MeasurableSet {U | certified tb f I c σ τ U i t} :=
  measurableSet_Fpre_comp tb f I σ τ i (fun F U => certStep f c F (I.loc i) (U i) t)
    (fun F => (measurableSet_certStep f c F (I.loc i) t).preimage (measurable_pi_apply i))
theorem measurableSet_regCertified (c : S) (σ : Equiv.Perm (Fin I.B))
    (τ : Equiv.Perm (Fin I.n)) (i : Fin I.n) (t : Lev f) :
    MeasurableSet {U | regCertified tb f I c σ τ U i t} :=
  measurableSet_Fpre_comp tb f I σ τ i (fun F U => regCertStep f c F (I.loc i) (U i) t)
    (fun F => (measurableSet_regCertStep f c F (I.loc i) t).preimage (measurable_pi_apply i))
variable {f I}
theorem Ex_mono {X X' : Equiv.Perm (Fin I.B) → Equiv.Perm (Fin I.n) → (Fin I.n → Lev f → ℝ) → ℝ≥0∞}
    (h : ∀ σ τ U, X σ τ U ≤ X' σ τ U) : Ex f I X ≤ Ex f I X' := by
  unfold Ex
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ =>
    lintegral_mono (h σ τ)) bot_le
theorem Ex_mono_ae {X X' : Equiv.Perm (Fin I.B) → Equiv.Perm (Fin I.n) → (Fin I.n → Lev f → ℝ) → ℝ≥0∞}
    (h : ∀ σ τ, ∀ᵐ U ∂(lotteryLaw f (Fin I.n)), X σ τ U ≤ X' σ τ U) : Ex f I X ≤ Ex f I X' := by
  unfold Ex
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ =>
    lintegral_mono_ae (h σ τ)) bot_le
theorem Ex_add {X X' : Equiv.Perm (Fin I.B) → Equiv.Perm (Fin I.n) → (Fin I.n → Lev f → ℝ) → ℝ≥0∞}
    (hX : ∀ σ τ, Measurable (X σ τ)) :
    Ex f I (fun σ τ U => X σ τ U + X' σ τ U) = Ex f I X + Ex f I X' := by
  unfold Ex
  simp_rw [lintegral_add_left (hX _ _), Finset.sum_add_distrib, mul_add]
theorem Ex_add_le {X X' : Equiv.Perm (Fin I.B) → Equiv.Perm (Fin I.n) → (Fin I.n → Lev f → ℝ) → ℝ≥0∞} :
    Ex f I X + Ex f I X' ≤ Ex f I (fun σ τ U => X σ τ U + X' σ τ U) := by
  unfold Ex
  rw [← mul_add, ← Finset.sum_add_distrib]
  gcongr with σ _
  rw [← Finset.sum_add_distrib]
  gcongr with τ _
  exact le_lintegral_add _ _
theorem Ex_sum {ι : Type*} (s : Finset ι)
    (X : ι → Equiv.Perm (Fin I.B) → Equiv.Perm (Fin I.n) → (Fin I.n → Lev f → ℝ) → ℝ≥0∞)
    (hX : ∀ k σ τ, Measurable (X k σ τ)) :
    Ex f I (fun σ τ U => ∑ k ∈ s, X k σ τ U) = ∑ k ∈ s, Ex f I (X k) := by
  unfold Ex
  simp_rw [lintegral_finset_sum s (fun k _ => hX k _ _)]
  have : ∀ σ, ∑ τ : Equiv.Perm (Fin I.n), ∑ k ∈ s, ∫⁻ U, X k σ τ U ∂(lotteryLaw f (Fin I.n)) =
      ∑ k ∈ s, ∑ τ : Equiv.Perm (Fin I.n), ∫⁻ U, X k σ τ U ∂(lotteryLaw f (Fin I.n)) :=
    fun σ => Finset.sum_comm
  rw [Finset.sum_congr rfl (fun σ _ => this σ), Finset.sum_comm, Finset.mul_sum]
theorem Ex_const_mul (c : ℝ≥0∞)
    (X : Equiv.Perm (Fin I.B) → Equiv.Perm (Fin I.n) → (Fin I.n → Lev f → ℝ) → ℝ≥0∞)
    (hX : ∀ σ τ, Measurable (X σ τ)) :
    Ex f I (fun σ τ U => c * X σ τ U) = c * Ex f I X := by
  unfold Ex
  simp_rw [lintegral_const_mul c (hX _ _), ← Finset.mul_sum]
  ring
theorem Ex_const (c : ℝ≥0∞) : Ex f I (fun _ _ _ => c) = c := by
  unfold Ex
  simp only [lintegral_const, measure_univ, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc (I.B.factorial : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel, one_mul]
  · exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
      (by exact_mod_cast Nat.factorial_ne_zero _)
  · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
theorem Ex_tau_mul (π : Equiv.Perm (Fin I.n))
    (X : Equiv.Perm (Fin I.B) → Equiv.Perm (Fin I.n) → (Fin I.n → Lev f → ℝ) → ℝ≥0∞) :
    Ex f I X = Ex f I (fun σ τ U => X σ (τ * π) U) := by
  unfold Ex
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  exact (Fintype.sum_equiv (Equiv.mulRight π) _ _ (fun τ => rfl)).symm
theorem lintegral_pi_update {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*}
    [MeasurableSpace X] [Nonempty X] (ν : Measure X) [IsProbabilityMeasure ν]
    (h : (ι → X) → ℝ≥0∞) (hh : Measurable h) (i : ι) :
    ∫⁻ U, h U ∂(Measure.pi fun _ : ι => ν) =
      ∫⁻ U, ∫⁻ u, h (Function.update U i u) ∂ν ∂(Measure.pi fun _ : ι => ν) := by
  set h' : (ι → X) → ℝ≥0∞ := fun U => ∫⁻ u, h (Function.update U i u) ∂ν with hh'def
  have hh' : Measurable h' := by
    have : Measurable (fun p : (ι → X) × X => h (Function.update p.1 i p.2)) :=
      hh.comp measurable_update'
    exact this.lintegral_prod_right'
  let x : ι → X := fun _ => Classical.arbitrary X
  rw [lintegral_eq_lmarginal_univ (μ := fun _ : ι => ν) x,
    lintegral_eq_lmarginal_univ (μ := fun _ : ι => ν) x,
    lmarginal_erase' _ hh (Finset.mem_univ i), lmarginal_erase' _ hh' (Finset.mem_univ i)]
  congr 2
  funext y
  simp only [hh'def, Function.update_idem]
  rw [lintegral_const, measure_univ, mul_one]
theorem Ex_fresh (tb : TieBreak S) (i : Fin I.n)
    (g : Equiv.Perm (Fin I.B) → Equiv.Perm (Fin I.n) → Finset S → (Lev f → ℝ) → ℝ≥0∞)
    (hg : ∀ σ τ F, Measurable (g σ τ F)) :
    Ex f I (fun σ τ U => g σ τ (Fpre tb f I σ τ U i) (U i)) =
      Ex f I (fun σ τ U => ∫⁻ u, g σ τ (Fpre tb f I σ τ U i) u ∂(stepLaw f)) := by
  unfold Ex
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => ?_))
  unfold lotteryLaw
  rw [lintegral_pi_update (stepLaw f) _ (measurable_Fpre_comp tb f I σ τ i
    (fun F U => g σ τ F (U i)) (fun F => (hg σ τ F).comp (measurable_pi_apply i))) i]
  refine lintegral_congr (fun U => lintegral_congr (fun u => ?_))
  simp only [Function.update_self]
  congr 1
  rw [Fpre_eq_Fbefore, Fpre_eq_Fbefore]
  refine Fbefore_indep tb f I σ τ _ _ _ (fun j hj => ?_)
  have : j ≠ i := fun h => by subst h; exact lt_irrefl _ hj
  exact Function.update_of_ne this _ _
end
end BatchedFacilityLocation.Nonuniform.Lib


