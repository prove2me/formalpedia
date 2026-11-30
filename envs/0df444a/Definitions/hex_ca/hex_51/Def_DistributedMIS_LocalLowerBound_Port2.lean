-- Prove2me | Definitions.hex_ca.hex_51.Def_DistributedMIS_LocalLowerBound_Port2
-- name    : DistributedMIS_LocalLowerBound_Port2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:15:21.743726+00:00
-- url     : https://prove2.me/theorems/ca51360c-209b-58b7-a0a4-d799e113c295
-- title:
--   MIS LOCAL lower bound library, part 2 of 5
-- statement:
--   Part 2 of 5 of a machine-checked library proving the randomized LOCAL lower bound for maximal independent set of Seri Khoury and Aaron Schild, *No Truly Sublogarithmic-Round Algorithm for Distributed MIS in the LOCAL Model*: every randomized LOCAL algorithm that outputs an MIS with probability at least $\sigma$ needs
--
--   $$
--   T \ge \frac{\sigma}{100000}\cdot\frac{\log n}{\log\log n}
--   $$
--
--   rounds on all sufficiently large $n$.
--
--   The library is a port, to Lean 4.33 and Mathlib 0df444a, of the authors' Lean 4 development of the paper (modules `MISLocal.*`), followed by a bridge (`MISBridge.*`) to the platform's `LocalProgram` model. It covers finite probability spaces, entropy and conflict budgets, the occupancy bound, tree geometry of regular skeletons, clique blowups with random bipartite edges, tentative identifiers, the repaired simulation and the finite LOCAL obstruction. The modules in this part, in dependency order: RevealedEntropy, ConditionalSources, SharedViews, AncestorSequence, NestedGiven, SymmetryTransport, WeightedBranch, EntropyCharging, ParentCharging, LocalHomogeneity, AnySourceEntropy, TreeParent, GeometricCharging, InputGeometry, TableSampling, FiniteKernels, RandomMatrix, EndpointTails, ProjectedTails, PrivateSources, StochasticEntropy.
--
--   Each part imports the previous one. Part 5 ends with `MISBridge.main_lower_bound`, which is exactly the mission's main theorem.
--
--   **Formalization Note** The parts are published as definition units only for packaging reasons. Every unit is sorry-free and every lemma in it is fully proved.
-- source:
--   Mission source paper (LOCAL MIS lower bound), port of the authors' Lean development

import Definitions.hex_f7.hex_7f.Def_DistributedMIS_LocalLowerBound_Port1
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
variable {I : Type*} [DecidableEq I] {T : I → Type*}
def observeInputs (S : Finset I) (x : ∀ i, T i) : ∀ i, Option (T i) :=
  fun i => if i ∈ S then some (x i) else none
theorem observeInputs_eq_iff (S : Finset I) (x y : ∀ i, T i) :
    observeInputs S x = observeInputs S y ↔ ∀ i ∈ S, x i = y i := by
  constructor
  · intro h i hi
    have he := congrFun h i
    simpa only [observeInputs, hi, if_true, Option.some.injEq] using he
  · intro h
    funext i
    by_cases hi : i ∈ S <;> simp [observeInputs, hi, h i]
theorem observeInputs_insert_fibers (S : Finset I) (i : I) (x y : ∀ i, T i) :
    observeInputs (insert i S) x = observeInputs (insert i S) y ↔
      (observeInputs S x,x i) = (observeInputs S y,y i) := by
  simp only [observeInputs_eq_iff, Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨fun j hj => h j (Finset.mem_insert_of_mem hj), h i (Finset.mem_insert_self _ _)⟩
  · rintro ⟨hS,hi⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact hS j hj
theorem observeInputs_doesNotRead (S : Finset I) (i : I) (hi : i ∉ S) :
    FiniteProb.DoesNotRead (observeInputs (T := T) S) i := by
  intro x y hxy
  apply (observeInputs_eq_iff S x y).mpr
  intro j hj
  exact hxy j (fun h => hi (h ▸ hj))
namespace FiniteProb
variable [Fintype I] [∀ i, Fintype (T i)] {A B : Type*} [Fintype A] [Fintype B]
def revealGain (P : ∀ i, FiniteProb (T i)) (Y : (∀ i, T i) → A)
    (S : Finset I) (i : I) : ℝ :=
  (pi P).condEntropy Y (observeInputs S) - (pi P).condEntropy Y (observeInputs (insert i S))
theorem revealGain_eq (P : ∀ i, FiniteProb (T i)) (Y : (∀ i, T i) → A)
    (S : Finset I) (i : I) :
    revealGain P Y S i = (pi P).condEntropy Y (observeInputs S) -
      (pi P).condEntropy Y (fun x => (observeInputs S x,x i)) := by
  unfold revealGain
  rw [(pi P).condEntropy_same_fibers Y _ _ (observeInputs_insert_fibers S i)]
theorem revealGain_nonneg (P : ∀ i, FiniteProb (T i)) (Y : (∀ i, T i) → A)
    (S : Finset I) (i : I) : 0 ≤ revealGain P Y S i := by
  rw [revealGain_eq]
  exact (pi P).reveal_gain_nonneg Y (fun x => x i) (observeInputs S)
theorem revealGain_known (P : ∀ i, FiniteProb (T i)) (Y : (∀ i, T i) → A)
    (S : Finset I) (i : I) (hi : i ∈ S) : revealGain P Y S i = 0 := by
  simp only [revealGain, Finset.insert_eq_of_mem hi, sub_self]
theorem revealGain_unread (P : ∀ i, FiniteProb (T i)) (Y : (∀ i, T i) → A)
    (S : Finset I) (i : I) (hY : DoesNotRead Y i) : revealGain P Y S i = 0 := by
  by_cases hi : i ∈ S
  · exact revealGain_known P Y S i hi
  · rw [revealGain_eq, (pi P).reveal_gain_symm]
    rw [coordinate_condEntropy P i _ (observeInputs_doesNotRead S i hi),
      coordinate_condEntropy P i _ (by
        intro x y hxy
        exact Prod.ext (observeInputs_doesNotRead S i hi x y hxy) (hY x y hxy)), sub_self]
theorem revealGain_refinement (P : ∀ i, FiniteProb (T i))
    (Y : (∀ i, T i) → A) (W : (∀ i, T i) → B)
    (S U : Finset I) (i : I) (hSU : S ⊆ U) (hi : i ∉ U)
    (hYW : ∀ x y, W x = W y → Y x = Y y) :
    revealGain P Y S i ≤ revealGain P W U i := by
  have hiS : i ∉ S := fun h => hi (hSU h)
  rw [revealGain_eq, revealGain_eq,
    (pi P).reveal_gain_symm Y (fun x => x i) (observeInputs S),
    (pi P).reveal_gain_symm W (fun x => x i) (observeInputs U),
    coordinate_condEntropy P i _ (observeInputs_doesNotRead S i hiS),
    coordinate_condEntropy P i _ (observeInputs_doesNotRead U i hi)]
  apply sub_le_sub_left
  apply (pi P).condEntropy_refinement
  intro x y he
  refine Prod.ext ?_ (hYW x y (congrArg Prod.snd he))
  apply (observeInputs_eq_iff S x y).mpr
  intro j hj
  exact (observeInputs_eq_iff U x y).mp (congrArg Prod.fst he) j (hSU hj)
end FiniteProb
def revealPrefix {n : ℕ} (t : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => i.val < t)
@[simp] theorem revealPrefix_zero {n : ℕ} : revealPrefix (n := n) 0 = ∅ := by
  ext i
  simp [revealPrefix]
@[simp] theorem revealPrefix_full (n : ℕ) : revealPrefix (n := n) n = Finset.univ := by
  ext i
  simp [revealPrefix, i.isLt]
theorem revealPrefix_succ {n : ℕ} (i : Fin n) :
    revealPrefix (i.val+1) = insert i (revealPrefix i.val) := by
  ext j
  simp only [revealPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]
  omega
theorem self_not_revealPrefix {n : ℕ} (i : Fin n) : i ∉ revealPrefix i.val := by
  simp [revealPrefix]
namespace FiniteProb
theorem revealGain_sum {n : ℕ} {T : Fin n → Type*} [∀ i, Fintype (T i)]
    {A : Type*} [Fintype A] (P : ∀ i, FiniteProb (T i)) (Y : (∀ i, T i) → A)
    (S : Finset (Fin n)) :
    (∑ i, revealGain P Y (S ∪ revealPrefix i.val) i) = (pi P).condEntropy Y (observeInputs S) := by
  let f : ℕ → ℝ := fun t => (pi P).condEntropy Y (observeInputs (S ∪ revealPrefix t))
  have he (i : Fin n) : revealGain P Y (S ∪ revealPrefix i.val) i = f i.val-f (i.val+1) := by
    simp only [revealGain, f, revealPrefix_succ, Finset.union_insert]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun t => f t-f (t+1)) n, Finset.sum_range_sub']
  have hfull : f n = 0 := by
    change (pi P).condEntropy Y (observeInputs (S ∪ revealPrefix n)) = 0
    rw [revealPrefix_full, Finset.union_eq_right.mpr (Finset.subset_univ S)]
    apply (pi P).condEntropy_of_determined
    intro x y hxy
    have heq : x = y := funext (fun i => (observeInputs_eq_iff Finset.univ x y).mp hxy i (Finset.mem_univ i))
    exact congrArg Y heq
  rw [hfull, sub_zero]
  simp [f]
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
theorem bit_forall {I : Type*} [Fintype I] (p : I → Prop) :
    bit (∀ i, p i) = ∏ i, bit (p i) := by
  by_cases h : ∀ i, p i
  · simp [bit, h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [show bit (∀ i, p i) = 0 by simp [bit, h]]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bit, hi])
namespace FiniteProb
variable {I : Type*} [Fintype I] [DecidableEq I]
  {T : I → Type*} [∀ i, Fintype (T i)]
theorem pi_observe_probability (P : ∀ i, FiniteProb (T i))
    (S : Finset I) (x₀ : ∀ i, T i) :
    (pi P).prob (fun x => observeInputs S x = observeInputs S x₀) =
      ∏ i, if i ∈ S then (P i).weight (x₀ i) else 1 := by
  have hb (x : ∀ i, T i) : bit (observeInputs S x = observeInputs S x₀) =
      ∏ i, if i ∈ S then bit (x i = x₀ i) else 1 := by
    rw [show bit (observeInputs S x = observeInputs S x₀) = bit (∀ i, i ∈ S → x i = x₀ i) from
      congrArg bit (propext (observeInputs_eq_iff S x x₀)), bit_forall]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [hi, bit]
  change (pi P).expect _ = _
  rw [(pi P).expect_congr hb, expect_pi_prod P
    (fun i a => if i ∈ S then bit (a = x₀ i) else 1)]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp [hi, expect, bit]
  · simp [hi]
def pinInputs (P : ∀ i, FiniteProb (T i)) (S : Finset I) (x₀ : ∀ i, T i) :
    ∀ i, FiniteProb (T i) := fun i => if i ∈ S then pointMass (x₀ i) else P i
theorem given_observe_eq_pi (P : ∀ i, FiniteProb (T i)) (S : Finset I) (x₀ : ∀ i, T i)
    (hb : 0 < ((pi P).map (observeInputs S)).weight (observeInputs S x₀)) :
    (pi P).given (observeInputs S) (observeInputs S x₀) = pi (pinInputs P S x₀) := by
  have hprob : ((pi P).map (observeInputs S)).weight (observeInputs S x₀) =
      ∏ i, if i ∈ S then (P i).weight (x₀ i) else 1 := pi_observe_probability P S x₀
  ext x
  rw [given_weight _ _ _ hb]
  by_cases hx : observeInputs S x = observeInputs S x₀
  · have hfactor : (pi P).weight x =
        ((pi P).map (observeInputs S)).weight (observeInputs S x₀) *
          (pi (pinInputs P S x₀)).weight x := by
      rw [hprob]
      change (∏ i, (P i).weight (x i)) =
        (∏ i, if i ∈ S then (P i).weight (x₀ i) else 1) *
          ∏ i, (pinInputs P S x₀ i).weight (x i)
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · have heq := (observeInputs_eq_iff S x x₀).mp hx i hi
        simp [pinInputs, hi, pointMass, bit, heq]
      · simp [pinInputs, hi]
    rw [hfactor]
    simp [bit, hx, ne_of_gt hb]
  · have hx' : ∃ i, i ∈ S ∧ x i ≠ x₀ i := by
      by_contra hn
      apply hx
      apply (observeInputs_eq_iff S x x₀).mpr
      intro i hi
      by_contra he
      exact hn ⟨i,hi,he⟩
    obtain ⟨i,hi,hxi⟩ := hx'
    have hzero : (pi (pinInputs P S x₀)).weight x = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [pinInputs, hi, pointMass, bit, hxi]
    simp [bit, hx, hzero]
theorem map_positive_has_preimage {Ω A : Type*} [Fintype Ω] [Fintype A]
    (μ : FiniteProb Ω) (X : Ω → A) (a : A) (ha : 0 < (μ.map X).weight a) :
    ∃ ω, X ω = a := by
  by_contra hn
  have he : μ.prob (fun ω => X ω = a) = 0 := by
    rw [μ.prob_congr (q := fun _ => False) (by
      intro ω
      exact ⟨fun h => hn ⟨ω,h⟩, False.elim⟩), prob_false]
  change 0 < μ.prob (fun ω => X ω = a) at ha
  linarith
theorem given_observe_is_product (P : ∀ i, FiniteProb (T i)) (S : Finset I)
    (y : ∀ i, Option (T i)) (hy : 0 < ((pi P).map (observeInputs S)).weight y) :
    ∃ Q : ∀ i, FiniteProb (T i), (pi P).given (observeInputs S) y = pi Q := by
  obtain ⟨x,hx⟩ := (pi P).map_positive_has_preimage (observeInputs S) y hy
  refine ⟨pinInputs P S x, ?_⟩
  rw [← hx]
  exact given_observe_eq_pi P S x (by rwa [hx])
theorem conditional_disjoint_blocks_independent {J : Type*} [Fintype J] [DecidableEq J]
    {B : J → Type*} (P : ∀ i, FiniteProb (T i)) (S : Finset I)
    (y : ∀ i, Option (T i)) (hy : 0 < ((pi P).map (observeInputs S)).weight y)
    (owner : I → Option J) (f : ∀ j, (∀ i : {i // owner i = some j}, T i.val) → B j) :
    ((pi P).given (observeInputs S) y).Independent (fun j x => f j (fun i => x i.val)) := by
  obtain ⟨Q,hQ⟩ := given_observe_is_product P S y hy
  rw [hQ]
  exact disjoint_blocks_independent Q owner f
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
def ReadsOnly {I A : Type*} {T : I → Type*} (Y : (∀ i, T i) → A) (S : Finset I) : Prop :=
  ∀ x z, (∀ i ∈ S, x i = z i) → Y x = Y z
theorem ReadsOnly.doesNotRead {I A : Type*} {T : I → Type*}
    {Y : (∀ i, T i) → A} {S : Finset I} (h : ReadsOnly Y S) (i : I) (hi : i ∉ S) :
    FiniteProb.DoesNotRead Y i := by
  intro x z hxz
  apply h
  intro j hj
  exact hxz j (fun hji => hi (hji ▸ hj))
namespace FiniteProb
theorem Independent.congr_on_support {Ω J : Type*} [Fintype Ω] [Fintype J]
    {B : J → Type*} {μ : FiniteProb Ω} {X Y : ∀ j, Ω → B j}
    (h : μ.Independent X) (hXY : ∀ j ω, 0 < μ.weight ω → X j ω = Y j ω) : μ.Independent Y := by
  intro f
  calc
    _ = μ.expect (fun ω => ∏ j, f j (X j ω)) := by
      apply μ.expect_congr_on_support
      intro ω hω
      exact Finset.prod_congr rfl (fun j _ => congrArg (f j) (hXY j ω hω).symm)
    _ = ∏ j, μ.expect (fun ω => f j (X j ω)) := h f
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      apply μ.expect_congr_on_support
      intro ω hω
      exact congrArg (f j) (hXY j ω hω)
theorem conditional_independent_of_disjoint_reads
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {T : I → Type*} [∀ i, Fintype (T i)] {B : J → Type*}
    (P : ∀ i, FiniteProb (T i)) (Y : ∀ j, (∀ i, T i) → B j)
    (reads : J → Finset I) (S : Finset I)
    (hlocal : ∀ j, ReadsOnly (Y j) (reads j))
    (hdisjoint : ∀ j k, j ≠ k → ∀ i, i ∈ reads j → i ∈ reads k → i ∈ S)
    (y : ∀ i, Option (T i)) (hy : 0 < ((pi P).map (observeInputs S)).weight y) :
    ((pi P).given (observeInputs S) y).Independent Y := by
  obtain ⟨x₀,hx₀⟩ := (pi P).map_positive_has_preimage (observeInputs S) y hy
  let owner : I → Option J := fun i =>
    if h : ∃ j, i ∈ reads j ∧ i ∉ S then some h.choose else none
  have howner (j : J) (i : I) (hi : i ∈ reads j) (hiS : i ∉ S) : owner i = some j := by
    have hex : ∃ k, i ∈ reads k ∧ i ∉ S := ⟨j,hi,hiS⟩
    have heq : hex.choose = j := by
      by_contra hn
      exact hiS (hdisjoint hex.choose j hn i hex.choose_spec.1 hi)
    simp [owner, hex, heq]
  let f : ∀ j, (∀ i : {i // owner i = some j}, T i.val) → B j :=
    fun j z => Y j (fun i => if h : owner i = some j then z ⟨i,h⟩ else x₀ i)
  have hblock := conditional_disjoint_blocks_independent P S y hy owner f
  apply hblock.congr_on_support
  intro j x hx
  symm
  apply hlocal j
  intro i hi
  have hxy : observeInputs S x = observeInputs S x₀ :=
    ((pi P).given_support_eq (observeInputs S) y hy hx).trans hx₀.symm
  by_cases hiS : i ∈ S
  · have hv := (observeInputs_eq_iff S x x₀).mp hxy i hiS
    dsimp
    split_ifs <;> simp_all
  · have ho := howner j i hi hiS
    dsimp
    simp only [ho, dite_true, if_true]
theorem independent_bool_pair_distribution {Ω A : Type*} [Fintype Ω] [Fintype A]
    (μ : FiniteProb Ω) (Y : Bool → Ω → A) (h : μ.Independent Y) :
    μ.map (fun ω => (Y false ω,Y true ω)) = (μ.map (Y false)).product (μ.map (Y true)) := by
  ext ab
  have hf := h (fun b a => bit (a = if b then ab.2 else ab.1))
  simp only [Fintype.prod_bool, Bool.false_eq_true, if_false, if_true] at hf
  change μ.expect (fun ω => bit ((Y false ω,Y true ω) = ab)) =
    μ.expect (fun ω => bit (Y false ω = ab.1)) * μ.expect (fun ω => bit (Y true ω = ab.2))
  have he (ω : Ω) : bit ((Y false ω,Y true ω) = ab) =
      bit (Y false ω = ab.1)*bit (Y true ω = ab.2) := by
    by_cases h0 : Y false ω = ab.1 <;> by_cases h1 : Y true ω = ab.2 <;>
      simp [bit, Prod.ext_iff, h0, h1]
  rw [μ.expect_congr he]
  simpa only [mul_comm] using hf
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
theorem restrictOutput_some_original {A : Type*} (P : A → Prop) (x : Option A)
    {a : A} (h : restrictOutput P x = some a) : x = some a :=
  (restrictOutput_eq_some P x a).mp h |>.1
theorem selectedConflict_of_restriction {C A B : Type*} (E : C → A → B → Prop)
    (c : C) (u u' : Option A) (v v' : Option B)
    (hu : ∀ a, u' = some a → u = some a) (hv : ∀ b, v' = some b → v = some b) :
    selectedConflict E (c,u',v') → selectedConflict E (c,u,v) := by
  cases u' with
  | none => simp [selectedConflict]
  | some a =>
    cases v' with
    | none => simp [selectedConflict]
    | some b => simp [selectedConflict, hu a rfl, hv b rfl]
namespace FiniteProb
variable {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
def survivor (μ : FiniteProb Ω) (U : Ω → Option A) (Y : ℕ → Ω → B) (m : ℕ) :
    ℕ → Ω → Option A
  | 0 => U
  | n+1 => μ.keptOutput (μ.survivor U Y m n) (Y n) m
def firstDeleted (μ : FiniteProb Ω) (U : Ω → Option A) (Y : ℕ → Ω → B) (m n : ℕ) :
    Ω → Option A := μ.deletedOutput (μ.survivor U Y m n) (Y n) m
theorem survivor_some_original (μ : FiniteProb Ω) (U : Ω → Option A)
    (Y : ℕ → Ω → B) (m n : ℕ) (ω : Ω) (a : A) :
    μ.survivor U Y m n ω = some a → U ω = some a := by
  induction n with
  | zero => exact id
  | succ n ih =>
    intro h
    exact ih (restrictOutput_some_original _ _ h)
theorem firstDeleted_some_survivor (μ : FiniteProb Ω) (U : Ω → Option A)
    (Y : ℕ → Ω → B) (m n : ℕ) (ω : Ω) (a : A) :
    μ.firstDeleted U Y m n ω = some a → μ.survivor U Y m n ω = some a :=
  restrictOutput_some_original _ _
theorem firstDeleted_some_original (μ : FiniteProb Ω) (U : Ω → Option A)
    (Y : ℕ → Ω → B) (m n : ℕ) (ω : Ω) (a : A) :
    μ.firstDeleted U Y m n ω = some a → U ω = some a := fun h =>
  μ.survivor_some_original U Y m n ω a (μ.firstDeleted_some_survivor U Y m n ω a h)
theorem ancestor_mass_partition (μ : FiniteProb Ω) (U : Ω → Option A)
    (Y : ℕ → Ω → B) (m n : ℕ) :
    μ.prob (fun ω => μ.survivor U Y m n ω ≠ none) +
      ∑ j ∈ Finset.range n, μ.prob (fun ω => μ.firstDeleted U Y m j ω ≠ none) =
        μ.prob (fun ω => U ω ≠ none) := by
  induction n with
  | zero => simp [survivor]
  | succ n ih =>
    have h := μ.kept_deleted_mass (μ.survivor U Y m n) (Y n) m
    change μ.prob (fun ω => μ.survivor U Y m (n+1) ω ≠ none) +
      μ.prob (fun ω => μ.firstDeleted U Y m n ω ≠ none) = _ at h
    rw [Finset.sum_range_succ]
    linarith
def budgetPart (μ : FiniteProb Ω) (U : Ω → Option A) (Y : ℕ → Ω → B) (m n : ℕ) :
    Option (Fin n) → Ω → Option A
  | none => μ.survivor U Y m (n+1)
  | some i => μ.firstDeleted U Y m (i.val+1)
def budgetView (Y : ℕ → Ω → B) (n : ℕ) : Option (Fin n) → Ω → B
  | none => Y n
  | some i => Y i.val
theorem budgetPart_mass (μ : FiniteProb Ω) (U : Ω → Option A) (Y : ℕ → Ω → B) (m n : ℕ) :
    (∑ i, μ.prob (fun ω => μ.budgetPart U Y m n i ω ≠ none)) +
      μ.prob (fun ω => μ.firstDeleted U Y m 0 ω ≠ none) = μ.prob (fun ω => U ω ≠ none) := by
  have h := μ.ancestor_mass_partition U Y m (n+1)
  rw [Finset.sum_range_succ'] at h
  simp only [budgetPart, Fintype.sum_option,
    Fin.sum_univ_eq_sum_range (fun i => μ.prob (fun ω => μ.firstDeleted U Y m (i+1) ω ≠ none)) n]
  linarith
theorem budgetPart_mass_le (μ : FiniteProb Ω) (U : Ω → Option A) (Y : ℕ → Ω → B) (m n : ℕ) :
    (∑ i, μ.prob (fun ω => μ.budgetPart U Y m n i ω ≠ none)) ≤ μ.prob (fun ω => U ω ≠ none) := by
  have h := μ.budgetPart_mass U Y m n
  linarith [μ.prob_nonneg (fun ω => μ.firstDeleted U Y m 0 ω ≠ none)]
theorem budgetPart_some_original (μ : FiniteProb Ω) (U : Ω → Option A)
    (Y : ℕ → Ω → B) (m n : ℕ) (i : Option (Fin n)) (ω : Ω) (a : A) :
    μ.budgetPart U Y m n i ω = some a → U ω = some a := by
  cases i with
  | none => exact μ.survivor_some_original U Y m (n+1) ω a
  | some i => exact μ.firstDeleted_some_original U Y m (i.val+1) ω a
theorem survivor_short_support (μ : FiniteProb Ω) (U : Ω → Option A)
    (Y : ℕ → Ω → B) (m n : ℕ) (b : B) (hb : 0 < (μ.map (Y n)).weight b) (a : A)
    (ha : a ∉ ((μ.given (Y n) b).map (μ.survivor U Y m n)).outputList m) :
    ((μ.given (Y n) b).map (μ.survivor U Y m (n+1))).weight (some a) = 0 :=
  μ.kept_given_support (μ.survivor U Y m n) (Y n) m b hb a ha
theorem firstDeleted_short_support (μ : FiniteProb Ω) (U : Ω → Option A)
    (Y : ℕ → Ω → B) (m n : ℕ) (b : B) (hb : 0 < (μ.map (Y n)).weight b) (a : A)
    (ha : a ∉ ((μ.given (Y n) b).map (μ.survivor U Y m n)).outputList m) :
    ((μ.given (Y n) b).map (μ.firstDeleted U Y m (n+1))).weight (some a) = 0 := by
  apply le_antisymm _ (((μ.given (Y n) b).map _).nonneg _)
  calc
    _ ≤ ((μ.given (Y n) b).map (μ.survivor U Y m (n+1))).weight (some a) :=
      (μ.given (Y n) b).prob_mono (fun ω h =>
        μ.firstDeleted_some_survivor U Y m (n+1) ω a h)
    _ = 0 := μ.survivor_short_support U Y m n b hb a ha
omit [Fintype C] in
theorem budgetPart_zero_conflict (μ : FiniteProb Ω) (U V : Ω → Option A)
    (Y Z : ℕ → Ω → B) (m n : ℕ) (F : Ω → C) (E : C → A → A → Prop)
    (hz : μ.prob (fun ω => selectedConflict E (F ω,U ω,V ω)) = 0) (i : Option (Fin n)) :
    μ.prob (fun ω => selectedConflict E
      (F ω,μ.budgetPart U Y m n i ω,μ.budgetPart V Z m n i ω)) = 0 := by
  apply le_antisymm _ (μ.prob_nonneg _)
  calc
    _ ≤ μ.prob (fun ω => selectedConflict E (F ω,U ω,V ω)) := μ.prob_mono (fun ω =>
      selectedConflict_of_restriction E _ _ _ _ _
        (μ.budgetPart_some_original U Y m n i ω) (μ.budgetPart_some_original V Z m n i ω))
    _ = 0 := hz
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
theorem given_positive_original (μ : FiniteProb Ω) (Y : Ω → B) (b : B)
    (hb : 0 < (μ.map Y).weight b) {ω : Ω} (hω : 0 < (μ.given Y b).weight ω) :
    0 < μ.weight ω := by
  rw [μ.given_weight Y b hb] at hω
  have hy := μ.given_support_eq Y b hb
    (show 0 < (μ.given Y b).weight ω by rwa [μ.given_weight Y b hb])
  simp only [hy, bit, if_true, mul_one] at hω
  exact (div_pos_iff_of_pos_right hb).mp hω
theorem given_refinement_mass (μ : FiniteProb Ω) (F : Ω → A) (Y : Ω → B)
    (coarse : A → B) (hY : ∀ ω, Y ω = coarse (F ω)) (a : A)
    (hb : 0 < (μ.map Y).weight (coarse a)) :
    ((μ.given Y (coarse a)).map F).weight a =
      (μ.map F).weight a / (μ.map Y).weight (coarse a) := by
  rw [μ.given_pair_mass F Y a (coarse a) hb]
  congr 1
  apply μ.prob_congr
  intro ω
  simp only [Prod.mk.injEq, hY]
  exact ⟨And.left, fun h => ⟨h,congrArg coarse h⟩⟩
theorem given_given_refinement (μ : FiniteProb Ω) (F : Ω → A) (Y : Ω → B)
    (coarse : A → B) (hY : ∀ ω, Y ω = coarse (F ω)) (a : A)
    (ha : 0 < (μ.map F).weight a) :
    (μ.given Y (coarse a)).given F a = μ.given F a := by
  have hb : 0 < (μ.map Y).weight (coarse a) := lt_of_lt_of_le ha
    (μ.prob_mono (fun ω h => (hY ω).trans (congrArg coarse h)))
  have hm := μ.given_refinement_mass F Y coarse hY a hb
  have hp : 0 < ((μ.given Y (coarse a)).map F).weight a := by rw [hm]; positivity
  ext ω
  rw [given_weight _ F a hp, μ.given_weight Y (coarse a) hb, hm, μ.given_weight F a ha]
  by_cases hf : F ω = a
  · have hy : Y ω = coarse a := (hY ω).trans (congrArg coarse hf)
    simp only [hf, hy, bit, if_true, mul_one]
    field_simp
  · simp [bit, hf]
theorem given_given_at_support (μ : FiniteProb Ω) (F : Ω → A) (Y : Ω → B)
    (coarse : A → B) (hY : ∀ ω, Y ω = coarse (F ω)) (b : B)
    (hb : 0 < (μ.map Y).weight b) {ω : Ω} (hω : 0 < (μ.given Y b).weight ω) :
    (μ.given Y b).given F (F ω) = μ.given F (F ω) := by
  have hy := μ.given_support_eq Y b hb hω
  have ha := μ.map_weight_pos F (μ.given_positive_original Y b hb hω)
  have h := μ.given_given_refinement F Y coarse hY (F ω) ha
  rwa [← hY ω, hy] at h
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
theorem expect_invariant (μ : FiniteProb Ω) (e : Ω → Ω) (he : μ.map e = μ) (f : Ω → ℝ) :
    μ.expect (fun ω => f (e ω)) = μ.expect f := by
  rw [← μ.expect_map e f, he]
theorem prob_invariant (μ : FiniteProb Ω) (e : Ω → Ω) (he : μ.map e = μ) (E : Ω → Prop) :
    μ.prob (fun ω => E (e ω)) = μ.prob E := μ.expect_invariant e he (fun ω => bit (E ω))
theorem map_transport (μ : FiniteProb Ω) (e : Ω → Ω) (he : μ.map e = μ)
    (X X' : Ω → A) (hX : ∀ ω, X' (e ω) = X ω) : μ.map X' = μ.map X := by
  nth_rw 1 [← he]
  rw [map_comp]
  exact congrArg (map μ) (funext hX)
theorem given_map_transport (μ : FiniteProb Ω) (e : Ω → Ω) (he : μ.map e = μ)
    (X X' : Ω → A) (Y Y' : Ω → B) (β : B ≃ B)
    (hX : ∀ ω, X' (e ω) = X ω) (hY : ∀ ω, Y' (e ω) = β (Y ω)) (b : B) :
    (μ.given Y' (β b)).map X' = (μ.given Y b).map X := by
  have hmass : (μ.map Y').weight (β b) = (μ.map Y).weight b := by
    change μ.prob (fun ω => Y' ω = β b) = μ.prob (fun ω => Y ω = b)
    rw [← μ.prob_invariant e he (fun ω => Y' ω = β b)]
    exact μ.prob_congr (fun ω => by rw [hY, β.injective.eq_iff])
  by_cases hb : 0 < (μ.map Y).weight b
  · have hb' : 0 < (μ.map Y').weight (β b) := by rwa [hmass]
    ext a
    rw [given_pair_mass _ X' Y' a (β b) hb', given_pair_mass _ X Y a b hb, hmass]
    congr 1
    change μ.prob (fun ω => (X' ω,Y' ω) = (a,β b)) = μ.prob (fun ω => (X ω,Y ω) = (a,b))
    rw [← μ.prob_invariant e he (fun ω => (X' ω,Y' ω) = (a,β b))]
    apply μ.prob_congr
    intro ω
    simp only [hX, hY, Prod.mk.injEq, β.injective.eq_iff]
  · have hb' : ¬ 0 < (μ.map Y').weight (β b) := by rwa [hmass]
    simp only [given, hb, hb', dif_neg]
    exact μ.map_transport e he X X' hX
theorem keptOutput_transport (μ : FiniteProb Ω) (e : Ω → Ω) (he : μ.map e = μ)
    (U U' : Ω → Option A) (Y Y' : Ω → B) (β : B ≃ B)
    (hU : ∀ ω, U' (e ω) = U ω) (hY : ∀ ω, Y' (e ω) = β (Y ω)) (m : ℕ) (ω : Ω) :
    μ.keptOutput U' Y' m (e ω) = μ.keptOutput U Y m ω := by
  unfold keptOutput
  rw [hU, hY, μ.given_map_transport e he U U' Y Y' β hU hY]
theorem deletedOutput_transport (μ : FiniteProb Ω) (e : Ω → Ω) (he : μ.map e = μ)
    (U U' : Ω → Option A) (Y Y' : Ω → B) (β : B ≃ B)
    (hU : ∀ ω, U' (e ω) = U ω) (hY : ∀ ω, Y' (e ω) = β (Y ω)) (m : ℕ) (ω : Ω) :
    μ.deletedOutput U' Y' m (e ω) = μ.deletedOutput U Y m ω := by
  unfold deletedOutput
  rw [hU, hY, μ.given_map_transport e he U U' Y Y' β hU hY]
theorem survivor_transport (μ : FiniteProb Ω) (e : Ω → Ω) (he : μ.map e = μ)
    (U U' : Ω → Option A) (Y Y' : ℕ → Ω → B) (β : ℕ → B ≃ B)
    (hU : ∀ ω, U' (e ω) = U ω) (hY : ∀ n ω, Y' n (e ω) = β n (Y n ω)) (m n : ℕ) :
    ∀ ω, μ.survivor U' Y' m n (e ω) = μ.survivor U Y m n ω := by
  induction n with
  | zero => exact hU
  | succ n ih => exact μ.keptOutput_transport e he _ _ _ _ (β n) ih (hY n) m
theorem firstDeleted_transport (μ : FiniteProb Ω) (e : Ω → Ω) (he : μ.map e = μ)
    (U U' : Ω → Option A) (Y Y' : ℕ → Ω → B) (β : ℕ → B ≃ B)
    (hU : ∀ ω, U' (e ω) = U ω) (hY : ∀ n ω, Y' n (e ω) = β n (Y n ω)) (m n : ℕ) :
    ∀ ω, μ.firstDeleted U' Y' m n (e ω) = μ.firstDeleted U Y m n ω :=
  μ.deletedOutput_transport e he _ _ _ _ (β n) (μ.survivor_transport e he U U' Y Y' β hU hY m n)
    (hY n) m
theorem entropy_transport (μ : FiniteProb Ω) (e : Ω → Ω) (he : μ.map e = μ)
    (X X' : Ω → A) (α : A ≃ A) (hX : ∀ ω, X' (e ω) = α (X ω)) :
    μ.entropyOf X' = μ.entropyOf X := by
  nth_rw 1 [← he]
  rw [entropyOf_map]
  rw [μ.entropyOf_congr hX]
  exact μ.entropyOf_comp_injective X α α.injective
theorem conditional_entropy_transport (μ : FiniteProb Ω) (e : Ω → Ω) (he : μ.map e = μ)
    (X X' : Ω → A) (Y Y' : Ω → B) (α : A ≃ A) (β : B ≃ B)
    (hX : ∀ ω, X' (e ω) = α (X ω)) (hY : ∀ ω, Y' (e ω) = β (Y ω)) :
    μ.condEntropy X' Y' = μ.condEntropy X Y := by
  unfold condEntropy
  rw [μ.entropy_transport e he (fun ω => (X ω,Y ω)) (fun ω => (X' ω,Y' ω))
      (α.prodCongr β) (fun ω => Prod.ext (hX ω) (hY ω)),
    μ.entropy_transport e he Y Y' β hY]
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω A B C I : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype I]
def occupancyScalar (μ : FiniteProb Ω) (U : Ω → Option A) (Y : Ω → B) (D : ℝ) (b : B) : ℝ :=
  max ((μ.given Y b).prob (fun ω => U ω ≠ none)-2/D) 0 / 2
omit [Fintype A] in
theorem occupancyScalar_nonneg (μ : FiniteProb Ω) (U : Ω → Option A) (Y : Ω → B)
    (D : ℝ) (b : B) : 0 ≤ μ.occupancyScalar U Y D b := by
  exact div_nonneg (le_max_right _ _) (by norm_num)
omit [Fintype A] in
theorem occupancyScalar_le_one (μ : FiniteProb Ω) (U : Ω → Option A) (Y : Ω → B)
    {D : ℝ} (hD : 0 < D) (b : B) : μ.occupancyScalar U Y D b ≤ 1 := by
  have h := (μ.given Y b).prob_le_one (fun ω => U ω ≠ none)
  have hi : 0 < 2/D := div_pos (by norm_num) hD
  unfold occupancyScalar
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  exact max_le (by linarith) (by norm_num)
omit [Fintype A] in
theorem occupancyScalar_mass (μ : FiniteProb Ω) (U : Ω → Option A) (Y : Ω → B) (D : ℝ) :
    μ.prob (fun ω => U ω ≠ none) ≤
      2*μ.expect (fun ω => μ.occupancyScalar U Y D (Y ω))+2/D := by
  have h := (μ.map Y).expect_mono (fun b =>
    show (μ.given Y b).prob (fun ω => U ω ≠ none) ≤ 2*μ.occupancyScalar U Y D b+2/D by
      have h := le_max_left ((μ.given Y b).prob (fun ω => U ω ≠ none)-2/D) 0
      dsimp [occupancyScalar]
      linarith)
  rw [expect_add, expect_mul, expect_const] at h
  have ht := μ.total_conditional_expectation Y (fun ω => bit (U ω ≠ none))
  change (μ.map Y).expect (fun b => (μ.given Y b).prob (fun ω => U ω ≠ none)) =
    μ.prob (fun ω => U ω ≠ none) at ht
  rwa [ht, expect_map] at h
theorem relative_branch_failures (μ : FiniteProb Ω) (U : Ω → Option A)
    (Y : Ω → B) (F : I → Ω → C) (coarse : I → C → B)
    (href : ∀ i ω, Y ω = coarse i (F i ω)) (ell M m : ℕ)
    (hD : 12 ≤ (Fintype.card I : ℝ)) (hlog : 1 ≤ Real.log (Fintype.card I : ℝ))
    (hM : 0 < M) (hm : 0 < m) (hellM : 32*ell ≤ M)
    (hsize : (M:ℝ)*Fintype.card I ≤ (Fintype.card I : ℝ)^4)
    (hratio : (M:ℝ)/m = 1/(Fintype.card I : ℝ))
    (b : B) (hb : 0 < (μ.map Y).weight b)
    (hind : (μ.given Y b).Independent F)
    (hatom : ∀ a, ((μ.given Y b).map U).weight (some a) ≤ 1/(m:ℝ))
    (hf : 0 < μ.occupancyScalar U Y (Fintype.card I) b) :
    (∑ i, (μ.given Y b).prob (fun ω =>
      ((μ.given (F i) (F i ω)).map U).tail ell <
        μ.occupancyScalar U Y (Fintype.card I) b)) ≤
      256*Real.log (Fintype.card I : ℝ) := by
  let D : ℝ := Fintype.card I
  have hDp : 0 < D := by dsimp [D]; linarith
  have hlo := (((μ.given Y b).map U)).tail_lower_of_atom_bound M
    (show (0:ℝ) ≤ 1/(m:ℝ) by positivity) hatom
  rw [prob_map, mul_one_div, hratio] at hlo
  have hscalar : μ.occupancyScalar U Y D b =
      ((μ.given Y b).prob (fun ω => U ω ≠ none)-2/D)/2 := by
    unfold occupancyScalar at hf ⊢
    rw [max_eq_left]
    by_contra h
    rw [max_eq_right (le_of_not_ge h)] at hf
    norm_num at hf
  have hp : 2/D < (μ.given Y b).prob (fun ω => U ω ≠ none) := by
    change 0 < μ.occupancyScalar U Y D b at hf
    rw [hscalar] at hf
    linarith
  have ht : 1/D ≤ ((μ.given Y b).map U).tail M := by
    change _ - 1/D ≤ _ at hlo
    simp only [div_eq_mul_inv] at hp hlo ⊢
    linarith
  have hft : μ.occupancyScalar U Y D b ≤ ((μ.given Y b).map U).tail M/2 := by
    rw [hscalar]
    change _ - 1/D ≤ _ at hlo
    have hi : 0 < 1/D := one_div_pos.mpr hDp
    simp only [div_eq_mul_inv] at hlo hi ⊢
    linarith
  have hbranch := (μ.given Y b).branch_transfer F U hind ell M hD hlog hM hellM hsize ht
  apply le_trans _ hbranch
  apply Finset.sum_le_sum
  intro i _
  apply (μ.given Y b).expect_mono_on_support
  intro ω hω
  have he := μ.given_given_at_support (F i) Y (coarse i) (href i) b hb hω
  try dsimp only
  rw [he]
  exact bit_mono (fun h => lt_of_lt_of_le h hft)
theorem weighted_branch_failures (μ : FiniteProb Ω) (U : Ω → Option A)
    (Y : Ω → B) (F : I → Ω → C) (coarse : I → C → B)
    (href : ∀ i ω, Y ω = coarse i (F i ω)) (ell M m : ℕ)
    (hD : 12 ≤ (Fintype.card I : ℝ)) (hlog : 1 ≤ Real.log (Fintype.card I : ℝ))
    (hM : 0 < M) (hm : 0 < m) (hellM : 32*ell ≤ M)
    (hsize : (M:ℝ)*Fintype.card I ≤ (Fintype.card I : ℝ)^4)
    (hratio : (M:ℝ)/m = 1/(Fintype.card I : ℝ))
    (hind : ∀ b, 0 < (μ.map Y).weight b → (μ.given Y b).Independent F)
    (hatom : ∀ b, 0 < (μ.map Y).weight b → ∀ a,
      ((μ.given Y b).map U).weight (some a) ≤ 1/(m:ℝ)) :
    (∑ i, μ.expect (fun ω => μ.occupancyScalar U Y (Fintype.card I) (Y ω) *
      bit (((μ.given (F i) (F i ω)).map U).tail ell <
        μ.occupancyScalar U Y (Fintype.card I) (Y ω)))) ≤
      256*Real.log (Fintype.card I : ℝ) *
        μ.expect (fun ω => μ.occupancyScalar U Y (Fintype.card I) (Y ω)) := by
  let f := μ.occupancyScalar U Y (Fintype.card I)
  let fail := fun i ω => ((μ.given (F i) (F i ω)).map U).tail ell < f (Y ω)
  have hpoint (b : B) (hb : 0 < (μ.map Y).weight b) :
      (μ.given Y b).expect (fun ω => ∑ i, f (Y ω)*bit (fail i ω)) ≤
        256*Real.log (Fintype.card I : ℝ)*f b := by
    rw [expect_sum]
    have he (i : I) : (μ.given Y b).expect (fun ω => f (Y ω)*bit (fail i ω)) =
        f b * (μ.given Y b).prob (fun ω => ((μ.given (F i) (F i ω)).map U).tail ell < f b) := by
      rw [μ.given_pullout Y b hb f]
      congr 1
      exact μ.given_prob_congr Y b hb _ _ (by intro ω hω; simp only [fail, hω])
    simp only [he, ← Finset.mul_sum]
    by_cases hf : 0 < f b
    · have h := μ.relative_branch_failures U Y F coarse href ell M m hD hlog hM hm
        hellM hsize hratio b hb (hind b hb) (hatom b hb) hf
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left h hf.le
    · have hz : f b = 0 := le_antisymm (le_of_not_gt hf) (μ.occupancyScalar_nonneg U Y _ b)
      simp [hz]
  have hav := (μ.map Y).expect_mono_on_support _ _ hpoint
  rw [expect_mul] at hav
  have ht := μ.total_conditional_expectation Y (fun ω => ∑ i, f (Y ω)*bit (fail i ω))
  change (μ.map Y).expect (fun b => (μ.given Y b).expect
    (fun ω => ∑ i, f (Y ω)*bit (fail i ω))) = _ at ht
  rw [ht, expect_sum, expect_map] at hav
  exact hav
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
theorem sum_le_of_charging {V E : Type*} [Fintype V] [Fintype E]
    (active : V → Prop) (d : ℕ) (route : ({v // active v} × Fin d) ↪ E)
    (g : V → ℝ) (h : E → ℝ) (hzero : ∀ v, ¬ active v → g v = 0)
    (hnonneg : ∀ e, 0 ≤ h e) (hcharge : ∀ z, g z.1.val ≤ h (route z)) :
    (d : ℝ) * (∑ v, g v) ≤ ∑ e, h e := by
  have hz : (∑ v : {v // ¬ active v}, g v.val) = 0 :=
    Finset.sum_eq_zero (fun v _ => hzero v.val v.property)
  have hsum := Fintype.sum_subtype_add_sum_subtype active g
  rw [hz, add_zero] at hsum
  have hcount : (∑ z : {v // active v} × Fin d, g z.1.val) = (d : ℝ)*(∑ v, g v) := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum]
  rw [← hcount]
  calc
    _ ≤ ∑ z, h (route z) := Finset.sum_le_sum (fun z _ => hcharge z)
    _ = ∑ e ∈ Finset.univ.map route, h e := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun e _ _ => hnonneg e)
structure SourceCharge {I V E : Type*} [DecidableEq I]
    (left right : E → V) (reads vertexView : V → Finset I)
    (edgeView : E → Finset I) (d : ℕ) where
  route : ∀ i : I, ({v // i ∈ reads v ∧ i ∉ vertexView v} × Fin d) ↪ E
  incident : ∀ i z, left (route i z) = z.1.val ∨ right (route i z) = z.1.val
  contains : ∀ i z, vertexView z.1.val ⊆ edgeView (route i z)
  fresh : ∀ i z, i ∉ edgeView (route i z)
namespace FiniteProb
theorem conditional_edge_vertex_entropy {n d : ℕ}
    {V E A : Type*} [Fintype V] [Fintype E] [Fintype A]
    {T : Fin n → Type*} [∀ i, Fintype (T i)]
    (P : ∀ i, FiniteProb (T i)) (Y : V → (∀ i, T i) → A)
    (left right : E → V) (reads vertexView : V → Finset (Fin n))
    (edgeView : E → Finset (Fin n))
    (hlocal : ∀ v i, i ∉ reads v → DoesNotRead (Y v) i)
    (charge : SourceCharge left right reads vertexView edgeView d) :
    (d : ℝ) * (∑ v, (pi P).condEntropy (Y v) (observeInputs (vertexView v))) ≤
      ∑ e, (pi P).condEntropy (fun x => (Y (left e) x,Y (right e) x))
        (observeInputs (edgeView e)) := by
  have hstep (i : Fin n) :
      (d : ℝ)*(∑ v, revealGain P (Y v) (vertexView v ∪ revealPrefix i.val) i) ≤
        ∑ e, revealGain P (fun x => (Y (left e) x,Y (right e) x))
          (edgeView e ∪ revealPrefix i.val) i := by
    apply sum_le_of_charging (fun v => i ∈ reads v ∧ i ∉ vertexView v) d (charge.route i)
    · intro v hv
      by_cases hi : i ∈ vertexView v
      · exact revealGain_known P (Y v) _ i (Finset.mem_union_left _ hi)
      · exact revealGain_unread P (Y v) _ i (hlocal v i (fun h => hv ⟨h,hi⟩))
    · intro e
      exact revealGain_nonneg P _ _ i
    · intro z
      apply revealGain_refinement P _ _ _ _ i
      · exact Finset.union_subset_union (charge.contains i z) (Finset.Subset.refl _)
      · exact fun h => (Finset.mem_union.mp h).elim (charge.fresh i z) (self_not_revealPrefix i)
      · intro x y hxy
        rcases charge.incident i z with hleft | hright
        · simpa only [hleft] using congrArg Prod.fst hxy
        · simpa only [hright] using congrArg Prod.snd hxy
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hstep i)
  rw [← Finset.mul_sum, Finset.sum_comm] at hs
  conv_rhs at hs => rw [Finset.sum_comm]
  simpa only [revealGain_sum] using hs
theorem symmetric_conditional_edge_entropy {n d : ℕ}
    {V E A : Type*} [Fintype V] [Nonempty V] [Fintype E] [Fintype A]
    {T : Fin n → Type*} [∀ i, Fintype (T i)]
    (P : ∀ i, FiniteProb (T i)) (Y : V → (∀ i, T i) → A)
    (left right : E → V) (reads vertexView : V → Finset (Fin n))
    (edgeView : E → Finset (Fin n))
    (hlocal : ∀ v i, i ∉ reads v → DoesNotRead (Y v) i)
    (charge : SourceCharge left right reads vertexView edgeView d)
    (hcard : 2*Fintype.card E = (d+1)*Fintype.card V) {Hv He : ℝ}
    (hv : ∀ v, (pi P).condEntropy (Y v) (observeInputs (vertexView v)) = Hv)
    (he : ∀ e, (pi P).condEntropy (fun x => (Y (left e) x,Y (right e) x))
      (observeInputs (edgeView e)) = He) :
    ((d : ℝ)+1)/2*He ≥ (d : ℝ)*Hv := by
  have h := conditional_edge_vertex_entropy P Y left right reads vertexView edgeView hlocal charge
  simp only [hv, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hc : (Fintype.card E : ℝ) = ((d : ℝ)+1)*(Fintype.card V : ℝ)/2 := by
    have hc' : (2:ℝ)*Fintype.card E = ((d : ℝ)+1)*Fintype.card V := by exact_mod_cast hcard
    linarith
  rw [hc] at h
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hp).mp
  convert h using 1 <;> first | ring | rfl
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
variable {I V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq I] [DecidableEq V] [DecidableEq E]
def edgeIncident (left right : E → V) (v : V) (e : E) : Prop := left e = v ∨ right e = v
def sourceChargeOfParents (left right : E → V) (reads vertexView : V → Finset I)
    (edgeView : E → Finset I) (d : ℕ)
    (parent : ∀ i, {v // i ∈ reads v ∧ i ∉ vertexView v} → E)
    (hdegree : ∀ v, (Finset.univ.filter (edgeIncident left right v)).card = d+1)
    (hparent : ∀ i v, edgeIncident left right v.val (parent i v))
    (hcover : ∀ i (v w : {v // i ∈ reads v ∧ i ∉ vertexView v}), v.val ≠ w.val →
      ∀ e, edgeIncident left right v.val e → edgeIncident left right w.val e →
        e = parent i v ∨ e = parent i w)
    (hinner : ∀ i v e, edgeIncident left right v.val e →
      i ∈ edgeView e → e = parent i v)
    (hcontains : ∀ v e, edgeIncident left right v e → vertexView v ⊆ edgeView e) :
    SourceCharge left right reads vertexView edgeView d := by
  let outgoing := fun i (v : {v // i ∈ reads v ∧ i ∉ vertexView v}) =>
    (Finset.univ.filter (edgeIncident left right v.val)).erase (parent i v)
  have hcard (i : I) (v : {v // i ∈ reads v ∧ i ∉ vertexView v}) :
      (outgoing i v).card = d := by
    dsimp [outgoing]
    rw [Finset.card_erase_of_mem (by simp [hparent i v]), hdegree]
    omega
  let enum := fun i (v : {v // i ∈ reads v ∧ i ∉ vertexView v}) =>
    (Fintype.equivOfCardEq (by simp [hcard i v]) : Fin d ≃ {e // e ∈ outgoing i v})
  let send := fun i (v : {v // i ∈ reads v ∧ i ∉ vertexView v}) (j : Fin d) => (enum i v j).val
  have hsend_inc (i : I) (v : {v // i ∈ reads v ∧ i ∉ vertexView v}) (j : Fin d) :
      edgeIncident left right v.val (send i v j) := by
    exact (Finset.mem_filter.mp (Finset.mem_erase.mp (enum i v j).property).2).2
  have hsend_ne (i : I) (v : {v // i ∈ reads v ∧ i ∉ vertexView v}) (j : Fin d) :
      send i v j ≠ parent i v := (Finset.mem_erase.mp (enum i v j).property).1
  have hinj (i : I) : Function.Injective (fun z : {v // i ∈ reads v ∧ i ∉ vertexView v} × Fin d =>
      send i z.1 z.2) := by
    rintro ⟨v,j⟩ ⟨w,k⟩ heq
    change send i v j = send i w k at heq
    by_cases hvw : v.val = w.val
    · have he : v = w := Subtype.ext hvw
      subst w
      have hsub : enum i v j = enum i v k := Subtype.ext heq
      have hjk := (enum i v).injective hsub
      exact Prod.ext rfl hjk
    · have hwinc : edgeIncident left right w.val (send i v j) := by
        rw [heq]
        exact hsend_inc i w k
      rcases hcover i v w hvw (send i v j) (hsend_inc i v j) hwinc with hp | hp
      · exact False.elim (hsend_ne i v j hp)
      · exact False.elim (hsend_ne i w k (heq.symm.trans hp))
  refine ⟨fun i => ⟨fun z => send i z.1 z.2, hinj i⟩, ?_, ?_, ?_⟩
  · intro i z
    exact hsend_inc i z.1 z.2
  · intro i z
    exact hcontains z.1.val _ (hsend_inc i z.1 z.2)
  · intro i z hi
    exact hsend_ne i z.1 z.2 (hinner i z.1 _ (hsend_inc i z.1 z.2) hi)
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
def endpoint {V E : Type*} (left right : E → V) (e : E) (b : Bool) : V :=
  if b then right e else left e
structure EndpointTransport {Ω V E A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (μ : FiniteProb Ω) (U : V → Ω → Option A) (W : ℕ → V → Ω → B) (F : ℕ → E → Ω → B)
    (left right : E → V) (s t : E × Bool) where
  input : Ω → Ω
  preserves : μ.map input = μ
  firstView : ℕ → B ≃ B
  secondView : ℕ → B ≃ B
  sharedView : ℕ → B ≃ B
  outputFirst : ∀ ω, U (endpoint left right t.1 t.2) (input ω) = U (endpoint left right s.1 s.2) ω
  outputSecond : ∀ ω, U (endpoint left right t.1 (!t.2)) (input ω) = U (endpoint left right s.1 (!s.2)) ω
  viewFirst : ∀ j ω, W j (endpoint left right t.1 t.2) (input ω) =
    firstView j (W j (endpoint left right s.1 s.2) ω)
  viewSecond : ∀ j ω, W j (endpoint left right t.1 (!t.2)) (input ω) =
    secondView j (W j (endpoint left right s.1 (!s.2)) ω)
  viewShared : ∀ j ω, F j t.1 (input ω) = sharedView j (F j s.1 ω)
def ViewHomogeneous {Ω V E A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (μ : FiniteProb Ω) (U : V → Ω → Option A) (W : ℕ → V → Ω → B) (F : ℕ → E → Ω → B)
    (left right : E → V) : Prop :=
  ∀ s t : E × Bool, Nonempty (EndpointTransport μ U W F left right s t)
namespace FiniteProb
variable {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
theorem occupancyScalar_transport (μ : FiniteProb Ω) (e : Ω → Ω) (he : μ.map e = μ)
    (U U' : Ω → Option A) (Y Y' : Ω → B) (β : B ≃ B)
    (hU : ∀ ω, U' (e ω) = U ω) (hY : ∀ ω, Y' (e ω) = β (Y ω)) (D : ℝ) (ω : Ω) :
    μ.occupancyScalar U' Y' D (Y' (e ω)) = μ.occupancyScalar U Y D (Y ω) := by
  rw [hY]
  unfold occupancyScalar
  rw [← (μ.given Y' (β (Y ω))).prob_map U' (fun x => x ≠ none),
    μ.given_map_transport e he U U' Y Y' β hU hY, prob_map]
end FiniteProb
namespace ViewHomogeneous
variable {Ω V E A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    {μ : FiniteProb Ω} {U : V → Ω → Option A} {W : ℕ → V → Ω → B} {F : ℕ → E → Ω → B}
    {left right : E → V}
theorem survivor (h : ViewHomogeneous μ U W F left right) (m n : ℕ) :
    ViewHomogeneous μ (fun v => μ.survivor (U v) (fun j => W (j+1) v) m n) W F left right := by
  intro s t
  obtain ⟨a⟩ := h s t
  exact ⟨{ a with
    outputFirst := μ.survivor_transport a.input a.preserves _ _ _ _ (fun j => a.firstView (j+1))
      a.outputFirst (fun j => a.viewFirst (j+1)) m n
    outputSecond := μ.survivor_transport a.input a.preserves _ _ _ _ (fun j => a.secondView (j+1))
      a.outputSecond (fun j => a.viewSecond (j+1)) m n }⟩
theorem firstDeleted (h : ViewHomogeneous μ U W F left right) (m n : ℕ) :
    ViewHomogeneous μ (fun v => μ.firstDeleted (U v) (fun j => W (j+1) v) m n) W F left right := by
  intro s t
  obtain ⟨a⟩ := h s t
  exact ⟨{ a with
    outputFirst := μ.firstDeleted_transport a.input a.preserves _ _ _ _ (fun j => a.firstView (j+1))
      a.outputFirst (fun j => a.viewFirst (j+1)) m n
    outputSecond := μ.firstDeleted_transport a.input a.preserves _ _ _ _ (fun j => a.secondView (j+1))
      a.outputSecond (fun j => a.viewSecond (j+1)) m n }⟩
theorem scalar_pair_moment (h : ViewHomogeneous μ U W F left right) (j : ℕ) (D : ℝ)
    (e e' : E) :
    μ.expect (fun ω => μ.occupancyScalar (U (left e')) (W j (left e')) D (W j (left e') ω) *
      μ.occupancyScalar (U (right e')) (W j (right e')) D (W j (right e') ω)) =
    μ.expect (fun ω => μ.occupancyScalar (U (left e)) (W j (left e)) D (W j (left e) ω) *
      μ.occupancyScalar (U (right e)) (W j (right e)) D (W j (right e) ω)) := by
  obtain ⟨a⟩ := h (e,false) (e',false)
  rw [← μ.expect_invariant a.input a.preserves]
  apply μ.expect_congr
  intro ω
  have h1 := μ.occupancyScalar_transport a.input a.preserves _ _ _ _ (a.firstView j)
    a.outputFirst (a.viewFirst j) D ω
  have h2 := μ.occupancyScalar_transport a.input a.preserves _ _ _ _ (a.secondView j)
    a.outputSecond (a.viewSecond j) D ω
  simpa only [endpoint, Bool.not_false, Bool.false_eq_true, if_false, if_true] using congrArg₂ (·*·) h1 h2
theorem scalar_mean (h : ViewHomogeneous μ U W F left right) (j : ℕ) (D : ℝ)
    (e₀ : E) (v : V) (hcover : ∃ e b, endpoint left right e b = v) :
    μ.expect (fun ω => μ.occupancyScalar (U v) (W j v) D (W j v ω)) =
      μ.expect (fun ω => μ.occupancyScalar (U (left e₀)) (W j (left e₀)) D (W j (left e₀) ω)) := by
  obtain ⟨e,b,rfl⟩ := hcover
  obtain ⟨a⟩ := h (e₀,false) (e,b)
  rw [← μ.expect_invariant a.input a.preserves]
  apply μ.expect_congr
  intro ω
  exact μ.occupancyScalar_transport a.input a.preserves _ _ _ _ (a.firstView j)
    a.outputFirst (a.viewFirst j) D ω
theorem weighted_failure_equal (h : ViewHomogeneous μ U W F left right)
    (j : ℕ) (D : ℝ) (ell : ℕ) (v : V) (e e' : E)
    (hv : edgeIncident left right v e) (hv' : edgeIncident left right v e') :
    μ.expect (fun ω => μ.occupancyScalar (U v) (W j v) D (W j v ω) *
      bit (((μ.given (F j e') (F j e' ω)).map (U v)).tail ell <
        μ.occupancyScalar (U v) (W j v) D (W j v ω))) =
    μ.expect (fun ω => μ.occupancyScalar (U v) (W j v) D (W j v ω) *
      bit (((μ.given (F j e) (F j e ω)).map (U v)).tail ell <
        μ.occupancyScalar (U v) (W j v) D (W j v ω))) := by
  have hb : ∃ b, endpoint left right e b = v :=
    hv.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  have hb' : ∃ b, endpoint left right e' b = v :=
    hv'.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨b,hb⟩ := hb
  obtain ⟨b',hb'⟩ := hb'
  obtain ⟨a⟩ := h (e,b) (e',b')
  have hu : ∀ ω, U v (a.input ω) = U v ω := by simpa only [hb, hb'] using a.outputFirst
  have hy : ∀ ω, W j v (a.input ω) = a.firstView j (W j v ω) := by
    simpa only [hb, hb'] using a.viewFirst j
  rw [← μ.expect_invariant a.input a.preserves]
  apply μ.expect_congr
  intro ω
  have hs := μ.occupancyScalar_transport a.input a.preserves (U v) (U v) (W j v) (W j v)
    (a.firstView j) hu hy D ω
  have ht := μ.given_map_transport a.input a.preserves (U v) (U v) (F j e) (F j e')
    (a.sharedView j) hu (a.viewShared j) (F j e ω)
  rw [hs, a.viewShared j ω, ht]
theorem output_distribution (h : ViewHomogeneous μ U W F left right)
    (e₀ : E) (v : V) (hcover : ∃ e b, endpoint left right e b = v) :
    μ.map (U v) = μ.map (U (left e₀)) := by
  obtain ⟨e,b,rfl⟩ := hcover
  obtain ⟨a⟩ := h (e₀,false) (e,b)
  exact μ.map_transport a.input a.preserves _ _ a.outputFirst
theorem vertex_conditional_entropy (h : ViewHomogeneous μ U W F left right)
    (j : ℕ) (e₀ : E) (v : V) (hcover : ∃ e b, endpoint left right e b = v) :
    μ.condEntropy (U v) (W j v) = μ.condEntropy (U (left e₀)) (W j (left e₀)) := by
  obtain ⟨e,b,rfl⟩ := hcover
  obtain ⟨a⟩ := h (e₀,false) (e,b)
  exact μ.conditional_entropy_transport a.input a.preserves _ _ _ _ (Equiv.refl _) (a.firstView j)
    a.outputFirst (a.viewFirst j)
theorem edge_conditional_entropy (h : ViewHomogeneous μ U W F left right)
    (j : ℕ) (e₀ e : E) :
    μ.condEntropy (fun ω => (U (left e) ω,U (right e) ω)) (F j e) =
      μ.condEntropy (fun ω => (U (left e₀) ω,U (right e₀) ω)) (F j e₀) := by
  obtain ⟨a⟩ := h (e₀,false) (e,false)
  exact μ.conditional_entropy_transport a.input a.preserves _ _ _ _ (Equiv.refl _) (a.sharedView j)
    (fun ω => Prod.ext (a.outputFirst ω) (a.outputSecond ω)) (a.viewShared j)
end ViewHomogeneous
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
def sourcePrefix (I : Type*) [Fintype I] [DecidableEq I] (t : ℕ) : Finset I :=
  Finset.univ.filter (fun i => (Fintype.equivFin I i).val < t)
@[simp] theorem sourcePrefix_zero (I : Type*) [Fintype I] [DecidableEq I] :
    sourcePrefix I 0 = ∅ := by ext i; simp [sourcePrefix]
@[simp] theorem sourcePrefix_full (I : Type*) [Fintype I] [DecidableEq I] :
    sourcePrefix I (Fintype.card I) = Finset.univ := by
  ext i
  simp [sourcePrefix, (Fintype.equivFin I i).isLt]
theorem sourcePrefix_succ (I : Type*) [Fintype I] [DecidableEq I]
    (i : Fin (Fintype.card I)) :
    sourcePrefix I (i.val+1) = insert ((Fintype.equivFin I).symm i) (sourcePrefix I i.val) := by
  ext j
  simp only [sourcePrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  rw [← (Fintype.equivFin I).apply_eq_iff_eq_symm_apply, Fin.ext_iff]
  omega
theorem source_not_prefix (I : Type*) [Fintype I] [DecidableEq I]
    (i : Fin (Fintype.card I)) : (Fintype.equivFin I).symm i ∉ sourcePrefix I i.val := by
  simp [sourcePrefix]
namespace FiniteProb
theorem revealGain_sum_finite {I : Type*} [Fintype I] [DecidableEq I]
    {T : I → Type*} [∀ i, Fintype (T i)] {A : Type*} [Fintype A]
    (P : ∀ i, FiniteProb (T i)) (Y : (∀ i, T i) → A) (S : Finset I) :
    (∑ i : Fin (Fintype.card I), revealGain P Y (S ∪ sourcePrefix I i.val)
      ((Fintype.equivFin I).symm i)) = (pi P).condEntropy Y (observeInputs S) := by
  let f : ℕ → ℝ := fun t => (pi P).condEntropy Y (observeInputs (S ∪ sourcePrefix I t))
  have he (i : Fin (Fintype.card I)) : revealGain P Y (S ∪ sourcePrefix I i.val)
      ((Fintype.equivFin I).symm i) = f i.val-f (i.val+1) := by
    simp only [revealGain, f, sourcePrefix_succ, Finset.union_insert]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun t => f t-f (t+1)) (Fintype.card I), Finset.sum_range_sub']
  have hfull : f (Fintype.card I) = 0 := by
    change (pi P).condEntropy Y (observeInputs (S ∪ sourcePrefix I (Fintype.card I))) = 0
    rw [sourcePrefix_full, Finset.union_eq_right.mpr (Finset.subset_univ S)]
    apply (pi P).condEntropy_of_determined
    intro x y hxy
    exact congrArg Y (funext (fun i => (observeInputs_eq_iff Finset.univ x y).mp hxy i
      (Finset.mem_univ i)))
  rw [hfull, sub_zero]
  simp [f]
theorem conditional_edge_vertex_entropy_finite {I V E A : Type*}
    [Fintype I] [DecidableEq I] [Fintype V] [Fintype E] [Fintype A]
    {T : I → Type*} [∀ i, Fintype (T i)]
    (P : ∀ i, FiniteProb (T i)) (Y : V → (∀ i, T i) → A)
    (left right : E → V) (reads vertexView : V → Finset I) (edgeView : E → Finset I) {d : ℕ}
    (hlocal : ∀ v, ReadsOnly (Y v) (reads v))
    (charge : SourceCharge left right reads vertexView edgeView d) :
    (d : ℝ)*(∑ v, (pi P).condEntropy (Y v) (observeInputs (vertexView v))) ≤
      ∑ e, (pi P).condEntropy (fun x => (Y (left e) x,Y (right e) x))
        (observeInputs (edgeView e)) := by
  have hstep (j : Fin (Fintype.card I)) :
      (d : ℝ)*(∑ v, revealGain P (Y v) (vertexView v ∪ sourcePrefix I j.val)
        ((Fintype.equivFin I).symm j)) ≤
        ∑ e, revealGain P (fun x => (Y (left e) x,Y (right e) x))
          (edgeView e ∪ sourcePrefix I j.val) ((Fintype.equivFin I).symm j) := by
    let i := (Fintype.equivFin I).symm j
    apply sum_le_of_charging (fun v => i ∈ reads v ∧ i ∉ vertexView v) d (charge.route i)
    · intro v hv
      by_cases hi : i ∈ vertexView v
      · exact revealGain_known P (Y v) _ i (Finset.mem_union_left _ hi)
      · exact revealGain_unread P (Y v) _ i
          ((hlocal v).doesNotRead i (fun h => hv ⟨h,hi⟩))
    · intro e
      exact revealGain_nonneg P _ _ i
    · intro z
      apply revealGain_refinement P _ _ _ _ i
      · exact Finset.union_subset_union (charge.contains i z) (Finset.Subset.refl _)
      · exact fun h => (Finset.mem_union.mp h).elim (charge.fresh i z) (source_not_prefix I j)
      · intro x y hxy
        rcases charge.incident i z with hleft | hright
        · simpa only [hleft] using congrArg Prod.fst hxy
        · simpa only [hright] using congrArg Prod.snd hxy
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hstep j)
  rw [← Finset.mul_sum, Finset.sum_comm] at hs
  conv_rhs at hs => rw [Finset.sum_comm]
  simpa only [revealGain_sum_finite] using hs
theorem symmetric_conditional_entropy_finite {I V E A : Type*}
    [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V] [Fintype E] [Fintype A]
    {T : I → Type*} [∀ i, Fintype (T i)]
    (P : ∀ i, FiniteProb (T i)) (Y : V → (∀ i, T i) → A)
    (left right : E → V) (reads vertexView : V → Finset I) (edgeView : E → Finset I) {d : ℕ}
    (hlocal : ∀ v, ReadsOnly (Y v) (reads v))
    (charge : SourceCharge left right reads vertexView edgeView d)
    (hcard : 2*Fintype.card E = (d+1)*Fintype.card V) {Hv He : ℝ}
    (hv : ∀ v, (pi P).condEntropy (Y v) (observeInputs (vertexView v)) = Hv)
    (he : ∀ e, (pi P).condEntropy (fun x => (Y (left e) x,Y (right e) x))
      (observeInputs (edgeView e)) = He) :
    ((d : ℝ)+1)/2*He ≥ (d : ℝ)*Hv := by
  have h := conditional_edge_vertex_entropy_finite P Y left right reads vertexView edgeView hlocal charge
  simp only [hv, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hc : (Fintype.card E : ℝ) = ((d : ℝ)+1)*(Fintype.card V : ℝ)/2 := by
    have hc' : (2:ℝ)*Fintype.card E = ((d : ℝ)+1)*Fintype.card V := by exact_mod_cast hcard
    linarith
  rw [hc] at h
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hp).mp
  convert h using 1 <;> first | ring | rfl
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace TreeGeometry
variable {V : Type*} {G : SimpleGraph V}
def rootPath (hG : G.IsTree) (root v : V) : G.Walk v root :=
  (hG.existsUnique_path v root).choose
theorem rootPath_isPath (hG : G.IsTree) (root v : V) : (rootPath hG root v).IsPath :=
  (hG.existsUnique_path v root).choose_spec.1
theorem rootPath_unique (hG : G.IsTree) (root v : V) (p : G.Walk v root) (hp : p.IsPath) :
    p = rootPath hG root v := (hG.existsUnique_path v root).choose_spec.2 p hp
def parentDart (hG : G.IsTree) (root : V) (v : {v // v ≠ root}) : G.Dart :=
  (rootPath hG root v.val).firstDart (SimpleGraph.Walk.not_nil_of_ne v.property)
@[simp] theorem parentDart_fst (hG : G.IsTree) (root : V) (v : {v // v ≠ root}) :
    (parentDart hG root v).fst = v.val := rfl
theorem parent_length (hG : G.IsTree) (root : V) (v : {v // v ≠ root}) :
    (rootPath hG root v.val).length =
      (rootPath hG root (parentDart hG root v).snd).length+1 := by
  have ht := rootPath_unique hG root (rootPath hG root v.val).snd
    (rootPath hG root v.val).tail (rootPath_isPath hG root v.val).tail
  have hl := SimpleGraph.Walk.length_tail_add_one
    (SimpleGraph.Walk.not_nil_of_ne v.property : ¬ (rootPath hG root v.val).Nil)
  rw [ht] at hl
  exact hl.symm
def parentEdge (hG : G.IsTree) (root : V) (v : {v // v ≠ root}) : G.edgeSet :=
  ⟨(parentDart hG root v).edge, (parentDart hG root v).edge_mem⟩
theorem parentEdge_injective (hG : G.IsTree) (root : V) :
    Function.Injective (parentEdge hG root) := by
  intro v w h
  have he := congrArg Subtype.val h
  change (parentDart hG root v).edge = (parentDart hG root w).edge at he
  rcases (SimpleGraph.dart_edge_eq_iff _ _).mp he with hd | hd
  · apply Subtype.ext
    exact congrArg (fun d : G.Dart => d.fst) hd
  · have hv : (parentDart hG root v).snd = w.val := congrArg (fun d : G.Dart => d.snd) hd
    have hw : (parentDart hG root w).snd = v.val := (congrArg (fun d : G.Dart => d.fst) hd).symm
    have hlv := parent_length hG root v
    have hlw := parent_length hG root w
    rw [hv] at hlv
    rw [hw] at hlw
    omega
theorem parentEdge_bijective [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : G.IsTree) (root : V) :
    Function.Bijective (parentEdge hG root) := by
  classical
  letI : Nonempty V := ⟨root⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨parentEdge_injective hG root, ?_⟩
  have hc := hG.card_edgeFinset
  rw [G.edgeFinset_card] at hc
  have hsingle : Fintype.card {v : V // v = root} = 1 := by
    letI : Unique {v : V // v = root} := ⟨⟨⟨root,rfl⟩⟩, fun v => Subtype.ext v.property⟩
    exact Fintype.card_unique
  have hsub := Fintype.card_subtype_compl (fun v : V => v = root)
  rw [hsingle] at hsub
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  calc
    _ = Fintype.card V - 1 := hsub
    _ = _ := by omega
theorem edge_has_parent_endpoint [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : G.IsTree) (root : V)
    (v w : V) (hvw : G.Adj v w) :
    (∃ hv : v ≠ root, (parentEdge hG root ⟨v,hv⟩).val = s(v,w)) ∨
      (∃ hw : w ≠ root, (parentEdge hG root ⟨w,hw⟩).val = s(v,w)) := by
  obtain ⟨u, hu⟩ := (parentEdge_bijective hG root).2 ⟨s(v,w),hvw⟩
  have he : (parentDart hG root u).edge = s(v,w) := congrArg Subtype.val hu
  have hmem : u.val ∈ s(v,w) := by
    rw [← he]
    exact Sym2.mem_mk_left _ _
  rcases Sym2.mem_iff.mp hmem with huv | huw
  · left
    subst v
    exact ⟨u.property, he⟩
  · right
    subst w
    exact ⟨u.property, he⟩
theorem rootPath_support_subset (hG : G.IsTree) (root : V) (K : Set V)
    (hK : (G.induce K).Connected) (hroot : root ∈ K) {v : V} (hv : v ∈ K) :
    ∀ w ∈ (rootPath hG root v).support, w ∈ K := by
  obtain ⟨p,hp⟩ := hK.exists_isPath ⟨v,hv⟩ ⟨root,hroot⟩
  let emb : G.induce K ↪g G := SimpleGraph.Embedding.induce K
  have hpath := SimpleGraph.Walk.map_isPath_of_injective (f := emb.toHom) emb.injective hp
  have h1 : emb.toHom ⟨v,hv⟩ = v := by simp [emb]
  have h2 : emb.toHom ⟨root,hroot⟩ = root := by simp [emb]
  let q : G.Walk v root := (p.map emb.toHom).copy h1 h2
  have hq : q.IsPath := by simpa [q] using hpath
  have heq := rootPath_unique hG root v q hq
  intro w hw
  rw [← heq] at hw
  simp only [q, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hw
  obtain ⟨x,_,hx⟩ := List.mem_map.mp hw
  rw [← hx]
  exact x.property
theorem parent_stays_in_connected_set (hG : G.IsTree) (root : V) (K : Set V)
    (hK : (G.induce K).Connected) (hroot : root ∈ K)
    (v : {v // v ≠ root}) (hv : v.val ∈ K) : (parentDart hG root v).snd ∈ K := by
  exact rootPath_support_subset hG root K hK hroot hv _
    ((rootPath hG root v.val).getVert_mem_support 1)
theorem parent_of_edge_into_connected_set [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : G.IsTree) (root : V) (K : Set V) (hK : (G.induce K).Connected)
    (hroot : root ∈ K) {v w : V} (hv : v ∉ K) (hw : w ∈ K) (hvw : G.Adj v w) :
    ∃ hvr : v ≠ root, (parentEdge hG root ⟨v,hvr⟩).val = s(v,w) := by
  rcases edge_has_parent_endpoint hG root v w hvw with hp | ⟨hwr, hp⟩
  · exact hp
  · have hnext := parent_stays_in_connected_set hG root K hK hroot ⟨w,hwr⟩ hw
    have hmem : v ∈ (parentDart hG root ⟨w,hwr⟩).edge := by
      change v ∈ (parentEdge hG root ⟨w,hwr⟩).val
      rw [hp]
      exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem with h | h
    · exact False.elim (hv (h ▸ hw))
    · exact False.elim (hv (h ▸ hnext))
end TreeGeometry
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace TreeGeometry
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]
def edgeLeft (e : G.edgeSet) : V := e.val.out.1
def edgeRight (e : G.edgeSet) : V := e.val.out.2
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem edge_endpoints (e : G.edgeSet) : s(edgeLeft G e,edgeRight G e) = e.val :=
  Quot.out_eq e.val
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem incident_iff_mem (v : V) (e : G.edgeSet) :
    edgeIncident (edgeLeft G) (edgeRight G) v e ↔ v ∈ e.val := by
  rw [← edge_endpoints G e, Sym2.mem_iff]
  simp only [edgeIncident, eq_comm]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem edge_eq_of_incident {v w : V} (hvw : v ≠ w) (e : G.edgeSet)
    (hv : edgeIncident (edgeLeft G) (edgeRight G) v e)
    (hw : edgeIncident (edgeLeft G) (edgeRight G) w e) : e.val = s(v,w) := by
  exact (Sym2.mem_and_mem_iff hvw).mp
    ⟨(incident_iff_mem G v e).mp hv,(incident_iff_mem G w e).mp hw⟩
def regionParent (W : Set V) (ht : (G.induce W).IsTree) (root : W)
    (anchor : G.edgeSet) (v : W) : G.edgeSet :=
  if hv : v = root then anchor else
    (SimpleGraph.Embedding.induce W).toHom.mapEdgeSet (parentEdge ht root ⟨v,hv⟩)
omit [Fintype V] [DecidableRel G.Adj] in
theorem regionParent_incident (W : Set V) (ht : (G.induce W).IsTree) (root : W)
    (anchor : G.edgeSet) (ha : root.val ∈ anchor.val) (v : W) :
    v.val ∈ (regionParent G W ht root anchor v).val := by
  unfold regionParent
  split_ifs with hv
  · simpa [hv] using ha
  · change v.val ∈ s(v.val,(parentDart ht root ⟨v,hv⟩).snd.val)
    exact Sym2.mem_mk_left _ _
omit [Fintype V] [DecidableRel G.Adj] in
theorem regionParent_of_tree_parent (W : Set V) (ht : (G.induce W).IsTree)
    (root : W) (anchor : G.edgeSet) (v w : W) (hv : v ≠ root)
    (hp : (parentEdge ht root ⟨v,hv⟩).val = s(v,w)) :
    (regionParent G W ht root anchor v).val = s(v.val,w.val) := by
  simp only [regionParent, dif_neg hv]
  change Sym2.map Subtype.val (parentEdge ht root ⟨v,hv⟩).val = _
  rw [hp]
  rfl
theorem regionParent_cover (W : Set V) (ht : (G.induce W).IsTree)
    (root : W) (anchor : G.edgeSet) (v w : W) (hvw : G.Adj v.val w.val) :
    (regionParent G W ht root anchor v).val = s(v.val,w.val) ∨
      (regionParent G W ht root anchor w).val = s(v.val,w.val) := by
  rcases edge_has_parent_endpoint ht root v w hvw with ⟨hv,hp⟩ | ⟨hw,hp⟩
  · exact Or.inl (regionParent_of_tree_parent G W ht root anchor v w hv hp)
  · exact Or.inr (by
      rw [Sym2.eq_swap] at hp
      simpa only [Sym2.eq_swap] using
        regionParent_of_tree_parent G W ht root anchor w v hw hp)
theorem regionParent_anchor (W : Set V) (ht : (G.induce W).IsTree)
    (root : W) (anchor : G.edgeSet) (ha : root.val ∈ anchor.val) (v : W)
    (hv : v.val ∈ anchor.val) : regionParent G W ht root anchor v = anchor := by
  by_cases he : v = root
  · simp [regionParent, he]
  · have hne : v.val ≠ root.val := fun h => he (Subtype.ext h)
    have hae : anchor.val = s(v.val,root.val) := (Sym2.mem_and_mem_iff hne).mp ⟨hv,ha⟩
    have hadj : (G.induce W).Adj v root := by
      have h := anchor.property
      rw [hae] at h
      exact h
    rcases edge_has_parent_endpoint ht root v root hadj with ⟨hv',hp⟩ | ⟨hr,_⟩
    · apply Subtype.ext
      rw [regionParent_of_tree_parent G W ht root anchor v root hv' hp, hae]
    · exact False.elim (hr rfl)
def sourceChargeOfReaderTrees {I : Type*} [DecidableEq I]
    (reads vertexView : V → Finset I) (edgeView : G.edgeSet → Finset I) (d : ℕ)
    (root : ∀ i, {v // i ∈ reads v}) (anchor : I → G.edgeSet)
    (ht : ∀ i, (G.induce {v | i ∈ reads v}).IsTree)
    (ha : ∀ i, (root i).val ∈ (anchor i).val)
    (hdegree : ∀ v, (Finset.univ.filter
      (edgeIncident (edgeLeft G) (edgeRight G) v)).card = d+1)
    (hknown : ∀ v, vertexView v ⊆ reads v)
    (hinner : ∀ i v, i ∈ vertexView v →
      i ∈ vertexView (root i).val ∧
        ((G.induce {v | i ∈ reads v}).induce
          {w | i ∈ vertexView w.val}).Connected)
    (hedge : ∀ i e, i ∈ edgeView e →
      i ∈ vertexView (edgeLeft G e) ∨ i ∈ vertexView (edgeRight G e) ∨ e = anchor i)
    (hcontains : ∀ v e, edgeIncident (edgeLeft G) (edgeRight G) v e →
      vertexView v ⊆ edgeView e) :
    SourceCharge (edgeLeft G) (edgeRight G) reads vertexView edgeView d := by
  let parent := fun i (v : {v // i ∈ reads v ∧ i ∉ vertexView v}) =>
    regionParent G {v | i ∈ reads v} (ht i) (root i) (anchor i) ⟨v.val,v.property.1⟩
  apply sourceChargeOfParents (edgeLeft G) (edgeRight G) reads vertexView edgeView d parent hdegree
  · intro i v
    exact (incident_iff_mem G _ _).mpr
      (regionParent_incident G _ (ht i) (root i) (anchor i) (ha i) _)
  · intro i v w hne e hv hw
    have he := edge_eq_of_incident G hne e hv hw
    have hadj : G.Adj v.val w.val := by simpa only [he, SimpleGraph.mem_edgeSet] using e.property
    rcases regionParent_cover G _ (ht i) (root i) (anchor i)
      ⟨v.val,v.property.1⟩ ⟨w.val,w.property.1⟩ hadj with hp | hp
    · exact Or.inl (Subtype.ext (he.trans hp.symm))
    · exact Or.inr (Subtype.ext (he.trans hp.symm))
  · intro i v e hv hi
    have henter (w : V) (hw : i ∈ vertexView w)
        (hwe : edgeIncident (edgeLeft G) (edgeRight G) w e) : e = parent i v := by
      have hvw : v.val ≠ w := fun h => v.property.2 (h ▸ hw)
      have he := edge_eq_of_incident G hvw e hv hwe
      have hadj : G.Adj v.val w := by simpa only [he, SimpleGraph.mem_edgeSet] using e.property
      obtain ⟨hroot,hconn⟩ := hinner i w hw
      obtain ⟨hvr,hp⟩ := parent_of_edge_into_connected_set (ht i) (root i)
        {w | i ∈ vertexView w.val} hconn hroot
        (v := ⟨v.val,v.property.1⟩) (w := ⟨w,hknown w hw⟩) v.property.2 hw hadj
      apply Subtype.ext
      exact he.trans (regionParent_of_tree_parent G _ (ht i) (root i) (anchor i)
        ⟨v.val,v.property.1⟩ ⟨w,hknown w hw⟩ hvr hp).symm
    rcases hedge i e hi with hl | hr | he
    · exact henter _ hl (Or.inl rfl)
    · exact henter _ hr (Or.inr rfl)
    · subst e
      exact (regionParent_anchor G _ (ht i) (root i) (anchor i) (ha i)
        ⟨v.val,v.property.1⟩ ((incident_iff_mem G _ _).mp hv)).symm
  · exact hcontains
end TreeGeometry
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
def restrictObservation {I : Type*} [DecidableEq I] {T : I → Type*}
    (S : Finset I) (y : ∀ i, Option (T i)) : ∀ i, Option (T i) :=
  fun i => if i ∈ S then y i else none
theorem restrictObservation_observe {I : Type*} [DecidableEq I] {T : I → Type*}
    (S R : Finset I) (h : S ⊆ R) (x : ∀ i, T i) :
    restrictObservation S (observeInputs R x) = observeInputs S x := by
  funext i
  by_cases hi : i ∈ S
  · simp [restrictObservation, observeInputs, hi, h hi]
  · simp [restrictObservation, observeInputs, hi]
theorem observeInputs_readsOnly {I : Type*} [DecidableEq I] {T : I → Type*}
    (S R : Finset I) (h : S ⊆ R) : ReadsOnly (observeInputs (T := T) S) R := by
  intro x z hxz
  exact (observeInputs_eq_iff S x z).mpr (fun i hi => hxz i (h hi))
structure ProductInputGeometry (I V E : Type*) [DecidableEq I] [Fintype V] [Fintype E]
    (d r : ℕ) where
  left : E → V
  right : E → V
  noLoop : ∀ e, right e ≠ left e
  degree : ∀ v, (Finset.univ.filter (edgeIncident left right v)).card = d+1
  edgeCount : 2*Fintype.card E = (d+1)*Fintype.card V
  readers : V → Finset I
  vertex : ℕ → V → Finset I
  shared : ℕ → E → Finset I
  vertex_readers : ∀ j v, j ≤ r → vertex j v ⊆ readers v
  nested : ∀ j v, j < r → vertex (j+1) v ⊆ vertex j v
  empty_last : ∀ v, vertex r v = ∅
  contains : ∀ j v e, j ≤ r → edgeIncident left right v e → vertex j v ⊆ shared j e
  shared_inside : ∀ j v e, j < r → edgeIncident left right v e → shared (j+1) e ⊆ vertex j v
  endpoint_overlap : ∀ j e, j < r → vertex j (left e) ∩ vertex j (right e) ⊆ shared (j+1) e
  branch_overlap : ∀ j v e f, j ≤ r → e ≠ f → edgeIncident left right v e →
    edgeIncident left right v f → shared j e ∩ shared j f ⊆ vertex j v
  initial_reader_overlap : ∀ e, readers (left e) ∩ readers (right e) ⊆ shared 0 e
  initial_shared_overlap : ∀ v e, edgeIncident left right v e → readers v ∩ shared 0 e ⊆ vertex 0 v
  charge : ∀ j, j ≤ r → SourceCharge left right readers (vertex j) (shared j) d
namespace ProductInputGeometry
variable {I V E : Type*} [DecidableEq I] [Fintype V] [Fintype E] {d r : ℕ}
    (g : ProductInputGeometry I V E d r)
theorem endpoint_cover (v : V) : ∃ e b, endpoint g.left g.right e b = v := by
  have hc : 0 < (Finset.univ.filter (edgeIncident g.left g.right v)).card := by rw [g.degree]; omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp hc
  exact ((Finset.mem_filter.mp he).2).elim (fun h => ⟨e,false,h⟩) (fun h => ⟨e,true,h⟩)
def unconditionedCharge : SourceCharge g.left g.right g.readers (fun _ => ∅) (fun _ => ∅) d := by
  have c := g.charge r (le_refl r)
  have hv : g.vertex r = fun _ => ∅ := funext g.empty_last
  rw [hv] at c
  exact ⟨c.route,c.incident,fun _ _ => Finset.empty_subset _,fun _ _ => Finset.notMem_empty _⟩
def vertexObservation {T : I → Type*} (j : ℕ) (v : V) : (∀ i, T i) → ∀ i, Option (T i) :=
  observeInputs (g.vertex j v)
def sharedObservation {T : I → Type*} (j : ℕ) (e : E) : (∀ i, T i) → ∀ i, Option (T i) :=
  observeInputs (g.shared j e)
theorem vertex_from_shared {T : I → Type*} (j : ℕ) (hj : j ≤ r) (v : V) (e : E)
    (hve : edgeIncident g.left g.right v e) (x : ∀ i, T i) :
    g.vertexObservation j v x = restrictObservation (g.vertex j v) (g.sharedObservation j e x) :=
  (restrictObservation_observe _ _ (g.contains j v e hj hve) x).symm
theorem next_shared_from_vertex {T : I → Type*} (j : ℕ) (hj : j < r) (v : V) (e : E)
    (hve : edgeIncident g.left g.right v e) (x : ∀ i, T i) :
    g.sharedObservation (j+1) e x = restrictObservation (g.shared (j+1) e) (g.vertexObservation j v x) :=
  (restrictObservation_observe _ _ (g.shared_inside j v e hj hve) x).symm
theorem endpoint_views_independent [Fintype I] {T : I → Type*} [∀ i, Fintype (T i)]
    (P : ∀ i, FiniteProb (T i)) (j : ℕ) (hj : j < r) (e : E) (y : ∀ i, Option (T i))
    (hy : 0 < ((FiniteProb.pi P).map (g.sharedObservation (j+1) e)).weight y) :
    ((FiniteProb.pi P).given (g.sharedObservation (j+1) e) y).Independent
      (fun b : Bool => if b then g.vertexObservation j (g.right e) else g.vertexObservation j (g.left e)) := by
  apply FiniteProb.conditional_independent_of_disjoint_reads P _
    (fun b : Bool => if b then g.vertex j (g.right e) else g.vertex j (g.left e)) (g.shared (j+1) e)
    (by intro b; cases b <;> exact observeInputs_readsOnly _ _ (Finset.Subset.refl _)) _ y hy
  intro b c hbc i hi hi'
  cases b <;> cases c
  · exact False.elim (hbc rfl)
  · exact g.endpoint_overlap j e hj (Finset.mem_inter.mpr ⟨hi,hi'⟩)
  · exact g.endpoint_overlap j e hj (Finset.mem_inter.mpr ⟨hi',hi⟩)
  · exact False.elim (hbc rfl)
theorem branch_views_independent [Fintype I] [DecidableEq E]
    {T : I → Type*} [∀ i, Fintype (T i)] (P : ∀ i, FiniteProb (T i))
    (j : ℕ) (hj : j ≤ r) (v : V) (y : ∀ i, Option (T i))
    (hy : 0 < ((FiniteProb.pi P).map (g.vertexObservation j v)).weight y) :
    ((FiniteProb.pi P).given (g.vertexObservation j v) y).Independent
      (fun e : {e // edgeIncident g.left g.right v e} => g.sharedObservation j e.val) := by
  apply FiniteProb.conditional_independent_of_disjoint_reads P _
    (fun e : {e // edgeIncident g.left g.right v e} => g.shared j e.val) (g.vertex j v)
    (fun e => observeInputs_readsOnly _ _ (Finset.Subset.refl _)) _ y hy
  intro e f hef i hi hi'
  exact g.branch_overlap j v e.val f.val hj (fun h => hef (Subtype.ext h)) e.property f.property
    (Finset.mem_inter.mpr ⟨hi,hi'⟩)
end ProductInputGeometry
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω A B C I : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype I] [DecidableEq I] [DecidableEq B]
theorem pi_expect_two {T : I → Type*} [∀ i, Fintype (T i)]
    (P : ∀ i, FiniteProb (T i)) (i j : I) (hji : j ≠ i)
    (f : T i → ℝ) (g : T j → ℝ) :
    (pi P).expect (fun x => f (x i)*g (x j)) = (P i).expect f * (P j).expect g := by
  have he := (pi P).expect_map (Equiv.piSplitAt i T)
    (fun ab => f ab.1*g (ab.2 ⟨j,hji⟩))
  rw [pi_splitAt, product_expect] at he
  simp only [expect_mul, pi_expect_coordinate, Equiv.piSplitAt_apply] at he
  rw [← he]
  simp only [expect, ← mul_assoc, ← Finset.sum_mul]
def tableProbability (K : I → B → FiniteProb A) : FiniteProb (I → B → A) :=
  pi (fun i => pi (K i))
def tableDraw (Y : I → Ω → B) (i : I) (x : Ω × (I → B → A)) : A := x.2 i (Y i x.1)
theorem table_expect_one (K : I → B → FiniteProb A) (i : I) (b : B) (f : A → ℝ) :
    (tableProbability K).expect (fun t => f (t i b)) = (K i b).expect f := by
  exact (pi_expect_coordinate (fun i => pi (K i)) i (fun t => f (t b))).trans
    (pi_expect_coordinate (K i) b f)
theorem table_expect_pair (K : I → B → FiniteProb A) (i j : I) (hji : j ≠ i)
    (b c : B) (f g : A → ℝ) :
    (tableProbability K).expect (fun t => f (t i b)*g (t j c)) =
      (K i b).expect f * (K j c).expect g := by
  rw [tableProbability, pi_expect_two (fun i => pi (K i)) i j hji
    (fun t => f (t b)) (fun t => g (t c))]
  rw [pi_expect_coordinate, pi_expect_coordinate]
theorem table_pair_distribution (K : I → B → FiniteProb A) (i j : I) (hji : j ≠ i)
    (b c : B) :
    (tableProbability K).map (fun t => (t i b,t j c)) = (K i b).product (K j c) := by
  ext ab
  change (tableProbability K).expect (fun t => bit ((t i b,t j c) = ab)) = _
  have he (t : I → B → A) : bit ((t i b,t j c) = ab) =
      bit (t i b = ab.1)*bit (t j c = ab.2) := by
    by_cases h0 : t i b = ab.1 <;> by_cases h1 : t j c = ab.2 <;>
      simp [bit, Prod.ext_iff, h0, h1]
  rw [(tableProbability K).expect_congr he,
    table_expect_pair K i j hji b c (fun x => bit (x = ab.1)) (fun x => bit (x = ab.2))]
  simp [expect, bit, product]
omit [DecidableEq B] in
theorem product_map_left (P : FiniteProb Ω) (Q : FiniteProb A) (Y : Ω → B) :
    (P.product Q).map (fun x => Y x.1) = P.map Y := by
  rw [← map_comp _ Prod.fst Y, product_map_fst]
omit [DecidableEq B] in
theorem product_given_left (P : FiniteProb Ω) (Q : FiniteProb A) (Y : Ω → B)
    (b : B) (hb : 0 < (P.map Y).weight b) :
    (P.product Q).given (fun x => Y x.1) b = (P.given Y b).product Q := by
  have hb' : 0 < ((P.product Q).map (fun x => Y x.1)).weight b := by
    rwa [product_map_left]
  ext x
  rw [given_weight _ _ b hb', product_map_left]
  change (P.weight x.1*Q.weight x.2)*bit (Y x.1=b)/(P.map Y).weight b =
    (P.given Y b).weight x.1*Q.weight x.2
  rw [P.given_weight Y b hb]
  ring
theorem sampled_conditional_output (μ : FiniteProb Ω) (U : I → Ω → A) (Y : I → Ω → B)
    (i : I) (b : B) (hb : 0 < (μ.map (Y i)).weight b) :
    let K := fun i b => (μ.given (Y i) b).map (U i)
    ((μ.product (tableProbability K)).given (fun x => Y i x.1) b).map (tableDraw Y i) = K i b := by
  try dsimp only
  rw [product_given_left μ _ (Y i) b hb]
  ext a
  change ((μ.given (Y i) b).product _).expect (fun x => bit (tableDraw Y i x = a)) = _
  rw [product_expect]
  simp only [tableDraw]
  simp_rw [table_expect_one _ i _ (fun x => bit (x = a))]
  calc
    _ = (μ.given (Y i) b).expect (fun _ => ((μ.given (Y i) b).map (U i)).weight a) := by
      apply (μ.given (Y i) b).expect_congr_on_support
      intro ω hω
      try dsimp only
      rw [μ.given_support_eq (Y i) b hb hω]
      simp [expect, bit]
    _ = _ := expect_const _ _
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω A B C V : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype V]
def bind (μ : FiniteProb Ω) (K : Ω → FiniteProb A) : FiniteProb A where
  weight a := μ.expect (fun ω => (K ω).weight a)
  nonneg a := μ.expect_nonneg (fun ω => (K ω).nonneg a)
  total := by
    rw [← expect_sum]
    simp only [FiniteProb.total, expect_const]
theorem expect_bind (μ : FiniteProb Ω) (K : Ω → FiniteProb A) (f : A → ℝ) :
    (μ.bind K).expect f = μ.expect (fun ω => (K ω).expect f) := by
  simp only [bind, expect, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext ω
  congr 1
  funext a
  ring
theorem bind_map (μ : FiniteProb Ω) (K : Ω → FiniteProb A) (f : A → B) :
    (μ.bind K).map f = μ.bind (fun ω => (K ω).map f) := by
  ext b
  exact μ.expect_bind K (fun a => bit (f a=b))
theorem product_map_bind (μ : FiniteProb Ω) (Q : FiniteProb A) (X : Ω × A → B) :
    (μ.product Q).map X = μ.bind (fun ω => Q.map (fun a => X (ω,a))) := by
  ext b
  exact product_expect μ Q (fun x => bit (X x=b))
theorem bind_transport (μ : FiniteProb Ω) (e : Ω → Ω) (he : μ.map e = μ)
    (K K' : Ω → FiniteProb A) (α : A ≃ A)
    (hK : ∀ ω, K' (e ω) = (K ω).map α) : μ.bind K' = (μ.bind K).map α := by
  rw [bind_map]
  ext a
  change μ.expect (fun ω => (K' ω).weight a) = μ.expect (fun ω => ((K ω).map α).weight a)
  rw [← μ.expect_invariant e he (fun ω => (K' ω).weight a)]
  exact μ.expect_congr (fun ω => congrArg (fun P => P.weight a) (hK ω))
def mixedPair (μ : FiniteProb Ω) (F : Ω → C) (K L : Ω → FiniteProb A) :
    FiniteProb (C × A × A) :=
  μ.bind (fun ω => ((K ω).product (L ω)).map (fun ab => (F ω,ab.1,ab.2)))
theorem table_mixedPair [DecidableEq V] [DecidableEq B]
    (μ : FiniteProb Ω) (Y : V → Ω → B) (K : V → B → FiniteProb A)
    (i j : V) (hji : j ≠ i) (F : Ω → C) :
    (μ.product (tableProbability K)).map (fun x => (F x.1,tableDraw Y i x,tableDraw Y j x)) =
      μ.mixedPair F (fun ω => K i (Y i ω)) (fun ω => K j (Y j ω)) := by
  rw [product_map_bind]
  congr 1
  funext ω
  change (tableProbability K).map (fun t => (F ω,t i (Y i ω),t j (Y j ω))) = _
  rw [← map_comp (tableProbability K) (fun t => (t i (Y i ω),t j (Y j ω)))
      (fun ab : A × A => (F ω,ab.1,ab.2)),
    table_pair_distribution K i j hji]
theorem mixedPair_weight (μ : FiniteProb Ω) (F : Ω → C) (K L : Ω → FiniteProb A)
    (c : C) (a b : A) :
    (μ.mixedPair F K L).weight (c,a,b) =
      μ.expect (fun ω => bit (F ω=c)*(K ω).weight a*(L ω).weight b) := by
  apply μ.expect_congr
  intro ω
  change ((K ω).product (L ω)).prob (fun ab => (F ω,ab.1,ab.2) = (c,a,b)) = _
  by_cases hf : F ω=c
  · simp [prob, expect, product, Fintype.sum_prod_type, bit, hf]
  · simp [prob, expect, product, Fintype.sum_prod_type, bit, hf]
theorem sampled_is_projectedPair [DecidableEq V] [DecidableEq B]
    (μ : FiniteProb Ω) (U : V → Ω → A) (Y : V → Ω → B)
    (i j : V) (hji : j ≠ i) (F : Ω → C) (yi yj : C → B)
    (hi : ∀ ω, Y i ω = yi (F ω)) (hj : ∀ ω, Y j ω = yj (F ω)) :
    let K := fun v b => (μ.given (Y v) b).map (U v)
    (μ.product (tableProbability K)).map (fun x => (F x.1,tableDraw Y i x,tableDraw Y j x)) =
      μ.projectedPair F (U i) (U j) yi yj := by
  try dsimp only
  rw [table_mixedPair μ Y _ i j hji F]
  have hYi : Y i = fun ω => yi (F ω) := funext hi
  have hYj : Y j = fun ω => yj (F ω) := funext hj
  ext t
  rcases t with ⟨c,a,b⟩
  rw [mixedPair_weight]
  have hpoint (ω : Ω) : bit (F ω=c)*((μ.given (Y i) (Y i ω)).map (U i)).weight a *
      ((μ.given (Y j) (Y j ω)).map (U j)).weight b =
      (((μ.given (Y i) (yi c)).map (U i)).weight a *
        ((μ.given (Y j) (yj c)).map (U j)).weight b)*bit (F ω=c) := by
    by_cases hf : F ω=c
    · rw [hi ω, hj ω, hf]
      ring
    · simp [bit, hf]
  rw [μ.expect_congr hpoint, expect_mul]
  simp only [hYi, hYj, projectedPair, prob, map]
  ring
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω I A B : Type*} [Fintype Ω] [Fintype I] [Fintype A] [Fintype B]
theorem IndependentEvents.half_lower_tail {μ : FiniteProb Ω} {E : I → Ω → Prop}
    (h : μ.IndependentEvents E) :
    μ.prob (fun ω => eventCount E ω ≤ μ.eventMean E/2) ≤
      Real.exp (-μ.eventMean E/8) := by
  have hnum : Real.exp (-(1:ℝ)) ≤ 3/8 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (1:ℝ)) (by norm_num) 4
    norm_num [Finset.sum_range_succ] at hs
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos 1)).mpr
    linarith
  have hm := μ.prob_ge_le_expect_div (fun ω => Real.exp (-eventCount E ω))
    (fun ω => (Real.exp_pos _).le) (Real.exp_pos (-μ.eventMean E/2))
  have he := h.exp_expect_le (-(1:ℝ))
  simp only [neg_one_mul] at he
  calc
    _ ≤ μ.prob (fun ω => Real.exp (-μ.eventMean E/2) ≤ Real.exp (-eventCount E ω)) := by
      apply μ.prob_mono
      intro ω hω
      exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ μ.expect (fun ω => Real.exp (-eventCount E ω)) / Real.exp (-μ.eventMean E/2) := hm
    _ ≤ Real.exp ((Real.exp (-1)-1)*μ.eventMean E) / Real.exp (-μ.eventMean E/2) :=
      div_le_div_of_nonneg_right he (Real.exp_pos _).le
    _ = Real.exp ((Real.exp (-1)-1)*μ.eventMean E + μ.eventMean E/2) := by
      rw [← Real.exp_sub]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hn := μ.eventMean_nonneg E
      nlinarith)
def fairBits (I : Type*) [Fintype I] [DecidableEq I] : FiniteProb (I → Bool) :=
  pi (fun _ : I => uniform Bool)
theorem fairBits_coordinate [DecidableEq I] (i : I) :
    (fairBits I).prob (fun x => x i = true) = 1/2 := by
  change (pi (fun _ : I => uniform Bool)).expect (fun x => bit (x i = true)) = _
  rw [pi_expect_coordinate (fun _ : I => uniform Bool) i (fun b => bit (b = true))]
  norm_num [uniform, expect, bit, Fintype.sum_bool]
variable [DecidableEq A] [DecidableEq B]
def rectangleCount (S : Finset A) (T : Finset B) (G : A × B → Bool) : ℝ :=
  ∑ a ∈ S, ∑ b ∈ T, bit (G (a,b) = true)
theorem rectangleCount_eq (S : Finset A) (T : Finset B) (G : A × B → Bool) :
    eventCount (fun ab (G : A × B → Bool) => ab.1 ∈ S ∧ ab.2 ∈ T ∧ G ab = true) G =
      rectangleCount S T G := by
  classical
  let E := fun ab : A × B => ab.1 ∈ S ∧ ab.2 ∈ T ∧ G ab = true
  change (∑ ab, bit (E ab)) = _
  have hs := Finset.sum_subset (f := fun ab => bit (E ab)) (Finset.subset_univ (S.product T))
    (fun ab _ hab => by
      have hn : ¬ (ab.1 ∈ S ∧ ab.2 ∈ T) := by simpa using hab
      by_cases ha : ab.1 ∈ S <;> by_cases hb : ab.2 ∈ T <;> simp_all [E, bit])
  rw [← hs]
  calc
    _ = ∑ ab ∈ S.product T, bit (G ab = true) := by
      apply Finset.sum_congr rfl
      intro ab hab
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      simp [E, ha, hb]
    _ = _ := Finset.sum_product _ _ _
theorem rectangleCount_expect (S : Finset A) (T : Finset B) :
    (fairBits (A × B)).expect (rectangleCount S T) = (S.card : ℝ)*T.card/2 := by
  change (fairBits (A × B)).expect (fun G => ∑ a ∈ S, ∑ b ∈ T, bit (G (a,b) = true)) = _
  rw [expect_sum]
  simp only [expect_sum]
  change (∑ a ∈ S, ∑ b ∈ T, (fairBits (A × B)).prob (fun G => G (a,b) = true)) = _
  simp [fairBits_coordinate]
  ring
theorem rectangle_sparse_probability (S : Finset A) (T : Finset B) :
    (fairBits (A × B)).prob (fun G => rectangleCount S T G ≤ (S.card : ℝ)*T.card/4) ≤
      Real.exp (-((S.card : ℝ)*T.card)/16) := by
  let E := fun ab : A × B => fun G : A × B → Bool => ab.1 ∈ S ∧ ab.2 ∈ T ∧ G ab = true
  have hind : (fairBits (A × B)).IndependentEvents E :=
    (pi_independent (fun _ : A × B => uniform Bool)).events
      (fun ab b => ab.1 ∈ S ∧ ab.2 ∈ T ∧ b = true)
  have hmean : (fairBits (A × B)).eventMean E = (S.card : ℝ)*T.card/2 := by
    rw [← expect_eventCount]
    have he : eventCount E = rectangleCount S T := funext (rectangleCount_eq S T)
    rw [he, rectangleCount_expect]
  have h := hind.half_lower_tail
  simp only [hmean, E, rectangleCount_eq] at h
  convert h using 1 <;> congr 1 <;> first | (funext G; congr 1; ring) | ring
def exceptionalMatrix (ell : ℕ) (G : A × A → Bool) : Prop :=
  ∃ S : {S : Finset A // S.card = ell}, ∃ T : {T : Finset A // T.card = ell},
    rectangleCount S.val T.val G ≤ (ell : ℝ)^2/4
theorem exceptional_matrix_probability (ell : ℕ) :
    (fairBits (A × A)).prob (exceptionalMatrix (A := A) ell) ≤
      (Fintype.card A : ℝ)^(2*ell) * Real.exp (-(ell : ℝ)^2/16) := by
  let μ := fairBits (A × A)
  let sides := {S : Finset A // S.card = ell}
  let q := Real.exp (-(ell : ℝ)^2/16)
  have hpair (S T : sides) : μ.prob (fun G => rectangleCount S.val T.val G ≤ (ell : ℝ)^2/4) ≤ q := by
    have h := rectangle_sparse_probability S.val T.val
    simpa [S.property, T.property, pow_two, q, μ] using h
  have hfirst := μ.prob_exists_le_sum (fun S : sides => fun G =>
    ∃ T : sides, rectangleCount S.val T.val G ≤ (ell : ℝ)^2/4)
  have hsecond (S : sides) := μ.prob_exists_le_sum (fun T : sides => fun G =>
    rectangleCount S.val T.val G ≤ (ell : ℝ)^2/4)
  have hc : (Fintype.card sides : ℝ) ≤ (Fintype.card A : ℝ)^ell := by
    dsimp [sides]
    rw [Fintype.card_finset_len]
    exact_mod_cast Nat.choose_le_pow (Fintype.card A) ell
  calc
    _ ≤ ∑ S : sides, ∑ T : sides,
        μ.prob (fun G => rectangleCount S.val T.val G ≤ (ell : ℝ)^2/4) :=
      hfirst.trans (Finset.sum_le_sum (fun S _ => hsecond S))
    _ ≤ ∑ _S : sides, ∑ _T : sides, q :=
      Finset.sum_le_sum (fun S _ => Finset.sum_le_sum (fun T _ => hpair S T))
    _ = (Fintype.card sides : ℝ)^2*q := by simp; ring
    _ ≤ ((Fintype.card A : ℝ)^ell)^2*q := by gcongr
    _ = _ := by rw [← pow_mul, Nat.mul_comm ell 2]
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
theorem product_selected_probability (P : FiniteProb (Option A))
    (Q : FiniteProb (Option B)) (G : A → B → Prop) :
    (P.product Q).prob (fun ab => selectedConflict (fun _ : Unit => G) ((),ab.1,ab.2)) =
      ∑ a, ∑ b, P.weight (some a) * Q.weight (some b) * bit (G a b) := by
  simp only [prob, expect, product, Fintype.sum_prod_type, Fintype.sum_option, selectedConflict,
    bit_false, mul_zero, Finset.sum_const_zero, zero_add]
theorem matrix_tail_product [DecidableEq A] (P Q : FiniteProb (Option A))
    (G : A × A → Bool) {ell : ℕ} (hell : 0 < ell) :
    P.tail ell * Q.tail ell ≤
      4*(P.product Q).prob (fun ab => selectedConflict (fun _ : Unit => fun a b => G (a,b) = true)
        ((),ab.1,ab.2)) + bit (exceptionalMatrix ell G) := by
  by_cases hbad : exceptionalMatrix ell G
  · rw [show bit (exceptionalMatrix ell G) = 1 by simp [bit, hbad]]
    have hp := P.listTail_le_one (P.outputList ell)
    have hq := Q.listTail_le_one (Q.outputList ell)
    have hq0 := Q.listTail_nonneg (Q.outputList ell)
    have hm := mul_le_mul hp hq hq0 (by norm_num : (0:ℝ) ≤ 1)
    have he := (P.product Q).prob_nonneg
      (fun ab => selectedConflict (fun _ : Unit => fun a b => G (a,b) = true) ((),ab.1,ab.2))
    change P.tail ell*Q.tail ell ≤ 1*1 at hm
    linarith
  · rw [show bit (exceptionalMatrix ell G) = 0 by simp [bit, hbad], add_zero,
      product_selected_probability]
    apply dense_boolean_tail_product P Q (fun a b => G (a,b) = true) hell
    intro S hS T hT
    have hd : ¬ rectangleCount S T G ≤ (ell : ℝ)^2/4 :=
      fun h => hbad ⟨⟨S,hS⟩,⟨T,hT⟩,h⟩
    exact (lt_of_not_ge hd).le
theorem conditional_endpoint_tails [DecidableEq A] (μ : FiniteProb Ω)
    (U V : Ω → Option A) (F : Ω → C) (G : C → A × A → Bool)
    {ell : ℕ} (hell : 0 < ell) {q : ℝ}
    (hind : ∀ b, 0 < (μ.map F).weight b →
      (μ.given F b).map (fun ω => (U ω,V ω)) =
        ((μ.given F b).map U).product ((μ.given F b).map V))
    (hbad : μ.prob (fun ω => exceptionalMatrix ell (G (F ω))) ≤ q) :
    μ.expect (fun ω => ((μ.given F (F ω)).map U).tail ell *
      ((μ.given F (F ω)).map V).tail ell) ≤
      4*μ.prob (fun ω => selectedConflict (fun b a a' => G b (a,a') = true) (F ω,U ω,V ω)) + q := by
  let conflict := fun ω => selectedConflict (fun b a a' => G b (a,a') = true) (F ω,U ω,V ω)
  have hpoint (b : C) (hb : 0 < (μ.map F).weight b) :
      ((μ.given F b).map U).tail ell*((μ.given F b).map V).tail ell ≤
        4*(μ.given F b).prob conflict + bit (exceptionalMatrix ell (G b)) := by
    have he := matrix_tail_product ((μ.given F b).map U) ((μ.given F b).map V) (G b) hell
    rw [← hind b hb, prob_map] at he
    have hc : (μ.given F b).prob conflict =
        (μ.given F b).prob (fun ω => selectedConflict (fun _ : Unit => fun a a' => G b (a,a') = true)
          ((),U ω,V ω)) := by
      apply μ.given_prob_congr F b hb
      intro ω hω
      simp only [conflict, hω, selectedConflict]
    rwa [hc]
  have hmean : (μ.map F).expect (fun b => (μ.given F b).prob conflict) = μ.prob conflict :=
    μ.total_conditional_expectation F (fun ω => bit (conflict ω))
  have hsum := (μ.map F).expect_mono_on_support _ _ hpoint
  rw [expect_add, expect_mul, hmean] at hsum
  change (μ.map F).expect (fun b => ((μ.given F b).map U).tail ell*((μ.given F b).map V).tail ell) ≤
    4*μ.prob conflict + (μ.map F).prob (fun b => exceptionalMatrix ell (G b)) at hsum
  rw [expect_map, prob_map] at hsum
  linarith
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
variable {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
omit [Fintype B] in
theorem Independent.bool_product {Y : Bool → Ω → B} {μ : FiniteProb Ω}
    (h : μ.Independent Y) (f g : B → ℝ) :
    μ.expect (fun ω => f (Y false ω)*g (Y true ω)) =
      μ.expect (fun ω => f (Y false ω))*μ.expect (fun ω => g (Y true ω)) := by
  have he := h (fun b => if b then g else f)
  simpa only [Fintype.prod_bool, Bool.false_eq_true, if_true, if_false, mul_comm] using he
theorem given_tower_refinement (μ : FiniteProb Ω) (Y : Ω → B) (F : Ω → C)
    (coarse : B → C) (hF : ∀ ω, F ω = coarse (Y ω)) (b : C)
    (hb : 0 < (μ.map F).weight b) (f : Ω → ℝ) :
    (μ.given F b).expect (fun ω => (μ.given Y (Y ω)).expect f) = (μ.given F b).expect f := by
  have he : F = fun ω => coarse (Y ω) := funext hF
  subst F
  exact μ.given_tower Y coarse b hb f
def kernelConflict (μ : FiniteProb Ω) (K L : Ω → FiniteProb (Option A))
    (G : Ω → A × A → Bool) : ℝ :=
  μ.expect (fun ω => ∑ a, ∑ b, (K ω).weight (some a)*(L ω).weight (some b)*bit (G ω (a,b)=true))
theorem kernelConflict_nonneg (μ : FiniteProb Ω) (K L : Ω → FiniteProb (Option A))
    (G : Ω → A × A → Bool) : 0 ≤ μ.kernelConflict K L G := by
  apply μ.expect_nonneg
  intro ω
  exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
    mul_nonneg (mul_nonneg ((K ω).nonneg _) ((L ω).nonneg _)) (bit_nonneg _)))
theorem projected_shared_conflict (μ : FiniteProb Ω) (U V : Ω → Option A)
    (Y Z : Ω → B) (F : Ω → C) (fy fz : B → C)
    (hfy : ∀ ω, F ω = fy (Y ω)) (hfz : ∀ ω, F ω = fz (Z ω))
    (hind : ∀ b, 0 < (μ.map F).weight b →
      (μ.given F b).Independent (fun t : Bool => if t then Z else Y)) (G : C → A × A → Bool) :
    (μ.map F).expect (fun b =>
      (((μ.given F b).map U).product ((μ.given F b).map V)).prob
        (fun ab => selectedConflict (fun _ : Unit => fun a a' => G b (a,a')=true) ((),ab.1,ab.2))) =
      μ.kernelConflict (fun ω => (μ.given Y (Y ω)).map U)
        (fun ω => (μ.given Z (Z ω)).map V) (fun ω => G (F ω)) := by
  let H := fun ω => ∑ a, ∑ b, ((μ.given Y (Y ω)).map U).weight (some a) *
    ((μ.given Z (Z ω)).map V).weight (some b)*bit (G (F ω) (a,b)=true)
  have hpoint (c : C) (hc : 0 < (μ.map F).weight c) :
      (((μ.given F c).map U).product ((μ.given F c).map V)).prob
        (fun ab => selectedConflict (fun _ : Unit => fun a a' => G c (a,a')=true) ((),ab.1,ab.2)) =
      (μ.given F c).expect H := by
    rw [product_selected_probability]
    have he : (μ.given F c).expect H = (μ.given F c).expect (fun ω => ∑ a, ∑ b,
        ((μ.given Y (Y ω)).map U).weight (some a)*((μ.given Z (Z ω)).map V).weight (some b)*
          bit (G c (a,b)=true)) := by
      apply (μ.given F c).expect_congr_on_support
      intro ω hω
      dsimp [H]
      rw [μ.given_support_eq F c hc hω]
    rw [he, expect_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [expect_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hind' := (hind c hc).bool_product
      (fun y => ((μ.given Y y).map U).weight (some a))
      (fun z => ((μ.given Z z).map V).weight (some b))
    simp only [Bool.false_eq_true, if_false, if_true] at hind'
    have hu := μ.given_tower_refinement Y F fy hfy c hc (fun ω => bit (U ω=some a))
    have hv := μ.given_tower_refinement Z F fz hfz c hc (fun ω => bit (V ω=some b))
    change (μ.given F c).expect (fun ω => ((μ.given Y (Y ω)).map U).weight (some a)) =
      ((μ.given F c).map U).weight (some a) at hu
    change (μ.given F c).expect (fun ω => ((μ.given Z (Z ω)).map V).weight (some b)) =
      ((μ.given F c).map V).weight (some b) at hv
    rw [hu, hv] at hind'
    calc
      _ = bit (G c (a,b)=true) * (μ.given F c).expect (fun ω =>
          ((μ.given Y (Y ω)).map U).weight (some a)*((μ.given Z (Z ω)).map V).weight (some b)) := by
        rw [hind']; ring
      _ = _ := by
        rw [← expect_mul]
        apply (μ.given F c).expect_congr
        intro ω
        ring
  rw [(μ.map F).expect_congr_on_support _ _ hpoint]
  exact μ.total_conditional_expectation F H
theorem projected_endpoint_tails [DecidableEq A] (μ : FiniteProb Ω)
    (U V : Ω → Option A) (Y Z : Ω → B) (F : Ω → C) (fy fz : B → C)
    (hfy : ∀ ω, F ω = fy (Y ω)) (hfz : ∀ ω, F ω = fz (Z ω))
    (hind : ∀ b, 0 < (μ.map F).weight b →
      (μ.given F b).Independent (fun t : Bool => if t then Z else Y))
    (G : C → A × A → Bool) {ell : ℕ} (hell : 0 < ell) {q : ℝ}
    (hbad : μ.prob (fun ω => exceptionalMatrix ell (G (F ω))) ≤ q) :
    μ.expect (fun ω => ((μ.given F (F ω)).map U).tail ell*((μ.given F (F ω)).map V).tail ell) ≤
      4*μ.kernelConflict (fun ω => (μ.given Y (Y ω)).map U)
        (fun ω => (μ.given Z (Z ω)).map V) (fun ω => G (F ω))+q := by
  have h := (μ.map F).expect_mono (fun b =>
    matrix_tail_product ((μ.given F b).map U) ((μ.given F b).map V) (G b) hell)
  rw [expect_add, expect_mul, μ.projected_shared_conflict U V Y Z F fy fz hfy hfz hind G,
    expect_map] at h
  change _ ≤ 4*μ.kernelConflict _ _ _ + (μ.map F).prob (fun b => exceptionalMatrix ell (G b)) at h
  rw [prob_map] at h
  linarith
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
universe u
def rawView {I V : Type*} (S : Finset I) : Finset (I ⊕ V) := S.map Function.Embedding.inl
def privateReads {I V : Type*} [DecidableEq I] [DecidableEq V]
    (reads : V → Finset I) (v : V) : Finset (I ⊕ V) := rawView (reads v) ∪ {Sum.inr v}
def incidentSelection {V E : Type*} [Fintype E] [DecidableEq E]
    (left right : E → V) (d : ℕ)
    (hdegree : ∀ v, (Finset.univ.filter (edgeIncident left right v)).card = d+1)
    (v : V) : Fin d ↪ E := by
  let e : Fin (d+1) ≃ {e // e ∈ Finset.univ.filter (edgeIncident left right v)} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hdegree v])
  exact (Fin.castAddEmb 1).trans (e.toEmbedding.trans (Function.Embedding.subtype _))
theorem incidentSelection_incident {V E : Type*} [Fintype E] [DecidableEq E]
    (left right : E → V) (d : ℕ)
    (hdegree : ∀ v, (Finset.univ.filter (edgeIncident left right v)).card = d+1)
    (v : V) (j : Fin d) : edgeIncident left right v (incidentSelection left right d hdegree v j) := by
  exact (Finset.mem_filter.mp
    ((Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hdegree v]) :
      Fin (d+1) ≃ {e // e ∈ Finset.univ.filter (edgeIncident left right v)}) j.castSucc).property).2
def SourceCharge.withPrivate {I V E : Type*} [DecidableEq I] [DecidableEq V]
    [Fintype E] [DecidableEq E] {left right : E → V}
    {reads vertexView : V → Finset I} {edgeView : E → Finset I} {d : ℕ}
    (charge : SourceCharge left right reads vertexView edgeView d)
    (hdegree : ∀ v, (Finset.univ.filter (edgeIncident left right v)).card = d+1)
    (hcontains : ∀ v e, edgeIncident left right v e → vertexView v ⊆ edgeView e) :
    SourceCharge left right (privateReads reads) (fun v => rawView (vertexView v))
      (fun e => rawView (edgeView e)) d := by
  have hraw (i : I) (v : V) :
      Sum.inl i ∈ privateReads reads v ∧ Sum.inl i ∉ rawView (V := V) (vertexView v) ↔
        i ∈ reads v ∧ i ∉ vertexView v := by simp [privateReads, rawView]
  have hpriv (i v : V) :
      Sum.inr i ∈ privateReads reads v ∧ Sum.inr i ∉ rawView (V := V) (vertexView v) ↔ v = i := by
    simp [privateReads, rawView, eq_comm]
  let route : ∀ i : I ⊕ V,
      ({v // i ∈ privateReads reads v ∧ i ∉ rawView (V := V) (vertexView v)} × Fin d) ↪ E := by
    intro i
    cases i with
    | inl i =>
      exact ⟨fun z => charge.route i (⟨z.1.val,(hraw i z.1.val).mp z.1.property⟩,z.2), by
        intro a b h
        have he := (charge.route i).injective h
        exact Prod.ext (Subtype.ext (congrArg (fun z => z.1.val) he))
          (congrArg (fun z : {v // i ∈ reads v ∧ i ∉ vertexView v} × Fin d => z.2) he)⟩
    | inr i =>
      exact ⟨fun z => incidentSelection left right d hdegree i z.2, by
        intro a b h
        have hj := (incidentSelection left right d hdegree i).injective h
        exact Prod.ext (Subtype.ext (((hpriv i a.1.val).mp a.1.property).trans
          ((hpriv i b.1.val).mp b.1.property).symm)) hj⟩
  refine ⟨route,?_,?_,?_⟩
  · intro i z
    cases i with
    | inl i => exact charge.incident i _
    | inr i =>
      have h := incidentSelection_incident left right d hdegree i z.2
      have he := ((hpriv i z.1.val).mp z.1.property).symm
      exact h.elim (fun h => Or.inl (h.trans he)) (fun h => Or.inr (h.trans he))
  · intro i z
    cases i with
    | inl i =>
      exact Finset.map_subset_map.mpr
        (charge.contains i (⟨z.1.val,(hraw i z.1.val).mp z.1.property⟩,z.2))
    | inr i =>
      apply Finset.map_subset_map.mpr
      apply hcontains
      have h := incidentSelection_incident left right d hdegree i z.2
      have he := ((hpriv i z.1.val).mp z.1.property).symm
      exact h.elim (fun h => Or.inl (h.trans he)) (fun h => Or.inr (h.trans he))
  · intro i z
    cases i with
    | inl i =>
      have h := charge.fresh i (⟨z.1.val,(hraw i z.1.val).mp z.1.property⟩,z.2)
      simp only [rawView, Finset.mem_map, Function.Embedding.inl_apply,
        Sum.inl.injEq, exists_eq_right]
      exact h
    | inr i => simp [rawView]
namespace FiniteProb
instance sumInputFintype {I J : Type*} {T : I → Type u} {R : J → Type u}
    [∀ i, Fintype (T i)] [∀ j, Fintype (R j)] : ∀ s : I ⊕ J, Fintype (Sum.elim T R s)
  | Sum.inl i => inferInstanceAs (Fintype (T i))
  | Sum.inr j => inferInstanceAs (Fintype (R j))
def sumProb {I J : Type*} {T : I → Type u} {R : J → Type u}
    [∀ i, Fintype (T i)] [∀ j, Fintype (R j)]
    (P : ∀ i, FiniteProb (T i)) (Q : ∀ j, FiniteProb (R j)) :
    ∀ s : I ⊕ J, FiniteProb (Sum.elim T R s)
  | Sum.inl i => P i
  | Sum.inr j => Q j
theorem pi_sum {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {T : I → Type u} {R : J → Type u} [∀ i, Fintype (T i)] [∀ j, Fintype (R j)]
    (P : ∀ i, FiniteProb (T i)) (Q : ∀ j, FiniteProb (R j)) :
    (pi (sumProb P Q)).map (Equiv.sumPiEquivProdPi (Sum.elim T R)) = (pi P).product (pi Q) := by
  ext x
  rw [map_equiv_weight]
  simp only [pi, Fintype.prod_sum_type, Equiv.sumPiEquivProdPi_symm_apply, product, sumProb]
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
theorem table_edge_vertex_entropy {I V E A B : Type}
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype A] [Fintype B] [DecidableEq B]
    {T : I → Type} [∀ i, Fintype (T i)]
    (P : ∀ i, FiniteProb (T i)) (Y : V → (∀ i, T i) → B) (K : V → B → FiniteProb A)
    (left right : E → V) (reads vertexView : V → Finset I) (edgeView : E → Finset I) {d : ℕ}
    (hlocal : ∀ v, ReadsOnly (Y v) (reads v))
    (charge : SourceCharge left right reads vertexView edgeView d)
    (hdegree : ∀ v, (Finset.univ.filter (edgeIncident left right v)).card = d+1)
    (hcontains : ∀ v e, edgeIncident left right v e → vertexView v ⊆ edgeView e) :
    let ν := (pi P).product (tableProbability K)
    (d:ℝ)*(∑ v, ν.condEntropy (tableDraw Y v) (fun x => observeInputs (vertexView v) x.1)) ≤
      ∑ e, ν.condEntropy (fun x => (tableDraw Y (left e) x,tableDraw Y (right e) x))
        (fun x => observeInputs (edgeView e) x.1) := by
  let R : V → Type := fun _ => B → A
  let Q : ∀ v, FiniteProb (R v) := fun v => pi (K v)
  let split := Equiv.sumPiEquivProdPi (Sum.elim T R)
  let W := fun v x => tableDraw Y v (split x)
  have hW (v : V) : ReadsOnly (W v) (privateReads reads v) := by
    intro x z hxz
    have ht : x (Sum.inr v) = z (Sum.inr v) := hxz _ (by simp [privateReads])
    have hy : Y v (fun i => x (Sum.inl i)) = Y v (fun i => z (Sum.inl i)) := by
      apply hlocal v
      intro i hi
      exact hxz _ (by simp [privateReads, rawView, hi])
    change x (Sum.inr v) (Y v (fun i => x (Sum.inl i))) =
      z (Sum.inr v) (Y v (fun i => z (Sum.inl i)))
    rw [ht, hy]
  have h := conditional_edge_vertex_entropy_finite (sumProb P Q) W left right
    (privateReads reads) (fun v => rawView (vertexView v)) (fun e => rawView (edgeView e))
    hW (charge.withPrivate hdegree hcontains)
  have heq {C : Type} [Fintype C] (Z : ((∀ i, T i) × (V → B → A)) → C) (S : Finset I) :
      (pi (sumProb P Q)).condEntropy (fun x => Z (split x)) (observeInputs (rawView S)) =
        ((pi P).product (tableProbability K)).condEntropy Z (fun x => observeInputs S x.1) := by
    have hf : (pi (sumProb P Q)).condEntropy (fun x => Z (split x)) (observeInputs (rawView S)) =
        (pi (sumProb P Q)).condEntropy (fun x => Z (split x))
          (fun x => observeInputs S (split x).1) := by
      apply condEntropy_same_fibers
      intro x z
      rw [observeInputs_eq_iff, observeInputs_eq_iff]
      constructor
      · intro h i hi
        exact h (Sum.inl i) (by simp [rawView, hi])
      · intro h i hi
        rcases Finset.mem_map.mp hi with ⟨j,hj,rfl⟩
        exact h j hj
    rw [hf, ← condEntropy_map _ split Z (fun x => observeInputs S x.1)]
    change ((pi (sumProb P Q)).map (Equiv.sumPiEquivProdPi (Sum.elim T R))).condEntropy _ _ = _
    rw [pi_sum]
    rfl
  try dsimp only
  have hp (e : E) := heq (fun x => (tableDraw Y (left e) x,tableDraw Y (right e) x)) (edgeView e)
  simpa only [W, hp, heq] using h
theorem symmetric_table_entropy {I V E A B : Type}
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] [Fintype A] [Fintype B] [DecidableEq B]
    {T : I → Type} [∀ i, Fintype (T i)]
    (P : ∀ i, FiniteProb (T i)) (Y : V → (∀ i, T i) → B) (K : V → B → FiniteProb A)
    (left right : E → V) (reads vertexView : V → Finset I) (edgeView : E → Finset I) {d : ℕ}
    (hlocal : ∀ v, ReadsOnly (Y v) (reads v))
    (charge : SourceCharge left right reads vertexView edgeView d)
    (hdegree : ∀ v, (Finset.univ.filter (edgeIncident left right v)).card = d+1)
    (hcontains : ∀ v e, edgeIncident left right v e → vertexView v ⊆ edgeView e)
    (hcard : 2*Fintype.card E = (d+1)*Fintype.card V) {Hv He : ℝ}
    (hv : ∀ v, ((pi P).product (tableProbability K)).condEntropy (tableDraw Y v)
      (fun x => observeInputs (vertexView v) x.1) = Hv)
    (he : ∀ e, ((pi P).product (tableProbability K)).condEntropy
      (fun x => (tableDraw Y (left e) x,tableDraw Y (right e) x))
        (fun x => observeInputs (edgeView e) x.1) = He) :
    ((d:ℝ)+1)/2*He ≥ (d:ℝ)*Hv := by
  have h := table_edge_vertex_entropy P Y K left right reads vertexView edgeView hlocal charge hdegree hcontains
  try dsimp only at h
  simp only [hv, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hc : (Fintype.card E:ℝ) = ((d:ℝ)+1)*(Fintype.card V:ℝ)/2 := by
    have hc' : (2:ℝ)*Fintype.card E = ((d:ℝ)+1)*Fintype.card V := by exact_mod_cast hcard
    linarith
  rw [hc] at h
  have hp : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hp).mp
  convert h using 1 <;> first | ring | rfl
end FiniteProb
end
end MISLocal
end


