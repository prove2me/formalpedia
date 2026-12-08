-- Prove2me | solution 1 for FactoredSpaceModels.BayesianNetwork.DAG.perfectmap
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-08T15:29:14.708906+00:00
-- url     : https://prove2.me/submissions/38266367-1b99-4378-a73e-cff2a0b4cdc9

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Definitions.hex_b4.hex_cf.Def_FactoredSpaceModels_PerfectMaps

set_option autoImplicit true
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

section

/-!
# Factored Spaces

Core combinatorial definitions for §4 of "Factored Space Models".
-/

open Classical Finset

/-- A factored space, presented by its family of factors. Its outcomes are
indexed families of factor values. Finiteness is assumed where needed. -/
structure FactoredSpace (I : Type u) where
  Factor : I → Type v

/-- Outcomes of a factored space are indexed families of factor values. -/
instance FactoredSpace.instCoeSort : CoeSort (FactoredSpace I) (Type _) :=
  ⟨fun Ω => (i : I) → Ω.Factor i⟩

/-- The factored space on a subset of the coordinates. -/
abbrev FactoredSpace.restrict (Ω : FactoredSpace I) (J : Finset I) : FactoredSpace ↥J :=
  ⟨fun j => Ω.Factor j⟩

variable {I : Type*} [Fintype I]
variable {Ω : FactoredSpace I}

/-- The background variable at factor `i` is coordinate projection. -/
def backgroundVariable (i : I) (ω : Ω) : Ω.Factor i := ω i

/-- `Y` is derived from `X` on `C` (`def:derived`): a single function of
`X` recovers `Y` at every outcome in the event. -/
def DerivedOn {S α β : Type*} (X : S → α) (Y : S → β) (C : Set S) : Prop :=
  ∃ f : α → β, ∀ ω ∈ C, Y ω = f (X ω)

/-- The unconditional version of the paper's derived-variable relation. -/
abbrev Derived {S α β : Type*} (X : S → α) (Y : S → β) : Prop :=
  DerivedOn X Y Set.univ

/-- With a nonempty output type, being derived is equivalent to constancy on
fibres. Nonemptiness supplies values of the function outside `X(C)`. -/
lemma derivedOn_iff_fibres {S α β : Type*} [Nonempty β]
    (X : S → α) (Y : S → β) (C : Set S) :
    DerivedOn X Y C ↔ ∀ ω₁ ∈ C, ∀ ω₂ ∈ C, X ω₁ = X ω₂ → Y ω₁ = Y ω₂ := by
  constructor
  · rintro ⟨f, hf⟩ ω₁ h₁ ω₂ h₂ heq
    rw [hf ω₁ h₁, hf ω₂ h₂, heq]
  · intro h
    let f : α → β := fun x =>
      if hx : ∃ ω ∈ C, X ω = x then Y hx.choose else Classical.arbitrary β
    refine ⟨f, fun ω hω => ?_⟩
    have hx : ∃ ω' ∈ C, X ω' = X ω := ⟨ω, hω, rfl⟩
    dsimp [f]
    rw [dif_pos hx]
    exact h ω hω hx.choose hx.choose_spec.1 hx.choose_spec.2.symm

/-- Projection of an indexed outcome to a coordinate set. -/
def projectCoords (J : Finset I) (ω : Ω) : Ω.restrict J :=
  fun j => ω j

/-- Projection of an event, as in the paper's operations on indexed families. -/
def projectEvent (J : Finset I) (C : Set Ω) : Set (Ω.restrict J) :=
  projectCoords J '' C

-- ---------------------------------------------------------------------------
-- § Merge
-- ---------------------------------------------------------------------------

/-- Recombine two outcomes, taking coordinates in `J` from `ω₁` and all other
coordinates from `ω₂`. This implements the paper's merge of the restricted
families `ω₁_J` and `ω₂_{I\J}` in the full factored space. -/
noncomputable def merge (J : Finset I) (ω₁ ω₂ : Ω) : Ω :=
  fun i => if i ∈ J then ω₁ i else ω₂ i

omit [Fintype I] in
@[simp] lemma merge_mem (J : Finset I) (ω₁ ω₂ : Ω) {i : I} (hi : i ∈ J) :
    merge J ω₁ ω₂ i = ω₁ i := if_pos hi

omit [Fintype I] in
@[simp] lemma merge_not_mem (J : Finset I) (ω₁ ω₂ : Ω) {i : I} (hi : i ∉ J) :
    merge J ω₁ ω₂ i = ω₂ i := if_neg hi

omit [Fintype I] in
lemma merge_self (J : Finset I) (ω : Ω) : merge J ω ω = ω := by ext i; simp [merge]
lemma merge_univ (ω₁ ω₂ : Ω) : merge Finset.univ ω₁ ω₂ = ω₁ := by ext i; simp [merge]
omit [Fintype I] in
lemma merge_empty (ω₁ ω₂ : Ω) : merge ∅ ω₁ ω₂ = ω₂ := by ext i; simp [merge]

omit [Fintype I] in
lemma merge_eq_of_agree {J : Finset I} {ω₁ ω₂ : Ω}
    (h : ∀ i ∈ J, ω₁ i = ω₂ i) : merge J ω₁ ω₂ = ω₂ := by
  ext i; by_cases hi : i ∈ J
  · rw [merge_mem _ _ _ hi, h i hi]
  · rw [merge_not_mem _ _ _ hi]

-- ---------------------------------------------------------------------------
-- § Disintegration (Definition 4.5)
-- ---------------------------------------------------------------------------

def Disintegrates (J : Finset I) (C : Set Ω) : Prop :=
  ∀ ω₁ ω₂, ω₁ ∈ C → ω₂ ∈ C → merge J ω₁ ω₂ ∈ C

/-- Merge closure is exactly the paper's equation `C = C_J × C_{I\J}`.
The product is represented in the ambient outcome space by its two projections. -/
lemma disintegrates_iff_projected_rectangle (J : Finset I) (C : Set Ω) :
    Disintegrates J C ↔ C = {ω | projectCoords J ω ∈ projectEvent J C ∧
      projectCoords (Finset.univ \ J) ω ∈ projectEvent (Finset.univ \ J) C} := by
  constructor
  · intro h
    ext ω
    refine ⟨fun hω => ⟨⟨ω, hω, rfl⟩, ⟨ω, hω, rfl⟩⟩, ?_⟩
    rintro ⟨⟨a, ha, hJ⟩, ⟨b, hb, hK⟩⟩
    suffices merge J a b = ω from this ▸ h a b ha hb
    funext i
    by_cases hi : i ∈ J
    · simpa only [merge, projectCoords, if_pos hi] using congrFun hJ ⟨i, hi⟩
    · simpa only [merge, projectCoords, if_neg hi] using congrFun hK ⟨i, by simp [hi]⟩
  · intro h a b ha hb
    rw [h]
    constructor
    · exact ⟨a, ha, funext fun j => (merge_mem J a b j.property).symm⟩
    · exact ⟨b, hb, funext fun j => (merge_not_mem J a b (Finset.mem_sdiff.mp j.property).2).symm⟩

@[simp] lemma disintegrates_univ (C : Set Ω) : Disintegrates Finset.univ C :=
  fun ω₁ ω₂ h₁ _ => by rw [merge_univ]; exact h₁

omit [Fintype I] in
@[simp] lemma disintegrates_empty (C : Set Ω) : Disintegrates ∅ C :=
  fun ω₁ ω₂ _ h₂ => by rw [merge_empty]; exact h₂

omit [Fintype I] in
/-- Disintegration is closed under intersection (Lemma A.1). -/
lemma disintegrates_inter (J K : Finset I) (C : Set Ω)
    (hJ : Disintegrates J C) (hK : Disintegrates K C) : Disintegrates (J ∩ K) C := by
  intro ω₁ ω₂ h₁ h₂
  have h₃ : merge J ω₁ ω₂ ∈ C := hJ ω₁ ω₂ h₁ h₂
  have key : merge (J ∩ K) ω₁ ω₂ = merge K (merge J ω₁ ω₂) ω₂ := by
    ext i
    by_cases hk : i ∈ K
    · by_cases hj : i ∈ J
      · rw [merge_mem _ _ _ (Finset.mem_inter.mpr ⟨hj, hk⟩),
             merge_mem K _ _ hk, merge_mem J _ _ hj]
      · have hjk : i ∉ J ∩ K := fun h => hj (Finset.mem_inter.mp h).1
        rw [merge_not_mem _ _ _ hjk, merge_mem K _ _ hk, merge_not_mem J _ _ hj]
    · have hjk : i ∉ J ∩ K := fun h => hk (Finset.mem_inter.mp h).2
      rw [merge_not_mem _ _ _ hjk, merge_not_mem K _ _ hk]
  rw [key]; exact hK _ _ h₃ h₂

omit [Fintype I] in
/-- Disintegration is closed under union (Lemma A.1). -/
lemma disintegrates_union (J K : Finset I) (C : Set Ω)
    (hJ : Disintegrates J C) (hK : Disintegrates K C) : Disintegrates (J ∪ K) C := by
  intro ω₁ ω₂ h₁ h₂
  have h₃ : merge K ω₁ ω₂ ∈ C := hK ω₁ ω₂ h₁ h₂
  have key : merge (J ∪ K) ω₁ ω₂ = merge J ω₁ (merge K ω₁ ω₂) := by
    ext i
    by_cases hj : i ∈ J <;> by_cases hk : i ∈ K <;> simp [Finset.mem_union, hj, hk]
  rw [key]; exact hJ _ _ h₁ h₃

omit [Fintype I] in
/-- Both conclusions of the paper's closure lemma for disintegration. -/
lemma disintegrates_inter_union (J K : Finset I) (C : Set Ω)
    (hJ : Disintegrates J C) (hK : Disintegrates K C) :
    Disintegrates (J ∩ K) C ∧ Disintegrates (J ∪ K) C :=
  ⟨disintegrates_inter J K C hJ hK, disintegrates_union J K C hJ hK⟩

omit [Fintype I] in
/-- Finite union of disintegrating sets disintegrates. -/
lemma disintegrates_biUnion {α : Type*} (f : α → Finset I)
    (C : Set Ω) (s : Finset α) (h : ∀ x ∈ s, Disintegrates (f x) C) :
    Disintegrates (s.biUnion f) C := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.biUnion_insert]
    exact disintegrates_union _ _ _ (h a (Finset.mem_insert_self a t))
      (ih fun x hx => h x (Finset.mem_insert.mpr (Or.inr hx)))

-- ---------------------------------------------------------------------------
-- § Generation (Definition 4.7)
-- ---------------------------------------------------------------------------

/-- On the event `C`, the value of `X` depends only on coordinates in `J`:
any two outcomes in `C` agreeing on `J` have the same value of `X`.
For a nonempty value type, this is equivalent to the paper's derived-variable
condition `U_J ▷_C X`; see `onlyDependsOn_iff_derivedOn`. -/
def OnlyDependsOn {α : Type*} (J : Finset I) (X : Ω → α)
    (C : Set Ω) : Prop :=
  ∀ ω₁ ω₂, ω₁ ∈ C → ω₂ ∈ C → (∀ i ∈ J, ω₁ i = ω₂ i) → X ω₁ = X ω₂

omit [Fintype I] in
/-- The dependence clause in generation is exactly the paper's
`U_J →_C X`, for nonempty value types. -/
lemma onlyDependsOn_iff_derivedOn {α : Type*} [Nonempty α]
    (J : Finset I) (X : Ω → α) (C : Set Ω) :
    OnlyDependsOn J X C ↔ DerivedOn (fun ω (j : ↥J) => ω j) X C := by
  rw [derivedOn_iff_fibres]
  constructor
  · intro h ω₁ h₁ ω₂ h₂ heq
    exact h ω₁ ω₂ h₁ h₂ (fun j hj => congrFun heq ⟨j, hj⟩)
  · intro h ω₁ ω₂ h₁ h₂ hagree
    exact h ω₁ h₁ ω₂ h₂ (funext fun j => hagree j j.property)

def Generates {α : Type*} (J : Finset I) (X : Ω → α)
    (C : Set Ω) : Prop :=
  Disintegrates J C ∧ OnlyDependsOn J X C

lemma generates_univ {α : Type*} (X : Ω → α)
    (C : Set Ω) : Generates Finset.univ X C :=
  ⟨disintegrates_univ C, fun _ω₁ _ω₂ _ _ h =>
    congr_arg X (funext fun i => h i (mem_univ i))⟩

omit [Fintype I] in
/-- Generation is closed under intersection (Lemma A.2). -/
lemma generates_inter {α : Type*} (J K : Finset I) (X : Ω → α)
    (C : Set Ω) (hJ : Generates J X C) (hK : Generates K X C) :
    Generates (J ∩ K) X C := by
  refine ⟨disintegrates_inter J K C hJ.1 hK.1, fun ω₁ ω₂ h₁ h₂ hJK => ?_⟩
  have h₃ : merge J ω₁ ω₂ ∈ C := hJ.1 ω₁ ω₂ h₁ h₂
  exact (hJ.2 ω₁ _ h₁ h₃ fun i hi => (merge_mem J ω₁ ω₂ hi).symm).trans
    (hK.2 _ ω₂ h₃ h₂ fun i hi => by
      by_cases hj : i ∈ J
      · exact (merge_mem J ω₁ ω₂ hj).trans (hJK i (mem_inter.mpr ⟨hj, hi⟩))
      · exact merge_not_mem J ω₁ ω₂ hj)

omit [Fintype I] in
lemma generates_fst {α β : Type*} (J : Finset I)
    (X : Ω → α) (Y : Ω → β)
    (C : Set Ω) (h : Generates J (fun ω => (X ω, Y ω)) C) : Generates J X C :=
  ⟨h.1, fun ω₁ ω₂ h₁ h₂ hagree => (Prod.mk.inj (h.2 ω₁ ω₂ h₁ h₂ hagree)).1⟩

omit [Fintype I] in
lemma generates_snd {α β : Type*} (J : Finset I)
    (X : Ω → α) (Y : Ω → β)
    (C : Set Ω) (h : Generates J (fun ω => (X ω, Y ω)) C) : Generates J Y C :=
  ⟨h.1, fun ω₁ ω₂ h₁ h₂ hagree => (Prod.mk.inj (h.2 ω₁ ω₂ h₁ h₂ hagree)).2⟩

-- ---------------------------------------------------------------------------
-- § History (Definition 4.7)
-- ---------------------------------------------------------------------------

noncomputable def ℋ {α : Type*} (X : Ω → α)
    (C : Set Ω) : Finset I :=
  (⋂ (J : Finset I) (_ : Generates J X C), (J : Set I)).toFinset

/-- The history of event `A` given `C`: the history of its membership indicator,
as in the paper's `ℋ(A ∣ C) = ℋ(1_A ∣ C)`. The Boolean indicator is `true` on `A`
and `false` outside it. The subscript distinguishes event history from the
variable history `ℋ` in Lean. -/
noncomputable def ℋₑ (A C : Set Ω) : Finset I :=
  ℋ (fun ω => (decide (ω ∈ A) : Bool)) C

lemma mem_history_iff {α : Type*} (X : Ω → α)
    (C : Set Ω) (i : I) :
    i ∈ ℋ X C ↔ ∀ J : Finset I, Generates J X C → i ∈ J := by simp [ℋ]

lemma history_minimal {α : Type*} (X : Ω → α)
    (C : Set Ω) (J : Finset I) (hJ : Generates J X C) : ℋ X C ⊆ J :=
  fun i hi => (mem_history_iff X C i).mp hi J hJ

/-- A witness for membership in the history: if two outcomes of `C` differ only at the factor
    `i₀` and `X` takes different values on them, then no generating set can omit `i₀`, so
    `i₀ ∈ ℋ(X ∣ C)`. -/
lemma mem_history_of_pair {α : Type*} (X : Ω → α)
    (C : Set Ω) (i₀ : I) (ω₁ ω₂ : Ω)
    (h₁ : ω₁ ∈ C) (h₂ : ω₂ ∈ C) (hagree : ∀ i, i ≠ i₀ → ω₁ i = ω₂ i)
    (hne : X ω₁ ≠ X ω₂) : i₀ ∈ ℋ X C := by
  rw [mem_history_iff]
  intro J hJ
  by_contra hi
  exact hne (hJ.2 ω₁ ω₂ h₁ h₂ (fun k hk => hagree k (fun hkeq => hi (hkeq ▸ hk))))

-- ---------------------------------------------------------------------------
-- § History is the minimal generating set (Lemma 4.8)
-- ---------------------------------------------------------------------------

private lemma generates_fin_inf {α : Type*} (X : Ω → α)
    (C : Set Ω) (s : Finset (Finset I))
    (h : ∀ J ∈ s, Generates J X C) : Generates (s.inf id) X C := by
  induction s using Finset.induction with
  | empty => simpa [Finset.inf_empty] using generates_univ X C
  | @insert a t _ ih =>
    rw [Finset.inf_insert]; simp only [id]
    exact generates_inter a (t.inf id) X C
      (h a (Finset.mem_insert_self a t))
      (ih fun J hJ => h J (Finset.mem_insert.mpr (Or.inr hJ)))

/-- `ℋ X C` generates X given C (Lemma 4.8). -/
lemma history_generates {α : Type*} (X : Ω → α)
    (C : Set Ω) : Generates (ℋ X C) X C := by
  let gens : Finset (Finset I) := Finset.univ.filter (fun J => Generates J X C)
  have hℋ : ℋ X C = gens.inf id := by
    ext i; rw [mem_history_iff, Finset.mem_inf]
    exact ⟨fun h J hJ => h J (Finset.mem_filter.mp hJ).2,
           fun h J hJgen => h J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJgen⟩)⟩
  rw [hℋ]
  exact generates_fin_inf X C gens fun J hJ => (Finset.mem_filter.mp hJ).2

/-- The history is the unique least generating set, as in the paper. -/
lemma history_isLeast {α : Type*} (X : Ω → α)
    (C : Set Ω) :
    IsLeast {J : Finset I | Generates J X C} (ℋ X C) :=
  ⟨history_generates X C, fun J hJ => history_minimal X C J hJ⟩

/-- An empty history means exactly that the variable is constant on the event. -/
lemma history_eq_empty_iff {α : Type*} (X : Ω → α)
    (C : Set Ω) :
    ℋ X C = ∅ ↔ ∀ ω₁ ∈ C, ∀ ω₂ ∈ C, X ω₁ = X ω₂ := by
  constructor
  · intro h ω₁ h₁ ω₂ h₂
    have hg := (history_generates X C).2
    rw [h] at hg
    exact hg ω₁ ω₂ h₁ h₂ (by simp)
  · intro h
    exact Finset.subset_empty.mp (history_minimal X C ∅
      ⟨disintegrates_empty C, fun ω₁ ω₂ h₁ h₂ _ => h ω₁ h₁ ω₂ h₂⟩)

-- ---------------------------------------------------------------------------
-- § History of joint variable (Lemma 4.9)
-- ---------------------------------------------------------------------------

/-- `ℋ (X, Y) C = ℋ X C ∪ ℋ Y C` (Lemma 4.9). -/
lemma history_joint {α β : Type*} (X : Ω → α) (Y : Ω → β)
    (C : Set Ω) :
    ℋ (fun ω => (X ω, Y ω)) C = ℋ X C ∪ ℋ Y C := by
  ext i
  constructor
  · -- (⊆) by contradiction: if i ∉ ℋ X C and i ∉ ℋ Y C, build a generating set not containing i
    intro hi
    by_contra hc
    rw [Finset.mem_union, not_or] at hc
    have hX := hc.1; rw [mem_history_iff] at hX; push Not at hX
    have hY := hc.2; rw [mem_history_iff] at hY; push Not at hY
    obtain ⟨Jₓ, hJₓgen, hiJₓ⟩ := hX
    obtain ⟨Jᵧ, hJᵧgen, hiJᵧ⟩ := hY
    have hJ' : Generates (Jₓ ∪ Jᵧ) (fun ω => (X ω, Y ω)) C :=
      ⟨disintegrates_union Jₓ Jᵧ C hJₓgen.1 hJᵧgen.1,
       fun ω₁ ω₂ h₁ h₂ hagree => Prod.ext
         (hJₓgen.2 ω₁ ω₂ h₁ h₂ fun j hj => hagree j (Finset.mem_union.mpr (Or.inl hj)))
         (hJᵧgen.2 ω₁ ω₂ h₁ h₂ fun j hj => hagree j (Finset.mem_union.mpr (Or.inr hj)))⟩
    exact (fun h => (Finset.mem_union.mp h).elim hiJₓ hiJᵧ)
      ((mem_history_iff _ C i).mp hi (Jₓ ∪ Jᵧ) hJ')
  · -- (⊇) any generating set for (X,Y) generates X (resp. Y)
    intro hi
    rw [mem_history_iff]
    intro J hJ
    rcases Finset.mem_union.mp hi with hX | hY
    · exact (mem_history_iff X C i).mp hX J (generates_fst J X Y C hJ)
    · exact (mem_history_iff Y C i).mp hY J (generates_snd J X Y C hJ)

-- ---------------------------------------------------------------------------
-- § History = union of event histories (Lemma 4.10)
-- ---------------------------------------------------------------------------

-- J generating X also generates the Bool-indicator of any level set of X.
omit [Fintype I] in
private lemma generates_indicator_of_generates {α : Type*} [DecidableEq α]
    (J : Finset I) (X : Ω → α) (C : Set Ω)
    (hJ : Generates J X C) (x : α) :
    Generates J (fun ω => (decide (X ω = x) : Bool)) C :=
  ⟨hJ.1, fun ω₁ ω₂ h₁ h₂ hagree =>
    congrArg (fun v => decide (v = x)) (hJ.2 ω₁ ω₂ h₁ h₂ hagree)⟩

/-- `ℋ X C = ⋃_x ℋₑ {ω | X ω = x} C` (Lemma 4.10). -/
lemma history_union_events {α : Type*} [Fintype α] [DecidableEq α]
    (X : Ω → α) (C : Set Ω) :
    ℋ X C = Finset.univ.biUnion (fun x : α => ℋₑ {ω | X ω = x} C) := by
  -- Use the normalized form: ℋₑ {X=x} C = ℋ (decide ∘ (X · = x)) C
  have hconv : ∀ x : α, ℋₑ {ω | X ω = x} C = ℋ (fun ω => (decide (X ω = x) : Bool)) C := by
    intro x; unfold ℋₑ; apply congrArg (fun X => ℋ X C); funext ω; simp
  simp_rw [hconv]
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_history_iff]
  constructor
  · -- ℋ X C ⊆ ⋃_x ℋ(1_{X=x}) C  (by contradiction)
    intro hi
    by_contra hc
    push Not at hc
    -- For each x, choose a generating set Jₓ for 1_{X=x} not containing i
    -- (hc already says: ∀ x, ∃ J, Generates J (decide ...) C ∧ i ∉ J)
    choose Jₓ hJₓgen hiJₓ using hc
    -- J' = ⋃_x Jₓ generates X
    have hJ'gen : Generates (Finset.univ.biUnion Jₓ) X C := by
      refine ⟨disintegrates_biUnion Jₓ C Finset.univ fun x _ => (hJₓgen x).1, ?_⟩
      intro ω₁ ω₂ h₁ h₂ hagree
      -- For all x: X ω₁ = x ↔ X ω₂ = x  (from each Jₓ generating 1_{X=x})
      have hiff : ∀ x : α, X ω₁ = x ↔ X ω₂ = x := fun x => by
        have h := (hJₓgen x).2 ω₁ ω₂ h₁ h₂
          (fun j hj => hagree j (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hj⟩))
        have hbool : decide (X ω₁ = x) = decide (X ω₂ = x) := h
        exact ⟨fun hx => decide_eq_true_eq.mp (hbool ▸ decide_eq_true_eq.mpr hx),
               fun hx => decide_eq_true_eq.mp (hbool.symm ▸ decide_eq_true_eq.mpr hx)⟩
      exact (hiff (X ω₂)).mpr rfl
    have hiJ' : i ∉ Finset.univ.biUnion Jₓ := by simp [hiJₓ]
    exact hiJ' (hi _ hJ'gen)
  · -- ⋃_x ℋ(1_{X=x}) C ⊆ ℋ X C
    rintro ⟨x, hx⟩
    intro J hJgen
    exact hx J (generates_indicator_of_generates J X C hJgen x)

end

section

/-!
# Structural Independence and Structural Time

Defines structural independence (§4.3) and structural time (§4.4), and proves
the characterization theorem relating structural time to structural independence
(Lemma 4.12).

Also proves the compositional semigraphoid axioms for structural independence
(Proposition 5.1).
-/

universe w

open Classical Finset

variable {I : Type*} [Fintype I]
variable {Ω : FactoredSpace I}

namespace IndependenceAxioms

variable {A : Type*}

/-- The four semigraphoid axioms in `tab:semigraphoid`. `joint` represents
forming a joint variable (or taking a union of variable sets). -/
structure IsSemigraphoid (joint : A → A → A) (R : A → A → A → Prop) : Prop where
  symmetry : ∀ X Y Z, R X Y Z → R Y X Z
  decomposition : ∀ X Y Z W, R X (joint Y Z) W → R X Y W
  weak_union : ∀ X Y Z W, R X (joint Y Z) W → R X Z (joint Y W)
  contraction : ∀ X Y Z W, R X Y W → R X Z (joint Y W) → R X (joint Y Z) W

/-- A graphoid additionally satisfies intersection. -/
structure IsGraphoid (joint : A → A → A) (R : A → A → A → Prop) : Prop
    extends IsSemigraphoid joint R where
  intersection : ∀ X Y Z W, R X Y (joint Z W) → R X Z (joint Y W) →
    Y ≠ Z → R X (joint Y Z) W

/-- A compositional semigraphoid additionally satisfies composition. -/
structure IsCompositionalSemigraphoid (joint : A → A → A) (R : A → A → A → Prop) : Prop
    extends IsSemigraphoid joint R where
  composition : ∀ X Y Z W, R X Y W → R X Z W → R X (joint Y Z) W

/-- A compositional graphoid satisfies all six axioms. -/
structure IsCompositionalGraphoid (joint : A → A → A) (R : A → A → A → Prop) : Prop
    extends IsGraphoid joint R where
  composition : ∀ X Y Z W, R X Y W → R X Z W → R X (joint Y Z) W

end IndependenceAxioms

-- ---------------------------------------------------------------------------
-- § Structural independence (Definition 4.11)
-- ---------------------------------------------------------------------------

/-- `X` and `Y` are **structurally independent given `Z`** in the factored space
    (paper Definition 4.11):
    for every value `z` of `Z`, the histories of `X` and `Y` given `{Z = z}` are disjoint.

    We write this as `StructIndep X Y Z Ω`. -/
def StructIndep {α β γ : Type*}
    (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) : Prop :=
  ∀ z : γ, (ℋ X {ω | Z ω = z}) ∩ (ℋ Y {ω | Z ω = z}) = ∅

/-- Unconditional structural independence: `X ⊥ₛ Y`, i.e., the histories are disjoint. -/
def StructIndepUnc {α β : Type*}
    (X : Ω → α) (Y : Ω → β) : Prop :=
  ℋ X Set.univ ∩ ℋ Y Set.univ = ∅

/-- Self-independence given `Z` expresses deterministic dependence on `Z`.
This is the deterministic relationship used in `prop:perfectmap`. -/
lemma structIndep_self_iff_derived {α γ : Type*} [Nonempty α]
    (X : Ω → α) (Z : Ω → γ) :
    StructIndep X X Z ↔ Derived Z X := by
  simp only [StructIndep, Finset.inter_self, history_eq_empty_iff,
    Derived, derivedOn_iff_fibres, Set.mem_univ, forall_const, Set.mem_ofPred_eq]
  constructor
  · intro h ω₁ ω₂ heq
    exact h (Z ω₁) ω₁ rfl ω₂ heq.symm
  · intro h z ω₁ h₁ ω₂ h₂
    exact h ω₁ ω₂ (h₁.trans h₂.symm)

-- ---------------------------------------------------------------------------
-- § Structural time (Definition 4.12)
-- ---------------------------------------------------------------------------

/-- `X` is **structurally before** `Y` in the factored space:
    the (unconditional) history of `X` is a subset of that of `Y`.

    Paper Definition 4.12: `X ≤ₛ Y ↔ ℋ(X) ⊆ ℋ(Y)`. -/
def StructBefore {α β : Type*}
    (X : Ω → α) (Y : Ω → β) : Prop :=
  ℋ X Set.univ ⊆ ℋ Y Set.univ

/-- Strict structural time: `ℋ(X) ⊊ ℋ(Y)`. -/
def StructStrictlyBefore {α β : Type*}
    (X : Ω → α) (Y : Ω → β) : Prop :=
  ℋ X Set.univ ⊂ ℋ Y Set.univ

-- ---------------------------------------------------------------------------
-- § Structural time ↔ structural independence (Lemma 4.13)
-- ---------------------------------------------------------------------------

-- The history of the i-th projection is contained in {i}.
private lemma history_proj_subset_singleton (i : I) :
    ℋ (fun ω : Ω => ω i) Set.univ ⊆ {i} :=
  history_minimal _ _ {i}
    ⟨fun _ _ _ _ => Set.mem_univ _,
     fun _ _ _ _ h => h i (Finset.mem_singleton_self i)⟩

/-- Lemma 4.13 (Structural time and structural independence):
    `X` is structurally before `Y` if and only if
    for every variable `Z` on `Ω`, `Y ⊥ₛ Z` implies `X ⊥ₛ Z`. -/
lemma struct_before_iff_indep_transfer {α β : Type*}
    (X : Ω → α) (Y : Ω → β) :
    StructBefore X Y ↔
    ∀ (γ : Type w) (Z : Ω → γ),
      StructIndepUnc Y Z → StructIndepUnc X Z := by
  constructor
  · intro hXY γ Z hYZ
    simp only [StructIndepUnc] at *
    exact Finset.subset_empty.mp (hYZ ▸ Finset.inter_subset_inter hXY Finset.Subset.rfl)
  · intro h
    -- Use Z = Bool indicator (lifted to universe w via ULift) of ω i = ω₁ i,
    -- where ω₁ witnesses that i ∈ ℋ X (so i must separate points).
    simp only [StructBefore]
    intro i hi
    by_contra hiY
    -- Step A: ℋ X \ {i} does not generate X (else i ∈ ℋ X \ {i} ⊥)
    have hnotgen : ¬ Generates (ℋ X Set.univ \ {i}) X Set.univ := fun hg =>
      absurd (history_minimal X Set.univ _ hg hi)
        (by simp [Finset.mem_sdiff, Finset.mem_singleton])
    -- Hence OnlyDependsOn (ℋ X \ {i}) X univ fails: get witnesses ω1, ω2
    have hnotodo : ¬ OnlyDependsOn (ℋ X Set.univ \ {i}) X Set.univ := fun hodo =>
      hnotgen ⟨fun ω1 ω2 _ _ => Set.mem_univ _, hodo⟩
    simp only [OnlyDependsOn, not_forall] at hnotodo
    obtain ⟨ω1, ω2, -, -, hagree, hXneq⟩ := hnotodo
    -- Step B: ω1 i ≠ ω2 i (OnlyDependsOn ℋ X forces disagreement at i)
    have hidi : ω1 i ≠ ω2 i := fun heq =>
      hXneq ((history_generates X Set.univ).2 ω1 ω2 (Set.mem_univ _) (Set.mem_univ _)
        (fun j hjX =>
          if hji : j = i then hji ▸ heq
          else hagree j (Finset.mem_sdiff.mpr ⟨hjX, fun h => hji (Finset.mem_singleton.mp h)⟩)))
    -- Step C: define Z ω = ULift.up (if ω i = ω1 i then true else false)
    -- This has type Ω → ULift.{w} Bool, which is in the right universe for h.
    let c₀ := ω1 i
    let Z : Ω → ULift.{w} Bool :=
      fun ω => ULift.up (if ω i = c₀ then true else false)
    -- ℋ Z ⊆ {i}: {i} generates Z (only depends on coord i)
    have hZsub : ℋ Z Set.univ ⊆ {i} :=
      history_minimal _ _ {i}
        ⟨fun _ _ _ _ => Set.mem_univ _, fun ω1' ω2' _ _ hag => by
           simp only [Z]; apply congrArg ULift.up
           split_ifs with h1 h2 h2 <;> try rfl
           · exact absurd (hag i (Finset.mem_singleton_self i)) (by intro heq; exact h2 (heq ▸ h1))
           · exact absurd (hag i (Finset.mem_singleton_self i)) (by intro heq; exact h1 (heq ▸ h2))⟩
    -- ℋ Y ∩ ℋ Z = ∅ (since i ∉ ℋ Y and ℋ Z ⊆ {i})
    have hYZ : ℋ Y Set.univ ∩ ℋ Z Set.univ = ∅ :=
      Finset.subset_empty.mp fun j hj =>
        absurd (Finset.mem_singleton.mp (hZsub (Finset.mem_inter.mp hj).2) ▸
          (Finset.mem_inter.mp hj).1) hiY
    -- Apply h at γ = ULift.{w} Bool (solving the universe issue)
    have hXZ : ℋ X Set.univ ∩ ℋ Z Set.univ = ∅ := by
      have := h (ULift.{w} Bool) Z (by unfold StructIndepUnc; exact hYZ)
      unfold StructIndepUnc at this; exact this
    -- Step D: i ∈ ℋ Z: for any generator J of Z with i ∉ J, derive contradiction
    -- using ω1 and ωb = merge {i} ω2 ω1 (agree outside i, but differ at i)
    have hi_Z : i ∈ ℋ Z Set.univ := by
      rw [mem_history_iff]
      intro J ⟨_, hod⟩
      by_contra hiJ
      let ωb := merge {i} ω2 ω1
      have hagree' : ∀ j ∈ J, ω1 j = ωb j := fun j hjJ =>
        (merge_not_mem {i} ω2 ω1 (fun hji => hiJ (Finset.mem_singleton.mp hji ▸ hjJ))).symm
      have hZeq := hod ω1 ωb (Set.mem_univ _) (Set.mem_univ _) hagree'
      simp only [Z, ULift.up.injEq] at hZeq
      have hbi : ωb i = ω2 i := merge_mem {i} ω2 ω1 (Finset.mem_singleton_self i)
      simp only [c₀, hbi, ite_true] at hZeq
      by_cases heq : ω2 i = ω1 i
      · exact hidi heq.symm
      · simp [heq] at hZeq
    -- i ∈ ℋ X ∩ ℋ Z = ∅, contradiction
    exact absurd (hXZ ▸ Finset.mem_inter.mpr ⟨hi, hi_Z⟩) (by simp)

-- ---------------------------------------------------------------------------
-- § Compositional semigraphoid axioms (Proposition 5.1)
-- ---------------------------------------------------------------------------

-- We use type `Bool` to approximate "event" independence for the axioms.
-- The axioms hold for all types α, β, γ, δ.

variable {α β γ δ : Type*}

/-- Symmetry: X ⊥ₛ Y | Z → Y ⊥ₛ X | Z -/
lemma struct_indep_symm
    (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (h : StructIndep X Y Z) :
    StructIndep Y X Z := by
  intro z
  rw [Finset.inter_comm]
  exact h z

/-- Decomposition: X ⊥ₛ (Y, W) | Z → X ⊥ₛ Y | Z -/
lemma struct_indep_decomp
    (X : Ω → α) (Y : Ω → β)
    (W : Ω → δ) (Z : Ω → γ)
    (h : StructIndep X (fun ω => (Y ω, W ω)) Z) : StructIndep X Y Z := by
  intro z
  have hz := h z
  rw [history_joint] at hz
  have : ℋ X {ω | Z ω = z} ∩ ℋ Y {ω | Z ω = z} ⊆ ∅ := by
    calc ℋ X {ω | Z ω = z} ∩ ℋ Y {ω | Z ω = z}
        ⊆ ℋ X {ω | Z ω = z} ∩ (ℋ Y {ω | Z ω = z} ∪ ℋ W {ω | Z ω = z}) := by
          apply Finset.inter_subset_inter_left
          exact Finset.subset_union_left
      _ = ∅ := hz
  exact Finset.subset_empty.mp this

/-- Weak union: X ⊥ₛ (Y, W) | Z → X ⊥ₛ Y | (Z, W) -/
lemma struct_indep_weak_union
    (X : Ω → α) (Y : Ω → β)
    (W : Ω → δ) (Z : Ω → γ)
    (h : StructIndep X (fun ω => (Y ω, W ω)) Z) :
    StructIndep X Y (fun ω => (Z ω, W ω)) := by
  intro ⟨z, w⟩
  -- Rewrite conditioning set {(Z,W)=(z,w)} as {Z=z} ∩ {W=w}
  have hC : {ω | (fun ω => (Z ω, W ω)) ω = (z, w)} =
      {ω | Z ω = z} ∩ {ω | W ω = w} := by
    ext ω; simp [Prod.mk.injEq, Set.mem_inter_iff]
  -- From h at z, rewrite history_joint
  have hz := h z
  rw [history_joint] at hz
  -- hz : ℋ X {Z=z} ∩ (ℋ Y {Z=z} ∪ ℋ W {Z=z}) = ∅
  rw [hC]
  -- Step 1: ℋ X {Z=z} generates X on {Z=z} ∩ {W=w}
  have hgen_X : Generates (ℋ X {ω | Z ω = z}) X ({ω | Z ω = z} ∩ {ω | W ω = w}) := by
    have hXCz := history_generates X {ω | Z ω = z}
    have hWCz := history_generates W {ω | Z ω = z}
    refine ⟨fun ω₁ ω₂ hω₁ hω₂ => ?_, fun ω₁ ω₂ hω₁ hω₂ hagree => ?_⟩
    · -- Disintegrates: merge stays in {Z=z} ∩ {W=w}
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω₁ hω₂ ⊢
      refine ⟨hXCz.1 ω₁ ω₂ hω₁.1 hω₂.1, ?_⟩
      -- W(merge (ℋ X C_z) ω₁ ω₂) = w, since merge agrees with ω₂ on ℋ W C_z
      have hmerge_in : merge (ℋ X {ω | Z ω = z}) ω₁ ω₂ ∈ {ω | Z ω = z} :=
        hXCz.1 ω₁ ω₂ hω₁.1 hω₂.1
      have heq : W (merge (ℋ X {ω | Z ω = z}) ω₁ ω₂) = W ω₂ :=
        hWCz.2 _ ω₂ hmerge_in hω₂.1 fun k hk => by
          -- k ∈ ℋ W C_z → k ∉ ℋ X C_z (by hz) → merge gives ω₂ k
          have hknotX : k ∉ ℋ X {ω | Z ω = z} := fun hkX => by
            have : k ∈ (∅ : Finset I) :=
              hz ▸ Finset.mem_inter.mpr ⟨hkX, Finset.mem_union_right _ hk⟩
            simp at this
          exact merge_not_mem _ ω₁ ω₂ hknotX
      rw [heq]; exact hω₂.2
    · -- OnlyDependsOn: follows from C' ⊆ C
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω₁ hω₂
      exact hXCz.2 ω₁ ω₂ hω₁.1 hω₂.1 hagree
  -- Step 2: ℋ Y C_z ∪ ℋ W C_z generates Y on {Z=z} ∩ {W=w}
  have hgen_Y : Generates (ℋ Y {ω | Z ω = z} ∪ ℋ W {ω | Z ω = z}) Y
      ({ω | Z ω = z} ∩ {ω | W ω = w}) := by
    -- ℋ (Y,W) C_z = ℋ Y C_z ∪ ℋ W C_z generates (Y,W) on C_z
    have hYWCz : Generates (ℋ Y {ω | Z ω = z} ∪ ℋ W {ω | Z ω = z})
        (fun ω => (Y ω, W ω)) {ω | Z ω = z} := by
      rw [← history_joint]; exact history_generates _ _
    have hWCz := history_generates W {ω | Z ω = z}
    refine ⟨fun ω₁ ω₂ hω₁ hω₂ => ?_, fun ω₁ ω₂ hω₁ hω₂ hagree => ?_⟩
    · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω₁ hω₂ ⊢
      refine ⟨hYWCz.1 ω₁ ω₂ hω₁.1 hω₂.1, ?_⟩
      -- W(merge J ω₁ ω₂) = w: merge agrees with ω₁ on ℋ W C_z (since ℋ W C_z ⊆ J)
      have hmerge_in : merge (ℋ Y {ω | Z ω = z} ∪ ℋ W {ω | Z ω = z}) ω₁ ω₂ ∈
          {ω | Z ω = z} := hYWCz.1 ω₁ ω₂ hω₁.1 hω₂.1
      have heq : W (merge (ℋ Y {ω | Z ω = z} ∪ ℋ W {ω | Z ω = z}) ω₁ ω₂) = W ω₁ :=
        hWCz.2 _ ω₁ hmerge_in hω₁.1 fun k hk =>
          merge_mem _ ω₁ ω₂ (Finset.mem_union_right _ hk)
      rw [heq]; exact hω₁.2
    · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω₁ hω₂
      exact (generates_fst _ Y W _ hYWCz).2 ω₁ ω₂ hω₁.1 hω₂.1 hagree
  -- Conclude: ℋ X C' ⊆ ℋ X C_z and ℋ Y C' ⊆ ℋ Y C_z ∪ ℋ W C_z, so intersection ⊆ ∅
  have hXle : ℋ X ({ω | Z ω = z} ∩ {ω | W ω = w}) ⊆ ℋ X {ω | Z ω = z} :=
    history_minimal X _ _ hgen_X
  have hYle : ℋ Y ({ω | Z ω = z} ∩ {ω | W ω = w}) ⊆
      ℋ Y {ω | Z ω = z} ∪ ℋ W {ω | Z ω = z} :=
    history_minimal Y _ _ hgen_Y
  exact Finset.subset_empty.mp
    (hz ▸ Finset.inter_subset_inter hXle hYle)

/-- Composition: X ⊥ₛ Y | W → X ⊥ₛ Z | W → X ⊥ₛ (Y, Z) | W

    This is the composition axiom, which holds for structural independence but
    NOT for statistical independence in general (paper §5.1, Lemma B.1). -/
lemma struct_indep_composition
    (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (W : Ω → δ)
    (hY : StructIndep X Y W) (hZ : StructIndep X Z W) :
    StructIndep X (fun ω => (Y ω, Z ω)) W := by
  intro w
  rw [history_joint, Finset.inter_union_distrib_left]
  have hYw := hY w
  have hZw := hZ w
  simp [hYw, hZw]

/-- Structural independence satisfies **symmetry** (axiom 1). -/
alias struct_indep_symm_ax := struct_indep_symm

/-- Structural independence satisfies **decomposition** (axiom 2). -/
alias struct_indep_decomp_ax := struct_indep_decomp

/-- Structural independence satisfies **weak union** (axiom 3). -/
alias struct_indep_weak_union_ax := struct_indep_weak_union

/-- Structural independence satisfies **composition** (axiom 6). -/
alias struct_indep_composition_ax := struct_indep_composition

-- The contraction axiom and the bundled compositional-semigraphoid statement are proved in
-- `FactoredSpaceModels.SoundComplete`, following the paper: they are derived from the
-- soundness-and-completeness theorem rather than directly from histories.

end

section

/-!
# Probability on Factored Spaces

Defines factorizing distributions, factored space models, and conditional independence.
-/

open Classical Finset BigOperators

/-- Uniform probability mass on a nonempty finite type. -/
noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ENNReal)⁻¹) (by
    simp [Fintype.card_ne_zero, ENNReal.mul_inv_cancel])

@[simp] lemma uniformPMF_apply (α : Type*) [Fintype α] [Nonempty α] (x : α) :
    uniformPMF α x = (Fintype.card α : ENNReal)⁻¹ := rfl

/-- The finite-sum presentation used by coordinate and polynomial proofs. -/
lemma PMF.toOuterMeasure_apply_eq_sum_filter {Ω : Type*} [Fintype Ω] (P : PMF Ω) (S : Set Ω) :
    P.toOuterMeasure S = ∑ ω ∈ Finset.univ.filter (· ∈ S), P ω := by
  simp [PMF.toOuterMeasure_apply_fintype, Finset.sum_filter, Set.indicator_apply]

lemma PMF.toOuterMeasure_apply_ne_top {Ω : Type*} (p : PMF Ω) (S : Set Ω) :
    p.toOuterMeasure S ≠ ⊤ := by
  have huniv : p.toOuterMeasure Set.univ = 1 :=
    (p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
  exact ne_top_of_le_ne_top (huniv.trans_ne ENNReal.one_ne_top)
    (p.toOuterMeasure.mono (Set.subset_univ S))

/-- Conditional independence of events, in division-free form.
This equation also applies when the conditioning event has probability zero. -/
def CondIndepEvents {Ω : Type*} (p : PMF Ω) (A B C : Set Ω) : Prop :=
  let P := p.toOuterMeasure
  P (A ∩ C) * P (B ∩ C) = P (A ∩ B ∩ C) * P C

/-- Two random variables are independent given an event `C` if, for every `x` and `y`,
their level sets are independent given `C`. -/
def CondIndepGivenEvent {Ω : Type*} {α β : Type*} (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (C : Set Ω) : Prop :=
  ∀ x y, CondIndepEvents P {ω | X ω = x} {ω | Y ω = y} C

/-- Conditional independence of random variables under a PMF. -/
def CondIndep {Ω : Type*} {α β γ : Type*}
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  ∀ x y z, CondIndepEvents P {ω | X ω = x} {ω | Y ω = y} {ω | Z ω = z}

/-- Every pair of events is conditionally independent given a null event. -/
lemma condIndepEvents_of_measure_eq_zero {Ω : Type*}
    (P : PMF Ω) (A B C : Set Ω) (hC : P.toOuterMeasure C = 0) :
    CondIndepEvents P A B C := by
  have hAC : P.toOuterMeasure (A ∩ C) = 0 := by
    exact le_antisymm ((P.toOuterMeasure.mono Set.inter_subset_right).trans hC.le) zero_le
  simp only [CondIndepEvents, hAC, hC, zero_mul, mul_zero]

-- A concrete ordinary sample space, without a supplied factored-space structure.
example (P : PMF Bool) (X Y : Bool → Nat) :
    CondIndep P X Y (fun b => b) := by
  intro x y z
  simp only [CondIndepEvents, PMF.toOuterMeasure_apply_eq_sum_filter, Finset.sum_filter]
  cases z <;> simp <;> split_ifs <;> simp_all

variable {I : Type*} [Fintype I]
variable {Ω : FactoredSpace I} [∀ i, Fintype (Ω.Factor i)]

-- ---------------------------------------------------------------------------
-- § Factorizing distributions (Definition 4.3)
-- ---------------------------------------------------------------------------

/-- A product-distribution witness. `factorizes_iff_hasProductFactors` identifies this with
the paper's marginal-product predicate `Factorizes`. -/
def HasProductFactors (P : PMF Ω) : Prop :=
  ∃ (Pᵢ : ∀ i, PMF (Ω.Factor i)),
    ∀ ω : Ω, P ω = ∏ i, Pᵢ i (ω i)

-- ---------------------------------------------------------------------------
-- § Factored space model (Definition 4.4)
-- ---------------------------------------------------------------------------

-- ---------------------------------------------------------------------------
-- § Marginal distributions
-- ---------------------------------------------------------------------------

/-- The masses of the coordinate fibres sum to one: each outcome contributes
to exactly one value of coordinate `i₀`. This supplies the normalization proof
for the marginal distribution `marginal P i₀`. -/
lemma marginal_mass_one (P : PMF Ω) (i₀ : I) :
    ∑ x : Ω.Factor i₀, ∑ ω : Ω, (if ω i₀ = x then P ω else 0) = 1 := by
  rw [Finset.sum_comm]
  simpa [Finset.sum_ite_eq, tsum_fintype] using P.tsum_coe

/-- The marginal of `P` on factor `i₀`: `P_i₀(x) = Σ_{ω: ω_{i₀}=x} P(ω)`. -/
noncomputable def marginal (P : PMF Ω) (i₀ : I) : PMF (Ω.Factor i₀) :=
  PMF.ofFintype (fun x => ∑ ω : Ω, if ω i₀ = x then P ω else 0)
    (marginal_mass_one P i₀)

lemma marginal_apply (P : PMF Ω) (i₀ : I) (x : Ω.Factor i₀) :
    marginal P i₀ x = ∑ ω : Ω, if ω i₀ = x then P ω else 0 := by
  simp [marginal, PMF.ofFintype_apply]

private lemma marginal_eq_factor {P : PMF Ω} {Pᵢ : ∀ i, PMF (Ω.Factor i)}
    (hP : ∀ ω, P ω = ∏ i, Pᵢ i (ω i)) (i₀ : I) (x : Ω.Factor i₀) :
    marginal P i₀ x = Pᵢ i₀ x := by
  rw [marginal_apply]; simp_rw [hP]
  let f : (i : I) → Ω.Factor i → ENNReal := fun i y => if h : i = i₀ then (if h ▸ y = x then (Pᵢ i₀) (h ▸ y) else 0) else (Pᵢ i) y
  have hf : ∀ ω : Ω, (if ω i₀ = x then ∏ i, (Pᵢ i) (ω i) else 0) = ∏ i, f i (ω i) := by
    intro ω; simp only [f]; split_ifs with h
    · apply Finset.prod_congr rfl; intro i _
      by_cases hi : i = i₀
      · subst hi; simp [h]
      · simp [dif_neg hi]
    · symm; apply Finset.prod_eq_zero (Finset.mem_univ i₀); simp [h]
  have hsum : (∑ x_1 : Ω, if x_1 i₀ = x then ∏ i, (Pᵢ i) (x_1 i) else 0) =
      ∑ x_1 : Ω, ∏ i, f i (x_1 i) :=
    Finset.sum_congr rfl (fun ω _ => hf ω)
  rw [hsum]
  rw [← Fintype.prod_sum]
  have norm0 : ∑ y : Ω.Factor i₀, f i₀ y = (Pᵢ i₀) x := by
    simp only [f, dif_pos rfl]; exact Finset.sum_ite_eq' Finset.univ x ((Pᵢ i₀)) |>.trans (by simp)
  have norm_ne : ∀ i, i ≠ i₀ → ∑ y : Ω.Factor i, f i y = 1 := by
    intro i hi; simp only [f, dif_neg hi]; exact by have := (Pᵢ i).tsum_coe; rwa [tsum_fintype] at this
  rw [Finset.prod_eq_single i₀ (fun i _ hi => by rw [norm_ne i hi]) (by simp)]
  exact norm0

/-- If `P` factorizes, it equals the product of its marginals. -/
lemma factorizes_eq_product (P : PMF Ω) (hP : HasProductFactors P) :
    ∀ ω, P ω = ∏ i, marginal P i (ω i) := by
  obtain ⟨Pᵢ, hP⟩ := hP
  intro ω
  rw [hP]
  apply Finset.prod_congr rfl; intro i _
  exact (marginal_eq_factor hP i (ω i)).symm

/-- Factorization in the paper's literal marginal-product form. -/
def Factorizes (P : PMF Ω) : Prop :=
  ∀ ω, P ω = ∏ i, marginal P i (ω i)

/-- The product-witness formulation used in proofs is equivalent to the
paper's marginal-product formulation. -/
lemma factorizes_iff_hasProductFactors (P : PMF Ω) :
    Factorizes P ↔ HasProductFactors P :=
  ⟨fun h => ⟨marginal P, h⟩, factorizes_eq_product P⟩

/-- A distribution together with proof that it factorizes over the factored space. -/
structure FactorizingDistribution where
  pmf : PMF Ω
  factorizes : Factorizes pmf

/-- Real coordinates embed factorizing distributions in the finite-dimensional
space used for the paper's relative Euclidean topology. -/
noncomputable def FactorizingDistribution.coordinates (P : FactorizingDistribution (Ω := Ω)) :
    Ω → ℝ := fun ω => (P.pmf ω).toReal

universe u v w

/-- A model is a factored space together with an observation map. Neither the
observed distribution nor a chosen lift belongs to its identity. Finiteness is
required by probability operations, not by this structural data. -/
structure FactoredSpaceModel (I : Type u) (Obs : Type w) where
  space : FactoredSpace.{u, v} I
  O : space → Obs

namespace FactoredSpaceModel

variable {I Obs : Type*} [Fintype I] (M : FactoredSpaceModel I Obs)
variable [∀ i, Fintype (M.space.Factor i)]

/-- A factored space model is a model of `P` when a factorizing latent law pushes forward to `P` (Definition 4.4). -/
def IsModelOf (P : PMF Obs) : Prop :=
  ∃ Q : PMF M.space, Factorizes Q ∧ Q.map M.O = P

/-- A particular factorizing lift witnessing `M.IsModelOf P`, kept separate from
both the structural model and the existential property. -/
structure Lift (P : PMF Obs) where
  P_lift : PMF M.space
  factorizes : Factorizes P_lift
  pushforward : ∀ o, P o =
    ∑ ω ∈ Finset.univ.filter (fun ω => M.O ω = o), P_lift ω

end FactoredSpaceModel

namespace FactoredSpaceModel

variable {Obs : Type*} {M : FactoredSpaceModel I Obs}
variable [∀ i, Fintype (M.space.Factor i)] {P : PMF Obs}

/-- Observing any latent distribution is ordinary PMF pushforward; this operation
needs no chosen factorization witness or finite observation type. -/
noncomputable def observe (Q : PMF M.space) : PMF Obs := Q.map M.O

lemma observe_apply (Q : PMF M.space) (o : Obs) :
    M.observe Q o = ∑ ω ∈ Finset.univ.filter (fun ω => M.O ω = o), Q ω := by
  simp only [observe, PMF.map_apply, tsum_fintype, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ω _
  rw [eq_comm (a := o)]

/-- A model represents exactly the pushforwards of its factorizing distributions.
This characterizes existence without selecting a particular lift. -/
lemma isModelOf_iff_exists_observe :
    M.IsModelOf P ↔ ∃ Q : PMF M.space, Factorizes Q ∧ M.observe Q = P := Iff.rfl

/-- A chosen lift pushes forward to the observed distribution. -/
lemma Lift.observe_eq (L : M.Lift P) : M.observe L.P_lift = P := by
  ext o
  exact (M.observe_apply L.P_lift o).trans (L.pushforward o).symm

lemma isModelOf_iff_nonempty_lift (M : FactoredSpaceModel I Obs)
    [∀ i, Fintype (M.space.Factor i)] (P : PMF Obs) :
    M.IsModelOf P ↔ Nonempty (M.Lift P) := by
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨⟨Q, hQ, M.observe_apply Q⟩⟩
  · rintro ⟨L⟩
    exact ⟨L.P_lift, L.factorizes, L.observe_eq⟩

lemma Lift.isModelOf (M : FactoredSpaceModel I Obs) [∀ i, Fintype (M.space.Factor i)]
    {P : PMF Obs} (L : M.Lift P) : M.IsModelOf P :=
  ⟨L.P_lift, L.factorizes, L.observe_eq⟩

/-- Event probabilities agree with probabilities of their observation preimages.
Mathlib's pushforward law applies without a finite observation type. -/
lemma Lift.pr_event (L : M.Lift P) (D : Set Obs) :
    P.toOuterMeasure D = L.P_lift.toOuterMeasure (M.O ⁻¹' D) := by
  exact (congrArg (fun Q : PMF Obs => Q.toOuterMeasure D) L.observe_eq).symm.trans
    (PMF.toOuterMeasure_map_apply M.O L.P_lift D)

/-- Event conditional independence transports across the observation map,
including zero-probability conditioning events. -/
lemma Lift.condIndepEvents_iff (L : M.Lift P)
    (A B C : Set Obs) :
    CondIndepEvents P A B C ↔
      CondIndepEvents L.P_lift (M.O ⁻¹' A) (M.O ⁻¹' B) (M.O ⁻¹' C) := by
  dsimp only [CondIndepEvents]
  rw [L.pr_event (A ∩ C), L.pr_event (B ∩ C), L.pr_event (A ∩ B ∩ C), L.pr_event C]
  rfl

/-- Variable conditional independence transports using a particular lift.
No positivity of the conditioning probabilities is required. -/
lemma Lift.condIndep_iff (L : M.Lift P)
    {α β γ : Type*} (X : Obs → α)
    (Y : Obs → β) (Z : Obs → γ) :
    CondIndep P X Y Z ↔
      CondIndep L.P_lift (X ∘ M.O) (Y ∘ M.O) (Z ∘ M.O) := by
  unfold CondIndep
  apply forall_congr'; intro x
  apply forall_congr'; intro y
  apply forall_congr'; intro z
  exact L.condIndepEvents_iff {ω | X ω = x} {ω | Y ω = y} {ω | Z ω = z}

end FactoredSpaceModel

/-- The marginal on an arbitrary set of coordinates (`def:marginal`). Unlike
`margProd`, this retains dependence between the coordinates for arbitrary `P`. -/
noncomputable def jointMarginal (P : PMF Ω) (J : Finset I) :
    PMF (Ω.restrict J) := P.map (fun ω j => ω j)

lemma jointMarginal_apply (P : PMF Ω) (J : Finset I)
    (x : Ω.restrict J) :
    jointMarginal P J x = ∑ ω ∈ Finset.univ.filter (fun ω => (fun j : ↥J => ω j) = x), P ω := by
  simp only [jointMarginal, PMF.map_apply, tsum_fintype, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ω _
  rw [eq_comm (a := x)]
  by_cases h : (fun j : ↥J => ω ↑j) = x <;> simp only [h, ite_true, ite_false]

omit [Fintype I] in
/-- The pointwise product of distributions on disjoint coordinate sets has
total mass one. Restricting an outcome on `J ∪ K` identifies it with a pair of
outcomes on `J` and `K`, so the sum is the product of the two total masses.
This supplies the normalization proof for `outerProduct`. -/
lemma outerProduct_mass_one {J K : Finset I} (hJK : Disjoint J K)
    (P : PMF (Ω.restrict J)) (Q : PMF (Ω.restrict K)) :
    ∑ x : Ω.restrict (J ∪ K),
      P ((Equiv.piFinsetUnion Ω.Factor hJK).symm x).1 *
        Q ((Equiv.piFinsetUnion Ω.Factor hJK).symm x).2 = 1 := by
  rw [Fintype.sum_equiv (Equiv.piFinsetUnion Ω.Factor hJK).symm _
    (fun p => P p.1 * Q p.2) (fun _ => rfl)]
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
  have hP : ∑ x, P x = 1 := by simpa only [tsum_fintype] using P.tsum_coe
  have hQ : ∑ x, Q x = 1 := by simpa only [tsum_fintype] using Q.tsum_coe
  rw [hP, hQ, one_mul]

/-- The outer product on two disjoint coordinate sets (`def:outer-product`),
with no assumption that the sets cover the whole index type. -/
noncomputable def outerProduct {J K : Finset I} (hJK : Disjoint J K)
    (P : PMF (Ω.restrict J)) (Q : PMF (Ω.restrict K)) :
    PMF (Ω.restrict (J ∪ K)) :=
  PMF.ofFintype
    (fun x => P ((Equiv.piFinsetUnion Ω.Factor hJK).symm x).1 *
      Q ((Equiv.piFinsetUnion Ω.Factor hJK).symm x).2)
    (outerProduct_mass_one hJK P Q)

omit [Fintype I] in
/-- The outer product has precisely the pointwise formula printed in the paper. -/
lemma outerProduct_apply {J K : Finset I} (hJK : Disjoint J K)
    (P : PMF (Ω.restrict J)) (Q : PMF (Ω.restrict K))
    (x : Ω.restrict (J ∪ K)) :
    outerProduct hJK P Q x =
      P (fun j => x ⟨j, Finset.mem_union_left K j.property⟩) *
      Q (fun k => x ⟨k, Finset.mem_union_right J k.property⟩) := by
  let e := Equiv.piFinsetUnion Ω.Factor hJK
  have hL : (e.symm x).1 = fun j : ↥J => x ⟨j, Finset.mem_union_left K j.property⟩ := by
    funext j
    have h := Equiv.piFinsetUnion_left Ω.Factor hJK (f := (e.symm x).1)
      (g := (e.symm x).2) j.property (Finset.mem_union_left K j.property)
    change e (e.symm x) _ = _ at h
    rw [e.apply_symm_apply] at h
    exact h.symm
  have hR : (e.symm x).2 = fun k : ↥K => x ⟨k, Finset.mem_union_right J k.property⟩ := by
    funext k
    have h := Equiv.piFinsetUnion_right Ω.Factor hJK (f := (e.symm x).1)
      (g := (e.symm x).2) k.property (Finset.mem_union_right J k.property)
    change e (e.symm x) _ = _ at h
    rw [e.apply_symm_apply] at h
    exact h.symm
  change (PMF.ofFintype _ _) x = _
  rw [PMF.ofFintype_apply]
  change P ((e.symm x).1) * Q ((e.symm x).2) = _
  rw [hL, hR]

end

section

/-!
# Histories and level sets with arbitrary value types

There are only finitely many sets of factors, even when a variable's value
type is infinite. This suffices for the union-of-event-histories theorem.
-/

open Classical Finset

variable {I : Type*} [Fintype I] {Ω : FactoredSpace I}

/-- A factor belongs to a variable's history precisely when it belongs to
the history of one of its level sets. The value type need not be finite. -/
lemma mem_history_iff_exists_event {α : Type*}
    (X : Ω → α) (C : Set Ω) (i : I) :
    i ∈ ℋ X C ↔ ∃ x, i ∈ ℋₑ {ω | X ω = x} C := by
  let F : Finset (Finset I) :=
    Finset.univ.filter (fun J => ∃ x, J = ℋₑ {ω | X ω = x} C)
  have hxF (x : α) : ℋₑ {ω | X ω = x} C ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl⟩
  have hgen : Generates (F.biUnion id) X C := by
    refine ⟨disintegrates_biUnion id C F ?_, ?_⟩
    · intro J hJ
      obtain ⟨x, rfl⟩ := (Finset.mem_filter.mp hJ).2
      exact (history_generates (fun ω => (decide (X ω = x) : Bool)) C).1
    · intro ω₁ ω₂ h₁ h₂ hagree
      have h := (history_generates (fun ω => (decide (X ω = X ω₂) : Bool)) C).2
        ω₁ ω₂ h₁ h₂ (fun j hj =>
          hagree j (Finset.mem_biUnion.mpr ⟨_, hxF (X ω₂), hj⟩))
      simpa using h
  constructor
  · intro hi
    obtain ⟨J, hJ, hiJ⟩ := Finset.mem_biUnion.mp (history_minimal X C _ hgen hi)
    obtain ⟨x, rfl⟩ := (Finset.mem_filter.mp hJ).2
    exact ⟨x, hiJ⟩
  · rintro ⟨x, hx⟩
    apply history_minimal _ C (ℋ X C) ?_ hx
    exact ⟨(history_generates X C).1, fun ω₁ ω₂ h₁ h₂ hagree =>
      congrArg (fun a => (decide (a = x) : Bool))
        ((history_generates X C).2 ω₁ ω₂ h₁ h₂ hagree)⟩

/-- A variable's history is the union of the histories of its level sets,
including when its value type is infinite. -/
lemma history_union_events_set {α : Type*}
    (X : Ω → α) (C : Set Ω) :
    (ℋ X C : Set I) = ⋃ x, (ℋₑ {ω | X ω = x} C : Set I) := by
  ext i
  simpa only [Finset.mem_coe, Set.mem_iUnion] using mem_history_iff_exists_event X C i

end

section

/-!
# Soundness and Completeness of Structural Independence

Main result (Theorem 5.2): for random variables X, Y, Z on a factored space,
structural independence X ⊥ₛ Y | Z is equivalent to X ⊥ᴾ Y | Z for all P
that factorize over the space.
-/

open Classical Finset BigOperators

set_option maxHeartbeats 200000

variable {I : Type*} [Fintype I]
variable {Ω : FactoredSpace I} [∀ i, Fintype (Ω.Factor i)]

/-- Events `A` and `B` are conditionally independent given `C` under every
distribution that factorizes over the factored space. This is the paper's
universal event independence `A ⊥^⊗ B ∣ C`. -/
def UnivIndepEvents (A B C : Set Ω) : Prop :=
  ∀ P : PMF Ω, Factorizes P → CondIndepEvents P A B C

-- ---------------------------------------------------------------------------
-- § J generates event A given C ↔ set identity (Lemma C.6)
-- ---------------------------------------------------------------------------

/-- Coordinates `J` generate event `A` given `C` when they generate its membership
indicator `1_A`. The indicator is represented by a Boolean: `true` on `A` and
`false` outside it. Thus `J` must disintegrate `C`, and membership in `A` must
depend only on the `J` coordinates within `C`. -/
def GeneratesEvent (J : Finset I) (A C : Set Ω) : Prop :=
  Generates J (fun ω => (decide (ω ∈ A) : Bool)) C

omit [Fintype I] [(i : I) → Fintype (Ω.Factor i)] in
lemma generates_event_iff (J : Finset I) (A C : Set Ω)
    (hJ : Disintegrates J C) :
    GeneratesEvent J A C ↔
    ∀ ω₁ ω₂, ω₁ ∈ C → ω₂ ∈ C → (merge J ω₁ ω₂ ∈ A ↔ ω₁ ∈ A) := by
  unfold GeneratesEvent Generates OnlyDependsOn
  constructor
  · intro ⟨_, hOnly⟩ ω₁ ω₂ h₁ h₂
    have hAgree : ∀ i ∈ J, (merge J ω₁ ω₂) i = ω₁ i := fun i hi => merge_mem J ω₁ ω₂ hi
    have := hOnly (merge J ω₁ ω₂) ω₁ (hJ ω₁ ω₂ h₁ h₂) h₁ hAgree
    rwa [decide_eq_decide] at this
  · intro h
    refine ⟨hJ, fun ω₁ ω₂ h₁ h₂ hAgree => ?_⟩
    have hmerge_eq : merge J ω₁ ω₂ = ω₂ := merge_eq_of_agree hAgree
    have hiff := h ω₁ ω₂ h₁ h₂
    rw [hmerge_eq] at hiff
    rw [decide_eq_decide]; exact hiff.symm

-- ---------------------------------------------------------------------------
-- § Soundness for events (Lemma C.9)
-- ---------------------------------------------------------------------------

-- Key: merge J ω₁ ω₂ = merge (univ\J) ω₂ ω₁
omit [(i : I) → Fintype (Ω.Factor i)] in
private lemma merge_compl_eq (J : Finset I) (ω₁ ω₂ : Ω) :
    merge J ω₁ ω₂ = merge (Finset.univ \ J) ω₂ ω₁ := by
  ext i
  by_cases hi : i ∈ J
  · simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ]
  · simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ]

-- Key: P(merge J ω₁ ω₂) · P(merge (univ\J) ω₁ ω₂) = P(ω₁) · P(ω₂) when P factorizes
omit [(i : I) → Fintype (Ω.Factor i)] in
private lemma factorizes_merge_prod {Pᵢ : ∀ i : I, PMF (Ω.Factor i)} (J : Finset I)
    (ω₁ ω₂ : Ω) :
    (∏ i, Pᵢ i (merge J ω₁ ω₂ i)) * (∏ i, Pᵢ i (merge (Finset.univ \ J) ω₁ ω₂ i)) =
    (∏ i, Pᵢ i (ω₁ i)) * (∏ i, Pᵢ i (ω₂ i)) := by
  have : (∏ i, Pᵢ i (merge J ω₁ ω₂ i)) * (∏ i, Pᵢ i (merge (Finset.univ \ J) ω₁ ω₂ i)) =
      ∏ i, (Pᵢ i (merge J ω₁ ω₂ i) * Pᵢ i (merge (Finset.univ \ J) ω₁ ω₂ i)) :=
    (Finset.prod_mul_distrib).symm
  rw [this]
  have : (∏ i, Pᵢ i (ω₁ i)) * (∏ i, Pᵢ i (ω₂ i)) =
      ∏ i, (Pᵢ i (ω₁ i) * Pᵢ i (ω₂ i)) :=
    (Finset.prod_mul_distrib).symm
  rw [this]
  apply Finset.prod_congr rfl; intro i _
  by_cases hi : i ∈ J
  · simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ]
  · simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ, mul_comm]

/-- Soundness for events: disjoint histories → independence for all factorizing P. -/
lemma soundness_events (A B C : Set Ω)
    (h : ℋₑ A C ∩ ℋₑ B C = ∅) :
    ∀ P : PMF Ω, Factorizes P → CondIndepEvents P A B C := by
  intro P hP
  obtain ⟨Pᵢ, hPᵢ⟩ := (factorizes_iff_hasProductFactors P).mp hP
  set J := ℋₑ A C
  have hJdis := (history_generates (fun ω => (decide (ω ∈ A) : Bool)) C).1
  -- ℋₑ B C ⊆ univ \ J
  have hB_sub : ℋₑ B C ⊆ Finset.univ \ J := fun i hi => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hiA
    have : i ∈ (∅ : Finset I) := h ▸ Finset.mem_inter.mpr ⟨hiA, hi⟩
    simp at this
  -- univ\J disintegrates C: merge (univ\J) ω₁ ω₂ = merge J ω₂ ω₁ ∈ C
  have hJcdis : Disintegrates (Finset.univ \ J) C := fun ω₁ ω₂ h₁ h₂ => by
    rw [merge_compl_eq J ω₂ ω₁ |>.symm]; exact hJdis ω₂ ω₁ h₂ h₁
  -- fiber property of A
  have hA_fib : ∀ ω₁ ω₂ : Ω, ω₁ ∈ C → ω₂ ∈ C → (merge J ω₁ ω₂ ∈ A ↔ ω₁ ∈ A) :=
    (generates_event_iff J A C hJdis).mp (history_generates _ C)
  -- fiber property of B: since ℋₑ B C ⊆ univ\J, univ\J generates B given C
  have hB_fib : ∀ ω₁ ω₂ : Ω, ω₁ ∈ C → ω₂ ∈ C →
      (merge (Finset.univ \ J) ω₁ ω₂ ∈ B ↔ ω₁ ∈ B) := by
    apply (generates_event_iff _ B C hJcdis).mp
    exact ⟨hJcdis, fun ω₁ ω₂ h₁ h₂ hagree =>
      (history_generates (fun ω => (decide (ω ∈ B) : Bool)) C).2 ω₁ ω₂ h₁ h₂
        (fun i hi => hagree i (hB_sub hi))⟩
  simp only [CondIndepEvents, PMF.toOuterMeasure_apply_eq_sum_filter]
  simp_rw [hPᵢ]
  -- Expand products into double sums, then apply bijection
  -- (∑ A∩C, P) * (∑ B∩C, P) = ∑_{(A∩C)×(B∩C)}, P⊗P = ∑_{(A∩B∩C)×C}, P⊗P = (∑ A∩B∩C, P) * (∑ C, P)
  have expand_prod : ∀ (s t : Finset Ω) (f g : Ω → ENNReal),
      (∑ ω ∈ s, f ω) * (∑ ω ∈ t, g ω) = ∑ p ∈ s ×ˢ t, f p.1 * g p.2 := by
    intro s t f g
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_product']
  rw [expand_prod, expand_prod]
  -- Now apply bijection (ω₁, ω₂) ↦ (merge J ω₁ ω₂, merge (univ\J) ω₁ ω₂)
  -- Inverse: (ω₃, ω₄) ↦ (merge J ω₃ ω₄, merge J ω₄ ω₃)
  apply Finset.sum_nbij' (fun p => (merge J p.1 p.2, merge (Finset.univ \ J) p.1 p.2))
                          (fun p => (merge J p.1 p.2, merge J p.2 p.1))
  · -- Forward map lands in (A∩B∩C) × C
    intro ⟨ω₁, ω₂⟩ hmem
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
               Set.mem_inter_iff] at hmem ⊢
    obtain ⟨⟨hω₁A, hω₁C⟩, ⟨hω₂B, hω₂C⟩⟩ := hmem
    exact ⟨⟨⟨(hA_fib ω₁ ω₂ hω₁C hω₂C).mpr hω₁A,
              merge_compl_eq J ω₁ ω₂ ▸ (hB_fib ω₂ ω₁ hω₂C hω₁C).mpr hω₂B⟩,
             hJdis ω₁ ω₂ hω₁C hω₂C⟩,
           hJcdis ω₁ ω₂ hω₁C hω₂C⟩
  · -- Inverse map lands in (A∩C) × (B∩C)
    intro ⟨ω₃, ω₄⟩ hmem
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
               Set.mem_inter_iff] at hmem ⊢
    obtain ⟨⟨⟨hω₃A, hω₃B⟩, hω₃C⟩, hω₄C⟩ := hmem
    exact ⟨⟨(hA_fib ω₃ ω₄ hω₃C hω₄C).mpr hω₃A, hJdis ω₃ ω₄ hω₃C hω₄C⟩,
           ⟨merge_compl_eq J ω₄ ω₃ ▸ (hB_fib ω₃ ω₄ hω₃C hω₄C).mpr hω₃B,
            hJdis ω₄ ω₃ hω₄C hω₃C⟩⟩
  · -- left_inv: forward ∘ inverse = id
    intro ⟨ω₃, ω₄⟩ _
    simp only [Prod.mk.injEq]
    constructor <;> { ext i; by_cases hi : i ∈ J <;> simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ] }
  · -- right_inv: inverse ∘ forward = id
    intro ⟨ω₁, ω₂⟩ _
    simp only [Prod.mk.injEq]
    constructor <;> { ext i; by_cases hi : i ∈ J <;> simp [merge, hi, Finset.mem_sdiff, Finset.mem_univ] }
  · -- Summand preserved: ∏ f (merge J ω₁ ω₂) · ∏ f (merge (univ\J) ω₁ ω₂) = ∏ f ω₁ · ∏ f ω₂
    intro ⟨ω₁, ω₂⟩ _
    exact (factorizes_merge_prod J ω₁ ω₂).symm

-- ---------------------------------------------------------------------------
-- § Cohistory (Definition C.11)
-- ---------------------------------------------------------------------------


-- ---------------------------------------------------------------------------
-- § Notation for the completeness-for-events section (`sec:completeevents`)
-- ---------------------------------------------------------------------------

/-- `𝒟_CΩ` (`sec:completeevents`): distributions that factorize over the space and
    assign positive probability to `C`. -/
def FactPos (P : PMF Ω) (C : Set Ω) : Prop :=
  Factorizes P ∧ 0 < P.toOuterMeasure C

/-- `𝒟_{C,i}Ω` (`sec:completeevents`): pairs `(P, Q)` in `𝒟_CΩ` whose marginals agree
    on every factor `j ≠ i` (they can differ only in factor `i`). -/
def FactPosPair (P Q : PMF Ω) (C : Set Ω) (i : I) : Prop :=
  FactPos P C ∧ FactPos Q C ∧ ∀ j ≠ i, marginal P j = marginal Q j

/-- Factor `i` is **`(P,Q)`-irrelevant** to `A` given `C` (`sec:completeevents`): the pointwise
    notion `P(A ∣ C) = Q(A ∣ C)` written division-free as a cross-multiplication. This is the
    per-pair version of the global condition baked into `cohistory`. -/
def PQIrrelevant {Ω : Type*} (p q : PMF Ω) (A C : Set Ω) : Prop :=
  let P := p.toOuterMeasure
  let Q := q.toOuterMeasure
  P (A ∩ C) * Q C = Q (A ∩ C) * P C

/-- Factor `i` is **`(P,Q)`-relevant** to `A` given `C`: the negation of `(P,Q)`-irrelevance. -/
def PQRelevant {Ω : Type*} [Fintype Ω] (P Q : PMF Ω) (A C : Set Ω) : Prop :=
  ¬ PQIrrelevant P Q A C

/-- The cohistory consists of factors whose variation preserves the conditional
probability of `A`, whenever `C` has positive probability in both distributions. -/
noncomputable def cohistory (A C : Set Ω) : Finset I :=
  univ.filter (fun i => ∀ P Q : PMF Ω,
    FactPosPair P Q C i → PQIrrelevant P Q A C)

/-- Factor `i` is **(globally) relevant** to `A` given `C` (`sec:completeevents`): it is not in the
    cohistory, i.e. there is some pair `(P,Q) ∈ 𝒟_{C,i}Ω` for which `i` is `(P,Q)`-relevant. -/
def Relevant (A C : Set Ω) (i : I) : Prop :=
  i ∉ cohistory A C

/-- The "all factorizing `P`" version of conditional independence of an **event** `B` and a
    **random variable** `Y` given `C` (paper `B ⊥* Y ∣ C`): `B ⊥ᴾ {Y = y} ∣ C` for all `y`
    and all factorizing `P`. -/
def UnivIndepEventVar {δ : Type*} (B : Set Ω) (Y : Ω → δ)
    (C : Set Ω) : Prop :=
  ∀ P : PMF Ω, Factorizes P →
    ∀ y, CondIndepEvents P B {ω | Y ω = y} C

/-- The "all factorizing `P`" version of conditional independence of two **random variables**
    `X`, `Y` given `C` (paper `X ⊥* Y ∣ C`). -/
def UnivIndepVars {δ ε : Type*} (X : Ω → δ) (Y : Ω → ε)
    (C : Set Ω) : Prop :=
  ∀ P : PMF Ω, Factorizes P → CondIndepGivenEvent P X Y C

/-- Conditional independence of an event `B` and a random variable `Y` given `C` under a single
    `P` (paper `B ⊥ᴾ Y ∣ C`): `B ⊥ᴾ {Y = y} ∣ C` for all values `y`. -/
def CondIndepEventVar {Ω : Type*} [Fintype Ω] {δ : Type*} (P : PMF Ω) (B : Set Ω)
    (Y : Ω → δ) (C : Set Ω) : Prop :=
  ∀ y, CondIndepEvents P B {ω | Y ω = y} C

-- ---------------------------------------------------------------------------
-- § Completeness: two key lemmas (Lemmas C.12, C.13, C.19)
-- ---------------------------------------------------------------------------

-- ---------------------------------------------------------------------------
-- § Internal lemmas of `sec:completeevents`
-- ---------------------------------------------------------------------------

/-- Build a factorizing PMF from a family of marginals. -/
noncomputable def mkProdPMF (m : ∀ i : I, PMF (Ω.Factor i)) : PMF Ω :=
  PMF.ofFintype (fun ω => ∏ i, m i (ω i)) (by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun i _ => by
      have := (m i).tsum_coe; rw [tsum_fintype] at this; exact this))

private lemma mkProdPMF_apply (m : ∀ i : I, PMF (Ω.Factor i)) (ω : Ω) :
    mkProdPMF m ω = ∏ i, m i (ω i) := by
  simp [mkProdPMF, PMF.ofFintype_apply]

private lemma mkProdPMF_factorizes (m : ∀ i : I, PMF (Ω.Factor i)) : Factorizes (mkProdPMF m) :=
  (factorizes_iff_hasProductFactors _).mpr ⟨m, fun ω => mkProdPMF_apply m ω⟩

/-- Product PMF over an arbitrary finite index type, used to build the halves `P_J`
and `P_{J^c}` of a factorizing `P`. -/
noncomputable def prodPMF {κ : Type*} [Fintype κ] {W : κ → Type*} [∀ k, Fintype (W k)]
    (m : ∀ k, PMF (W k)) : PMF ((k : κ) → W k) :=
  PMF.ofFintype (fun w => ∏ k, m k (w k)) (by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun k _ => by
      have := (m k).tsum_coe; rwa [tsum_fintype] at this))

private lemma prodPMF_apply {κ : Type*} [Fintype κ] {W : κ → Type*} [∀ k, Fintype (W k)]
    (m : ∀ k, PMF (W k)) (w : (k : κ) → W k) : prodPMF m w = ∏ k, m k (w k) := by
  simp [prodPMF, PMF.ofFintype_apply]

/-- **Contraction for conditional independence of events.**  If `A ⊥ B ∣ C ∩ D` and
    `A ⊥ D ∣ C`, then `A ⊥ (B ∩ D) ∣ C`.  This is the event-level form of the contraction
    axiom of `tab:semigraphoid`; the proof is the usual chain of conditional probabilities,
    written division-free (multiply through by `P(D ∩ C)`, and treat `P(D ∩ C) = 0`
    separately). -/
lemma cond_indep_events_contraction {Ω : Type*} [Fintype Ω] (P : PMF Ω) (A B C D : Set Ω)
    (h1 : CondIndepEvents P A B (C ∩ D)) (h2 : CondIndepEvents P A D C) :
    CondIndepEvents P A (B ∩ D) C := by
  dsimp only [CondIndepEvents] at h1 h2 ⊢
  let μ := P.toOuterMeasure
  have e1 : A ∩ (C ∩ D) = A ∩ D ∩ C := by ext ω; simp only [Set.mem_inter_iff]; tauto
  have e2 : B ∩ (C ∩ D) = B ∩ D ∩ C := by ext ω; simp only [Set.mem_inter_iff]; tauto
  have e3 : A ∩ B ∩ (C ∩ D) = A ∩ (B ∩ D) ∩ C := by ext ω; simp only [Set.mem_inter_iff]; tauto
  have e4 : C ∩ D = D ∩ C := Set.inter_comm C D
  rw [e1, e2, e3, e4] at h1
  by_cases hd : μ (D ∩ C) = 0
  · have hb : μ (B ∩ D ∩ C) = 0 :=
      le_antisymm (hd ▸ P.toOuterMeasure.mono (fun ω hω => ⟨hω.1.2, hω.2⟩)) (zero_le)
    have hc : μ (A ∩ (B ∩ D) ∩ C) = 0 :=
      le_antisymm (hd ▸ P.toOuterMeasure.mono (fun ω hω => ⟨hω.1.2.2, hω.2⟩)) (zero_le)
    rw [hb, hc, mul_zero, zero_mul]
  · refine (ENNReal.mul_left_inj hd (PMF.toOuterMeasure_apply_ne_top P (D ∩ C))).mp ?_
    calc μ (A ∩ C) * μ (B ∩ D ∩ C) * μ (D ∩ C)
        = μ (A ∩ C) * μ (D ∩ C) * μ (B ∩ D ∩ C) := by ac_rfl
      _ = μ (A ∩ D ∩ C) * μ C * μ (B ∩ D ∩ C) := by rw [h2]
      _ = (μ (A ∩ D ∩ C) * μ (B ∩ D ∩ C)) * μ C := by ac_rfl
      _ = (μ (A ∩ (B ∩ D) ∩ C) * μ (D ∩ C)) * μ C := by rw [h1]
      _ = μ (A ∩ (B ∩ D) ∩ C) * μ C * μ (D ∩ C) := by ac_rfl

/-- **Mutual exclusion principle** (`lemma:exclusion_principle`). For a *fixed* pair
    `(P, Q) ∈ 𝒟_{C,i}Ω` with `A ⊥* B ∣ C`, the factor `i` cannot be `(P,Q)`-relevant to
    both `A` given `C` and `B` given `C`. Equivalently, `i` is `(P,Q)`-irrelevant to `A` given
    `C` or `(P,Q)`-irrelevant to `B` given `C`. Distinct from `cohistory_covers_index`, which is
    the *global* per-index statement. -/
lemma exclusion_principle (A B C : Set Ω)
    (hAB : UnivIndepEvents A B C) (i : I) (P Q : PMF Ω)
    (hPQ : FactPosPair P Q C i) :
    PQIrrelevant P Q A C ∨ PQIrrelevant P Q B C := by
  let μ := P.toOuterMeasure
  let ν := Q.toOuterMeasure
  obtain ⟨hP, hQ, hagree⟩ := hPQ
  have hP_indep : μ (A ∩ C) * μ (B ∩ C) = μ (A ∩ B ∩ C) * μ C :=
    hAB P hP.1
  have hQ_indep : ν (A ∩ C) * ν (B ∩ C) = ν (A ∩ B ∩ C) * ν C :=
    hAB Q hQ.1
  -- `R = ⊗_j (marginal P j + marginal Q j)/2`: factorizes, and equals `(P+Q)/2` pointwise
  -- because `P, Q` share all marginals except factor `i`.
  let mR : ∀ j : I, PMF (Ω.Factor j) := fun j =>
    PMF.ofFintype (fun x => (marginal P j x + marginal Q j x) / 2) (by
      have hP := (marginal P j).tsum_coe; rw [tsum_fintype] at hP
      have hQ := (marginal Q j).tsum_coe; rw [tsum_fintype] at hQ
      rw [show ∑ x : Ω.Factor j, ((marginal P j) x + (marginal Q j) x) / 2 = 1 from by
        simp_rw [ENNReal.div_eq_inv_mul]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hP, hQ,
          show (1:ENNReal) + 1 = 2 from by norm_num,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]])
  let R := mkProdPMF mR
  have hR_fac : Factorizes R := mkProdPMF_factorizes mR
  have hR_eq : ∀ ω, R ω = (P ω + Q ω) / 2 := by
    intro ω
    simp only [R, mkProdPMF_apply, mR, PMF.ofFintype_apply]
    rw [hP.1 ω, hQ.1 ω]
    have hj_agree : ∀ j : I, j ≠ i →
        marginal P j (ω j) = marginal Q j (ω j) :=
      fun j hji => congrFun (congrArg DFunLike.coe (hagree j hji)) (ω j)
    -- Split off factor `i` from all three products; the `j ≠ i` factors agree.
    rw [← Finset.mul_prod_erase Finset.univ (fun j => marginal P j (ω j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => marginal Q j (ω j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ
          (fun j => (marginal P j (ω j) + marginal Q j (ω j)) / 2) (Finset.mem_univ i)]
    have hfg : ∏ j ∈ Finset.univ.erase i, (marginal P j (ω j) + marginal Q j (ω j)) / 2
        = ∏ j ∈ Finset.univ.erase i, marginal P j (ω j) := by
      apply Finset.prod_congr rfl; intro j hj
      rw [hj_agree j (Finset.mem_erase.mp hj).1, ← two_mul, mul_comm,
        ENNReal.mul_div_cancel_right (by norm_num : (2:ENNReal) ≠ 0) (by norm_num)]
    have hgf : ∏ j ∈ Finset.univ.erase i, marginal Q j (ω j)
        = ∏ j ∈ Finset.univ.erase i, marginal P j (ω j) := by
      apply Finset.prod_congr rfl; intro j hj
      exact (hj_agree j (Finset.mem_erase.mp hj).1).symm
    rw [hfg, hgf]
    simp only [ENNReal.div_eq_inv_mul, mul_add, add_mul]
    ac_rfl
  have hR_pr : ∀ S, R.toOuterMeasure S = (P.toOuterMeasure S + Q.toOuterMeasure S) / 2 := by
    intro S; simp only [PMF.toOuterMeasure_apply_eq_sum_filter]
    simp_rw [hR_eq, ENNReal.div_eq_inv_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hR_indep : R.toOuterMeasure (A ∩ C) * R.toOuterMeasure (B ∩ C) = R.toOuterMeasure (A ∩ B ∩ C) * R.toOuterMeasure C :=
    hAB R hR_fac
  rw [hR_pr (A ∩ C), hR_pr (B ∩ C), hR_pr (A ∩ B ∩ C), hR_pr C] at hR_indep
  -- All event probabilities are finite.
  have hPac : μ (A ∩ C) ≠ ⊤ := P.toOuterMeasure_apply_ne_top _
  have hQac : ν (A ∩ C) ≠ ⊤ := Q.toOuterMeasure_apply_ne_top _
  have hPbc : μ (B ∩ C) ≠ ⊤ := P.toOuterMeasure_apply_ne_top _
  have hQbc : ν (B ∩ C) ≠ ⊤ := Q.toOuterMeasure_apply_ne_top _
  have hPabc : μ (A ∩ B ∩ C) ≠ ⊤ := P.toOuterMeasure_apply_ne_top _
  have hQabc : ν (A ∩ B ∩ C) ≠ ⊤ := Q.toOuterMeasure_apply_ne_top _
  have hPc : μ C ≠ ⊤ := P.toOuterMeasure_apply_ne_top _
  have hQc : ν C ≠ ⊤ := Q.toOuterMeasure_apply_ne_top _
  have e1 : (μ (A ∩ C)).toReal * (μ (B ∩ C)).toReal
      = (μ (A ∩ B ∩ C)).toReal * (μ C).toReal := by
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul, hP_indep]
  have e2 : (ν (A ∩ C)).toReal * (ν (B ∩ C)).toReal
      = (ν (A ∩ B ∩ C)).toReal * (ν C).toReal := by
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul, hQ_indep]
  have e3 := congrArg ENNReal.toReal hR_indep
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat] at e3
  rw [ENNReal.toReal_add hPac hQac, ENNReal.toReal_add hPbc hQbc,
    ENNReal.toReal_add hPabc hQabc, ENNReal.toReal_add hPc hQc] at e3
  -- Clear the `/2`s.
  have hr3 : ((μ (A ∩ C)).toReal + (ν (A ∩ C)).toReal)
        * ((μ (B ∩ C)).toReal + (ν (B ∩ C)).toReal)
      = ((μ (A ∩ B ∩ C)).toReal + (ν (A ∩ B ∩ C)).toReal)
        * ((μ C).toReal + (ν C).toReal) := by
    linear_combination 4 * e3
  -- The crux: relevance to `A` and relevance to `B` cannot both hold.
  have keyprod : ((μ (A ∩ C)).toReal * (ν C).toReal
        - (ν (A ∩ C)).toReal * (μ C).toReal)
      * ((μ (B ∩ C)).toReal * (ν C).toReal
        - (ν (B ∩ C)).toReal * (μ C).toReal) = 0 := by
    linear_combination ((μ C).toReal * (ν C).toReal + (ν C).toReal ^ 2) * e1
      + ((μ C).toReal * (ν C).toReal + (μ C).toReal ^ 2) * e2
      - ((μ C).toReal * (ν C).toReal) * hr3
  rcases mul_eq_zero.mp keyprod with h | h
  · left
    dsimp only [PQIrrelevant]
    rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hPac hQc),
        ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hQac hPc)]
    apply congrArg ENNReal.ofReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
    linarith [h]
  · right
    dsimp only [PQIrrelevant]
    rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hPbc hQc),
        ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hQbc hPc)]
    apply congrArg ENNReal.ofReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
    linarith [h]

/-- `lemma:C_positivity_preserved` (~1280). For `P, P' ∈ 𝒟_CΩ` and `λ ∈ [0,1]`, the factorwise
    convex combination `Pᵏ_j = (1-λ)·P_j + λ·P'_j` and its product `Pᵏ = ⊗_j Pᵏ_j` again lie in
    `𝒟_CΩ`. We encode the interpolated distribution abstractly: `Pᵏ` is *any* factorizing
    distribution whose `j`-th marginal is the stated convex combination of `marginal P j` and
    `marginal P' j`. -/
lemma C_positivity_preserved (C : Set Ω) (P P' Plam : PMF Ω)
    (hP : FactPos P C) (hP' : FactPos P' C) (lam : ENNReal) (hlam : lam ≤ 1)
    (hfac : Factorizes Plam)
    (hmarg : ∀ j x, marginal Plam j x = (1 - lam) * marginal P j x + lam * marginal P' j x) :
    FactPos Plam C := by
  unfold FactPos
  refine ⟨hfac, ?_⟩
  simp only [FactPos, PMF.toOuterMeasure_apply_eq_sum_filter] at hP hP'
  rcases eq_or_lt_of_le hlam with rfl | hlam'
  · -- lam = 1: Plam ω = P' ω for all ω, so Plam.toOuterMeasure C = P'.toOuterMeasure C > 0
    simp only [PMF.toOuterMeasure_apply_eq_sum_filter] at *
    obtain ⟨ω, hωC, hP'ω⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hP'.2)
    have heq : Plam ω = P' ω := by
      rw [hfac, hP'.1]
      apply Finset.prod_congr rfl; intro i _; simp [hmarg]
    calc 0 < P' ω := hP'ω.bot_lt
      _ = Plam ω := heq.symm
      _ ≤ ∑ ω ∈ Finset.univ.filter (· ∈ C), Plam ω :=
          Finset.single_le_sum (fun a _ => by exact bot_le) hωC
  · -- lam < 1: (1 - lam) > 0; for ω ∈ supp P ∩ C, marginal Plam i (ω i) ≥ (1-lam)*marginal P i (ω i) > 0
    simp only [PMF.toOuterMeasure_apply_eq_sum_filter] at *
    obtain ⟨ω, hωC, hPω⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hP.2)
    -- Plam ω > 0: each factor marginal Plam i (ω i) ≥ (1-lam)*marginal P i (ω i) > 0
    have hPlamω : Plam ω ≠ 0 := by
      rw [hfac]
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      rw [hmarg]
      -- (1-lam)*marginal P i (ω i) + lam*marginal P' i (ω i) ≠ 0
      -- since (1-lam) > 0 and marginal P i (ω i) > 0
      have hPi : marginal P i (ω i) ≠ 0 := by
        intro h0
        apply hPω; rw [hP.1]
        exact Finset.prod_eq_zero (Finset.mem_univ i) h0
      intro hsum
      have hterm0 : (1 - lam) * marginal P i (ω i) = 0 := (add_eq_zero.mp hsum).1
      simp only [mul_eq_zero] at hterm0
      rcases hterm0 with h | h
      · have h1 : 1 ≤ lam := by rwa [tsub_eq_zero_iff_le] at h
        exact absurd h1 (not_le.mpr hlam')
      · exact hPi h
    calc 0 < Plam ω := hPlamω.bot_lt
      _ ≤ ∑ ω ∈ Finset.univ.filter (· ∈ C), Plam ω :=
          Finset.single_le_sum (fun a _ => by exact bot_le) hωC

/-- A distribution **splits over `J`** with halves `P_J` and `P_{J^c}` if it is their outer
    product: `P(ω) = P_J(ω_J) · P_{J^c}(ω_{J^c})`. Faithful encoding of the paper's
    `P = P_J ⊗ P_{J^c}` that does *not* require full factorization over all of `I`. -/
def SplitsOver (J : Finset I) (P : PMF Ω)
    (PJ : PMF (Ω.restrict J)) (PJc : PMF (Ω.restrict (Finset.univ \ J))) : Prop :=
  ∀ ω, P ω = PJ (projectCoords J ω) * PJc (projectCoords (Finset.univ \ J) ω)

/-- A distribution that factorizes over all of `I` splits over every `J ⊆ I`:
    `P = P_J ⊗ P_{J^c}` with both halves again products of the factors. -/
noncomputable def margProd (P : PMF Ω) (J : Finset I) :
    PMF (Ω.restrict J) := prodPMF (fun j : ↥J => marginal P ↑j)

lemma splitsOver_margProd (J : Finset I) (P : PMF Ω) (hP : Factorizes P) :
    SplitsOver J P (margProd P J) (margProd P (Finset.univ \ J)) := by
  intro ω
  rw [hP ω, margProd, margProd, prodPMF_apply, prodPMF_apply]
  show (∏ i : I, marginal P i (ω i))
      = (∏ j : ↥J, marginal P ↑j (ω j)) * ∏ j : ↥(Finset.univ \ J), marginal P ↑j (ω j)
  rw [Finset.prod_coe_sort J (fun i => marginal P i (ω i)),
      Finset.prod_coe_sort (Finset.univ \ J) (fun i => marginal P i (ω i)), mul_comm,
      Finset.prod_sdiff (Finset.subset_univ J)]

lemma margProd_congr {P Q : PMF Ω} {J : Finset I}
    (h : ∀ j ∈ J, marginal P j = marginal Q j) : margProd P J = margProd Q J := by
  ext x
  simp only [margProd, prodPMF_apply]
  exact Finset.prod_congr rfl (fun j _ => by rw [h ↑j j.2])

lemma factorizes_splitsOver (J : Finset I) (P : PMF Ω) (hP : Factorizes P) :
    ∃ (PJ : PMF (Ω.restrict J)) (PJc : PMF (Ω.restrict (Finset.univ \ J))),
      SplitsOver J P PJ PJc :=
  ⟨_, _, splitsOver_margProd J P hP⟩

private lemma mkProdPMF_marginal (m : ∀ i : I, PMF (Ω.Factor i)) (i₀ : I) :
    marginal (mkProdPMF m) i₀ = m i₀ := by
  ext x
  simp only [marginal, PMF.ofFintype_apply]
  simp_rw [mkProdPMF_apply m]
  let f : (i : I) → Ω.Factor i → ENNReal :=
    fun i y => if h : i = i₀ then (if h ▸ y = x then m i₀ (h ▸ y) else 0) else m i y
  have hf : ∀ ω : Ω, (if ω i₀ = x then ∏ i, m i (ω i) else 0) = ∏ i, f i (ω i) := by
    intro ω; simp only [f]; split_ifs with h
    · apply Finset.prod_congr rfl; intro i _
      by_cases hi : i = i₀
      · subst hi; simp [h]
      · simp [dif_neg hi]
    · symm; apply Finset.prod_eq_zero (Finset.mem_univ i₀); simp [h]
  simp_rw [hf, ← Fintype.prod_sum]
  have norm0 : ∑ y : Ω.Factor i₀, f i₀ y = m i₀ x := by
    simp only [f, dif_pos rfl]; exact Finset.sum_ite_eq' Finset.univ x (m i₀) |>.trans (by simp)
  have norm_ne : ∀ i, i ≠ i₀ → ∑ y : Ω.Factor i, f i y = 1 := by
    intro i hi; simp only [f, dif_neg hi]
    have := (m i).tsum_coe; rwa [tsum_fintype] at this
  rw [Finset.prod_eq_single i₀ (fun i _ hi => by rw [norm_ne i hi]) (by simp)]
  exact norm0

/-- `lemma:support_statements` part 1 (~1359). Support monotonicity: if `supp P ⊆ supp Q` and
    `P(C) > 0`, then `Q(C) > 0`. `P, Q` need not factorize. -/
lemma support_statements_mono (C : Set Ω) (P Q : PMF Ω)
    (hsupp : ∀ ω, P ω ≠ 0 → Q ω ≠ 0) (hPC : 0 < P.toOuterMeasure C) :
    0 < Q.toOuterMeasure C := by
  simp only [PMF.toOuterMeasure_apply_eq_sum_filter] at *
  obtain ⟨ω, hω, hP⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hPC)
  exact lt_of_lt_of_le ((hsupp ω hP).bot_lt)
    (Finset.single_le_sum (fun a _ => by exact bot_le) hω)

omit [(i : I) → Fintype (Ω.Factor i)] in
/-- `lemma:support_statements` part 2 (~1359). Cartesian-support identity: if `P` splits over `J`
    with halves `P_J, P_{J^c}`, then `supp P = supp P_J × supp P_{J^c}`, i.e. `ω ∈ supp P` iff its
    two projections lie in the supports of the respective halves. -/
lemma support_statements_prod (J : Finset I) (P : PMF Ω)
    (PJ : PMF (Ω.restrict J)) (PJc : PMF (Ω.restrict (Finset.univ \ J)))
    (hsplit : SplitsOver J P PJ PJc) :
    ∀ ω, P ω ≠ 0 ↔ PJ (projectCoords J ω) ≠ 0 ∧ PJc (projectCoords (Finset.univ \ J) ω) ≠ 0 := by
  intro ω; rw [hsplit ω]; exact mul_ne_zero_iff

/-- `lemma:support_statements` part 3 (~1359). Marginal-domination transfer: if `P` and `Q` split
    over `J` and `supp P_J ⊆ supp Q_J`, with `P(C) > 0`, then `Q(C) > 0`.

    NOTE (faithful narrowing): the printed statement allows a general `Q = Q_J ⊗ Q_{J^c}`, but the
    paper's own proof (and every use site) silently shares the `J^c`-half between `P` and `Q`; a
    truly disjoint `Q_{J^c}` would break the conclusion. We therefore require a common `Pc`, which
    matches the paper's proof and intended lemma. -/
lemma support_statements_split (J : Finset I) (C : Set Ω)
    (PJ QJ : PMF (Ω.restrict J)) (Pc : PMF (Ω.restrict (Finset.univ \ J)))
    (P Q : PMF Ω)
    (hP : SplitsOver J P PJ Pc) (hQ : SplitsOver J Q QJ Pc)
    (hsupp : ∀ x, PJ x ≠ 0 → QJ x ≠ 0) (hPC : 0 < P.toOuterMeasure C) :
    0 < Q.toOuterMeasure C := by
  apply support_statements_mono C P Q _ hPC
  intro ω hω; rw [hP ω] at hω; rw [hQ ω]
  have := (mul_ne_zero_iff.mp hω)
  exact mul_ne_zero (hsupp _ this.1) this.2

-- Step 1: cross-mult assuming m₂'s cohistory factors have full support
private lemma prog_irr_step_pos (A C : Set Ω)
    (m₁ m₂ : ∀ i : I, PMF (Ω.Factor i))
    (hm12 : ∀ j, j ∉ cohistory A C → m₁ j = m₂ j)
    (hpos : ∀ i ∈ cohistory A C, ∀ x, m₂ i x ≠ 0)
    (h1C : 0 < (mkProdPMF m₁).toOuterMeasure C) :
    (mkProdPMF m₁).toOuterMeasure (A ∩ C) * (mkProdPMF m₂).toOuterMeasure C =
    (mkProdPMF m₂).toOuterMeasure (A ∩ C) * (mkProdPMF m₁).toOuterMeasure C := by
  suffices h : ∀ F : Finset I, F ⊆ cohistory A C →
      let R := mkProdPMF (fun i => if i ∈ F then m₂ i else m₁ i)
      (mkProdPMF m₁).toOuterMeasure (A ∩ C) * R.toOuterMeasure C = R.toOuterMeasure (A ∩ C) * (mkProdPMF m₁).toOuterMeasure C
      ∧ 0 < R.toOuterMeasure C by
    have hcohistory := h (cohistory A C) Finset.Subset.rfl
    simp only at hcohistory
    have hReq : (fun i => if i ∈ cohistory A C then m₂ i else m₁ i) = m₂ := by
      funext i; split_ifs with hi
      · rfl
      · exact hm12 i hi
    simp only [hReq] at hcohistory
    exact hcohistory.1
  intro F
  induction F using Finset.induction with
  | empty =>
    intro _
    have hReq0 : (fun i => if i ∈ (∅ : Finset I) then m₂ i else m₁ i) = m₁ := by
      funext i; simp
    simp only [hReq0]
    exact ⟨trivial, h1C⟩
  | @insert i F' hi_nF' ih =>
    intro hF
    have hF' : F' ⊆ cohistory A C := (Finset.subset_insert i F').trans hF
    have hi_coh : i ∈ cohistory A C := hF (Finset.mem_insert_self i F')
    have ⟨ih_eq, ih_pos⟩ := ih hF'
    let RF' := mkProdPMF (fun j => if j ∈ F' then m₂ j else m₁ j)
    let RFi := mkProdPMF (fun j => if j ∈ insert i F' then m₂ j else m₁ j)
    have hdiff : ∀ j ≠ i, marginal RF' j = marginal RFi j := by
      intro j hji
      simp only [RF', RFi, mkProdPMF_marginal, Finset.mem_insert, hji, false_or]
    have hRFi_pos : 0 < RFi.toOuterMeasure C := by
      apply support_statements_mono C RF' RFi _ ih_pos
      intro ω hω
      simp only [RF', RFi, mkProdPMF_apply] at *
      rw [Finset.prod_ne_zero_iff] at *
      intro j _
      by_cases hji : j = i
      · rw [hji]; simp [Finset.mem_insert]; exact hpos i hi_coh _
      · have hj := hω j (Finset.mem_univ _)
        simp only [Finset.mem_insert, hji, false_or] at hj ⊢
        exact hj
    have hcoh_step : RF'.toOuterMeasure (A ∩ C) * RFi.toOuterMeasure C = RFi.toOuterMeasure (A ∩ C) * RF'.toOuterMeasure C := by
      simp only [cohistory, Finset.mem_filter, Finset.mem_univ, true_and] at hi_coh
      simpa [PQIrrelevant, PMF.toOuterMeasure_apply_eq_sum_filter, RF', RFi] using hi_coh RF' RFi
        ⟨⟨mkProdPMF_factorizes _, ih_pos⟩, ⟨mkProdPMF_factorizes _, hRFi_pos⟩, hdiff⟩
    have hRF'_ne_top := RF'.toOuterMeasure_apply_ne_top C
    let μ := (mkProdPMF m₁).toOuterMeasure
    let ν := RFi.toOuterMeasure
    let ν' := RF'.toOuterMeasure
    constructor
    · have h_cancel : (μ (A ∩ C) * ν C) * ν' C =
          (ν (A ∩ C) * μ C) * ν' C := by
        calc (μ (A ∩ C) * ν C) * ν' C
            = (μ (A ∩ C) * ν' C) * ν C := by ac_rfl
          _ = (ν' (A ∩ C) * μ C) * ν C := by rw [ih_eq]
          _ = ν' (A ∩ C) * ν C * μ C := by ac_rfl
          _ = ν (A ∩ C) * ν' C * μ C := by rw [hcoh_step]
          _ = (ν (A ∩ C) * μ C) * ν' C := by ac_rfl
      exact (ENNReal.mul_left_inj (ne_of_gt ih_pos) hRF'_ne_top).mp h_cancel
    · exact hRFi_pos

-- Full prog_irr_step: relay via strictly positive Q'
private lemma prog_irr_step (A C : Set Ω)
    (m₁ m₂ : ∀ i : I, PMF (Ω.Factor i))
    (hm12 : ∀ j, j ∉ cohistory A C → m₁ j = m₂ j)
    (h1C : 0 < (mkProdPMF m₁).toOuterMeasure C) (h2C : 0 < (mkProdPMF m₂).toOuterMeasure C) :
    (mkProdPMF m₁).toOuterMeasure (A ∩ C) * (mkProdPMF m₂).toOuterMeasure C =
    (mkProdPMF m₂).toOuterMeasure (A ∩ C) * (mkProdPMF m₁).toOuterMeasure C := by
  -- From h1C, the product space is nonempty
  have hne_space : ∀ i, Nonempty (Ω.Factor i) := by
    simp only [PMF.toOuterMeasure_apply_eq_sum_filter] at h1C
    obtain ⟨ω, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt h1C)
    exact fun i => ⟨ω i⟩
  -- Relay via strictly positive m' (uniform on cohistory, = m₁ elsewhere)
  have : ∀ i, Nonempty (Ω.Factor i) := hne_space
  let m' : ∀ i : I, PMF (Ω.Factor i) := fun i =>
    if i ∈ cohistory A C then uniformPMF (Ω.Factor i) else m₁ i
  have hm'_pos : ∀ i ∈ cohistory A C, ∀ x, m' i x ≠ 0 := by
    intro i hi x; simp only [m', hi, if_pos]
    rw [uniformPMF_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (Fintype.card (Ω.Factor i)))
  have hm1m' : ∀ j, j ∉ cohistory A C → m₁ j = m' j := by
    intro j hj; simp [m', hj]
  have hm2m' : ∀ j, j ∉ cohistory A C → m₂ j = m' j := by
    intro j hj; simp [m', hj]; exact (hm12 j hj).symm
  have hm'C : 0 < (mkProdPMF m').toOuterMeasure C := by
    apply support_statements_mono C (mkProdPMF m₁) (mkProdPMF m') _ h1C
    intro ω hω
    simp only [mkProdPMF_apply] at hω ⊢
    rw [Finset.prod_ne_zero_iff] at hω ⊢
    intro i _
    by_cases hi : i ∈ cohistory A C
    · exact hm'_pos i hi _
    · simpa [m', hi] using hω i (Finset.mem_univ _)
  have h1 := prog_irr_step_pos A C m₁ m' hm1m' hm'_pos h1C
  have h2 := prog_irr_step_pos A C m₂ m' hm2m' hm'_pos h2C
  let μ₁ := (mkProdPMF m₁).toOuterMeasure
  let μ₂ := (mkProdPMF m₂).toOuterMeasure
  let ν := (mkProdPMF m').toOuterMeasure
  have hchain : (μ₁ (A ∩ C) * μ₂ C) * ν C =
      (μ₂ (A ∩ C) * μ₁ C) * ν C := by
    calc (μ₁ (A ∩ C) * μ₂ C) * ν C
        = μ₁ (A ∩ C) * ν C * μ₂ C := by ac_rfl
      _ = ν (A ∩ C) * μ₁ C * μ₂ C := by rw [h1]
      _ = ν (A ∩ C) * μ₂ C * μ₁ C := by ac_rfl
      _ = μ₂ (A ∩ C) * ν C * μ₁ C := by rw [h2]
      _ = (μ₂ (A ∩ C) * μ₁ C) * ν C := by ac_rfl
  have hm'C_ne_top := (mkProdPMF m').toOuterMeasure_apply_ne_top C
  exact (ENNReal.mul_left_inj (ne_of_gt hm'C) hm'C_ne_top).mp hchain

/-- `lemma:progressive_application_irrelevance` (~1395). For `P, Q ∈ 𝒟_CΩ` agreeing on the
    marginals of every factor that is relevant to `A` given `C`, we have `P(A ∣ C) = Q(A ∣ C)`
    (division-free: cross-multiplication). -/
lemma progressive_application_irrelevance (A C : Set Ω)
    (P Q : PMF Ω) (hP : FactPos P C) (hQ : FactPos Q C)
    (hagree : ∀ j, Relevant A C j → marginal P j = marginal Q j) :
    P.toOuterMeasure (A ∩ C) * Q.toOuterMeasure C = Q.toOuterMeasure (A ∩ C) * P.toOuterMeasure C := by
  -- Replace P and Q by their mkProdPMF versions (same probabilities)
  have hPeq : ∀ S, P.toOuterMeasure S = (mkProdPMF (marginal P)).toOuterMeasure S := by
    intro S
    simp only [PMF.toOuterMeasure_apply_eq_sum_filter]
    simp [mkProdPMF_apply, ← factorizes_eq_product P ((factorizes_iff_hasProductFactors P).mp hP.1)]
  have hQeq : ∀ S, Q.toOuterMeasure S = (mkProdPMF (marginal Q)).toOuterMeasure S := by
    intro S
    simp only [PMF.toOuterMeasure_apply_eq_sum_filter]
    simp [mkProdPMF_apply, ← factorizes_eq_product Q ((factorizes_iff_hasProductFactors Q).mp hQ.1)]
  rw [hPeq (A ∩ C), hPeq C, hQeq (A ∩ C), hQeq C]
  apply prog_irr_step A C (marginal P) (marginal Q)
  · intro j hj; exact hagree j hj
  · rw [← hPeq C]; exact hP.2
  · rw [← hQeq C]; exact hQ.2

-- ---------------------------------------------------------------------------
-- § Interpolation between factorizing distributions, and polynomiality
--   (`lemma:obtain_polynomial`, ~1125)
-- ---------------------------------------------------------------------------

/-- The interpolated marginals `(1-λ)·m_i + λ·m'_i`, for `λ ∈ [0,1]`. -/
noncomputable def interpMarg (m m' : ∀ i : I, PMF (Ω.Factor i)) (lam : ENNReal) (hlam : lam ≤ 1)
    (i : I) : PMF (Ω.Factor i) :=
  PMF.ofFintype (fun y => (1 - lam) * m i y + lam * m' i y) (by
    have h1 : ∑ y, m i y = 1 := by have := (m i).tsum_coe; rwa [tsum_fintype] at this
    have h2 : ∑ y, m' i y = 1 := by have := (m' i).tsum_coe; rwa [tsum_fintype] at this
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2, mul_one, mul_one,
      tsub_add_cancel_of_le hlam])

/-- The interpolated product distribution `R^λ = ⨂_i ((1-λ)·m_i + λ·m'_i)`. -/
noncomputable def interpPMF (m m' : ∀ i : I, PMF (Ω.Factor i)) (lam : ENNReal) (hlam : lam ≤ 1) :
    PMF Ω := mkProdPMF (interpMarg m m' lam hlam)

lemma interpPMF_factorizes (m m' : ∀ i : I, PMF (Ω.Factor i)) (lam : ENNReal) (hlam : lam ≤ 1) :
    Factorizes (interpPMF m m' lam hlam) := mkProdPMF_factorizes _

lemma interpPMF_marginal (m m' : ∀ i : I, PMF (Ω.Factor i)) (lam : ENNReal) (hlam : lam ≤ 1) (i : I)
    (y : Ω.Factor i) :
    marginal (interpPMF m m' lam hlam) i y = (1 - lam) * m i y + lam * m' i y := by
  rw [interpPMF, mkProdPMF_marginal, interpMarg, PMF.ofFintype_apply]

open Polynomial in
/-- `R^λ(S)`, viewed as a real polynomial in `λ` (`lemma:obtain_polynomial`). -/
noncomputable def interpPoly (m m' : ∀ i : I, PMF (Ω.Factor i)) (S : Set Ω) :
    Polynomial ℝ :=
  ∑ ω ∈ Finset.univ.filter (· ∈ S),
    ∏ i : I, ((1 - Polynomial.X) * Polynomial.C ((m i (ω i)).toReal)
      + Polynomial.X * Polynomial.C ((m' i (ω i)).toReal))

/-- The degree bound in `lemma:obtain_polynomial`: there is at most one power
of the interpolation parameter from each factor. -/
lemma interpPoly_natDegree_le (m m' : ∀ i : I, PMF (Ω.Factor i)) (S : Set Ω) :
    (interpPoly m m' S).natDegree ≤ Fintype.card I := by
  unfold interpPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro ω _
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : I, 1 := by
      apply Finset.sum_le_sum
      intro i _
      apply Polynomial.natDegree_add_le_of_degree_le
      · refine Polynomial.natDegree_mul_le.trans ?_
        simpa using Polynomial.natDegree_sub_le (1 : Polynomial ℝ) Polynomial.X
      · simpa using Polynomial.natDegree_mul_le (p := Polynomial.X)
          (q := Polynomial.C ((m' i (ω i)).toReal))
    _ = Fintype.card I := by simp

lemma interpPoly_eval (m m' : ∀ i : I, PMF (Ω.Factor i)) (S : Set Ω)
    (t : ℝ) (ht0 : 0 ≤ t) (hlam1 : ENNReal.ofReal t ≤ 1) :
    (interpPoly m m' S).eval t
      = ((interpPMF m m' (ENNReal.ofReal t) hlam1).toOuterMeasure S).toReal := by
  have hlamR : (ENNReal.ofReal t).toReal = t := ENNReal.toReal_ofReal ht0
  have hsubR : (1 - ENNReal.ofReal t).toReal = 1 - t := by
    rw [ENNReal.toReal_sub_of_le hlam1 ENNReal.one_ne_top, hlamR, ENNReal.toReal_one]
  have hpt : ∀ ω : Ω,
      (interpPMF m m' (ENNReal.ofReal t) hlam1 ω).toReal
        = ∏ i : I, ((1 - t) * (m i (ω i)).toReal + t * (m' i (ω i)).toReal) := by
    intro ω
    rw [interpPMF, mkProdPMF_apply, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [interpMarg, PMF.ofFintype_apply,
      ENNReal.toReal_add
        (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, hsubR, hlamR]
  simp only [interpPoly, PMF.toOuterMeasure_apply_eq_sum_filter, Polynomial.eval_finsetSum]
  rw [ENNReal.toReal_sum (fun ω _ => PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [hpt ω]
  simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]

lemma toOuterMeasure_mkProdPMF_marginal (P : PMF Ω) (hP : Factorizes P)
    (S : Set Ω) : (mkProdPMF (marginal P)).toOuterMeasure S = P.toOuterMeasure S := by
  simp only [PMF.toOuterMeasure_apply_eq_sum_filter]
  exact Finset.sum_congr rfl (fun ω _ => by rw [mkProdPMF_apply, ← hP])

lemma interpPMF_congr_lam (m m' : ∀ i : I, PMF (Ω.Factor i)) {lam lam' : ENNReal}
    (h : lam ≤ 1) (h' : lam' ≤ 1) (heq : lam = lam') :
    interpPMF m m' lam h = interpPMF m m' lam' h' := by subst heq; rfl

lemma interpPMF_zero (m m' : ∀ i : I, PMF (Ω.Factor i)) (h : (0 : ENNReal) ≤ 1) :
    interpPMF m m' 0 h = mkProdPMF m := by
  ext ω
  rw [interpPMF, mkProdPMF_apply, mkProdPMF_apply]
  exact Finset.prod_congr rfl (fun i _ => by simp [interpMarg, PMF.ofFintype_apply])

lemma interpPMF_one (m m' : ∀ i : I, PMF (Ω.Factor i)) (h : (1 : ENNReal) ≤ 1) :
    interpPMF m m' 1 h = mkProdPMF m' := by
  ext ω
  rw [interpPMF, mkProdPMF_apply, mkProdPMF_apply]
  exact Finset.prod_congr rfl (fun i _ => by simp [interpMarg, PMF.ofFintype_apply])

/-- The cross-multiplied "irrelevance defect" `P(A∩C)Q(C) − Q(A∩C)P(C)` along the interpolation,
    as a real polynomial in `λ`. -/
noncomputable def crossPoly (m m' n n' : ∀ i : I, PMF (Ω.Factor i)) (A C : Set Ω) :
    Polynomial ℝ :=
  interpPoly m m' (A ∩ C) * interpPoly n n' C - interpPoly n n' (A ∩ C) * interpPoly m m' C

private lemma toReal_mul_eq_iff {a b c d : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (hd : d ≠ ⊤) : a.toReal * b.toReal = c.toReal * d.toReal ↔ a * b = c * d := by
  rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top ha hb) (ENNReal.mul_ne_top hc hd)

/-- `crossPoly` vanishes at `λ = t` exactly when the interpolated pair is irrelevant. -/
lemma crossPoly_eval_eq_zero_iff (m m' n n' : ∀ i : I, PMF (Ω.Factor i)) (A C : Set Ω)
    (t : ℝ) (ht0 : 0 ≤ t) (hlam1 : ENNReal.ofReal t ≤ 1) :
    (crossPoly m m' n n' A C).eval t = 0 ↔
      PQIrrelevant (interpPMF m m' (ENNReal.ofReal t) hlam1)
        (interpPMF n n' (ENNReal.ofReal t) hlam1) A C := by
  rw [crossPoly, PQIrrelevant]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul,
    interpPoly_eval m m' _ t ht0 hlam1, interpPoly_eval n n' _ t ht0 hlam1]
  rw [sub_eq_zero]
  apply toReal_mul_eq_iff <;> apply PMF.toOuterMeasure_apply_ne_top

/-- The conditional-independence defect `P(A∩C)P(B∩C) − P(A∩B∩C)P(C)` along the interpolation,
    as a real polynomial in `λ` (`lemma:obtain_polynomial`, ~1125). -/
noncomputable def indepPoly (m m' : ∀ i : I, PMF (Ω.Factor i)) (A B C : Set Ω) :
    Polynomial ℝ :=
  interpPoly m m' (A ∩ C) * interpPoly m m' (B ∩ C)
    - interpPoly m m' (A ∩ B ∩ C) * interpPoly m m' C

lemma indepPoly_eval_eq_zero_iff (m m' : ∀ i : I, PMF (Ω.Factor i)) (A B C : Set Ω)
    (t : ℝ) (ht0 : 0 ≤ t) (hlam1 : ENNReal.ofReal t ≤ 1) :
    (indepPoly m m' A B C).eval t = 0 ↔
      CondIndepEvents (interpPMF m m' (ENNReal.ofReal t) hlam1) A B C := by
  rw [indepPoly]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, interpPoly_eval m m' _ t ht0 hlam1]
  rw [sub_eq_zero]
  apply toReal_mul_eq_iff <;> apply PMF.toOuterMeasure_apply_ne_top

/-- Unfolded characterization of the cohistory. -/
lemma mem_cohistory_iff (A C : Set Ω) (i : I) :
    i ∈ cohistory A C ↔ ∀ P Q : PMF Ω, Factorizes P → Factorizes Q →
      (∀ j ≠ i, marginal P j = marginal Q j) → 0 < P.toOuterMeasure C → 0 < Q.toOuterMeasure C →
      PQIrrelevant P Q A C := by
  simp only [cohistory, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h P Q hP hQ hagree hPC hQC
    exact h P Q ⟨⟨hP, hPC⟩, ⟨hQ, hQC⟩, hagree⟩
  · intro h P Q ⟨⟨hP, hPC⟩, ⟨hQ, hQC⟩, hagree⟩
    exact h P Q hP hQ hagree hPC hQC

private lemma interp_marginal_agree (m m' n n' : ∀ i : I, PMF (Ω.Factor i)) (lam : ENNReal)
    (hlam : lam ≤ 1) (j : I) (h1 : m j = n j) (h2 : m' j = n' j) :
    marginal (interpPMF m m' lam hlam) j = marginal (interpPMF n n' lam hlam) j := by
  ext y; rw [interpPMF_marginal, interpPMF_marginal, h1, h2]

private lemma interp_factPos (C : Set Ω) (P P' : PMF Ω)
    (hP : FactPos P C) (hP' : FactPos P' C) (lam : ENNReal) (hlam : lam ≤ 1) :
    FactPos (interpPMF (marginal P) (marginal P') lam hlam) C :=
  C_positivity_preserved C P P' _ hP hP' lam hlam (interpPMF_factorizes _ _ _ _)
    (fun j x => interpPMF_marginal _ _ _ _ j x)

/-- Per-index global irrelevance (pointwise form of paper Lemma `completeness_cohistory`):
    if `A ⊥* B | C`, every factor `i` is globally irrelevant to `A` given `C` or to `B` given `C`.
    NOTE: this is the *global* per-index statement, not the paper's mutual-exclusion principle
    (`lemma:exclusion_principle`), which concerns relevance for a single fixed pair `(P, Q)`. -/
lemma cohistory_covers_index (A B C : Set Ω)
    (hAB : UnivIndepEvents A B C) (i : I) :
    i ∈ cohistory A C ∨ i ∈ cohistory B C := by
  by_cases hA : i ∈ cohistory A C
  · exact Or.inl hA
  refine Or.inr ?_
  -- A witness pair `(P, Q)` for which `i` is relevant to `A` given `C`.
  rw [mem_cohistory_iff] at hA
  push Not at hA
  obtain ⟨P, Q, hPf, hQf, hagree, hPC, hQC, hArel⟩ := hA
  rw [mem_cohistory_iff]
  intro P' Q' hP'f hQ'f hagree' hP'C hQ'C
  -- Interpolate `P → P'` and `Q → Q'` and read off the two defect polynomials.
  set gA := crossPoly (marginal P) (marginal P') (marginal Q) (marginal Q') A C with hgA
  set gB := crossPoly (marginal P) (marginal P') (marginal Q) (marginal Q') B C with hgB
  have hle : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ENNReal.ofReal t ≤ 1 :=
    fun t ht => by simpa using ENNReal.ofReal_le_ofReal ht.2
  -- At `λ = 0` the interpolation is `(P, Q)`, where `i` is relevant to `A`.
  have hzero : ∀ (D : Set Ω) (h0 : ENNReal.ofReal (0 : ℝ) ≤ 1),
      PQIrrelevant (interpPMF (marginal P) (marginal P') (ENNReal.ofReal (0 : ℝ)) h0)
        (interpPMF (marginal Q) (marginal Q') (ENNReal.ofReal (0 : ℝ)) h0) D C
        ↔ PQIrrelevant P Q D C := by
    intro D h0
    have hz : ENNReal.ofReal (0 : ℝ) = 0 := by simp
    have e1 : interpPMF (marginal P) (marginal P') (ENNReal.ofReal (0 : ℝ)) h0
        = mkProdPMF (marginal P) :=
      (interpPMF_congr_lam _ _ h0 zero_le_one hz).trans (interpPMF_zero _ _ zero_le_one)
    have e2 : interpPMF (marginal Q) (marginal Q') (ENNReal.ofReal (0 : ℝ)) h0
        = mkProdPMF (marginal Q) :=
      (interpPMF_congr_lam _ _ h0 zero_le_one hz).trans (interpPMF_zero _ _ zero_le_one)
    rw [PQIrrelevant, PQIrrelevant, e1, e2, toOuterMeasure_mkProdPMF_marginal P hPf,
      toOuterMeasure_mkProdPMF_marginal P hPf, toOuterMeasure_mkProdPMF_marginal Q hQf, toOuterMeasure_mkProdPMF_marginal Q hQf]
  have hgA0 : Polynomial.eval 0 gA ≠ 0 := by
    rw [hgA]
    intro hc
    rw [crossPoly_eval_eq_zero_iff _ _ _ _ A C 0 le_rfl (hle 0 (by norm_num))] at hc
    exact hArel ((hzero A (hle 0 (by norm_num))).mp hc)
  have hgAne : gA ≠ 0 := fun h => hgA0 (by rw [h]; simp)
  -- `gB` vanishes on the (infinite) set of `λ ∈ [0,1]` that are not roots of `gA`.
  have hTinf : (Set.Icc (0 : ℝ) 1 \ {x | gA.IsRoot x}).Infinite :=
    (Set.Icc_infinite (by norm_num)).sdiff (Polynomial.finite_setOfPred_isRoot hgAne)
  have hroot : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ {x | gA.IsRoot x}, gB.IsRoot t := by
    rintro t ⟨htI, htR⟩
    have hlam1 := hle t htI
    have hPl : FactPos (interpPMF (marginal P) (marginal P') (ENNReal.ofReal t) hlam1) C :=
      interp_factPos C P P' ⟨hPf, hPC⟩ ⟨hP'f, hP'C⟩ _ hlam1
    have hQl : FactPos (interpPMF (marginal Q) (marginal Q') (ENNReal.ofReal t) hlam1) C :=
      interp_factPos C Q Q' ⟨hQf, hQC⟩ ⟨hQ'f, hQ'C⟩ _ hlam1
    have hmarg : ∀ j ≠ i,
        marginal (interpPMF (marginal P) (marginal P') (ENNReal.ofReal t) hlam1) j
          = marginal (interpPMF (marginal Q) (marginal Q') (ENNReal.ofReal t) hlam1) j :=
      fun j hj => interp_marginal_agree _ _ _ _ _ hlam1 j (hagree j hj) (hagree' j hj)
    rcases exclusion_principle A B C hAB i _ _ ⟨hPl, hQl, hmarg⟩ with h | h
    · exact absurd ((crossPoly_eval_eq_zero_iff _ _ _ _ A C t htI.1 hlam1).mpr h) htR
    · exact (crossPoly_eval_eq_zero_iff _ _ _ _ B C t htI.1 hlam1).mpr h
  have hgBzero : gB = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot gB (hTinf.mono hroot)
  -- Evaluate at `λ = 1`, which is the pair `(P', Q')`.
  have h1 := (crossPoly_eval_eq_zero_iff (marginal P) (marginal P') (marginal Q) (marginal Q')
    B C 1 zero_le_one (hle 1 (by norm_num))).mp (by rw [← hgB, hgBzero]; simp)
  have ho : ENNReal.ofReal (1 : ℝ) = 1 := by simp
  have e1 : interpPMF (marginal P) (marginal P') (ENNReal.ofReal (1 : ℝ))
      (hle 1 (by norm_num)) = mkProdPMF (marginal P') :=
    (interpPMF_congr_lam _ _ (hle 1 (by norm_num)) le_rfl ho).trans (interpPMF_one _ _ le_rfl)
  have e2 : interpPMF (marginal Q) (marginal Q') (ENNReal.ofReal (1 : ℝ))
      (hle 1 (by norm_num)) = mkProdPMF (marginal Q') :=
    (interpPMF_congr_lam _ _ (hle 1 (by norm_num)) le_rfl ho).trans (interpPMF_one _ _ le_rfl)
  rw [PQIrrelevant, e1, e2, toOuterMeasure_mkProdPMF_marginal P' hP'f, toOuterMeasure_mkProdPMF_marginal P' hP'f,
    toOuterMeasure_mkProdPMF_marginal Q' hQ'f, toOuterMeasure_mkProdPMF_marginal Q' hQ'f] at h1
  exact h1

/-- Cohistory union covers everything: if A ⊥* B | C, then
    every factor is irrelevant to A or to B. -/
lemma cohistory_union_full (A B C : Set Ω)
    (h : UnivIndepEvents A B C) :
    cohistory A C ∪ cohistory B C = Finset.univ := by
  ext i
  simp [Finset.mem_union, Finset.mem_univ, iff_true]
  exact cohistory_covers_index A B C h i

/-- `lemma:decomposition_graphoid_rule` (~1437). Decomposition of mixed independence:
    `B ⊥ᴾ (Y, Z) ∣ C` implies `B ⊥ᴾ Y ∣ C`. -/
lemma decomposition_graphoid_rule {Ω : Type*} [Fintype Ω] {δ ε : Type*}
    (P : PMF Ω) (B C : Set Ω)
    (Y : Ω → δ) (Z : Ω → ε)
    (h : CondIndepEventVar P B (fun ω => (Y ω, Z ω)) C) :
    CondIndepEventVar P B Y C := by
  intro y
  simp only [CondIndepEventVar, CondIndepEvents, PMF.toOuterMeasure_apply_eq_sum_filter, Set.mem_inter_iff, Set.mem_ofPred_eq] at *
  -- Partition {Y=y}∩C and B∩{Y=y}∩C by fiber over Z
  let Zimg := (Finset.univ : Finset Ω).image Z
  -- sum_{Y=y, C} = sum_z sum_{Z=z, Y=y, C}
  have hpart1 : ∑ ω ∈ Finset.univ.filter (fun ω => Y ω = y ∧ ω ∈ C), P ω =
      ∑ z ∈ Zimg, ∑ ω ∈ Finset.univ.filter (fun ω => Z ω = z ∧ Y ω = y ∧ ω ∈ C), P ω := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Z) (f := fun ω => P ω)
          (t := Zimg) (s := Finset.univ.filter (fun ω => Y ω = y ∧ ω ∈ C))]
    · apply Finset.sum_congr rfl; intro z _; apply Finset.sum_congr _ (fun _ _ => rfl); ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and];
      tauto
    · intro ω _; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  -- sum_{B, Y=y, C} = sum_z sum_{B, Z=z, Y=y, C}
  have hpart2 : ∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ B ∧ Y ω = y ∧ ω ∈ C), P ω =
      ∑ z ∈ Zimg, ∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ B ∧ Z ω = z ∧ Y ω = y ∧ ω ∈ C), P ω := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Z) (f := fun ω => P ω)
          (t := Zimg) (s := Finset.univ.filter (fun ω => ω ∈ B ∧ Y ω = y ∧ ω ∈ C))]
    · apply Finset.sum_congr rfl; intro z _; apply Finset.sum_congr _ (fun _ _ => rfl); ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and];
      tauto
    · intro ω _; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  -- From h, for each z: (∑_BC) * (∑_{Z=z,Y=y,C}) = (∑_{B,Z=z,Y=y,C}) * (∑_C)
  have hfib : ∀ z ∈ Zimg,
      (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ B ∧ ω ∈ C), P ω) *
      (∑ ω ∈ Finset.univ.filter (fun ω => Z ω = z ∧ Y ω = y ∧ ω ∈ C), P ω) =
      (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ B ∧ Z ω = z ∧ Y ω = y ∧ ω ∈ C), P ω) *
      (∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ C), P ω) := by
    intro z _
    have hz := h (y, z)
    simp only [Prod.mk.injEq] at hz
    convert hz using 2 <;>
    { apply Finset.sum_congr _ (fun _ _ => rfl); ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto }
  rw [show ∑ x ∈ Finset.univ.filter (fun x => (x ∈ B ∧ Y x = y) ∧ x ∈ C), P x =
      ∑ x ∈ Finset.univ.filter (fun x => x ∈ B ∧ Y x = y ∧ x ∈ C), P x by
    apply Finset.sum_congr _ (fun _ _ => rfl); ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto]
  rw [hpart1, hpart2, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro z _
  by_cases hzZ : z ∈ Zimg
  · exact hfib z hzZ
  · -- z ∉ Zimg means no ω has Z ω = z, so both fiber sums are 0
    have hnoZ : ∀ ω : Ω, Z ω ≠ z := by
      intro ω heq; exact hzZ (heq ▸ Finset.mem_image_of_mem Z (Finset.mem_univ ω))
    have h1 : ∑ ω ∈ Finset.univ.filter (fun ω => Z ω = z ∧ Y ω = y ∧ ω ∈ C), P ω = 0 := by
      apply Finset.sum_eq_zero; intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      exact absurd hω.1 (hnoZ ω)
    have h2 : ∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ B ∧ Z ω = z ∧ Y ω = y ∧ ω ∈ C), P ω = 0 := by
      apply Finset.sum_eq_zero; intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      exact absurd hω.2.1 (hnoZ ω)
    simp [h1, h2]

/-- `cor:decomposition` (~1445). For `J' ⊆ J ⊆ I`, the independence `B ⊥ᴾ U_J ∣ C` implies
    `B ⊥ᴾ U_{J'} ∣ C`. -/
lemma decomposition_proj (P : PMF Ω) (B C : Set Ω)
    (J' J : Finset I) (hJ : J' ⊆ J)
    (h : CondIndepEventVar P B (projectCoords J) C) :
    CondIndepEventVar P B (projectCoords J') C := by
  -- Apply decomposition_graphoid_rule with Z = projectCoords (J \ J')
  apply decomposition_graphoid_rule P B C (projectCoords J') (projectCoords (J \ J'))
  -- Need: B ⊥ᴾ (projectCoords J', projectCoords (J\J')) ∣ C
  -- The key: {ω | (projectCoords J' ω, projectCoords (J\J') ω) = (α, β)} = {ω | projectCoords J ω = merge_proj α β}
  -- where merge_proj reconstructs the J-projection from the J' and J\J' parts.
  intro ⟨α, β⟩
  -- {ω | (projectCoords J' ω, projectCoords (J\J') ω) = (α, β)}
  --   = {ω | projectCoords J ω = (fun j : ↥J => if h : j.1 ∈ J' then α ⟨j.1, h⟩ else β ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, h⟩⟩)}
  have hset : {ω : Ω | (projectCoords J' ω, projectCoords (J \ J') ω) = (α, β)} =
      {ω : Ω | projectCoords J ω =
        fun j : ↥J => if h : (j : I) ∈ J' then α ⟨j, h⟩
                      else β ⟨j, Finset.mem_sdiff.mpr ⟨j.2, h⟩⟩} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Prod.mk.injEq, projectCoords, funext_iff, Subtype.forall]
    constructor
    · intro ⟨h1, h2⟩ i hiJ
      by_cases hiJ' : i ∈ J'
      · simp [hiJ', h1 i hiJ']
      · simp [hiJ', h2 i (Finset.mem_sdiff.mpr ⟨hiJ, hiJ'⟩)]
    · intro hproj
      constructor
      · intro i hiJ'; have hiJ_mem := hJ hiJ'
        have := hproj i hiJ_mem; simp [hiJ'] at this; exact this
      · intro i hiJd
        have hiJ_mem := (Finset.mem_sdiff.mp hiJd).1
        have hiJ'_not := (Finset.mem_sdiff.mp hiJd).2
        have := hproj i hiJ_mem; simp [hiJ'_not] at this; exact this
  rw [hset]; exact h _

/-- `lemma:cartesian_product_distribution` (~1464). If `P` splits over `J` with halves
    `P_J, P_{J^c}`, then for `A_J ⊆ Ω_J` and `A_{J^c} ⊆ Ω_{J^c}`,
    `P(A_J × A_{J^c}) = P_J(A_J) · P_{J^c}(A_{J^c})`. The product event `A_J × A_{J^c}` is the set
    of `ω` whose `J`-projection lies in `A_J` and whose `J^c`-projection lies in `A_{J^c}`. -/
lemma cartesian_product_distribution (J : Finset I) (P : PMF Ω)
    (PJ : PMF (Ω.restrict J)) (PJc : PMF (Ω.restrict (Finset.univ \ J)))
    (hsplit : SplitsOver J P PJ PJc)
    (AJ : Set (Ω.restrict J)) (AJc : Set (Ω.restrict (Finset.univ \ J))) :
    P.toOuterMeasure {ω : Ω | projectCoords J ω ∈ AJ ∧ projectCoords (Finset.univ \ J) ω ∈ AJc}
      = (∑ x ∈ Finset.univ.filter (· ∈ AJ), PJ x)
        * (∑ x ∈ Finset.univ.filter (· ∈ AJc), PJc x) := by
  simp only [PMF.toOuterMeasure_apply_eq_sum_filter, SplitsOver] at *
  simp_rw [hsplit]
  -- Rewrite RHS as a product sum over AJ ×ˢ AJc
  rw [show (∑ x ∈ Finset.univ.filter (· ∈ AJ), PJ x) * ∑ x ∈ Finset.univ.filter (· ∈ AJc), PJc x =
      ∑ p ∈ Finset.univ.filter (· ∈ AJ) ×ˢ Finset.univ.filter (· ∈ AJc), PJ p.1 * PJc p.2 by
    rw [Finset.sum_product]; simp_rw [← Finset.mul_sum]; rw [Finset.sum_mul]]
  -- Use bijection ω ↦ (projectCoords J ω, projectCoords (univ\J) ω) from domain to AJ ×ˢ AJc
  let inv := fun (p : (Ω.restrict J) × (Ω.restrict (Finset.univ \ J))) =>
      (fun i : I => if h : i ∈ J then p.1 ⟨i, h⟩ else
        p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩)
  apply Finset.sum_nbij'
    (fun ω => (projectCoords J ω, projectCoords (Finset.univ \ J) ω)) inv
  · -- Forward membership
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hω
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hω
  · -- Inverse membership
    intro ⟨a, b⟩ hab
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · show projectCoords J (inv (a, b)) ∈ AJ
      have : projectCoords J (inv (a, b)) = a := by
        funext j; simp only [inv, projectCoords, dif_pos j.2]
      rw [this]; exact hab.1
    · show projectCoords (Finset.univ \ J) (inv (a, b)) ∈ AJc
      have : projectCoords (Finset.univ \ J) (inv (a, b)) = b := by
        funext j; simp only [inv, projectCoords, dif_neg (Finset.mem_sdiff.mp j.2).2]
      rw [this]; exact hab.2
  · -- Left inverse: inv (projectCoords J ω, projectCoords (univ\J) ω) = ω
    intro ω _
    simp only [inv, projectCoords]
    funext i
    by_cases hi : i ∈ J
    · simp [dif_pos hi]
    · simp [dif_neg hi]
  · -- Right inverse: (projectCoords J (inv p), projectCoords (univ\J) (inv p)) = p
    intro ⟨a, b⟩ _
    have hfwd1 : projectCoords J (inv (a, b)) = a := by
      funext j; simp only [inv, projectCoords, dif_pos j.2]
    have hfwd2 : projectCoords (Finset.univ \ J) (inv (a, b)) = b := by
      funext j; simp only [inv, projectCoords, dif_neg (Finset.mem_sdiff.mp j.2).2]
    simp [hfwd1, hfwd2]
  · -- Summand preserved
    intro ω _
    rfl

/-- The event `D^α = {ω ∈ D : U_J ω = α}` (paper eq. `eq:D_alpha`, ~1477). -/
def eventAt (J : Finset I) (D : Set Ω) (α : Ω.restrict J) :
    Set Ω :=
  {ω ∈ D | projectCoords J ω = α}

/-- `lemma:preparation_independence_cohistory` (~1486). Let `P` factorize over `Ω`, `J ⊆ I`,
    `α ∈ Ω_J`, `D ⊆ Ω`, and let `δ_α` be the Dirac distribution at `α` on `Ω_J`. With `P_J, P_{J^c}`
    the marginal halves of `P`, and `D^α_{J^c}` the `J^c`-projection of `D^α`:
    1. `P(D^α) = P_J(α) · P_{J^c}(D^α_{J^c})`.
    2. `(δ_α ⊗ P_{J^c})(D) = P_{J^c}(D^α_{J^c})`.
    Both halves and `δ_α ⊗ P_{J^c}` are supplied as hypotheses (`SplitsOver`-style) so the
    statement avoids constructing product PMFs. -/
lemma preparation_independence_cohistory (J : Finset I) (P : PMF Ω)
    (_hP : Factorizes P) (α : Ω.restrict J) (D : Set Ω)
    (PJ : PMF (Ω.restrict J)) (PJc : PMF (Ω.restrict (Finset.univ \ J)))
    (hsplit : SplitsOver J P PJ PJc)
    (δP : PMF Ω)
    (hδ : ∀ ω, δP ω = (if projectCoords J ω = α then 1 else 0) * PJc (fun j => ω j)) :
    P.toOuterMeasure (eventAt J D α)
        = PJ α * (∑ y ∈ Finset.univ.filter
            (fun y => ∃ ω ∈ eventAt J D α, projectCoords (Finset.univ \ J) ω = y), PJc y)
      ∧ δP.toOuterMeasure D
        = (∑ y ∈ Finset.univ.filter
            (fun y => ∃ ω ∈ eventAt J D α, projectCoords (Finset.univ \ J) ω = y), PJc y) := by
  -- The map ω ↦ projectCoords (univ\J) ω is a bijection on eventAt J D α:
  -- all ω in eventAt have projectCoords J ω = α, so ω is determined by its J^c projection.
  let ev : Finset Ω := Finset.univ.filter (fun ω => ω ∈ eventAt J D α)
  let yFiber : Finset (Ω.restrict (Finset.univ \ J)) :=
    Finset.univ.filter (fun y => ∃ ω ∈ eventAt J D α, projectCoords (Finset.univ \ J) ω = y)
  -- Inverse of projectCoords (univ\J) on eventAt: reconstruct ω from α and y
  let inv_fn : (Ω.restrict (Finset.univ \ J)) → Ω := fun y =>
    fun i => if h : i ∈ J then α ⟨i, h⟩
             else y ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
  -- Bijection: ∑_ω∈ev, PJc (projectCoords (univ\J) ω) = ∑_y∈yFiber, PJc y
  have hcore : ∑ ω ∈ ev, PJc (projectCoords (Finset.univ \ J) ω) = ∑ y ∈ yFiber, PJc y := by
    apply Finset.sum_nbij' (fun ω => projectCoords (Finset.univ \ J) ω) inv_fn
    · -- Forward: ev → yFiber
      intro ω hω
      simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      simp only [yFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ω, hω, rfl⟩
    · -- Backward: yFiber → ev
      intro y hy
      simp only [yFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨ω₀, hω₀, hproj⟩ := hy
      simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and]
      -- Show inv_fn y ∈ eventAt J D α
      rw [show inv_fn y = ω₀ from by
        rw [← hproj]
        funext i
        by_cases hi : i ∈ J
        · simp only [inv_fn, dif_pos hi]
          simp only [eventAt] at hω₀
          exact (congrFun hω₀.2 ⟨i, hi⟩).symm
        · simp [inv_fn, dif_neg hi, projectCoords]]
      exact hω₀
    · -- Left inverse: inv_fn (projectCoords (univ\J) ω) = ω for ω ∈ ev
      intro ω hω
      simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      funext i
      by_cases hi : i ∈ J
      · simp only [inv_fn, dif_pos hi]
        simp only [eventAt] at hω
        exact (congrFun hω.2 ⟨i, hi⟩).symm
      · simp [inv_fn, dif_neg hi, projectCoords]
    · -- Right inverse: projectCoords (univ\J) (inv_fn y) = y for y ∈ yFiber
      intro y _
      funext ⟨i, hi⟩
      simp [inv_fn, projectCoords, (Finset.mem_sdiff.mp hi).2]
    · -- Summand preserved
      intros; rfl
  -- Part 1: P.toOuterMeasure (eventAt J D α) = PJ α * ∑_y∈yFiber, PJc y
  refine ⟨?_, ?_⟩
  · simp only [PMF.toOuterMeasure_apply_eq_sum_filter]
    conv_lhs =>
      rw [show Finset.univ.filter (· ∈ eventAt J D α) = ev from rfl]
    -- Replace P ω by PJ α * PJc (projectCoords (univ\J) ω) using hsplit and that ev elements have projectCoords J ω = α
    conv_lhs =>
      arg 2; ext ω
      rw [hsplit ω]
    -- Now goal: ∑ ω ∈ ev, PJ (projectCoords J ω) * PJc (projectCoords (univ\J) ω) = PJ α * ...
    have heqsum : ∑ ω ∈ ev, PJ (projectCoords J ω) * PJc (projectCoords (Finset.univ \ J) ω) =
        PJ α * ∑ ω ∈ ev, PJc (projectCoords (Finset.univ \ J) ω) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ω hω
      simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rw [hω.2]
    rw [heqsum, hcore]
  · -- Part 2: δP.toOuterMeasure D = ∑_y∈yFiber, PJc y
    simp only [PMF.toOuterMeasure_apply_eq_sum_filter]
    simp_rw [hδ]
    -- ∑_ω∈D, (if projectCoords J ω = α then 1 else 0) * PJc (fun j => ω j)
    -- = ∑_ω∈{ω∈D | projectCoords J ω = α}, PJc (projectCoords (univ\J) ω)
    -- = ∑_ω∈ev, PJc (projectCoords (univ\J) ω)
    -- Rewrite (if p then 1 else 0) * f = if p then f else 0 (in ENNReal)
    have hfilt : ∑ ω ∈ Finset.univ.filter (· ∈ D),
          (if projectCoords J ω = α then 1 else 0) * PJc (fun j => ω j) =
        ∑ ω ∈ ev, PJc (projectCoords (Finset.univ \ J) ω) := by
      conv_lhs =>
        arg 2; ext ω
        rw [show (if projectCoords J ω = α then (1 : ENNReal) else 0) * PJc (fun j => ω j) =
            if projectCoords J ω = α then PJc (fun j => ω j) else 0 by
          split_ifs <;> simp]
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext ω
        simp only [ev, eventAt, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_sep_iff]
      · intro ω hω
        simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        rfl
    rw [hfilt, hcore]

/-- If `J` disintegrates `C` (`C = C_J × C_{J^c}`), then under every factorizing `P` the two
    projections `U_J` and `U_{J^c}` are conditionally independent given `C`: every event in
    sight is a rectangle, so `cartesian_product_distribution` splits all four probabilities.
    This is the computation behind `lemma:similar_indep_properties` (~1510). -/
lemma projectCoords_indep_of_disintegrates (C : Set Ω) (J : Finset I)
    (hdis : Disintegrates J C) :
    UnivIndepVars (projectCoords J) (projectCoords (Finset.univ \ J)) C := by
  intro P hP α β
  obtain ⟨PJ, PJc, hsplit⟩ := factorizes_splitsOver J P hP
  set CJ : Set (Ω.restrict J) := {x | ∃ ω ∈ C, projectCoords J ω = x} with hCJ
  set CJc : Set (Ω.restrict (Finset.univ \ J)) :=
    {y | ∃ ω ∈ C, projectCoords (Finset.univ \ J) ω = y} with hCJc
  -- The disintegration `C = C_J × C_{J^c}`, in membership form.
  have hCprod : ∀ ω, ω ∈ C ↔ (projectCoords J ω ∈ CJ ∧ projectCoords (Finset.univ \ J) ω ∈ CJc) := by
    intro ω
    refine ⟨fun hω => ⟨⟨ω, hω, rfl⟩, ⟨ω, hω, rfl⟩⟩, ?_⟩
    rintro ⟨⟨ω₁, hω₁, h₁⟩, ⟨ω₂, hω₂, h₂⟩⟩
    have hmerge : merge J ω₁ ω₂ = ω := by
      funext i
      by_cases hi : i ∈ J
      · rw [merge_mem J ω₁ ω₂ hi]; exact congrFun h₁ ⟨i, hi⟩
      · rw [merge_not_mem J ω₁ ω₂ hi]
        exact congrFun h₂ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
    exact hmerge ▸ hdis ω₁ ω₂ hω₁ hω₂
  -- Every event below is a rectangle, so `cartesian_product_distribution` applies.
  have key : ∀ (AJ : Set (Ω.restrict J)) (AJc : Set (Ω.restrict (Finset.univ \ J)))
      (S : Set Ω),
      (∀ ω, ω ∈ S ↔ (projectCoords J ω ∈ AJ ∧ projectCoords (Finset.univ \ J) ω ∈ AJc)) →
      P.toOuterMeasure S = (∑ x ∈ Finset.univ.filter (· ∈ AJ), PJ x)
        * (∑ x ∈ Finset.univ.filter (· ∈ AJc), PJc x) := by
    intro AJ AJc S hS
    rw [show S = {ω | projectCoords J ω ∈ AJ ∧ projectCoords (Finset.univ \ J) ω ∈ AJc} from Set.ext hS]
    exact cartesian_product_distribution J P PJ PJc hsplit AJ AJc
  dsimp only [CondIndepEvents]
  rw [key ({α} ∩ CJ) CJc _ (fun ω => by
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h => ⟨⟨h.1, ((hCprod ω).mp h.2).1⟩, ((hCprod ω).mp h.2).2⟩,
               fun h => ⟨h.1.1, (hCprod ω).mpr ⟨h.1.2, h.2⟩⟩⟩),
      key CJ ({β} ∩ CJc) _ (fun ω => by
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h => ⟨((hCprod ω).mp h.2).1, ⟨h.1, ((hCprod ω).mp h.2).2⟩⟩,
               fun h => ⟨h.2.1, (hCprod ω).mpr ⟨h.1, h.2.2⟩⟩⟩),
      key ({α} ∩ CJ) ({β} ∩ CJc) _ (fun ω => by
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h => ⟨⟨h.1.1, ((hCprod ω).mp h.2).1⟩, ⟨h.1.2, ((hCprod ω).mp h.2).2⟩⟩,
               fun h => ⟨⟨h.1.1, h.2.1⟩, (hCprod ω).mpr ⟨h.1.2, h.2.2⟩⟩⟩),
      key CJ CJc C hCprod]
  ac_rfl

/-- `lemma:similar_indep_properties` (~1510). For `J = ℋ(A ∣ C)` (the history), the projection
    variables satisfy `U_J ⊥* U_{J^c} ∣ C`; the history disintegrates `C` by definition. -/
lemma similar_indep_properties (A C : Set Ω) (J : Finset I)
    (hJ : J = ℋₑ A C) :
    UnivIndepVars (projectCoords J) (projectCoords (Finset.univ \ J)) C :=
  projectCoords_indep_of_disintegrates C J (by rw [hJ]; exact (history_generates _ _).1)

/-- `lemma:intermediate_independence_claim` (~1530). For `J = cohistory A C`, the event `A` is
    independent of the projection `U_J` given `C` for all factorizing `P`: `A ⊥* U_J ∣ C`. -/
-- Helper: `δ_α ⊗ P_{J^c}`, realized as a product PMF (point masses on `J`, the marginals of
-- `P` off `J`), so that it visibly factorizes over `Ω` (paper `eq:delta_factorizes`, ~1554).
private noncomputable def diracProd (J : Finset I) (α : Ω.restrict J)
    (P : PMF Ω) : PMF Ω :=
  mkProdPMF (fun i => if h : i ∈ J then PMF.pure (α ⟨i, h⟩) else marginal P i)

private lemma diracProd_apply (J : Finset I) (α : Ω.restrict J)
    (P : PMF Ω) (ω : Ω) :
    diracProd J α P ω
      = (if projectCoords J ω = α then 1 else 0)
        * margProd P (Finset.univ \ J) (projectCoords (Finset.univ \ J) ω) := by
  rw [diracProd, mkProdPMF_apply, margProd, prodPMF_apply]
  set g : I → ENNReal :=
    fun i => (dite (i ∈ J) (fun h => PMF.pure (α ⟨i, h⟩)) (fun _ => marginal P i) :
      PMF (Ω.Factor i)) (ω i) with hg
  have h1 : (∏ i, g i) = (∏ i ∈ Finset.univ \ J, g i) * ∏ i ∈ J, g i :=
    (Finset.prod_sdiff (Finset.subset_univ J)).symm
  have h2 : (∏ i ∈ Finset.univ \ J, g i)
      = ∏ j : ↥(Finset.univ \ J), marginal P ↑j (ω j) := by
    rw [Finset.prod_coe_sort (Finset.univ \ J) (fun i => marginal P i (ω i))]
    exact Finset.prod_congr rfl
      (fun i hi => by simp only [hg, dif_neg (Finset.mem_sdiff.mp hi).2])
  have h3 : (∏ i ∈ J, g i) = if projectCoords J ω = α then 1 else 0 := by
    by_cases h : projectCoords J ω = α
    · rw [if_pos h]
      refine Finset.prod_eq_one (fun i hi => ?_)
      simp only [hg, dif_pos hi, PMF.pure_apply]
      exact if_pos (congrFun h ⟨i, hi⟩)
    · rw [if_neg h]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      refine Finset.prod_eq_zero j.2 ?_
      simp only [hg, dif_pos j.2, PMF.pure_apply]
      exact if_neg hj
  rw [h1, h2, h3, mul_comm]
  rfl

private lemma diracProd_marginal (J : Finset I) (α : Ω.restrict J)
    (P : PMF Ω) {j : I} (hj : j ∉ J) :
    marginal (diracProd J α P) j = marginal P j := by
  rw [diracProd, mkProdPMF_marginal]; exact dif_neg hj

lemma intermediate_independence_claim (A C : Set Ω) (J : Finset I)
    (hJ : J = cohistory A C) :
    UnivIndepEventVar A (projectCoords J) C := by
  intro P hP α
  dsimp only [CondIndepEvents]
  set B : Set Ω := {ω | projectCoords J ω = α} with hB
  have hBC : B ∩ C = eventAt J C α := by
    ext ω; simp only [hB, eventAt, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have hABC : A ∩ B ∩ C = eventAt J (A ∩ C) α := by
    ext ω; simp only [hB, eventAt, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have hsplit := splitsOver_margProd J P hP
  have hδ : ∀ ω, diracProd J α P ω
      = (if projectCoords J ω = α then 1 else 0) * margProd P (Finset.univ \ J) (fun j => ω j) :=
    diracProd_apply J α P
  obtain ⟨hp1C, hp2C⟩ := preparation_independence_cohistory J P hP α C _ _ hsplit _ hδ
  obtain ⟨hp1A, hp2A⟩ := preparation_independence_cohistory J P hP α (A ∩ C) _ _ hsplit _ hδ
  rw [← hp2C] at hp1C
  rw [← hp2A] at hp1A
  by_cases hzero : P.toOuterMeasure (B ∩ C) = 0
  · have h1 : P.toOuterMeasure (A ∩ B ∩ C) = 0 :=
      le_antisymm (hzero ▸ P.toOuterMeasure.mono (fun ω hω => ⟨hω.1.2, hω.2⟩)) zero_le
    rw [hzero, h1, mul_zero, zero_mul]
  · -- `P(B ∩ C) = P_J(α) · (δ_α ⊗ P_{J^c})(C) ≠ 0`, so both factors are nonzero.
    rw [hBC] at hzero
    have hδCpos : 0 < (diracProd J α P).toOuterMeasure C :=
      pos_iff_ne_zero.mpr (fun h => hzero (by rw [hp1C, h, mul_zero]))
    have hsub : eventAt J C α ⊆ C := fun ω hω => hω.1
    have hPCpos : 0 < P.toOuterMeasure C :=
      lt_of_lt_of_le (pos_iff_ne_zero.mpr hzero) (P.toOuterMeasure.mono hsub)
    have hagree : ∀ j, Relevant A C j → marginal P j = marginal (diracProd J α P) j := by
      intro j hj
      exact (diracProd_marginal J α P (by rw [hJ]; exact hj)).symm
    have hprog := progressive_application_irrelevance A C P (diracProd J α P)
      ⟨hP, hPCpos⟩ ⟨mkProdPMF_factorizes _, hδCpos⟩ hagree
    rw [hBC, hABC, hp1C, hp1A]
    let μ := P.toOuterMeasure
    let ν := (diracProd J α P).toOuterMeasure
    calc μ (A ∩ C) * (margProd P J α * ν C)
        = margProd P J α * (μ (A ∩ C) * ν C) := by ac_rfl
      _ = margProd P J α * (ν (A ∩ C) * μ C) := by rw [hprog]
      _ = margProd P J α * ν (A ∩ C) * μ C := by ac_rfl

/-- `lemma:cohistory_has_independence_property` (~1599). For `J = cohistory A C`, the projection
    variables satisfy `U_J ⊥* U_{J^c} ∣ C`. -/
lemma cohistory_has_independence_property (A C : Set Ω) (J : Finset I)
    (hJ : J = cohistory A C) :
    UnivIndepVars (projectCoords J) (projectCoords (Finset.univ \ J)) C := by
  intro P hP α β
  set B : Set Ω := {ω | projectCoords J ω = α} with hB
  -- `A ⊥* B ∣ C` by `intermediate_independence_claim`.
  have hAB : UnivIndepEvents A B C :=
    fun P' hP' => intermediate_independence_claim A C J hJ P' hP' α
  -- Hence `J^c ⊆ cohistory B C`, by `lemma:completeness_cohistory`.
  have hcov : Finset.univ \ J ⊆ cohistory B C := by
    intro i hi
    rcases Finset.mem_union.mp (cohistory_union_full A B C hAB ▸ Finset.mem_univ i) with h | h
    · exact absurd h (by rw [← hJ]; exact (Finset.mem_sdiff.mp hi).2)
    · exact h
  -- `B ⊥* U_{cohistory B C} ∣ C`, then decompose down to `J^c`.
  have hBK : CondIndepEventVar P B (projectCoords (cohistory B C)) C :=
    fun y => intermediate_independence_claim B C (cohistory B C) rfl P hP y
  exact decomposition_proj P B C (Finset.univ \ J) (cohistory B C) hcov hBK β

/-- `lemma:cohistory_disintegrates` (~1618). For `J = cohistory A C`, the cohistory disintegrates
    `C`: `C = C_J × C_{J^c}`, i.e. `J` disintegrates `C` in the sense of `Disintegrates`. -/

-- Helper: a rectangle event splits along a `SplitsOver` decomposition built from marginals.
private lemma measure_rectangle (J : Finset I) (P : PMF Ω) (hP : Factorizes P)
    (AJ : Set (Ω.restrict J)) (AJc : Set (Ω.restrict (Finset.univ \ J)))
    (S : Set Ω)
    (hS : ∀ ω, ω ∈ S ↔ (projectCoords J ω ∈ AJ ∧ projectCoords (Finset.univ \ J) ω ∈ AJc)) :
    P.toOuterMeasure S = (∑ x ∈ Finset.univ.filter (· ∈ AJ), margProd P J x)
      * (∑ x ∈ Finset.univ.filter (· ∈ AJc), margProd P (Finset.univ \ J) x) := by
  rw [show S = {ω | projectCoords J ω ∈ AJ ∧ projectCoords (Finset.univ \ J) ω ∈ AJc} from Set.ext hS]
  exact cartesian_product_distribution J P _ _ (splitsOver_margProd J P hP) AJ AJc

-- Helper: `J` disintegrates `C` iff its complement does (`C = C_J × C_{J^c}` is symmetric).
omit [(i : I) → Fintype (Ω.Factor i)] in
private lemma disintegrates_compl (J : Finset I) (C : Set Ω)
    (h : Disintegrates J C) : Disintegrates (Finset.univ \ J) C := by
  intro ω₁ ω₂ h₁ h₂
  have := h ω₂ ω₁ h₂ h₁
  rwa [merge_compl_eq] at this

-- Helper: `δ_ω`, the point mass at `ω₀`, written as a product of point masses so that it
-- visibly factorizes over `Ω` (paper `eq:delta_factorizes`, ~1554).
private noncomputable def diracPMF (ω₀ : Ω) : PMF Ω :=
  mkProdPMF (fun i => PMF.pure (ω₀ i))

private lemma diracPMF_apply (ω₀ ω : Ω) :
    diracPMF ω₀ ω = if ω = ω₀ then 1 else 0 := by
  simp only [diracPMF, mkProdPMF_apply, PMF.pure_apply]
  by_cases h : ω = ω₀
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma diracPMF_event (ω₀ : Ω) (S : Set Ω) :
    (diracPMF ω₀).toOuterMeasure S = if ω₀ ∈ S then 1 else 0 := by
  simp only [PMF.toOuterMeasure_apply_eq_sum_filter]
  simp_rw [diracPMF_apply]
  rw [Finset.sum_ite_eq' (Finset.univ.filter (· ∈ S)) ω₀ (fun _ => (1 : ENNReal))]
  simp [Finset.mem_filter]

private lemma diracPMF_marginal (ω₀ : Ω) (j : I) :
    marginal (diracPMF ω₀) j = PMF.pure (ω₀ j) := mkProdPMF_marginal _ j

-- Helper: an event containing a point of positive mass has positive probability.
private lemma measure_pos_of_mem (P : PMF Ω) (S : Set Ω) (ω : Ω)
    (hω : ω ∈ S) (hp : 0 < P ω) : 0 < P.toOuterMeasure S := by
  simp only [PMF.toOuterMeasure_apply_eq_sum_filter]
  exact lt_of_lt_of_le hp
    (Finset.single_le_sum (fun a _ => zero_le) (by simp [Finset.mem_filter, hω]))

lemma cohistory_disintegrates (A C : Set Ω) (J : Finset I)
    (hJ : J = cohistory A C) :
    Disintegrates J C := by
  intro ω₁ ω₂ h₁ h₂
  have : ∀ i, Nonempty (Ω.Factor i) := fun i => ⟨ω₁ i⟩
  -- A strictly positive factorizing distribution: the uniform product.
  set P : PMF Ω := mkProdPMF (fun i => uniformPMF (Ω.Factor i)) with hPdef
  have hPpos : ∀ ω, 0 < P ω := by
    intro ω
    rw [hPdef, mkProdPMF_apply]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => ?_))
    simp only [uniformPMF_apply, ne_eq, ENNReal.inv_eq_zero]
    exact ENNReal.natCast_ne_top _
  set Aev : Set Ω := {ω | projectCoords J ω = projectCoords J ω₁} with hAev
  set Bev : Set Ω :=
    {ω | projectCoords (Finset.univ \ J) ω = projectCoords (Finset.univ \ J) ω₂} with hBev
  have hIndep : CondIndepEvents P Aev Bev C :=
    cohistory_has_independence_property A C J hJ P (mkProdPMF_factorizes _)
      (projectCoords J ω₁) (projectCoords (Finset.univ \ J) ω₂)
  dsimp only [CondIndepEvents] at hIndep
  have hposA : 0 < P.toOuterMeasure (Aev ∩ C) := measure_pos_of_mem P _ ω₁ ⟨rfl, h₁⟩ (hPpos ω₁)
  have hposB : 0 < P.toOuterMeasure (Bev ∩ C) := measure_pos_of_mem P _ ω₂ ⟨rfl, h₂⟩ (hPpos ω₂)
  have hposprod : P.toOuterMeasure (Aev ∩ Bev ∩ C) * P.toOuterMeasure C ≠ 0 := by
    rw [← hIndep]
    exact mul_ne_zero hposA.ne' hposB.ne'
  have hne : P.toOuterMeasure (Aev ∩ Bev ∩ C) ≠ 0 := fun h => hposprod (by rw [h, zero_mul])
  simp only [PMF.toOuterMeasure_apply_eq_sum_filter] at hne
  obtain ⟨ω, hωmem, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff] at hωmem
  -- `Aev ∩ Bev` is the single point `merge J ω₁ ω₂`.
  have hωeq : ω = merge J ω₁ ω₂ := by
    funext k
    by_cases hk : k ∈ J
    · rw [merge_mem J ω₁ ω₂ hk]; exact congrFun hωmem.1.1 ⟨k, hk⟩
    · rw [merge_not_mem J ω₁ ω₂ hk]
      exact congrFun hωmem.1.2 ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩
  exact hωeq ▸ hωmem.2

/-- `lemma:cohistory_is_complement` (~1206). Cohistory = complement of history:
    `cohistory A C = I \ ℋ(A ∣ C)`. -/
theorem cohistory_eq_complement (A C : Set Ω) :
    cohistory A C = Finset.univ \ ℋₑ A C := by
  -- `⊇`: a factor outside the history is irrelevant, because `P(A ∣ C)` only depends on the
  -- `J`-half of `P` for `J = ℋ(A ∣ C)` (tex ~1655).
  have hA : Finset.univ \ ℋₑ A C ⊆ cohistory A C := by
    intro i hi
    have hiJ : i ∉ ℋₑ A C := (Finset.mem_sdiff.mp hi).2
    set J := ℋₑ A C with hJdef
    have hgen : GeneratesEvent J A C := history_generates _ _
    have hdis : Disintegrates J C := hgen.1
    have hfib := (generates_event_iff J A C hdis).mp hgen
    simp only [cohistory, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro P Q ⟨⟨hPf, _⟩, ⟨hQf, _⟩, hagree⟩
    -- The three rectangles `A ∩ C = (A ∩ C)_J × C_{J^c}` and `C = C_J × C_{J^c}`.
    set ACJ : Set (Ω.restrict J) := {x | ∃ ω ∈ A ∩ C, projectCoords J ω = x} with hACJ
    set CJ : Set (Ω.restrict J) := {x | ∃ ω ∈ C, projectCoords J ω = x} with hCJ
    set CJc : Set (Ω.restrict (Finset.univ \ J)) :=
      {y | ∃ ω ∈ C, projectCoords (Finset.univ \ J) ω = y} with hCJc
    have hmerge : ∀ ω ω₁ ω₂ : Ω, projectCoords J ω₁ = projectCoords J ω →
        projectCoords (Finset.univ \ J) ω₂ = projectCoords (Finset.univ \ J) ω → merge J ω₁ ω₂ = ω := by
      intro ω ω₁ ω₂ h₁ h₂
      funext k
      by_cases hk : k ∈ J
      · rw [merge_mem J ω₁ ω₂ hk]; exact congrFun h₁ ⟨k, hk⟩
      · rw [merge_not_mem J ω₁ ω₂ hk]
        exact congrFun h₂ ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩
    have hCrect : ∀ ω, ω ∈ C ↔ (projectCoords J ω ∈ CJ ∧ projectCoords (Finset.univ \ J) ω ∈ CJc) := by
      intro ω
      refine ⟨fun hω => ⟨⟨ω, hω, rfl⟩, ⟨ω, hω, rfl⟩⟩, ?_⟩
      rintro ⟨⟨ω₁, hω₁, h₁⟩, ⟨ω₂, hω₂, h₂⟩⟩
      exact hmerge ω ω₁ ω₂ h₁ h₂ ▸ hdis ω₁ ω₂ hω₁ hω₂
    have hACrect : ∀ ω, ω ∈ A ∩ C ↔ (projectCoords J ω ∈ ACJ ∧ projectCoords (Finset.univ \ J) ω ∈ CJc) := by
      intro ω
      refine ⟨fun hω => ⟨⟨ω, hω, rfl⟩, ⟨ω, hω.2, rfl⟩⟩, ?_⟩
      rintro ⟨⟨ω₁, hω₁, h₁⟩, ⟨ω₂, hω₂, h₂⟩⟩
      have heq := hmerge ω ω₁ ω₂ h₁ h₂
      refine ⟨heq ▸ (hfib ω₁ ω₂ hω₁.2 hω₂).mpr hω₁.1, heq ▸ hdis ω₁ ω₂ hω₁.2 hω₂⟩
    -- The `J`-halves of `P` and `Q` coincide, since they differ only in factor `i ∉ J`.
    have hhalf : margProd P J = margProd Q J :=
      margProd_congr (fun j hj => hagree j (fun hji => hiJ (hji ▸ hj)))
    have hPr : P.toOuterMeasure (A ∩ C) * Q.toOuterMeasure C = Q.toOuterMeasure (A ∩ C) * P.toOuterMeasure C := by
      rw [measure_rectangle J P hPf ACJ CJc _ hACrect, measure_rectangle J P hPf CJ CJc C hCrect,
          measure_rectangle J Q hQf ACJ CJc _ hACrect, measure_rectangle J Q hQf CJ CJc C hCrect, hhalf]
      ac_rfl
    exact hPr
  -- `⊆`: the complement `K` of the cohistory generates `A` given `C`, hence contains the
  -- history (tex ~1668).  Two Dirac distributions that agree on `K` give the same `P(A ∣ C)`.
  have hB : ℋₑ A C ⊆ Finset.univ \ cohistory A C := by
    set K := Finset.univ \ cohistory A C with hK
    refine history_minimal _ _ K ?_
    have hdisK : Disintegrates K C :=
      disintegrates_compl _ C (cohistory_disintegrates A C _ rfl)
    refine (generates_event_iff K A C hdisK).mpr ?_
    intro ω₁ ω₂ h₁ h₂
    have hω'C : merge K ω₁ ω₂ ∈ C := hdisK ω₁ ω₂ h₁ h₂
    have hagree : ∀ j, Relevant A C j →
        marginal (diracPMF ω₁) j = marginal (diracPMF (merge K ω₁ ω₂)) j := by
      intro j hj
      have hjK : j ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
      rw [diracPMF_marginal, diracPMF_marginal, merge_mem K ω₁ ω₂ hjK]
    have hstep := progressive_application_irrelevance A C
      (diracPMF ω₁) (diracPMF (merge K ω₁ ω₂))
      ⟨mkProdPMF_factorizes _, by rw [diracPMF_event]; simp [h₁]⟩
      ⟨mkProdPMF_factorizes _, by rw [diracPMF_event]; simp [hω'C]⟩ hagree
    rw [diracPMF_event, diracPMF_event, diracPMF_event, diracPMF_event] at hstep
    by_cases hA1 : ω₁ ∈ A <;> by_cases hA2 : merge K ω₁ ω₂ ∈ A <;>
      simp [hA1, hA2, h₁, hω'C] at hstep ⊢
  ext i
  refine ⟨fun hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiH => ?_⟩, fun hi => hA hi⟩
  exact (Finset.mem_sdiff.mp (hB hiH)).2 hi

/-- Completeness for events: if A ⊥* B | C then histories are disjoint. -/
lemma completeness_events (A B C : Set Ω)
    (h : ∀ P : PMF Ω, Factorizes P → CondIndepEvents P A B C) :
    ℋₑ A C ∩ ℋₑ B C = ∅ := by
  have hfull := cohistory_union_full A B C h
  ext i
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hiA hiB
  have hmem : i ∈ cohistory A C ∪ cohistory B C := hfull ▸ Finset.mem_univ i
  rcases Finset.mem_union.mp hmem with hc | hc
  · rw [cohistory_eq_complement] at hc
    exact (Finset.mem_sdiff.mp hc).2 hiA
  · rw [cohistory_eq_complement] at hc
    exact (Finset.mem_sdiff.mp hc).2 hiB


-- ---------------------------------------------------------------------------
-- § Main theorem: Soundness and Completeness (Theorem 5.2)
-- ---------------------------------------------------------------------------

/-- **Soundness and Completeness of Structural Independence** (Theorem 5.2).

    For all random variables X, Y, Z on a factored space:
    X ⊥ₛ Y | Z  ↔  X ⊥ᴾ Y | Z for all factorizing P. -/
theorem soundness_completeness {α β γ : Type*}
    (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) :
    StructIndep X Y Z ↔
    ∀ P : PMF Ω, Factorizes P → CondIndep P X Y Z := by
  constructor
  · intro hSI P hP x y z
    apply soundness_events _ _ _ ?_ P hP
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hx := (mem_history_iff_exists_event X {ω | Z ω = z} i).mpr
      ⟨x, (Finset.mem_inter.mp hi).1⟩
    have hy := (mem_history_iff_exists_event Y {ω | Z ω = z} i).mpr
      ⟨y, (Finset.mem_inter.mp hi).2⟩
    exact Finset.notMem_empty i ((hSI z) ▸ Finset.mem_inter.mpr ⟨hx, hy⟩)
  · intro hPI z
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨x, hx⟩ := (mem_history_iff_exists_event X {ω | Z ω = z} i).mp
      (Finset.mem_inter.mp hi).1
    obtain ⟨y, hy⟩ := (mem_history_iff_exists_event Y {ω | Z ω = z} i).mp
      (Finset.mem_inter.mp hi).2
    have huniv : UnivIndepEvents {ω | X ω = x} {ω | Y ω = y} {ω | Z ω = z} :=
      fun P hP => hPI P hP x y z
    exact Finset.notMem_empty i
      (completeness_events _ _ _ huniv ▸ Finset.mem_inter.mpr ⟨hx, hy⟩)

-- ---------------------------------------------------------------------------
-- § Strong completeness (Proposition 5.3)
-- ---------------------------------------------------------------------------

/-- Local-to-global (Lemma C.2): if X ⊥ P Y | Z for all P near Q, then for all P.

    The proof uses that the independence condition is a polynomial in the
    marginal probabilities; a polynomial with infinitely many zeros is identically 0. -/
lemma local_to_global_coordinates {α β γ : Type*}
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (Q : PMF Ω) (hQ : Factorizes Q) (ε : ℝ) (hε : 0 < ε)
    (hLocal : ∀ P : PMF Ω, Factorizes P →
      (∀ ω, |(P ω).toReal - (Q ω).toReal| < ε) →
      CondIndep P X Y Z) :
    ∀ P : PMF Ω, Factorizes P → CondIndep P X Y Z := by
  intro P hP x y z
  set q := marginal Q with hqdef
  set p := marginal P with hpdef
  set A : Set Ω := {ω | X ω = x} with hA
  set B : Set Ω := {ω | Y ω = y} with hB
  set Cc : Set Ω := {ω | Z ω = z} with hC
  have hpt : ∀ (t : ℝ) (ht0 : 0 ≤ t) (h1 : ENNReal.ofReal t ≤ 1) (ω : Ω),
      (interpPoly q p {ω}).eval t = (interpPMF q p (ENNReal.ofReal t) h1 ω).toReal := by
    intro t ht0 h1 ω
    rw [interpPoly_eval q p {ω} t ht0 h1, PMF.toOuterMeasure_apply_singleton]
  -- A continuity modulus: the total deviation from `Q` is continuous and vanishes at `λ = 0`.
  set F : ℝ → ℝ :=
    fun t => ∑ ω : Ω, |(interpPoly q p {ω}).eval t - (Q ω).toReal| with hF
  have hFcont : Continuous F :=
    continuous_finsetSum _ (fun ω _ => ((Polynomial.continuous _).sub continuous_const).abs)
  have hz : ENNReal.ofReal (0 : ℝ) = 0 := by simp
  have h0le : ENNReal.ofReal (0 : ℝ) ≤ 1 := by simp
  have hF0 : F 0 = 0 := by
    refine Finset.sum_eq_zero (fun ω _ => ?_)
    rw [hpt 0 le_rfl h0le ω,
      (interpPMF_congr_lam q p h0le zero_le_one hz).trans (interpPMF_zero q p zero_le_one),
      mkProdPMF_apply, hqdef, ← hQ, sub_self, abs_zero]
  obtain ⟨δ, hδ0, hδ⟩ := (Metric.continuous_iff.mp hFcont) 0 ε hε
  set ρ : ℝ := min δ 1 with hρ
  have hρ0 : 0 < ρ := lt_min hδ0 one_pos
  -- On the interval `(0, ρ)` the defect polynomial vanishes.
  have hroot : ∀ t ∈ Set.Ioo (0 : ℝ) ρ, (indepPoly q p A B Cc).IsRoot t := by
    rintro t ⟨ht0, htρ⟩
    have ht0' : 0 ≤ t := le_of_lt ht0
    have ht1 : t ≤ 1 := le_trans (le_of_lt htρ) (min_le_right _ _)
    have h1 : ENNReal.ofReal t ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal ht1
    have hclose : ∀ ω, |(interpPMF q p (ENNReal.ofReal t) h1 ω).toReal - (Q ω).toReal| < ε := by
      intro ω
      have hd : dist (F t) (F 0) < ε :=
        hδ t (by simpa [Real.dist_eq, abs_of_pos ht0] using lt_of_lt_of_le htρ (min_le_left _ _))
      rw [hF0, Real.dist_eq, sub_zero] at hd
      have hle : |(interpPoly q p {ω}).eval t - (Q ω).toReal| ≤ F t := by
        simp only [hF]
        exact Finset.single_le_sum
          (f := fun a => |(interpPoly q p {a}).eval t - (Q a).toReal|)
          (fun a _ => abs_nonneg _) (Finset.mem_univ ω)
      rw [← hpt t ht0' h1 ω]
      exact lt_of_le_of_lt hle (lt_of_le_of_lt (le_abs_self _) hd)
    exact (indepPoly_eval_eq_zero_iff q p A B Cc t ht0' h1).mpr
      (hLocal _ (interpPMF_factorizes q p _ h1) hclose x y z)
  have hzero : indepPoly q p A B Cc = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite hρ0).mono hroot)
  -- Evaluate at `λ = 1`, which is `P` itself.
  have ho : ENNReal.ofReal (1 : ℝ) = 1 := by simp
  have h1le : ENNReal.ofReal (1 : ℝ) ≤ 1 := le_of_eq ho
  have hfin := (indepPoly_eval_eq_zero_iff q p A B Cc 1 zero_le_one h1le).mp (by
    rw [hzero]; simp)
  rw [(interpPMF_congr_lam q p h1le le_rfl ho).trans (interpPMF_one q p le_rfl)] at hfin
  dsimp only [CondIndepEvents] at hfin
  rw [toOuterMeasure_mkProdPMF_marginal P hP, toOuterMeasure_mkProdPMF_marginal P hP, toOuterMeasure_mkProdPMF_marginal P hP,
    toOuterMeasure_mkProdPMF_marginal P hP] at hfin
  exact hfin

/-- Paper Lemma 6.5, with its Euclidean neighborhood of a factorizing distribution. -/
lemma local_to_global {α β γ : Type*}
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (Q : FactorizingDistribution (Ω := Ω)) (ε : ℝ) (hε : 0 < ε)
    (hLocal : ∀ Q' : FactorizingDistribution (Ω := Ω),
      dist (WithLp.toLp 2 Q.coordinates) (WithLp.toLp 2 Q'.coordinates) < ε →
        CondIndep Q'.pmf X Y Z) :
    ∀ P : FactorizingDistribution (Ω := Ω), CondIndep P.pmf X Y Z := by
  have hc : Continuous (fun f : Ω → ℝ =>
      (WithLp.toLp 2 f : EuclideanSpace ℝ Ω)) :=
    PiLp.continuous_toLp _ _
  obtain ⟨δ, hδ, hball⟩ := (Metric.continuous_iff.mp hc) Q.coordinates ε hε
  intro P
  apply local_to_global_coordinates X Y Z Q.pmf Q.factorizes δ hδ _ P.pmf P.factorizes
  intro R hR hclose
  apply hLocal ⟨R, hR⟩
  rw [dist_comm]
  apply hball
  exact (dist_pi_lt_iff hδ).mpr (fun ω => by
    simpa [Real.dist_eq, FactorizingDistribution.coordinates] using hclose ω)

/-- Strong completeness (Proposition 5.3): if X ⊥ P Y | Z for all P in any
    open neighborhood of some Q ∈ 𝒟⊗Ω, then X ⊥ₛ Y | Z. -/
theorem strong_completeness {α β γ : Type*}
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (Q : PMF Ω) (hQ : Factorizes Q) (ε : ℝ) (hε : 0 < ε)
    (hLocal : ∀ P : PMF Ω, Factorizes P →
      (∀ ω, |(P ω).toReal - (Q ω).toReal| < ε) →
      CondIndep P X Y Z) :
    StructIndep X Y Z := by
  rw [soundness_completeness]
  exact local_to_global_coordinates X Y Z Q hQ ε hε hLocal

-- ---------------------------------------------------------------------------
-- § Contraction and the compositional semigraphoid (Proposition 5.1)
-- ---------------------------------------------------------------------------

/-- **Contraction** (axiom 4 of `tab:semigraphoid`):
    `X ⊥ₛ Y ∣ (Z, W)` and `X ⊥ₛ W ∣ Z` imply `X ⊥ₛ (Y, W) ∣ Z`.

    Following the paper (`sec:proofcomposition`), the four graphoid axioms other than
    composition are derived from `soundness_completeness` together with the corresponding
    axiom for statistical independence — here `cond_indep_events_contraction`. -/
lemma struct_indep_contraction {α β γ δ : Type*}
    (X : Ω → α) (Y : Ω → β)
    (W : Ω → δ) (Z : Ω → γ)
    (hYZ : StructIndep X Y (fun ω => (Z ω, W ω)))
    (hWZ : StructIndep X W Z) :
    StructIndep X (fun ω => (Y ω, W ω)) Z := by
  rw [soundness_completeness] at hYZ hWZ ⊢
  intro P hP x yw z
  obtain ⟨y, w⟩ := yw
  have hb : {ω | (Y ω, W ω) = (y, w)} = {ω | Y ω = y} ∩ {ω | W ω = w} := by
    ext ω; simp [Prod.ext_iff, Set.mem_inter_iff]
  have hc : {ω | Z ω = z} ∩ {ω | W ω = w} = {ω | (Z ω, W ω) = (z, w)} := by
    ext ω; simp [Prod.ext_iff, Set.mem_inter_iff]
  rw [hb]
  refine cond_indep_events_contraction P _ _ _ _ ?_ (hWZ P hP x w z)
  rw [hc]
  exact hYZ P hP x y (z, w)

/-- Structural independence satisfies **contraction** (axiom 4). -/
alias struct_indep_contraction_ax := struct_indep_contraction

/-- Structural independence is a **compositional semigraphoid** (Proposition 5.1):
    it satisfies symmetry, decomposition, weak union, contraction, and composition. -/
theorem struct_indep_compositional_semigraphoid {α β γ δ : Type*}
    (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (W : Ω → δ) :
    -- Symmetry
    (StructIndep X Y Z → StructIndep Y X Z) ∧
    -- Decomposition
    (StructIndep X (fun ω => (Y ω, W ω)) Z → StructIndep X Y Z) ∧
    -- Weak union
    (StructIndep X (fun ω => (Y ω, W ω)) Z → StructIndep X Y (fun ω => (Z ω, W ω))) ∧
    -- Contraction
    (StructIndep X Y (fun ω => (Z ω, W ω)) → StructIndep X W Z →
      StructIndep X (fun ω => (Y ω, W ω)) Z) ∧
    -- Composition
    (StructIndep X Y W → StructIndep X Z W → StructIndep X (fun ω => (Y ω, Z ω)) W) :=
  ⟨struct_indep_symm X Y Z,
   struct_indep_decomp X Y W Z,
   struct_indep_weak_union X Y W Z,
   fun h1 h2 => struct_indep_contraction X Y W Z h1 h2,
   struct_indep_composition X Y Z W⟩

/-- Structural independence in a model implies ordinary conditional independence
for every distribution it models. The statement needs only existence of a lift. -/
theorem FactoredSpaceModel.IsModelOf.condIndep_of_structIndep
    {Obs : Type*} [Fintype Obs] {M : FactoredSpaceModel I Obs}
    [∀ i, Fintype (M.space.Factor i)] {P : PMF Obs}
    (hM : M.IsModelOf P) {α β γ : Type*}
    (X : Obs → α) (Y : Obs → β) (Z : Obs → γ)
    (h : StructIndep (X ∘ M.O) (Y ∘ M.O) (Z ∘ M.O)) :
    CondIndep P X Y Z := by
  obtain ⟨L⟩ := (M.isModelOf_iff_nonempty_lift P).mp hM
  apply (L.condIndep_iff X Y Z).mpr
  exact (soundness_completeness _ _ _).mp h L.P_lift L.factorizes

end

section

/-!
# Faithful distributions on at most three outcomes

A uniform distribution on a factored space with at most three outcomes has exactly
its structural conditional independences. This supplies the distribution used in
the deterministic example in the proof of `prop:perfectmap`.
-/

open Classical Finset

private lemma small_card_independence {a b c d : ℕ}
    (ha : a ≤ c) (hb : b ≤ c) (hc : c ≤ 3) (h : a * b = d * c) :
    a = 0 ∨ a = c ∨ b = 0 ∨ b = c := by
  by_contra hn
  push Not at hn
  have hc' : c = 2 ∨ c = 3 := by omega
  have ha' : a = 1 ∨ a = 2 := by omega
  have hb' : b = 1 ∨ b = 2 := by omega
  rcases hc' with rfl | rfl <;>
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> omega

variable {I : Type*} [Fintype I]
variable {Ω : FactoredSpace I} [∀ i, Fintype (Ω.Factor i)]

/-- A conditionally trivial event is independent of every other event. -/
lemma condIndepEvents_of_trivial {Ω : Type*} [Fintype Ω] (P : PMF Ω)
    (A B C : Set Ω)
    (h : A ∩ C = ∅ ∨ C ⊆ A ∨ B ∩ C = ∅ ∨ C ⊆ B) :
    CondIndepEvents P A B C := by
  have hAC : A ∩ B ∩ C = (A ∩ C) ∩ B := by ext ω; simp; tauto
  have hBC : A ∩ B ∩ C = A ∩ (B ∩ C) := Set.inter_assoc ..
  rcases h with h | h | h | h
  · simp [CondIndepEvents, hAC, h]
  · have heq : A ∩ C = C := Set.inter_eq_right.mpr h
    have heq' : A ∩ B ∩ C = B ∩ C := by ext ω; simp only [Set.mem_inter_iff]; grind
    simp only [CondIndepEvents, heq, heq']; exact mul_comm _ _
  · simp [CondIndepEvents, hBC, h]
  · have heq : B ∩ C = C := Set.inter_eq_right.mpr h
    have heq' : A ∩ B ∩ C = A ∩ C := by ext ω; simp only [Set.mem_inter_iff]; grind
    simp only [CondIndepEvents, heq, heq']

/-- On at most three outcomes, independence under the uniform distribution forces
one event to be constant on the conditioning event. -/
lemma uniform_condIndepEvents_trivial {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (hcard : Fintype.card Ω ≤ 3)
    (A B C : Set Ω)
    (h : CondIndepEvents (uniformPMF _) A B C) :
    A ∩ C = ∅ ∨ C ⊆ A ∨ B ∩ C = ∅ ∨ C ⊆ B := by
  let n := Fintype.card Ω
  let s : Set Ω → Finset Ω :=
    fun D => Finset.univ.filter (· ∈ D)
  have hsum (D : Set Ω) :
      (∑ ω ∈ s D, (uniformPMF _ : PMF Ω) ω) =
        (s D).card * (n : ENNReal)⁻¹ := by
    simp [uniformPMF_apply, n, nsmul_eq_mul]
  have hn : (n : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hni : (n : ENNReal)⁻¹ ≠ 0 := by simp
  have hnit : (n : ENNReal)⁻¹ ≠ ⊤ := by simp [hn]
  have h' : (∑ ω ∈ s (A ∩ C), (uniformPMF _) ω) *
    (∑ ω ∈ s (B ∩ C), (uniformPMF _) ω) =
    (∑ ω ∈ s (A ∩ B ∩ C), (uniformPMF _) ω) *
    (∑ ω ∈ s C, (uniformPMF _) ω) := by
      simpa only [CondIndepEvents, PMF.toOuterMeasure_apply_eq_sum_filter] using h
  simp only [hsum] at h'
  have h'' : ((s (A ∩ C)).card : ENNReal) * (s (B ∩ C)).card *
      ((n : ENNReal)⁻¹ * (n : ENNReal)⁻¹) =
      (s (A ∩ B ∩ C)).card * (s C).card * ((n : ENNReal)⁻¹ * (n : ENNReal)⁻¹) := by
    convert h' using 1 <;> ac_rfl
  have heq : (s (A ∩ C)).card * (s (B ∩ C)).card =
      (s (A ∩ B ∩ C)).card * (s C).card := by
    have := (ENNReal.mul_left_inj (mul_ne_zero hni hni) (ENNReal.mul_ne_top hnit hnit)).mp h''
    exact_mod_cast this
  have hsub (D : Set Ω) : s (D ∩ C) ⊆ s C := by
    intro ω hω
    simp only [s, mem_filter, mem_univ, true_and] at hω ⊢
    exact hω.2
  have hc : (s C).card ≤ 3 := (Finset.card_le_univ _).trans hcard
  have hzero (D : Set Ω) (hD : (s (D ∩ C)).card = 0) : D ∩ C = ∅ := by
    ext ω
    have := Finset.card_eq_zero.mp hD
    have hmem : ω ∉ s (D ∩ C) := by rw [this]; simp
    simpa [s] using hmem
  have hfull (D : Set Ω) (hD : (s (D ∩ C)).card = (s C).card) : C ⊆ D := by
    have he := Finset.eq_of_subset_of_card_le (hsub D) hD.ge
    intro ω hω
    have : ω ∈ s (D ∩ C) := by rw [he]; simp [s, hω]
    simp only [s, mem_filter, mem_univ, true_and] at this
    exact this.1
  rcases small_card_independence (Finset.card_le_card (hsub A))
    (Finset.card_le_card (hsub B)) hc heq with h | h | h | h
  · exact Or.inl (hzero A h)
  · exact Or.inr (Or.inl (hfull A h))
  · exact Or.inr (Or.inr (Or.inl (hzero B h)))
  · exact Or.inr (Or.inr (Or.inr (hfull B h)))

/-- The uniform distribution on a finite product is the product of the uniform
factor distributions. -/
lemma uniform_factorizes [∀ i, Nonempty (Ω.Factor i)] :
    HasProductFactors (uniformPMF Ω) := by
  refine ⟨fun i => uniformPMF (Ω.Factor i), fun ω => ?_⟩
  simp only [uniformPMF_apply, Fintype.card_pi, Nat.cast_prod]
  exact ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr (by simp))

/-- On a factored space with at most three outcomes, the uniform distribution is
faithful for every family of finite-valued random variables, including all
conditioning values of probability zero. -/
theorem uniform_small_iff_structIndep [∀ i, Nonempty (Ω.Factor i)]
    (hcard : Fintype.card Ω ≤ 3)
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) :
    CondIndep (uniformPMF _) X Y Z ↔ StructIndep X Y Z := by
  constructor
  · intro h
    apply (soundness_completeness X Y Z).mpr
    intro P _ x y z
    exact condIndepEvents_of_trivial P _ _ _
      (uniform_condIndepEvents_trivial hcard _ _ _ (h x y z))
  · intro h
    exact (soundness_completeness X Y Z).mp h _ ((factorizes_iff_hasProductFactors _).mpr uniform_factorizes)

end

section

/-!
# Bayesian networks and factored space models

Formalization of the section "From Bayesian networks to factored space models"
(`\section{...}\label{sec:dagconstruction}`, tex ~363–494) together with the
deferred proofs `lemma:pomg_preparatory` (~820) and `lemma:taubijective` (~415).

## Encoding choices

* **DAG `G = (V, E, Val)`** (tex line 370).  `DAG V` bundles the edge
  relation `edge : V → V → Prop`, the per-vertex value family `Val : V → Type*`,
  and acyclicity. `[Fintype V]`, `[∀ v, Fintype (G.Val v)]`, and
  `[∀ v, Nontrivial (G.Val v)]` are supplied only where needed, with the last
  capturing "at least 2 elements".
  We do *not* use `SimpleGraph`/`Quiver`: d-separation needs edge **orientation**
  (collider status `→ w ←`), which a symmetric `SimpleGraph` would discard.
  Acyclicity is `Acyclic E := ∀ v, ¬ Relation.TransGen E v v`.
  Parents `pa(v)` and ancestors `A(v)` (tex line 372) are `Finset V`:
  `paG E v = {u | E u v}`, `ancG E v = {u | TransGen E u v}`.

* **Index set `I = ⋃_v I_v`** (tex eq. line 390–394).  Each `I_v` corresponds to a
  vertex `v` together with a parent configuration `x_{pa(v)} ∈ Val_{pa(v)}`.
  We encode `I` as the Sigma type `G.Index = Σ v, ((u : G.parents v) → G.Val u)`; the fibre
  over `⟨v, _⟩` is `Val v`, so `Ω^G_i := Val i.1` (tex line 399).  `I_v` as a subset
  of `I` is `G.nodeIndices v := {i : G.Index | i.1 = v}`.

* **Node variables `X_v`** (tex eq:def-graph-X, line 405).  The defining equation is
  recursive, `X_v(ω) = ω_{(v, X_{pa(v)}(ω))}`.  The recursion is carried out by well-founded recursion on `TransGen E`, and we record the
  defining equation as the spec lemma `DAG.node_spec`.  The equation *is* the content of
  eq:def-graph-X.  The fibre `Ω^G ⟨v, c⟩` reduces definitionally to `Val v`, so the
  spec lemma needs no `cast`/`HEq`.

* **Variables on node sets** `X_{V₁}` are tupled into a function on the subtype.

We reuse `ℋ`, `StructIndep`, `StructBefore`, `FactoredSpaceModel`, `HasProductFactors` from the
existing modules, instantiated at `I := G.Index` and `Ω := G.latentSpace`.
The public construction is `G.toFactoredSpaceModel`; `G.lift P hP` is a separate witness.

## Graphical correspondences

`DAG.dseparation_structuralindependence` in `DAGTheorems` proves both graphical
soundness and completeness. The bundled perfect-map proposition uses the
factorization theorem in `DAGMarkov`. The corrected surjectivity/right-inverse
form of `lemma:taubijective` is proved by the distribution construction.
-/

open Classical Finset

namespace BayesianNetwork

-- ---------------------------------------------------------------------------
-- § DAG scaffolding (tex lines 370–372)
-- ---------------------------------------------------------------------------

variable {V : Type*} [Fintype V]

/-- Parents of `v`: `pa(v) = {u : E u v}` (tex line 372). -/
noncomputable def paG (E : V → V → Prop) (v : V) : Finset V :=
  Finset.univ.filter (fun u => E u v)

/-- Ancestors of `v`: `A(v) = {u : u →⁺ v}`, the strict transitive closure (tex line 372). -/
noncomputable def ancG (E : V → V → Prop) (v : V) : Finset V :=
  Finset.univ.filter (fun u => Relation.TransGen E u v)

/-- `v₁` is an ancestor of `v₂` in `G` (tex line 464). -/
def IsAncestor (E : V → V → Prop) (v₁ v₂ : V) : Prop := Relation.TransGen E v₁ v₂

/-- `G` is acyclic: no vertex reaches itself along a directed path (tex line 370, "DAG"). -/
def Acyclic (E : V → V → Prop) : Prop := ∀ v, ¬ Relation.TransGen E v v

lemma mem_paG {E : V → V → Prop} {v u : V} : u ∈ paG E v ↔ E u v := by
  simp [paG]

lemma mem_ancG {E : V → V → Prop} {v u : V} : u ∈ ancG E v ↔ Relation.TransGen E u v := by
  simp [ancG]

/-- A directed acyclic graph with vertex values. Finiteness of vertices and values,
    and nontriviality of values, are hypotheses on constructions and results rather
    than part of graph identity. In particular, purely graphical results need no
    assumptions on `Val`. -/
structure DAG (V : Type*) where
  edge : V → V → Prop
  Val : V → Type*
  acyclic : Acyclic edge

namespace DAG

/-- Strict ancestry; unlike finset enumeration, this needs no finite vertices. -/
def IsAncestor (G : DAG V) (u v : V) : Prop :=
  BayesianNetwork.IsAncestor G.edge u v

/-- Enumerate the parents of a vertex of a finite graph. -/
noncomputable abbrev parents (G : DAG V) (v : V) : Finset V := paG G.edge v

/-- Enumerate the strict ancestors of a vertex of a finite graph. -/
noncomputable abbrev ancestors (G : DAG V) (v : V) : Finset V := ancG G.edge v

@[simp] theorem mem_parents (G : DAG V) (u v : V) :
    u ∈ G.parents v ↔ G.edge u v := mem_paG

@[simp] theorem mem_ancestors (G : DAG V) (u v : V) :
    u ∈ G.ancestors v ↔ G.IsAncestor u v := mem_ancG

theorem parents_subset_ancestors (G : DAG V) (v : V) :
    G.parents v ⊆ G.ancestors v := by
  intro u hu
  exact (G.mem_ancestors u v).mpr (Relation.TransGen.single ((G.mem_parents u v).mp hu))

omit [Fintype V] in
@[simp] theorem not_isAncestor_self (G : DAG V) (v : V) : ¬ G.IsAncestor v v :=
  G.acyclic v

/-- Finite DAG ancestry supports recursion. No finite or nontrivial vertex-value
    assumption is required; finiteness of vertices is essential here. -/
theorem ancestor_wellFounded (G : DAG V) : WellFounded G.IsAncestor := by
  have : Std.Irrefl (Relation.TransGen G.edge) := ⟨fun v => G.acyclic v⟩
  have : IsTrans V (Relation.TransGen G.edge) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  exact Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen G.edge)

end DAG

variable {Val : V → Type*} [∀ v, Fintype (Val v)] [∀ v, Nontrivial (Val v)]

/-- The full value space `Val = ∏_v Val_v` (tex line 370). -/
abbrev ValProd (Val : V → Type*) : FactoredSpace V := ⟨Val⟩

/-- On a DAG the strict-ancestor relation `TransGen E` is well-founded, which is what makes
    the recursive definition of the node variables `X_v` legitimate. -/
lemma acyclic_wf {E : V → V → Prop} (hG : Acyclic E) :
    WellFounded (Relation.TransGen E) := by
  exact (⟨E, fun _ => Unit, hG⟩ : DAG V).ancestor_wellFounded

/-- Marginal probability `P(x_v) = P({y ∈ Val : y_v = x_v})` (tex line 373). -/
noncomputable def margG (P : PMF (ValProd Val)) (v : V) (xv : Val v) : ENNReal :=
  ∑ x ∈ Finset.univ.filter (fun x : ValProd Val => x v = xv), P x

/-- Conditional probability `P(x_v | x_{pa(v)})`, i.e. `P(x_v ∧ x_{pa(v)}) / P(x_{pa(v)})`
    used in `eq:Bayes-factorizes`.  We encode the factor directly as the conditional value;
    with the usual convention it is `0` when the conditioning event has probability `0`. -/
noncomputable def condFactorG (P : PMF (ValProd Val)) (E : V → V → Prop) (v : V)
    (x : ValProd Val) : ENNReal :=
  (∑ y ∈ Finset.univ.filter
      (fun y : ValProd Val => y v = x v ∧ ∀ u ∈ paG E v, y u = x u), P y) /
  (∑ y ∈ Finset.univ.filter (fun y : ValProd Val => ∀ u ∈ paG E v, y u = x u), P y)

/-- A relation-based conditional-product predicate. This intentionally does not
require acyclicity: embedding vertex values and comparing different edge relations
use the same equation before constructing a bundled DAG. Graph-facing results use
`DAG.Factorizes`.

`P` **factorizes over `G`** (tex eq:Bayes-factorizes, line 376):
    `P(x) = ∏_v P(x_v | x_{pa(v)})` for all `x ∈ Val`. -/
def FactorizesOverG (E : V → V → Prop) (P : PMF (ValProd Val)) : Prop :=
  ∀ x : ValProd Val, P x = ∏ v : V, condFactorG P E v x

/-- A set is **ancestor-closed** if it contains the parents of each of its elements. -/
def AncClosed (E : V → V → Prop) (S : Finset V) : Prop := ∀ w ∈ S, ∀ u ∈ paG E w, u ∈ S

/-- Outside an ancestor-closed set there is always a vertex all of whose parents are inside it. -/
lemma exists_min_notMem (E : V → V → Prop) (hG : Acyclic E) {S : Finset V}
    (_hS : AncClosed E S) (hne : (Finset.univ \ S).Nonempty) :
    ∃ v, v ∉ S ∧ ∀ u ∈ paG E v, u ∈ S := by
  obtain ⟨v0, hv0⟩ := hne
  obtain ⟨v, hvmem, hvmin⟩ :=
    (acyclic_wf hG).has_min {w | w ∉ S} ⟨v0, (Finset.mem_sdiff.mp hv0).2⟩
  refine ⟨v, hvmem, fun u hu => ?_⟩
  by_contra huS
  exact hvmin u huS (Relation.TransGen.single (mem_paG.mp hu))

/-- `A(v) = ⋃_{u ∈ pa(v)} (A(u) ∪ {u})`. -/
lemma ancG_eq_biUnion_paG (E : V → V → Prop) (v : V) :
    ancG E v = (paG E v).biUnion (fun u => ancG E u ∪ {u}) := by
  ext w
  simp only [mem_ancG, Finset.mem_biUnion, Finset.mem_union, mem_ancG, Finset.mem_singleton,
    mem_paG]
  constructor
  · intro h
    obtain ⟨u, hu, huv⟩ := Relation.TransGen.tail'_iff.mp h
    refine ⟨u, huv, ?_⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hu with he | ht
    · exact Or.inr he.symm
    · exact Or.inl ht
  · rintro ⟨u, huv, hu | hu⟩
    · exact hu.tail huv
    · exact hu ▸ Relation.TransGen.single huv

omit [Fintype V] in
/-- An ancestor of `p` is neither `p` nor an ancestor-target of `p`, by acyclicity. -/
private lemma not_anc_of_anc {E : V → V → Prop} (hG : Acyclic E) {w p : V}
    (h : Relation.TransGen E p w) : ¬ (Relation.TransGen E w p ∨ w = p) := by
  rintro (hc | he)
  · exact hG p (h.trans hc)
  · exact hG p (he ▸ h)

namespace DAG

variable (G : DAG V) [∀ v, Fintype (G.Val v)]

/-- A vertex together with a configuration of its parents. -/
abbrev Index := Σ v : V, ((u : ↥(G.parents v)) → G.Val u)

/-- The latent factor at `(v,c)` is definitionally the value type of `v`. -/
abbrev latentSpace : FactoredSpace G.Index := ⟨fun i => G.Val i.1⟩

/-- The observed space of vertex assignments. -/
abbrev valueSpace : FactoredSpace V := ⟨G.Val⟩

/-- The coordinates belonging to vertex `v`. -/
noncomputable def nodeIndices (v : V) : Finset G.Index :=
  Finset.univ.filter (fun i => i.1 = v)

@[simp] theorem mem_nodeIndices {G : DAG V} [∀ v, Fintype (G.Val v)] {v : V} {i : G.Index} :
    i ∈ G.nodeIndices v ↔ i.1 = v := by simp [nodeIndices]

/-- Recursive evaluation of a vertex from the coordinate selected by its parents.
Acyclicity comes from `G`; neither nonempty values nor a cyclic fallback is needed. -/
noncomputable def node (v : V) (ω : G.latentSpace) : G.Val v :=
  G.ancestor_wellFounded.fix
    (fun v ih => ω ⟨v, fun u => ih u.1 (Relation.TransGen.single (mem_paG.mp u.2))⟩) v

omit [∀ v, Fintype (G.Val v)] in
/-- The recursive specification has ordinary definitional coordinate access. -/
theorem node_spec (v : V) (ω : G.latentSpace) :
    G.node v ω = ω ⟨v, fun u => G.node u.1 ω⟩ := by
  conv_lhs => rw [node, WellFounded.fix_eq]
  rfl

/-- Observe all recursively evaluated vertices. -/
noncomputable def observe (ω : G.latentSpace) : G.valueSpace :=
  fun v => G.node v ω

omit [∀ v, Fintype (G.Val v)] in
@[simp] theorem observe_apply (ω : G.latentSpace) (v : V) :
    G.observe ω v = G.node v ω := rfl

/-- The joint variable on a finite set of vertices. -/
noncomputable def nodes (S : Finset V) (ω : G.latentSpace) :
    (v : ↥S) → G.Val v := fun v => G.node v ω

/-- The canonical factored space model of a DAG, with its latent space and node observation map. -/
noncomputable abbrev toFactoredSpaceModel : FactoredSpaceModel G.Index G.valueSpace :=
  ⟨G.latentSpace, G.observe⟩

/-- Push forward a latent distribution along the graph's observation map. -/
noncomputable def observedDistribution (Q : PMF G.latentSpace) : PMF G.valueSpace :=
  G.toFactoredSpaceModel.observe Q

set_option backward.isDefEq.respectTransparency false in
theorem observedDistribution_apply (Q : PMF G.latentSpace) (x : G.valueSpace) :
    G.observedDistribution Q x = ∑ ω ∈ Finset.univ.filter (fun ω => G.observe ω = x), Q ω := by
  classical
  change G.toFactoredSpaceModel.observe Q x = _
  rw [FactoredSpaceModel.observe_apply]
  simp only [toFactoredSpaceModel]
  congr 1
  ext ω
  simp

variable [∀ v, Nontrivial (G.Val v)]

lemma nodeIndices_nonempty (v : V) : (G.nodeIndices v).Nonempty :=
  ⟨⟨v, fun u => Classical.arbitrary (G.Val u)⟩, by simp [nodeIndices]⟩

end DAG

namespace DAG

variable (G : DAG V) [∀ v, Fintype (G.Val v)] [∀ v, Nontrivial (G.Val v)]

/-- The parent-configuration event `{y : y_u = c_u for all u ∈ pa(v)}` of an index
    `i = (v, c)`, as a `Finset` of `G.Val`. -/
noncomputable def paEvent  (i : Index G) : Finset (G.valueSpace) :=
  Finset.univ.filter (fun y : G.valueSpace => ∀ u : {u // u ∈ G.parents i.1}, y u = i.2 u)

/-- The single factor of `τ⁻¹` at index `i = (v, x_{pa(v)})`, as a function of the value
    `a ∈ Val_v`: the conditional probability `P(a ∣ x_{pa(v)})`.

    The paper writes this simply as `P(ω_{v,x_pa(v)} ∣ x_{pa(v)})` (tex line 425), which is
    undefined when `P(x_{pa(v)}) = 0`.  With the usual `x / 0 = 0` convention `τ⁻¹(P)` would
    then fail to be a distribution at all, so on those parent configurations — which are
    `P`-null and hence never seen by `τ` — we use the uniform distribution on `Val_v`
    instead.  This makes every factor a genuine distribution over `Val_v`, so `τ⁻¹(P)` is a
    PMF that factorizes over `Ω^G`, and it agrees with the paper wherever the paper's
    expression is defined. -/
noncomputable def latentFactor  (P : PMF (G.valueSpace))
    (i : Index G) (a : G.Val i.1) : ENNReal :=
  if (∑ y ∈ paEvent G i, P y) = 0 then (Fintype.card (G.Val i.1) : ENNReal)⁻¹
  else (∑ y ∈ (paEvent G i).filter (fun y => y i.1 = a), P y) / (∑ y ∈ paEvent G i, P y)

/-- Each factor of `τ⁻¹` is a probability distribution on `Val_v`. -/
lemma latentFactor_sum  (P : PMF (G.valueSpace)) (i : Index G) :
    ∑ a : G.Val i.1, latentFactor G P i a = 1 := by
  classical
  set den := ∑ y ∈ paEvent G i, P y with hden
  by_cases h : den = 0
  · simp only [latentFactor, ← hden, if_pos h, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Fintype.card (G.Val i.1) : ENNReal) ≠ 0 := by
      simp [Fintype.card_ne_zero (α := G.Val i.1)]
    rw [Finset.card_univ]
    exact ENNReal.mul_inv_cancel hcard (by simp)
  · simp only [latentFactor, ← hden, if_neg h]
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hsplit : ∑ a : G.Val i.1, ∑ y ∈ (paEvent G i).filter (fun y => y i.1 = a), P y = den := by
      rw [hden]
      exact Finset.sum_fiberwise_of_maps_to (fun y _ => Finset.mem_univ (y i.1)) (fun y => P y)
    rw [hsplit]
    have hne : den ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
      calc den ≤ ∑ y : G.valueSpace, P y := Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)
        _ = 1 := by have := P.tsum_coe; rwa [tsum_fintype] at this
    exact ENNReal.mul_inv_cancel h hne

/-- The candidate inverse
    `τ⁻¹(P)(ω) = ∏_{(v,x_{pa(v)}) ∈ I} P(ω_{v,x_{pa(v)}} | x_{pa(v)})` (tex line 424–426),
    with the convention of `latentFactor` on `P`-null parent configurations. -/
noncomputable def latentPMF  (P : PMF (G.valueSpace)) :
    PMF (latentSpace G) :=
  PMF.ofFintype
    (fun ω => ∏ i : Index G, latentFactor G P i (ω i))
    (by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one (fun i _ => latentFactor_sum G P i))

/-- `τ⁻¹(P)` is by construction a product of distributions over the factors `Ω^G_i`,
    hence factorizes over `Ω^G` (tex line 429–430). -/
lemma latentPMF_factorizes  (P : PMF (G.valueSpace)) :
    HasProductFactors (latentPMF G P) :=
  ⟨fun i => PMF.ofFintype (latentFactor G P i) (latentFactor_sum G P i),
   fun ω => by simp [latentPMF, PMF.ofFintype_apply]⟩

-- § Helpers for pomg_preparatory
-- ---------------------------------------------------------------------------

omit [∀ v, Nontrivial (G.Val v)] [∀ v, Fintype (G.Val v)] in
/-- Applying ω at two sigma-type indices with same fst and equal snd gives equal values. -/
private lemma omega_at_congr
    (ω : latentSpace G) (v : V)
    (f g : (u : {u // u ∈ G.parents v}) → G.Val u) (h : f = g) :
    ω (⟨v, f⟩ : Index G) = ω (⟨v, g⟩ : Index G) := by
  cases h
  rfl

omit [∀ v, Nontrivial (G.Val v)] [∀ v, Fintype (G.Val v)] in
/-- `observe ω = x` iff for every vertex `v`, `ω` at the canonical index `⟨v, x_{pa(v)}⟩` equals
    `x v`.  Forward direction needs no induction; backward uses well-founded induction on `G`. -/
private lemma oobs_iff_coord
    (ω : latentSpace G) (x : G.valueSpace) :
    observe G ω = x ↔ ∀ v : V, ω ⟨v, fun u => x u⟩ = x v := by
  constructor
  · intro h v
    have hfun : (fun u : {u // u ∈ G.parents v} => node G u.1 ω) =
                (fun u : {u // u ∈ G.parents v} => x u.1) :=
      funext fun ⟨u, _⟩ => congr_fun h u
    have hgoal : node G v ω = x v := congr_fun h v
    rw [node_spec G] at hgoal
    rw [omega_at_congr G ω v _ _ hfun.symm]; exact hgoal
  · intro h
    ext v; simp only [observe]
    have : Std.Irrefl (Relation.TransGen G.edge) := ⟨fun v => G.acyclic v⟩
    have : IsTrans V (Relation.TransGen G.edge) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
    have wf := Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen G.edge)
    induction v using wf.induction with
    | _ v ih =>
      have hfun : (fun u : {u // u ∈ G.parents v} => node G u.1 ω) =
                  (fun u : {u // u ∈ G.parents v} => x u.1) :=
        funext fun ⟨u, hu⟩ => ih u (Relation.TransGen.single (mem_paG.mp hu))
      rw [node_spec G]; rw [omega_at_congr G ω v _ _ hfun]; exact h v

/-- Core sum/product identity: summing a factorized distribution over a set of ω where a
    collection of coordinates are fixed gives the product of the fixed-coordinate factors. -/
private lemma sum_allfix_prod
    {I : Type*} [Fintype I] {κ : I → Type*} [∀ i, Fintype (κ i)]
    (f : (i : I) → κ i → ENNReal) (hnorm : ∀ i, ∑ a : κ i, f i a = 1)
    (J : Finset I) (c : (j : J) → κ j) [outcomes : Fintype ((i : I) → κ i)] :
    ∑ ω ∈ Finset.univ.filter (fun ω : (i : I) → κ i => ∀ j : J, ω j = c j),
        (∏ i : I, f i (ω i)) = ∏ j : J, f j (c j) := by
  obtain rfl := Subsingleton.elim outcomes (Pi.instFintype (β := κ))
  let g : (i : I) → κ i → ENNReal :=
    fun i y => if hi : i ∈ J then (let j : J := ⟨i, hi⟩; if y = c j then f i y else 0) else f i y
  have hconv : ∑ ω ∈ Finset.univ.filter (fun ω : (i : I) → κ i => ∀ j : J, ω j = c j),
          (∏ i : I, f i (ω i)) = ∑ ω : (i : I) → κ i, ∏ i : I, g i (ω i) := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro ω _; simp only [g]
    split_ifs with h
    · apply Finset.prod_congr rfl; intro i _
      by_cases hi : i ∈ J
      · simp only [dif_pos hi]; have := h ⟨i, hi⟩; simp [this]
      · simp [dif_neg hi]
    · push Not at h; obtain ⟨⟨j, hj⟩, hjne⟩ := h
      symm; apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp only [dif_pos hj]; simp [hjne]
  rw [hconv, ← Fintype.prod_sum, ← Finset.prod_sdiff (Finset.subset_univ J)]
  rw [show ∏ i ∈ Finset.univ \ J, ∑ j : κ i, g i j = 1 from
    Finset.prod_eq_one fun i hi => by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
      simp only [g, dif_neg hi]; exact hnorm i]
  rw [one_mul, ← Finset.prod_coe_sort J]
  apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
  simp only [g, dif_pos hi]
  exact Finset.sum_ite_eq' Finset.univ (c ⟨i, hi⟩) (f i) |>.trans (by simp)

omit [∀ v, Nontrivial (G.Val v)] in
/-- The multi-vertex version of the sum/product identity: fixing coordinates at all
    "diagonal" indices `⟨v, x_{pa(v)}⟩` for `v : V` gives a product over `V`. -/
private lemma sum_vfix_factored  (x : G.valueSpace)
    (Pᵢ : (i : Index G) → PMF ((latentSpace G).Factor i))
    (hnorm : ∀ i : Index G, ∑ a : G.Val i.1, Pᵢ i a = 1) :
    (∑ ω ∈ Finset.univ.filter (fun ω : latentSpace G =>
        ∀ v : V, ω ⟨v, fun u => x u⟩ = x v),
        (∏ i : Index G, Pᵢ i (ω i))) =
    ∏ v : V, Pᵢ ⟨v, fun u => x u⟩ (x v) := by
  let diag : V → Index G := fun v => ⟨v, fun u => x u⟩
  let J : Finset (Index G) := Finset.univ.image diag
  let c : (j : J) → (latentSpace G).Factor j := fun ⟨⟨v, _⟩, _⟩ => x v
  have hfilt : Finset.univ.filter (fun ω : latentSpace G =>
        ∀ v : V, ω (diag v) = x v) =
    Finset.univ.filter (fun ω : latentSpace G => ∀ j : J, ω j = c j) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · intro h ⟨⟨v', pa'⟩, hjJ⟩
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hjJ; simp only [c, diag] at *
      have hv1 : v = v' := (Sigma.ext_iff.mp hv).1; subst hv1
      rw [omega_at_congr G ω v _ _ (heq_iff_eq.mp (Sigma.ext_iff.mp hv).2).symm]; exact h v
    · intro h v; exact h ⟨diag v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩
  rw [hfilt, sum_allfix_prod (fun i => Pᵢ i) hnorm J c]
  let e : V → J := fun v => ⟨diag v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩
  have hinj : Function.Injective e := fun v₁ v₂ h => (Sigma.ext_iff.mp (Subtype.ext_iff.mp h)).1
  have hsurj : Function.Surjective e := fun ⟨⟨v', pa'⟩, hjJ⟩ => by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hjJ
    have hv1 : v = v' := (Sigma.ext_iff.mp hv).1; subst hv1
    exact ⟨v, Subtype.ext hv⟩
  rw [← Fintype.prod_equiv (Equiv.ofBijective e ⟨hinj, hsurj⟩)]
  intro v; simp only [e, c, diag]; rfl

omit [∀ v, Nontrivial (G.Val v)] in
/-- `lemma:pomg_preparatory` (tex line 820–825):
    if `P^Ω` factorizes over `Ω^G`, then `P^Ω(X = x) = ∏_v P^Ω(U_{(v, x_{pa(v)})} = x_v)`,
    where `U_i` is the `i`-th coordinate (background) variable. -/
lemma pomg_preparatory
    (PΩ : PMF (latentSpace G))
    (hfac : HasProductFactors PΩ) (x : G.valueSpace) :
    (∑ ω ∈ Finset.univ.filter (fun ω => observe G ω = x), PΩ ω) =
    ∏ v : V, (∑ ω ∈ Finset.univ.filter
        (fun ω : latentSpace G =>
          ω ⟨v, fun u => x u⟩ = x v), PΩ ω) := by
  obtain ⟨Pᵢ, hP⟩ := hfac
  have hnorm : ∀ i : Index G, ∑ a : G.Val i.1, Pᵢ i a = 1 := fun i => by
    have := (Pᵢ i).tsum_coe; rwa [tsum_fintype] at this
  simp_rw [hP]
  -- Rewrite LHS filter using oobs_iff_coord
  rw [Finset.filter_congr (fun ω _ => oobs_iff_coord G ω x)]
  -- Apply sum_vfix_factored for the LHS
  rw [sum_vfix_factored G x Pᵢ hnorm]
  -- Compute each RHS factor: ∑ ω with ω ⟨v, fun u => x u⟩ = x v, ∏ i, Pᵢ i (ω i) = Pᵢ … (x v)
  apply Finset.prod_congr rfl; intro v _
  -- Use sum_allfix_prod with singleton set J = {⟨v, fun u => x u⟩}
  let j₀ : Index G := ⟨v, fun u => x u⟩
  let J₀ : Finset (Index G) := {j₀}
  -- c₀ : (j : J₀) → (latentSpace G).Factor j = G.Val j.val.1.
  -- Since j.val = j₀ (only element), j.val.1 = v, so x j.val.1 : G.Val j.val.1 = latentSpace j.val
  let c₀ : (j : J₀) → (latentSpace G).Factor j := fun ⟨i, _⟩ => x i.1
  have hfilt_eq : Finset.univ.filter (fun ω : latentSpace G =>
        ω j₀ = x v) =
    Finset.univ.filter (fun ω : latentSpace G =>
        ∀ j : J₀, ω j = c₀ j) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, J₀, c₀, j₀]
    constructor
    · intro h ⟨i, hi⟩
      have : i = j₀ := Finset.mem_singleton.mp hi
      subst this; exact h
    · intro h; exact h ⟨_, Finset.mem_singleton_self _⟩
  rw [hfilt_eq, sum_allfix_prod (fun i => Pᵢ i) hnorm J₀ c₀]
  simp; rfl

omit [∀ v, Nontrivial (G.Val v)] in
/-- `τ(P^Ω)(x) = ∏_v P^Ω_{(v, x_{pa(v)})}(x_v)`: the explicit product form of `τ` for a
    factorizing `P^Ω` (`lemma:pomg_preparatory`, tex ~820, combined with `sum_allfix_prod`). -/
lemma observedDistribution_eq_prod
    (PΩ : PMF (latentSpace G))
    {Pᵢ : ∀ i : Index G, PMF ((latentSpace G).Factor i)}
    (hP : ∀ ω, PΩ ω = ∏ i, Pᵢ i (ω i)) (x : G.valueSpace) :
    observedDistribution G PΩ x = ∏ v : V, Pᵢ ⟨v, fun u => x u⟩ (x v) := by
  have hnorm : ∀ i : Index G, ∑ a : G.Val i.1, Pᵢ i a = 1 := fun i => by
    have := (Pᵢ i).tsum_coe; rwa [tsum_fintype] at this
  have h1 : observedDistribution G PΩ x = ∑ ω ∈ Finset.univ.filter (fun ω => observe G ω = x), PΩ ω := by
    simp [observedDistribution_apply]
  rw [h1, pomg_preparatory G PΩ ⟨Pᵢ, hP⟩ x]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  simp_rw [hP]
  let j₀ : Index G := ⟨v, fun u => x u⟩
  let J₀ : Finset (Index G) := {j₀}
  let c₀ : (j : J₀) → (latentSpace G).Factor j := fun ⟨i, _⟩ => x i.1
  have hfilt_eq : Finset.univ.filter (fun ω : latentSpace G =>
        ω j₀ = x v) =
      Finset.univ.filter (fun ω : latentSpace G =>
        ∀ j : J₀, ω j = c₀ j) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, J₀, c₀, j₀]
    constructor
    · intro h ⟨i, hi⟩
      have : i = j₀ := Finset.mem_singleton.mp hi
      subst this; exact h
    · intro h; exact h ⟨_, Finset.mem_singleton_self _⟩
  rw [hfilt_eq, sum_allfix_prod (fun i => Pᵢ i) hnorm J₀ c₀]
  simp; rfl

-- ---------------------------------------------------------------------------
-- § Marginalizing out non-ancestors
-- ---------------------------------------------------------------------------

omit [∀ v, Nontrivial (G.Val v)] in
/-- Summing the product `∏_w m⟨w, y_{pa(w)}⟩(y_w)` over all completions of an assignment that is
    fixed on an ancestor-closed set `S` leaves exactly the `S`-part of the product.  This is the
    "sum out the non-ancestors" step behind `lemma:taubijective` (tex ~845–855). -/
lemma sum_fix_ancestral
    (m : ∀ i : Index G, PMF ((latentSpace G).Factor i))
    (hnorm : ∀ i : Index G, ∑ a : G.Val i.1, m i a = 1)
    (S : Finset V) (hS : AncClosed G.edge S) (z : G.valueSpace) :
    (∑ y ∈ Finset.univ.filter (fun y : G.valueSpace => ∀ w ∈ S, y w = z w),
        ∏ w : V, m ⟨w, fun u => y u⟩ (y w))
      = ∏ w ∈ S, m ⟨w, fun u => z u⟩ (z w) := by
  suffices H : ∀ n : ℕ, ∀ S : Finset V, (Finset.univ \ S).card = n → AncClosed G.edge S →
      ∀ z : G.valueSpace,
      (∑ y ∈ Finset.univ.filter (fun y : G.valueSpace => ∀ w ∈ S, y w = z w),
        ∏ w : V, m ⟨w, fun u => y u⟩ (y w))
      = ∏ w ∈ S, m ⟨w, fun u => z u⟩ (z w) from H _ S rfl hS z
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hcard hS z
    rcases Finset.eq_empty_or_nonempty (Finset.univ \ S) with hE | hne
    · -- `S = V`: the constraint pins `y = z`
      have hSuniv : S = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        intro w
        by_contra hw
        have hmem : w ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
        rw [hE] at hmem
        exact Finset.notMem_empty w hmem
      subst hSuniv
      rw [show Finset.univ.filter (fun y : G.valueSpace => ∀ w ∈ Finset.univ, y w = z w) = {z} from by
        ext y
        constructor
        · intro hy
          simp only [Finset.mem_filter] at hy
          exact Finset.mem_singleton.mpr (funext (fun w => hy.2 w (Finset.mem_univ w)))
        · intro hy
          rw [Finset.mem_singleton] at hy
          subst hy
          simp [Finset.mem_filter]]
      simp
    · -- peel off a vertex outside `S` all of whose parents are inside `S`
      obtain ⟨v, hvS, hvpa⟩ := exists_min_notMem G.edge G.acyclic hS hne
      set S' : Finset V := insert v S with hS'
      have hS'anc : AncClosed G.edge S' := by
        intro w hw u hu
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Finset.mem_insert_of_mem (hvpa u hu)
        · exact Finset.mem_insert_of_mem (hS w hw u hu)
      have hcard' : (Finset.univ \ S').card < n := by
        rw [← hcard, hS']
        refine Finset.card_lt_card ⟨fun w hw => ?_, ?_⟩
        · rw [Finset.mem_sdiff] at hw ⊢
          exact ⟨hw.1, fun hc => hw.2 (Finset.mem_insert_of_mem hc)⟩
        · intro hsub
          exact absurd (hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩))
            (by simp [Finset.mem_sdiff])
      -- fiber the sum over the value at `v`
      have hfib : (∑ y ∈ Finset.univ.filter (fun y : G.valueSpace => ∀ w ∈ S, y w = z w),
            ∏ w : V, m ⟨w, fun u => y u⟩ (y w))
          = ∑ a : G.Val v, ∑ y ∈ Finset.univ.filter
              (fun y : G.valueSpace => ∀ w ∈ S', y w = Function.update z v a w),
            ∏ w : V, m ⟨w, fun u => y u⟩ (y w) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun y : G.valueSpace => y v) (t := Finset.univ)
          (fun y _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS', Finset.mem_insert]
        constructor
        · rintro ⟨hy, hva⟩ w (rfl | hw)
          · simpa using hva
          · rw [Function.update_of_ne (fun (hc : w = v) => hvS (hc ▸ hw))]; exact hy w hw
        · intro h
          refine ⟨fun w hw => ?_, ?_⟩
          · have := h w (Or.inr hw)
            rwa [Function.update_of_ne (fun (hc : w = v) => hvS (hc ▸ hw))] at this
          · simpa using h v (Or.inl rfl)
      rw [hfib]
      have hstep : ∀ a : G.Val v,
          (∑ y ∈ Finset.univ.filter
              (fun y : G.valueSpace => ∀ w ∈ S', y w = Function.update z v a w),
            ∏ w : V, m ⟨w, fun u => y u⟩ (y w))
          = (∏ w ∈ S, m ⟨w, fun u => z u⟩ (z w)) * m ⟨v, fun u => z u⟩ a := by
        intro a
        rw [ih _ hcard' S' rfl hS'anc (Function.update z v a), hS',
          Finset.prod_insert hvS, mul_comm]
        apply congrArg₂ (· * ·)
        · refine Finset.prod_congr rfl (fun w hw => ?_)
          have hzw : Function.update z v a w = z w :=
            Function.update_of_ne (fun (hc : w = v) => hvS (hc ▸ hw)) _ _
          have hzpa : (fun u : {u // u ∈ G.parents w} => Function.update z v a ↑u)
              = (fun u : {u // u ∈ G.parents w} => z u) :=
            funext (fun u => Function.update_of_ne
              (fun (hc : (↑u : V) = v) => hvS (hc ▸ hS w hw ↑u u.2)) _ _)
          rw [hzw, hzpa]
        · have hzpa : (fun u : {u // u ∈ G.parents v} => Function.update z v a ↑u)
              = (fun u : {u // u ∈ G.parents v} => z u) :=
            funext (fun u => Function.update_of_ne
              (fun (hc : (↑u : V) = v) => hvS (hc ▸ hvpa ↑u u.2)) _ _)
          rw [hzpa, Function.update_self]
      simp_rw [hstep]
      rw [← Finset.mul_sum, hnorm ⟨v, fun u => z u⟩, mul_one]

omit [∀ v, Nontrivial (G.Val v)] in
/-- Fibred form of `sum_fix_ancestral`: a sum of the product over an event that only constrains
    the coordinates in an ancestor-closed set `S` collapses to a sum, over the representatives
    that agree with `x` off `S`, of the `S`-part of the product. -/
lemma sum_fix_ancestral_fiber
    (m : ∀ i : Index G, PMF ((latentSpace G).Factor i))
    (hnorm : ∀ i : Index G, ∑ a : G.Val i.1, m i a = 1)
    (S : Finset V) (hS : AncClosed G.edge S) (x : G.valueSpace) (p : G.valueSpace → Prop)
    [DecidablePred p]
    (hp : ∀ y y' : G.valueSpace, (∀ w ∈ S, y w = y' w) → (p y ↔ p y')) :
    (∑ y ∈ Finset.univ.filter p, ∏ w : V, m ⟨w, fun u => y u⟩ (y w))
      = ∑ c ∈ Finset.univ.filter (fun c : G.valueSpace => (∀ w, w ∉ S → c w = x w) ∧ p c),
          ∏ w ∈ S, m ⟨w, fun u => c u⟩ (c w) := by
  classical
  set ρ : G.valueSpace → G.valueSpace := fun y w => if w ∈ S then y w else x w with hρ
  have hfib : ∀ (y c : G.valueSpace), ρ y = c ↔ ((∀ w ∈ S, y w = c w) ∧ ∀ w, w ∉ S → c w = x w) := by
    intro y c
    constructor
    · intro h
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · have := congrFun h w; simpa [hρ, hw] using this
      · have := congrFun h w; simp only [hρ, if_neg hw] at this; exact this.symm
    · rintro ⟨h1, h2⟩
      funext w
      by_cases hw : w ∈ S
      · simp only [hρ, if_pos hw]; exact h1 w hw
      · simp only [hρ, if_neg hw]; exact (h2 w hw).symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := ρ) (t := Finset.univ)
    (fun y _ => Finset.mem_univ _), Finset.sum_filter]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  by_cases hQ : (∀ w, w ∉ S → c w = x w) ∧ p c
  · rw [if_pos hQ]
    rw [show (Finset.univ.filter p).filter (fun y => ρ y = c)
        = Finset.univ.filter (fun y : G.valueSpace => ∀ w ∈ S, y w = c w) from by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfib]
      exact ⟨fun h => h.2.1, fun h => ⟨(hp y c h).mpr hQ.2, h, hQ.1⟩⟩]
    exact sum_fix_ancestral G m hnorm S hS c
  · rw [if_neg hQ]
    refine Finset.sum_eq_zero (fun y hy => absurd ?_ hQ)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfib] at hy
    exact ⟨hy.2.2, (hp y c hy.2.1).mp hy.1⟩

omit [∀ v, Nontrivial (G.Val v)] in
/-- The codomain part of `lemma:taubijective`: `τ(P^Ω) ∈ Δ*(G)` whenever `P^Ω` factorizes. -/
lemma observedDistribution_factorizes_of_product
    (PΩ : PMF (latentSpace G)) (hfac : HasProductFactors PΩ) :
    FactorizesOverG G.edge (observedDistribution G PΩ) := by
  obtain ⟨Pᵢ, hP⟩ := hfac
  have hnorm : ∀ i : Index G, ∑ a : G.Val i.1, Pᵢ i a = 1 := fun i => by
    have := (Pᵢ i).tsum_coe; rwa [tsum_fintype] at this
  intro x
  set fac : V → ENNReal := fun v => Pᵢ ⟨v, fun u => x u⟩ (x v) with hfac'
  set Dv : V → ENNReal := fun v =>
    ∑ y ∈ Finset.univ.filter (fun y : G.valueSpace => ∀ u ∈ G.parents v, y u = x u), observedDistribution G PΩ y
    with hDv
  set Nv : V → ENNReal := fun v =>
    ∑ y ∈ Finset.univ.filter
      (fun y : G.valueSpace => y v = x v ∧ ∀ u ∈ G.parents v, y u = x u), observedDistribution G PΩ y with hNv
  -- The key identity `N_v = P_{(v,x_pa(v))}(x_v) · D_v`.
  have hkey : ∀ v : V, Nv v = fac v * Dv v := by
    intro v
    set A : Finset V := ancG G.edge v with hA
    have hvA : v ∉ A := fun hc => G.acyclic v (mem_ancG.mp hc)
    have hpaA : ∀ u ∈ G.parents v, u ∈ A :=
      fun u hu => mem_ancG.mpr (Relation.TransGen.single (mem_paG.mp hu))
    have hAanc : AncClosed G.edge A := by
      intro w hw u hu
      exact mem_ancG.mpr ((Relation.TransGen.single (mem_paG.mp hu)).trans (mem_ancG.mp hw))
    have hA'anc : AncClosed G.edge (insert v A) := by
      intro w hw u hu
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_insert_of_mem (hpaA u hu)
      · exact Finset.mem_insert_of_mem (hAanc w hw u hu)
    -- the two constraint predicates only look at `A` resp. `insert v A`
    have hpD : ∀ y y' : G.valueSpace, (∀ w ∈ A, y w = y' w) →
        ((∀ u ∈ G.parents v, y u = x u) ↔ ∀ u ∈ G.parents v, y' u = x u) := by
      intro y y' h
      constructor
      · intro hy u hu; rw [← h u (hpaA u hu)]; exact hy u hu
      · intro hy u hu; rw [h u (hpaA u hu)]; exact hy u hu
    have hpN : ∀ y y' : G.valueSpace, (∀ w ∈ insert v A, y w = y' w) →
        ((y v = x v ∧ ∀ u ∈ G.parents v, y u = x u)
          ↔ (y' v = x v ∧ ∀ u ∈ G.parents v, y' u = x u)) := by
      intro y y' h
      have hA'' : ∀ w ∈ A, y w = y' w := fun w hw => h w (Finset.mem_insert_of_mem hw)
      rw [h v (Finset.mem_insert_self v A)]
      exact and_congr_right (fun _ => hpD y y' hA'')
    have htau : ∀ y : G.valueSpace,
        observedDistribution G PΩ y = ∏ w : V, Pᵢ ⟨w, fun u => y u⟩ (y w) :=
      fun y => observedDistribution_eq_prod G PΩ hP y
    -- both sums collapse to sums over the same representative set
    have hCeq : Finset.univ.filter (fun c : G.valueSpace =>
          (∀ w, w ∉ insert v A → c w = x w) ∧ (c v = x v ∧ ∀ u ∈ G.parents v, c u = x u))
        = Finset.univ.filter (fun c : G.valueSpace =>
          (∀ w, w ∉ A → c w = x w) ∧ ∀ u ∈ G.parents v, c u = x u) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨h1, hv, h2⟩
        exact ⟨fun w hw => by
          by_cases hwv : w = v
          · exact hwv ▸ hv
          · exact h1 w ⟨hwv, hw⟩, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun w hw => h1 w hw.2, h1 v hvA, h2⟩
    have hDrw : Dv v
        = ∑ c ∈ Finset.univ.filter (fun c : G.valueSpace =>
            (∀ w, w ∉ A → c w = x w) ∧ ∀ u ∈ G.parents v, c u = x u),
          ∏ w ∈ A, Pᵢ ⟨w, fun u => c u⟩ (c w) := by
      rw [hDv]
      simp only []
      rw [Finset.sum_congr rfl (fun y _ => htau y)]
      exact sum_fix_ancestral_fiber G Pᵢ hnorm A hAanc x _ hpD
    have hNrw : Nv v
        = ∑ c ∈ Finset.univ.filter (fun c : G.valueSpace =>
            (∀ w, w ∉ A → c w = x w) ∧ ∀ u ∈ G.parents v, c u = x u),
          ∏ w ∈ insert v A, Pᵢ ⟨w, fun u => c u⟩ (c w) := by
      rw [hNv]
      simp only []
      rw [Finset.sum_congr rfl (fun y _ => htau y)]
      rw [sum_fix_ancestral_fiber G Pᵢ hnorm (insert v A) hA'anc x _ hpN, hCeq]
    rw [hDrw, hNrw, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [Finset.prod_insert hvA]
    apply congrArg (fun p => p * _)
    rw [hfac']
    have hcv : c v = x v := hc.1 v hvA
    have hcpa : (fun u : {u // u ∈ G.parents v} => c u) = (fun u : {u // u ∈ G.parents v} => x u) :=
      funext (fun u => hc.2 ↑u u.2)
    rw [hcv, hcpa]
  -- Now assemble the factorization.
  by_cases hD : ∀ v : V, Dv v ≠ 0
  · have hcond : ∀ v : V, condFactorG (observedDistribution G PΩ) G.edge v x = fac v := by
      intro v
      rw [condFactorG]
      show Nv v / Dv v = fac v
      rw [hkey v]
      rw [mul_div_assoc, ENNReal.div_self (hD v) ?_, mul_one]
      refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
      rw [hDv]
      calc (∑ y ∈ Finset.univ.filter (fun y : G.valueSpace => ∀ u ∈ G.parents v, y u = x u),
              observedDistribution G PΩ y)
          ≤ ∑ y : G.valueSpace, observedDistribution G PΩ y :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)
        _ = 1 := by have := (observedDistribution G PΩ).tsum_coe; rwa [tsum_fintype] at this
    simp only [hcond]
    exact observedDistribution_eq_prod G PΩ hP x
  · push Not at hD
    obtain ⟨v₀, hv₀⟩ := hD
    have hxD : observedDistribution G PΩ x ≤ Dv v₀ := by
      rw [hDv]
      exact Finset.single_le_sum (f := fun y => observedDistribution G PΩ y) (fun _ _ => zero_le)
        (by simp [Finset.mem_filter])
    have hN0 : Nv v₀ = 0 := by rw [hkey v₀, hv₀, mul_zero]
    have hcond0 : condFactorG (observedDistribution G PΩ) G.edge v₀ x = 0 := by
      rw [condFactorG]
      show Nv v₀ / Dv v₀ = 0
      rw [hN0, ENNReal.zero_div]
    rw [Finset.prod_eq_zero (Finset.mem_univ v₀) hcond0]
    exact le_antisymm (hv₀ ▸ hxD) zero_le

/-- `τ⁻¹` is a genuine right inverse of `τ`: `τ(τ⁻¹(P)) = P` for every `P` that factorizes
    over `G` (tex ~895–905).

    The proof avoids the paper's division by (possibly zero) parent probabilities: every factor
    of `P(x) = ∏_v P(x_v ∣ x_{pa(v)})` is *at most* the corresponding factor of `τ(τ⁻¹(P))(x)`
    — they agree unless `P(x_{pa(v)}) = 0`, where the left factor is `0` and the right one is the
    uniform fallback — so `P ≤ τ(τ⁻¹(P))` pointwise; two probability distributions ordered
    pointwise are equal. -/
lemma observedDistribution_latentPMF  (P : PMF (G.valueSpace))
    (hP : FactorizesOverG G.edge P) : observedDistribution G (latentPMF G P) = P := by
  set Q : PMF (G.valueSpace) := observedDistribution G (latentPMF G P) with hQdef
  have hQ : ∀ x : G.valueSpace, Q x = ∏ v : V, latentFactor G P ⟨v, fun u => x u⟩ (x v) := by
    intro x
    rw [hQdef]
    refine (observedDistribution_eq_prod G (latentPMF G P)
      (Pᵢ := fun i => PMF.ofFintype (latentFactor G P i) (latentFactor_sum G P i))
      (fun ω => by simp [latentPMF, PMF.ofFintype_apply]) x).trans ?_
    exact Finset.prod_congr rfl (fun v _ => by simp [PMF.ofFintype_apply])
  -- The `v`-th factor of `P` is at most the `v`-th factor of `Q`.
  have hfac : ∀ (x : G.valueSpace) (v : V),
      condFactorG P G.edge v x ≤ latentFactor G P ⟨v, fun u => x u⟩ (x v) := by
    intro x v
    have hden : (∑ y ∈ paEvent G (⟨v, fun u => x u⟩ : Index G), P y)
        = ∑ y ∈ Finset.univ.filter (fun y : G.valueSpace => ∀ u ∈ G.parents v, y u = x u), P y := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y
      simp only [paEvent, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall]
    have hnum : (∑ y ∈ (paEvent G (⟨v, fun u => x u⟩ : Index G)).filter
          (fun y => y v = x v), P y)
        = ∑ y ∈ Finset.univ.filter
            (fun y : G.valueSpace => y v = x v ∧ ∀ u ∈ G.parents v, y u = x u), P y := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y
      simp only [paEvent, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall]
      tauto
    rw [latentFactor, condFactorG]
    by_cases h : (∑ y ∈ paEvent G (⟨v, fun u => x u⟩ : Index G), P y) = 0
    · rw [if_pos h]
      rw [hden] at h
      have hnum0 : (∑ y ∈ Finset.univ.filter
          (fun y : G.valueSpace => y v = x v ∧ ∀ u ∈ G.parents v, y u = x u), P y) = 0 := by
        refine le_antisymm ?_ zero_le
        rw [← h]
        refine Finset.sum_le_sum_of_subset (fun y hy => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact hy.2
      rw [hnum0, h]
      simp
    · rw [if_neg h, hden, hnum]
  have hle : ∀ x : G.valueSpace, P x ≤ Q x := by
    intro x
    rw [hQ x, hP x]
    exact Finset.prod_le_prod (fun _ _ => zero_le) (fun v _ => hfac x v)
  -- Two PMFs ordered pointwise on a finite type are equal.
  have hsum : ∀ R : PMF (G.valueSpace), ∑ x : G.valueSpace, (R x).toReal = 1 := by
    intro R
    rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top _ _)]
    have := R.tsum_coe; rw [tsum_fintype] at this; rw [this, ENNReal.toReal_one]
  have hreal : ∀ x : G.valueSpace, (P x).toReal = (Q x).toReal := by
    refine fun x => (Finset.sum_eq_sum_iff_of_le
      (fun y _ => ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) |>.mpr
        (hle y))).mp (by rw [hsum P, hsum Q]) x (Finset.mem_univ x)
  ext x
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    (hreal x).symm

omit [∀ v, Nontrivial (G.Val v)] [∀ v, Fintype (G.Val v)] in
/-- `X_w` reads only the factors indexed by `w` and its ancestors: two outcomes that agree on
    all indices whose vertex is `w` or an ancestor of `w` give the same value. -/
lemma node_agree
    (ω₁ ω₂ : latentSpace G) (w : V)
    (h : ∀ i : Index G, (Relation.TransGen G.edge i.1 w ∨ i.1 = w) → ω₁ i = ω₂ i) :
    node G w ω₁ = node G w ω₂ := by
  refine (G.ancestor_wellFounded).induction
    (C := fun w => (∀ i : Index G, (Relation.TransGen G.edge i.1 w ∨ i.1 = w) → ω₁ i = ω₂ i) →
      node G w ω₁ = node G w ω₂) w ?_ h
  intro w ih hw
  rw [node_spec G, node_spec G]
  have hcfg : (fun u : {u // u ∈ G.parents w} => node G u.1 ω₁)
      = (fun u : {u // u ∈ G.parents w} => node G u.1 ω₂) := by
    funext u
    have hEu : Relation.TransGen G.edge u.1 w := Relation.TransGen.single (mem_paG.mp u.2)
    refine ih u.1 hEu (fun i hi => hw i ?_)
    rcases hi with hi | hi
    · exact Or.inl (hi.trans hEu)
    · exact Or.inl (hi ▸ hEu)
  rw [hcfg]
  exact hw ⟨w, _⟩ (Or.inr rfl)

omit [∀ v, Nontrivial (G.Val v)] in
/-- Membership in `⋃_{u ∈ A(v) ∪ {v}} I_u` is membership of the index's vertex. -/
lemma mem_ancBiUnion {v : V} {i : Index G} :
    i ∈ (G.ancestors v ∪ {v}).biUnion (nodeIndices G) ↔ (Relation.TransGen G.edge i.1 v ∨ i.1 = v) := by
  simp only [Finset.mem_biUnion, mem_nodeIndices, Finset.mem_union, mem_ancG, Finset.mem_singleton]
  exact ⟨fun ⟨u, hu, hiu⟩ => hiu ▸ hu, fun h => ⟨i.1, h, rfl⟩⟩

omit [∀ v, Nontrivial (G.Val v)] [∀ v, Fintype (G.Val v)] in
/-- Changing `ω` at a single index whose vertex `w` is neither `p` nor an ancestor of `p`
    leaves `X_p` unchanged. -/
lemma node_update
    (ω : latentSpace G) (p w : V)
    (hw : ¬ (Relation.TransGen G.edge w p ∨ w = p))
    (d : (u : {u // u ∈ G.parents w}) → G.Val u) (a : G.Val w) :
    node G p (Function.update ω (⟨w, d⟩ : Index G) a) = node G p ω := by
  refine node_agree G _ _ p (fun i hi => ?_)
  refine Function.update_of_ne ?_ _ _
  rintro rfl
  exact hw hi

lemma history_construction  (v : V) :
    ℋ (node G v) (Set.univ) = (G.ancestors v ∪ {v}).biUnion (nodeIndices G) := by
  -- `⊆`: the ancestor indices generate `X_w`, for every `w`.
  have hgen : ∀ w : V,
      Generates ((G.ancestors w ∪ {w}).biUnion (nodeIndices G)) (node G w) Set.univ := by
    intro w
    exact ⟨fun _ _ _ _ => Set.mem_univ _, fun ω₁ ω₂ _ _ hag =>
      node_agree G ω₁ ω₂ w (fun i hi => hag i ((mem_ancBiUnion G).mpr hi))⟩
  -- `⊇`, step 1: every index `⟨w, c⟩` lies in `ℋ(X_w)`.
  have hIv : ∀ (w : V) (c : (u : {u // u ∈ G.parents w}) → G.Val u),
      (⟨w, c⟩ : Index G) ∈ ℋ (node G w) Set.univ := by
    intro w c
    set x : G.valueSpace :=
      fun p => if h : p ∈ G.parents w then c ⟨p, h⟩ else Classical.arbitrary _ with hx
    set ω₀ : latentSpace G := fun i => x i.1 with hω₀
    have hX₀ : ∀ p : V, node G p ω₀ = x p :=
      fun p => congrFun ((oobs_iff_coord G ω₀ x).mpr (fun _ => rfl)) p
    obtain ⟨a, b, hab⟩ := exists_pair_ne (G.Val w)
    have hcfg : ∀ t : G.Val w,
        (fun u : {u // u ∈ G.parents w} =>
          node G u.1 (Function.update ω₀ (⟨w, c⟩ : Index G) t)) = c := by
      intro t
      funext u
      rw [node_update G ω₀ u.1 w
        (not_anc_of_anc G.acyclic (Relation.TransGen.single (mem_paG.mp u.2))) c t, hX₀]
      simp only [hx, dif_pos u.2]
    have hval : ∀ t : G.Val w,
        node G w (Function.update ω₀ (⟨w, c⟩ : Index G) t) = t := by
      intro t
      rw [node_spec G, hcfg t]
      exact Function.update_self _ _ _
    refine mem_history_of_pair _ _ _ (Function.update ω₀ (⟨w, c⟩ : Index G) a)
      (Function.update ω₀ (⟨w, c⟩ : Index G) b) (Set.mem_univ _) (Set.mem_univ _)
      (fun i hi => by rw [Function.update_of_ne hi, Function.update_of_ne hi]) ?_
    rw [hval a, hval b]; exact hab
  -- `⊇`, step 2: a set generating `X_w` also generates `X_u` for every parent `u` of `w`.
  have hmono : ∀ (w u : V), u ∈ G.parents w →
      ℋ (node G u) Set.univ ⊆ ℋ (node G w) Set.univ := by
    intro w u hu i₀ hi₀
    rw [mem_history_iff] at hi₀ ⊢
    intro J hJ
    refine hi₀ J ⟨fun _ _ _ _ => Set.mem_univ _, fun ω₁ ω₂ _ _ hag => ?_⟩
    by_contra hne
    set cfg₁ : (p : {p // p ∈ G.parents w}) → G.Val p := fun p => node G p.1 ω₁ with hc₁
    set cfg₂ : (p : {p // p ∈ G.parents w}) → G.Val p := fun p => node G p.1 ω₂ with hc₂
    have hfun : cfg₁ ≠ cfg₂ := fun h => hne (congrFun h ⟨u, hu⟩)
    have hcfgne : (⟨w, cfg₁⟩ : Index G) ≠ ⟨w, cfg₂⟩ := by
      intro h
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
      exact hfun h
    obtain ⟨a, b, hab⟩ := exists_pair_ne (G.Val w)
    -- The doubly-updated outcomes keep every parent value and force `X_w` to `a` resp. `b`.
    have hpar : ∀ (ω : latentSpace G) (p : {p // p ∈ G.parents w}),
        node G p.1
          (Function.update (Function.update ω (⟨w, cfg₁⟩ : Index G) a)
            (⟨w, cfg₂⟩ : Index G) b) = node G p.1 ω := by
      intro ω p
      have hnp := not_anc_of_anc G.acyclic (Relation.TransGen.single (mem_paG.mp p.2))
      rw [node_update G _ p.1 w hnp cfg₂ b, node_update G _ p.1 w hnp cfg₁ a]
    have hX1 : node G w
        (Function.update (Function.update ω₁ (⟨w, cfg₁⟩ : Index G) a)
          (⟨w, cfg₂⟩ : Index G) b) = a := by
      rw [node_spec G,
        show (fun p : {p // p ∈ G.parents w} => node G p.1
            (Function.update (Function.update ω₁ (⟨w, cfg₁⟩ : Index G) a)
              (⟨w, cfg₂⟩ : Index G) b)) = cfg₁ from funext (fun p => hpar ω₁ p),
        Function.update_of_ne hcfgne, Function.update_self]
    have hX2 : node G w
        (Function.update (Function.update ω₂ (⟨w, cfg₁⟩ : Index G) a)
          (⟨w, cfg₂⟩ : Index G) b) = b := by
      rw [node_spec G,
        show (fun p : {p // p ∈ G.parents w} => node G p.1
            (Function.update (Function.update ω₂ (⟨w, cfg₁⟩ : Index G) a)
              (⟨w, cfg₂⟩ : Index G) b)) = cfg₂ from funext (fun p => hpar ω₂ p),
        Function.update_self]
    have hagree' : ∀ i ∈ J,
        Function.update (Function.update ω₁ (⟨w, cfg₁⟩ : Index G) a)
          (⟨w, cfg₂⟩ : Index G) b i
        = Function.update (Function.update ω₂ (⟨w, cfg₁⟩ : Index G) a)
          (⟨w, cfg₂⟩ : Index G) b i := by
      intro i hi
      by_cases h2 : i = (⟨w, cfg₂⟩ : Index G)
      · subst h2; rw [Function.update_self, Function.update_self]
      by_cases h1 : i = (⟨w, cfg₁⟩ : Index G)
      · subst h1
        rw [Function.update_of_ne h2, Function.update_of_ne h2,
          Function.update_self, Function.update_self]
      · rw [Function.update_of_ne h2, Function.update_of_ne h2,
          Function.update_of_ne h1, Function.update_of_ne h1]
        exact hag i hi
    have hcon := hJ.2 _ _ (Set.mem_univ _) (Set.mem_univ _) hagree'
    rw [hX1, hX2] at hcon
    exact hab hcon
  -- Combine the two inclusions, by well-founded induction on the DAG.
  refine Finset.Subset.antisymm (history_minimal _ _ _ (hgen v)) ?_
  refine (G.ancestor_wellFounded).induction
    (C := fun w => (G.ancestors w ∪ {w}).biUnion (nodeIndices G) ⊆ ℋ (node G w) Set.univ) v ?_
  intro w ih i hi
  rw [mem_ancBiUnion] at hi
  obtain ⟨p, d⟩ := i
  simp only at hi
  rcases hi with hi | hi
  · obtain ⟨u, hu, hpu⟩ := Finset.mem_biUnion.mp
      ((ancG_eq_biUnion_paG G.edge w) ▸ (mem_ancG.mpr hi))
    have hpu' : Relation.TransGen G.edge p u ∨ p = u := by
      rcases Finset.mem_union.mp hpu with h | h
      · exact Or.inl (mem_ancG.mp h)
      · exact Or.inr (Finset.mem_singleton.mp h)
    exact hmono w u hu
      (ih u (Relation.TransGen.single (mem_paG.mp hu)) ((mem_ancBiUnion G).mpr hpu'))
  · subst hi; exact hIv p d


-- ---------------------------------------------------------------------------
-- § Factorization property (prop:distributionconstruction, tex line 444–447)
-- ---------------------------------------------------------------------------

/-- Factorization by the conditional parent factors of this graph. -/
def Factorizes (P : PMF G.valueSpace) : Prop := FactorizesOverG G.edge P

/-- A canonical factorizing latent distribution, with uniform factors on null
parent configurations. This witness does not enter the model's identity. -/
noncomputable def latentDistribution (P : PMF G.valueSpace) :
    FactorizingDistribution (Ω := G.latentSpace) :=
  ⟨latentPMF G P, (factorizes_iff_hasProductFactors _).2 (latentPMF_factorizes G P)⟩

omit [∀ v, Nontrivial (G.Val v)] in
/-- Every factorizing latent distribution induces a distribution factorizing over G. -/
theorem observedDistribution_factorizes (Q : FactorizingDistribution (Ω := G.latentSpace)) :
    G.Factorizes (G.observedDistribution Q.pmf) := by
  exact observedDistribution_factorizes_of_product G Q.pmf
    ((factorizes_iff_hasProductFactors _).1 Q.factorizes)

/-- The canonical latent distribution recovers every graph-factorizing distribution. -/
theorem observedDistribution_latentDistribution (P : PMF G.valueSpace) (hP : G.Factorizes P) :
    G.observedDistribution (G.latentDistribution P).pmf = P := by
  exact observedDistribution_latentPMF G P hP

/-- The observation map sends factorizing latent laws onto the graph-factorizing
laws; the canonical latent distribution is a right inverse on that set. -/
theorem observedDistribution_surjOn :
    Set.MapsTo G.observedDistribution {Q | _root_.Factorizes Q} {P | G.Factorizes P} ∧
    Set.MapsTo (fun P => (G.latentDistribution P).pmf) {P | G.Factorizes P}
      {Q | _root_.Factorizes Q} ∧
    Set.RightInvOn (fun P => (G.latentDistribution P).pmf) G.observedDistribution
      {P | G.Factorizes P} ∧
    Set.SurjOn G.observedDistribution {Q | _root_.Factorizes Q} {P | G.Factorizes P} := by
  have hmaps : Set.MapsTo G.observedDistribution {Q | _root_.Factorizes Q} {P | G.Factorizes P} :=
    fun Q hQ => G.observedDistribution_factorizes ⟨Q, hQ⟩
  have hmaps' : Set.MapsTo (fun P => (G.latentDistribution P).pmf) {P | G.Factorizes P}
      {Q | _root_.Factorizes Q} := fun P _ => (G.latentDistribution P).factorizes
  have hright : Set.RightInvOn (fun P => (G.latentDistribution P).pmf) G.observedDistribution
      {P | G.Factorizes P} := fun P hP => G.observedDistribution_latentDistribution P hP
  exact ⟨hmaps, hmaps', hright, hright.surjOn hmaps'⟩

/-- A chosen canonical lift, separate from the structural model. -/
noncomputable def lift (P : PMF G.valueSpace) (hP : G.Factorizes P) :
    G.toFactoredSpaceModel.Lift P where
  P_lift := (G.latentDistribution P).pmf
  factorizes := (G.latentDistribution P).factorizes
  pushforward := by
    intro x
    have h := congrArg (fun Q : PMF G.valueSpace => Q x)
      (G.observedDistribution_latentDistribution P hP)
    exact h.symm.trans (FactoredSpaceModel.observe_apply _ _)

/-- Distribution construction: graph factorization is exactly the existence
of a factorizing lift along the graph's structural model. -/
theorem factorizes_iff_isModelOf (P : PMF G.valueSpace) :
    G.Factorizes P ↔ G.toFactoredSpaceModel.IsModelOf P := by
  constructor
  · intro hP
    exact (G.lift P hP).isModelOf
  · intro hP
    obtain ⟨Q, hQ, rfl⟩ := FactoredSpaceModel.isModelOf_iff_exists_observe.mp hP
    exact G.observedDistribution_factorizes ⟨Q, hQ⟩

end DAG

/-- Independence `X_{A} ⊥ X_{B} | X_{C}` of node-set variables in `P`
    (used in the perfect-map definition; `CondIndep` reused from `Probability`). -/
def CondIndepSets {Obs : Type*} (P : PMF Obs)
    (X : ∀ v : V, Obs → Val v) (A B C : Finset V) : Prop :=
  CondIndep P
    (fun x (v : {v // v ∈ A}) => X v x)
    (fun x (v : {v // v ∈ B}) => X v x)
    (fun x (v : {v // v ∈ C}) => X v x)

namespace DAG

variable (G : DAG V) [∀ v, Fintype (G.Val v)] [∀ v, Nontrivial (G.Val v)]

set_option backward.isDefEq.respectTransparency false in
/-- The probabilistic part of `prop:dseparation-structuralindependence`:
structural independence in the constructed FSM is equivalent to independence in
all distributions factorizing over the DAG. This uses the proved surjectivity of
`τ` and structural soundness/completeness, without invoking d-separation theory. -/
lemma structIndep_iff_forall_factorizes
    (A B C : Finset V) :
    StructIndep (nodes G A) (nodes G B) (nodes G C) ↔
      ∀ P : PMF G.valueSpace, G.Factorizes P →
        CondIndepSets P (fun v x => x v) A B C := by
  constructor
  · intro h P hP
    have hM := (factorizes_iff_isModelOf G P).mp hP
    exact hM.condIndep_of_structIndep
      (fun x (v : ↥A) => x v) (fun x (v : ↥B) => x v)
      (fun x (v : ↥C) => x v) h
  · intro h
    apply (soundness_completeness (nodes G A) (nodes G B) (nodes G C)).mpr
    intro Q hQ
    let L : (toFactoredSpaceModel G).Lift (observedDistribution G Q) :=
      { P_lift := Q
        factorizes := hQ
        pushforward := fun _ => by
          exact FactoredSpaceModel.observe_apply (M := G.toFactoredSpaceModel) Q _ }
    have hPI := h (observedDistribution G Q) (observedDistribution_factorizes_of_product G Q ((factorizes_iff_hasProductFactors Q).mp hQ))
    exact (L.condIndep_iff (fun x (v : ↥A) => x v)
      (fun x (v : ↥B) => x v) (fun x (v : ↥C) => x v)).mp hPI

end DAG

/-- A node `w` is a **descendant-or-self** of `w₀` lying in `S`
    (used in the collider clause of d-separation). -/
def DescOrSelfIn (E : V → V → Prop) (S : Finset V) (w₀ : V) : Prop :=
  w₀ ∈ S ∨ ∃ d ∈ S, Relation.TransGen E w₀ d

/-- An (undirected, skeleton) **path** in `G` given as a vertex list:
    consecutive vertices are adjacent in the skeleton `E x y ∨ E y x`, the list runs from
    `a` to `b`, and the orientation relation `E` is retained for collider testing.
    `IsPath E a b p` says `p` is such a path with endpoints `a, b`.

    Vertices may repeat in this representation. On a DAG, testing these walks is
    equivalent to testing paths with distinct vertices; this is proved by loop
    deletion in `dSeparated_iff_simple_paths` in the `DSeparation` module. -/
def IsPath (E : V → V → Prop) (a b : V) (p : List V) : Prop :=
  p ≠ [] ∧ p.head? = some a ∧ p.getLast? = some b ∧
    List.IsChain (fun x y => E x y ∨ E y x) p

/-- An interior triple `(x, w, y)` of a path is a **collider** at `w` iff both edges point
    into `w`: `x → w ← y` (tex line 456, standard d-separation). -/
def IsCollider (E : V → V → Prop) (x w y : V) : Prop := E x w ∧ E y w

/-- A path is **blocked** by `V₃` (the standard d-separation criterion):
    some interior node `w` (with path-neighbours `x, y`) is either
    * a non-collider in `V₃`, or
    * a collider none of whose descendants-or-self lie in `V₃`. -/
def PathBlocked (E : V → V → Prop) (V₃ : Finset V) (p : List V) : Prop :=
  ∃ (l : List V) (x w y : V) (r : List V), p = l ++ x :: w :: y :: r ∧
    ((¬ IsCollider E x w y ∧ w ∈ V₃) ∨
      (IsCollider E x w y ∧ ¬ DescOrSelfIn E V₃ w))

/-- `V₁` and `V₂` are d-separated given `V₃` when all paths between
unconditioned endpoints are blocked. Endpoints in `V₃` already block a path.
This extends the usual convention for disjoint sets to all node-set triples,
as used by the paper (in particular its statement that a one-vertex path can
be blocked by that vertex itself). -/
def DSeparated (E : V → V → Prop) (V₁ V₂ V₃ : Finset V) : Prop :=
  ∀ a ∈ V₁, a ∉ V₃ → ∀ b ∈ V₂, b ∉ V₃ →
    ∀ p : List V, IsPath E a b p → PathBlocked E V₃ p

omit [Fintype V] in
/-- D-separated sets outside the conditioning set cannot share a vertex:
the one-vertex path is unblocked. -/
lemma DSeparated.disjoint {E : V → V → Prop} {A B C : Finset V}
    (h : DSeparated E A B C) (hAC : Disjoint A C) (hBC : Disjoint B C) : Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro v hvA hvB
  have hp : IsPath E v v [v] := by simp [IsPath]
  obtain ⟨l, x, w, y, r, heq, _⟩ := h v hvA
    (fun hvC => Finset.disjoint_left.mp hAC hvA hvC) v hvB
    (fun hvC => Finset.disjoint_left.mp hBC hvB hvC) [v] hp
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  omega

omit [Fintype V] in
/-- An endpoint blocks its own one-vertex path exactly when it is conditioned on. -/
lemma dSeparated_singleton_self_iff (E : V → V → Prop) (v : V) (C : Finset V) :
    DSeparated E {v} {v} C ↔ v ∈ C := by
  constructor
  · intro h
    by_contra hn
    have hd : Disjoint ({v} : Finset V) C := by simp [hn]
    have hdis := h.disjoint hd hd
    simp at hdis
  · intro hv a ha hnot
    have heq : a = v := Finset.mem_singleton.mp ha
    exact (hnot (heq.symm ▸ hv)).elim

end BayesianNetwork

namespace FactoredSpaceModel

open BayesianNetwork

variable {V : Type*} [Fintype V] {Val : V → Type*} [∀ v, Fintype (Val v)]

/-- A perfect map of `P` with regard to `X` models `P` via these observables and
captures exactly their conditional independences by structural independence. -/
def IsPerfectMapOf {κ : Type*} [Fintype κ]
    (M : FactoredSpaceModel κ (ValProd Val))
    [∀ k, Fintype (M.space.Factor k)] (P : PMF (ValProd Val))
    (X : ∀ v : V, M.space → Val v) : Prop :=
  M.IsModelOf P ∧ (∀ ω v, M.O ω v = X v ω) ∧
  ∀ A B C : Finset V,
    (CondIndepSets (V := V) (Val := Val) P (fun v x => x v) A B C ↔
      StructIndep
        (fun ω (v : {v // v ∈ A}) => X v ω)
        (fun ω (v : {v // v ∈ B}) => X v ω)
        (fun ω (v : {v // v ∈ C}) => X v ω))

end FactoredSpaceModel

namespace BayesianNetwork

variable {V : Type*} [Fintype V] {Val : V → Type*} [∀ v, Fintype (Val v)]

/-- The perfect-map property in distribution-first argument order. -/
abbrev IsPerfectMapFSMGen {κ : Type*} [Fintype κ]
    (P : PMF (ValProd Val)) (M : FactoredSpaceModel κ (ValProd Val))
    [∀ k, Fintype (M.space.Factor k)] (X : ∀ v : V, M.space → Val v) : Prop :=
  M.IsPerfectMapOf P X

namespace DAG

variable (G : DAG V) [∀ v, Fintype (G.Val v)] [∀ v, Nontrivial (G.Val v)]

/-- Ancestor relation (tex line 464): for distinct nodes `v₁, v₂`,
    `v₁` is an ancestor of `v₂` **iff** `X_{v₁} <ₛ X_{v₂}`. -/
lemma ancestor_iff_structStrictlyBefore
    {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    G.IsAncestor v₁ v₂ ↔ StructStrictlyBefore (node G v₁) (node G v₂) := by
  -- `S v = A(v) ∪ {v}`; by `history_construction`, `ℋ(X_v) = ⋃_{u ∈ S v} I_u`.
  set S : V → Finset V := fun v => G.ancestors v ∪ {v} with hS
  have hhist : ∀ v : V, ℋ (node G v) (Set.univ) = (S v).biUnion (nodeIndices G) :=
    fun v => history_construction G v
  have hmemS : ∀ u v : V, u ∈ S v ↔ (Relation.TransGen G.edge u v ∨ u = v) := by
    intro u v; simp only [hS, Finset.mem_union, mem_ancG, Finset.mem_singleton]
  -- Membership in the biUnion is membership of the first component in `S v`.
  have hbi : ∀ (v : V) (i : Index G), i ∈ (S v).biUnion (nodeIndices G) ↔ i.1 ∈ S v := by
    intro v i
    simp only [Finset.mem_biUnion, mem_nodeIndices]
    exact ⟨fun ⟨u, hu, hiu⟩ => hiu ▸ hu, fun h => ⟨i.1, h, rfl⟩⟩
  constructor
  · intro hanc
    have hsub : S v₁ ⊆ S v₂ := by
      intro u hu
      rcases (hmemS u v₁).mp hu with h | h
      · exact (hmemS u v₂).mpr (Or.inl (h.trans hanc))
      · exact (hmemS u v₂).mpr (Or.inl (h ▸ hanc))
    have hv₂ : v₂ ∉ S v₁ := by
      intro hmem
      rcases (hmemS v₂ v₁).mp hmem with h | h
      · exact G.acyclic v₂ (h.trans hanc)
      · exact hne h.symm
    refine ⟨?_, ?_⟩
    · rw [hhist v₁, hhist v₂]
      intro i hi
      exact (hbi v₂ i).mpr (hsub ((hbi v₁ i).mp hi))
    · obtain ⟨i, hi⟩ := nodeIndices_nonempty G v₂
      intro hsubs
      have : i ∈ ℋ (node G v₂) (Set.univ) := by
        rw [hhist v₂]
        exact (hbi v₂ i).mpr ((hmemS i.1 v₂).mpr (Or.inr (mem_nodeIndices.mp hi)))
      have h₁ := hsubs this
      rw [hhist v₁] at h₁
      exact hv₂ (mem_nodeIndices.mp hi ▸ (hbi v₁ i).mp h₁)
  · intro hlt
    obtain ⟨i, hi⟩ := nodeIndices_nonempty G v₁
    have h₁ : i ∈ ℋ (node G v₁) (Set.univ) := by
      rw [hhist v₁]
      exact (hbi v₁ i).mpr ((hmemS i.1 v₁).mpr (Or.inr (mem_nodeIndices.mp hi)))
    have h₂ := hlt.1 h₁
    rw [hhist v₂] at h₂
    have := (hmemS i.1 v₂).mp ((hbi v₂ i).mp h₂)
    rw [mem_nodeIndices.mp hi] at this
    exact this.resolve_right hne

/-- Separation in the bundled graph; conditioned endpoints block paths. -/
def DSeparated (G : DAG V) (A B C : Finset V) : Prop := BayesianNetwork.DSeparated G.edge A B C

/-- Perfect-map property for an explicit observation family, including all overlapping triples. -/
def IsPerfectMapDAGFor (P : PMF G.valueSpace) (X : ∀ v, G.valueSpace → G.Val v) : Prop :=
  ∀ A B C : Finset V, G.DSeparated A B C ↔ CondIndepSets P X A B C

/-- Canonical coordinate perfect-map property. -/
def IsPerfectMapOf (P : PMF G.valueSpace) : Prop :=
  G.IsPerfectMapDAGFor P (fun v x => x v)

/-- The perfect-map property for the graph's coordinate variables. -/
abbrev IsPerfectMapDAG (P : PMF G.valueSpace) : Prop := G.IsPerfectMapOf P


/-- The canonical graph model is a perfect map, with a separate existential lift. -/
def IsPerfectMapFSM (P : PMF G.valueSpace) : Prop :=
  G.toFactoredSpaceModel.IsModelOf P ∧ ∀ A B C : Finset V,
    CondIndepSets P (fun v x => x v) A B C ↔
      StructIndep (G.nodes A) (G.nodes B) (G.nodes C)

end DAG

/-- A bundled graph is a perfect map on prescribed value types when its value
family agrees with them and separation matches the coordinate independences.
The equality expresses compatibility without transporting probability measures. -/
def DAG.IsPerfectMapOn (G : DAG V) (P : PMF (ValProd Val)) : Prop :=
  G.Val = Val ∧ ∀ A B C : Finset V,
    G.DSeparated A B C ↔ CondIndepSets P (fun v x => x v) A B C

omit [Fintype V] in
/-- For its own values, compatibility reduces to the canonical perfect-map property. -/
lemma DAG.isPerfectMapOn_iff (G : DAG V)
    (P : PMF G.valueSpace) : G.IsPerfectMapOn P ↔ G.IsPerfectMapDAG P :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

namespace PerfectMapExample

noncomputable local instance : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
noncomputable local instance : DecidableEq Bool := fun a b => Classical.propDecidable (a = b)

/-- The value spaces in the paper's example: a ternary variable and its Boolean
indicator of being positive. -/
def Values : Bool → Type
  | false => Fin 3
  | true => Bool

instance (v : Bool) : Fintype (Values v) := by cases v <;> simp only [Values] <;> infer_instance
instance (v : Bool) : Nontrivial (Values v) := by cases v <;> simp only [Values] <;> infer_instance

/-- `X₁ = U₁` and `X₂ = [U₁ > 0]` on the single ternary factor. -/
def observe (ω : Unit → Fin 3) : (v : Bool) → Values v
  | false => ω ()
  | true => decide (ω () ≠ 0)

/-- Use full support, correcting the paper's claim that an arbitrary distribution
has the listed dependences. The observation space is the product of value spaces. -/
noncomputable def distribution : PMF ((v : Bool) → Values v) :=
  (uniformPMF (Unit → Fin 3)).map observe

/-- The one-factor FSM underlying the deterministic example. -/
abbrev model : FactoredSpaceModel Unit ((v : Bool) → Values v) where
  space := ⟨fun _ => Fin 3⟩
  O := observe

noncomputable def uniformLift : PMF (Unit → Fin 3) := uniformPMF _

lemma lift_pushforward (o : (v : Bool) → Values v) :
    distribution o = ∑ ω with model.O ω = o,
      uniformLift ω := by
  simp only [distribution, uniformLift, PMF.map_apply, tsum_fintype, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ω _
  rw [eq_comm (a := o)]
  congr 1

/-- A separate uniform lift witnesses the example distribution. -/
noncomputable def lift : model.Lift distribution where
  P_lift := uniformLift
  factorizes := by exact (factorizes_iff_hasProductFactors _).2 uniform_factorizes
  pushforward o := by
    simpa only using lift_pushforward o

/-- The example captures every conditional independence of all node-set tuples. -/
lemma model_perfect : model.IsPerfectMapOf (Val := Values) distribution (fun v ω => observe ω v) := by
  refine ⟨lift.isModelOf, fun _ _ => rfl, fun A B C => ?_⟩
  unfold CondIndepSets
  rw [lift.condIndep_iff]
  exact uniform_small_iff_structIndep (by simp) _ _ _

/-- The Boolean node is determined by the ternary node, and is therefore
structurally independent of itself given that node. -/
lemma indicator_self_indep :
    StructIndep (Ω := ⟨fun _ : Unit => Fin 3⟩)
      (fun (ω : Unit → Fin 3) (v : {v : Bool // v ∈ ({true} : Finset Bool)}) => observe ω v)
      (fun (ω : Unit → Fin 3) (v : {v : Bool // v ∈ ({true} : Finset Bool)}) => observe ω v)
      (fun (ω : Unit → Fin 3) (v : {v : Bool // v ∈ ({false} : Finset Bool)}) => observe ω v) := by
  intro z
  have he : ℋ (Ω := ⟨fun _ : Unit => Fin 3⟩) (fun (ω : Unit → Fin 3) (v : {v : Bool // v ∈ ({true} : Finset Bool)}) => observe ω v)
      {ω | (fun v : {v : Bool // v ∈ ({false} : Finset Bool)} => observe ω v) = z} = ∅ := by
    apply (history_eq_empty_iff _ _).mpr
    intro ω₁ h₁ ω₂ h₂
    have hx := congrFun (h₁.trans h₂.symm) ⟨false, by simp⟩
    change ω₁ () = ω₂ () at hx
    have hw : ω₁ = ω₂ := funext fun u => by cases u; exact hx
    rw [hw]
  rw [he, Finset.inter_self]

/-- No graph, even before imposing acyclicity, can be a perfect map of this
observational distribution. Its Boolean node is independent of itself given the
other node, whereas its one-vertex path is never blocked. -/
lemma no_perfect_DAG :
    ¬ ∃ G : DAG Bool, G.IsPerfectMapOn (Val := Values) distribution := by
  rintro ⟨G, _, h⟩
  have hd : Disjoint ({true} : Finset Bool) {false} := by simp
  have hCI := (model_perfect.2.2 {true} {true} {false}).mpr indicator_self_indep
  have hsep := (h {true} {true} {false}).mpr hCI
  have hdis := hsep.disjoint hd hd
  simp at hdis

end PerfectMapExample

/-- Clause 2 of `prop:perfectmap`, witnessed by exactly the ternary/indicator
construction from the paper, with a uniform distribution of full support. -/
lemma exists_perfectMapFSM_not_DAG :
    ∃ (W : Type) (_ : Fintype W) (Val : W → Type) (_ : ∀ w, Fintype (Val w))
        (_ : ∀ w, Nontrivial (Val w)) (Q : PMF (ValProd Val))
        (I : Type) (_ : Fintype I) (M : FactoredSpaceModel.{0, 0, 0} I (FactoredSpaceModels.BayesianNetwork.ValProd Val))
        (_ : ∀ i, Fintype (M.space.Factor i)) (Y : ∀ w, M.space → Val w),
      M.IsPerfectMapOf Q Y ∧ ¬ ∃ H : DAG W, H.IsPerfectMapOn Q := by
  exact ⟨Bool, inferInstance, PerfectMapExample.Values, inferInstance, inferInstance,
    PerfectMapExample.distribution, Unit, inferInstance, PerfectMapExample.model, inferInstance,
    (fun v ω => PerfectMapExample.observe ω v), PerfectMapExample.model_perfect,
    PerfectMapExample.no_perfect_DAG⟩


end BayesianNetwork

end

section

/-!
# Conditional probability tables for a DAG

Normalized tables define a factorizing distribution, including when some table
entries vanish. Adding edges preserves factorization: each table simply ignores
the additional parents. This permits counterexamples on subgraphs to be used
on the original DAG.
-/

open Classical Finset BigOperators

namespace BayesianNetwork

variable {V : Type*} [Fintype V]
variable {Val : V → Type*} [∀ v, Fintype (Val v)] [∀ v, Nontrivial (Val v)]

/-- A probability distribution for each node and parent configuration.
Tables themselves need no acyclicity and can be reindexed along changes of edges
or value types. Their sampling operation is defined only for a bundled DAG. -/
abbrev NodeKernel (E : V → V → Prop) (Val : V → Type*) [∀ v, Fintype (Val v)] :=
  (v : V) → ((u : ↥(paG E v)) → Val u) → PMF (Val v)

namespace DAG

variable (G : DAG V) [∀ v, Fintype (G.Val v)] [∀ v, Nontrivial (G.Val v)]

/-- A normalized conditional table at every vertex and parent configuration. -/
abbrev NodeKernel := BayesianNetwork.NodeKernel G.edge G.Val

/-- Independently sample every latent coordinate from the corresponding table,
then observe the recursively evaluated vertices. -/
noncomputable def kernelDistribution (K : G.NodeKernel) : PMF G.valueSpace :=
  G.observedDistribution (mkProdPMF (fun i : G.Index => K i.1 i.2))

omit [∀ v, Nontrivial (G.Val v)] in
/-- The mass of an assignment is the product of its selected table entries. -/
theorem kernelDistribution_apply (K : G.NodeKernel) (x : G.valueSpace) :
    G.kernelDistribution K x = ∏ v, K v (fun u => x u) (x v) := by
  exact G.observedDistribution_eq_prod _ (Pᵢ := fun i => K i.1 i.2)
    (fun ω => by simp [mkProdPMF, PMF.ofFintype_apply]) x

omit [∀ v, Nontrivial (G.Val v)] in
/-- Normalized conditional tables always yield a graph-factorizing distribution. -/
theorem kernelDistribution_factorizes (K : G.NodeKernel) :
    G.Factorizes (G.kernelDistribution K) := by
  apply G.observedDistribution_factorizes_of_product
  refine ⟨fun i => K i.1 i.2, ?_⟩
  intro ω
  simp [mkProdPMF, PMF.ofFintype_apply]

/-- Graph factorization is equivalent to a representation by normalized tables,
including arbitrary choices at null parent configurations. -/
theorem factorizes_iff_exists_kernels (P : PMF G.valueSpace) :
    G.Factorizes P ↔ ∃ K : G.NodeKernel, ∀ x, P x = ∏ v, K v (fun u => x u) (x v) :=
by
  constructor
  · intro hP
    obtain ⟨K, hK⟩ := G.latentPMF_factorizes P
    refine ⟨fun v c => K ⟨v, c⟩, fun x => ?_⟩
    rw [← G.observedDistribution_latentPMF P hP]
    exact G.observedDistribution_eq_prod _ hK x
  · rintro ⟨K, hK⟩
    have heq : P = G.kernelDistribution K := by
      ext x
      exact (hK x).trans (G.kernelDistribution_apply K x).symm
    rw [heq]
    exact G.kernelDistribution_factorizes K

end DAG

omit [Fintype V] in
/-- Every subgraph of a DAG is acyclic. -/
lemma Acyclic.mono {E F : V → V → Prop} (hG : Acyclic E)
    (hFE : ∀ u v, F u v → E u v) : Acyclic F := by
  intro v h
  exact hG v (Relation.TransGen.mono hFE v v h)

/-- Adding directed edges preserves factorization, as long as the larger graph
is still acyclic. The same probability tables ignore the additional parents. -/
lemma FactorizesOverG.mono {E F : V → V → Prop} (hG : Acyclic E)
    (hFE : ∀ u v, F u v → E u v) {P : PMF (ValProd Val)}
    (hP : FactorizesOverG F P) : FactorizesOverG E P := by
  obtain ⟨K, hK⟩ := (DAG.factorizes_iff_exists_kernels (⟨F, Val, hG.mono hFE⟩ : DAG V) P).mp hP
  apply (DAG.factorizes_iff_exists_kernels (⟨E, Val, hG⟩ : DAG V) P).mpr
  refine ⟨fun v c => K v (fun u => c ⟨u, mem_paG.mpr (hFE u v (mem_paG.mp u.property))⟩), ?_⟩
  exact hK

end BayesianNetwork

end

section

/-!
# Embedding state spaces of Bayesian networks

Injective relabeling of each node's states preserves factorization and preserves
any failure of conditional independence. States outside the image have probability
zero. In particular, binary counterexamples can be embedded into larger state spaces.
-/

open Classical Finset BigOperators

namespace PMF

/-- An injective relabeling preserves the mass at each original point. -/
lemma map_injective_apply {α β : Type*} (P : PMF α) (f : α → β)
    (hf : Function.Injective f) (a : α) : P.map f (f a) = P a := by
  simp [PMF.map_apply, hf.eq_iff]

end PMF

namespace BayesianNetwork

variable {V : Type*} [Fintype V]
variable {Val W : V → Type*}
variable [∀ v, Fintype (Val v)] [∀ v, Nontrivial (Val v)]
variable [∀ v, Fintype (W v)] [∀ v, Nontrivial (W v)]

/-- Injectively relabeling node states preserves DAG factorization, with zero
probability assigned to states outside the image. -/
lemma FactorizesOverG.map {E : V → V → Prop} (hG : Acyclic E)
    {P : PMF (ValProd Val)} (hP : FactorizesOverG E P)
    (f : ∀ v, Val v → W v) (hf : ∀ v, Function.Injective (f v)) :
    FactorizesOverG E (P.map (fun x v => f v (x v))) := by
  obtain ⟨K, hK⟩ := (DAG.factorizes_iff_exists_kernels (⟨E, _, hG⟩ : DAG V) P).mp hP
  let L : NodeKernel E W := fun v c =>
    (K v (fun u => Function.invFun (f u) (c u))).map (f v)
  apply (DAG.factorizes_iff_exists_kernels (⟨E, _, hG⟩ : DAG V) _).mpr
  refine ⟨L, fun y => ?_⟩
  by_cases hy : ∀ v, ∃ a, f v a = y v
  · choose x hx using hy
    have he : y = fun v => f v (x v) := funext (fun v => (hx v).symm)
    rw [he]
    have hinj : Function.Injective (fun x : ValProd Val => fun v => f v (x v)) := by
      intro a b hab
      exact funext (fun v => hf v (congrFun hab v))
    rw [PMF.map_injective_apply _ _ hinj, hK]
    apply Finset.prod_congr rfl
    intro v _
    have hinv (u : V) (a : Val u) : Function.invFun (f u) (f u a) = a :=
      Function.leftInverse_invFun (hf u) a
    simp only [L, hinv, PMF.map_injective_apply _ _ (hf v)]
  · push Not at hy
    obtain ⟨v, hv⟩ := hy
    have hzero : P.map (fun x v => f v (x v)) y = 0 := by
      rw [PMF.map_apply]
      rw [tsum_fintype]
      apply Finset.sum_eq_zero
      intro x _
      exact if_neg (fun he => hv (x v) (congrFun he v).symm)
    rw [hzero]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    simp only [L, PMF.map_apply]
    rw [tsum_fintype]
    apply Finset.sum_eq_zero
    intro a _
    exact if_neg (Ne.symm (hv a))

omit [∀ v, Nontrivial (Val v)] [∀ v, Nontrivial (W v)] in
/-- Conditional independence after injective relabeling implies conditional
independence before relabeling, so a counterexample survives the embedding. -/
lemma condIndepSets_of_map (P : PMF (ValProd Val))
    (f : ∀ v, Val v → W v) (hf : ∀ v, Function.Injective (f v))
    (A B C : Finset V)
    (h : CondIndepSets (P.map (fun x v => f v (x v))) (fun v x => x v) A B C) :
    CondIndepSets P (fun v x => x v) A B C := by
  intro x y z
  have H := h (fun v => f v (x v)) (fun v => f v (y v)) (fun v => f v (z v))
  let AX : Set (ValProd W) := {ω | (fun v : ↥A => ω v) = (fun v : ↥A => f v (x v))}
  let BY : Set (ValProd W) := {ω | (fun v : ↥B => ω v) = (fun v : ↥B => f v (y v))}
  let CZ : Set (ValProd W) := {ω | (fun v : ↥C => ω v) = (fun v : ↥C => f v (z v))}
  simp only [CondIndepEvents, PMF.toOuterMeasure_apply_eq_sum_filter] at H ⊢
  have h1 := PMF.toOuterMeasure_map_apply (fun x v => f v (x v)) P (AX ∩ CZ)
  have h2 := PMF.toOuterMeasure_map_apply (fun x v => f v (x v)) P (BY ∩ CZ)
  have h3 := PMF.toOuterMeasure_map_apply (fun x v => f v (x v)) P (AX ∩ BY ∩ CZ)
  have h4 := PMF.toOuterMeasure_map_apply (fun x v => f v (x v)) P CZ
  simp only [PMF.toOuterMeasure_apply_fintype, Set.indicator_apply] at h1 h2 h3 h4
  have heq (v : V) (a b : Val v) : f v a = f v b ↔ a = b := (hf v).eq_iff
  simp only [Finset.sum_filter, Set.mem_preimage, AX, BY, CZ, Set.mem_inter_iff,
    Set.mem_ofPred_eq, funext_iff, heq] at h1 h2 h3 h4 H ⊢
  rw [h1, h2, h3, h4] at H
  exact H

/-- A binary counterexample lifts to any prescribed node state spaces with at
least two elements. Unused states receive probability zero. -/
lemma exists_counterexample_of_binary (E : V → V → Prop) (hG : Acyclic E)
    (A B C : Finset V)
    (h : ∃ P : PMF (V → Bool), FactorizesOverG E P ∧
      ¬ CondIndepSets P (fun v x => x v) A B C) :
    ∃ Q : PMF (ValProd Val), FactorizesOverG E Q ∧
      ¬ CondIndepSets Q (fun v x => x v) A B C := by
  have htwo (v : V) : ∃ a b : Val v, a ≠ b := exists_pair_ne (Val v)
  choose a b hab using htwo
  let f : ∀ v, Bool → Val v := fun v s => if s then b v else a v
  have hf (v : V) : Function.Injective (f v) := by
    intro s t he
    cases s <;> cases t <;> simp_all [f, Ne.symm (hab v)]
  obtain ⟨P, hP, hn⟩ := h
  refine ⟨P.map (fun x v => f v (x v)), hP.map hG f hf, ?_⟩
  exact fun hQ => hn (condIndepSets_of_map P f hf A B C hQ)

end BayesianNetwork

end

section

/-!
# From the local Markov property to DAG factorization

The chain rule along an ancestral ordering supplies the missing factorization
step in the first clause of `prop:perfectmap`.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*} [Fintype V]
variable {Val : V → Type*} [∀ v, Fintype (Val v)] [∀ v, Nontrivial (Val v)]

/-- An ancestor-closed set contains every ancestor of each of its vertices. -/
lemma AncClosed.of_path {E : V → V → Prop} {S : Finset V} (hS : AncClosed E S)
    {u w : V} (huw : Relation.TransGen E u w) (hw : w ∈ S) : u ∈ S := by
  revert hw
  induction huw with
  | single h => exact fun hw => hS _ hw _ (mem_paG.mpr h)
  | tail _ h ih => exact fun hw => ih (hS _ hw _ (mem_paG.mpr h))

omit [Fintype V] in
/-- Prepending a vertex preserves an interior blockage. -/
lemma PathBlocked.cons {E : V → V → Prop} {C : Finset V} {p : List V}
    (h : PathBlocked E C p) (a : V) : PathBlocked E C (a :: p) := by
  obtain ⟨l, x, w, y, r, he, hb⟩ := h
  exact ⟨a :: l, x, w, y, r, by simp [he], hb⟩

/-- A path that starts along an outgoing edge outside an ancestral set and
ends inside that set must contain an inactive collider. -/
lemma pathBlocked_of_forward_to_ancestral {E : V → V → Prop} {S C : Finset V}
    (hS : AncClosed E S) (hCS : C ⊆ S) {a w b : V} {r : List V}
    (ha : a ∉ S) (haw : E a w)
    (hp : IsPath E a b (a :: w :: r)) (hb : b ∈ S) :
    PathBlocked E C (a :: w :: r) := by
  induction r generalizing a w with
  | nil =>
    have hwb : w = b := by simpa using hp.2.2.1
    exact (ha (hS w (hwb.symm ▸ hb) a (mem_paG.mpr haw))).elim
  | cons y r ih =>
    have hw : w ∉ S := fun hw => ha (hS w hw a (mem_paG.mpr haw))
    have htail : IsPath E w b (w :: y :: r) := by
      refine ⟨by simp, rfl, ?_, ?_⟩
      · simpa only [List.getLast?_cons_cons] using hp.2.2.1
      · exact (List.isChain_cons_cons.mp hp.2.2.2).2
    by_cases hwy : E w y
    · exact (ih hw hwy htail).cons a
    · have hyw : E y w :=
        ((List.isChain_cons_cons.mp htail.2.2.2).1).resolve_left hwy
      refine ⟨[], a, w, y, r, rfl, Or.inr ⟨⟨haw, hyw⟩, ?_⟩⟩
      rintro (hwC | ⟨d, hd, hwd⟩)
      · exact hw (hCS hwC)
      · exact hw (hS.of_path hwd (hCS hd))

/-- The parents of a vertex separate it from any ancestral prefix
that contains its parents but excludes the vertex. -/
lemma dSeparated_orderedLocal (E : V → V → Prop) (S : Finset V)
    (hS : AncClosed E S) (v : V) (hv : v ∉ S) (hpa : paG E v ⊆ S) :
    DSeparated E {v} S (paG E v) := by
  intro a ha _ b hb hbpa p hp
  have hav : a = v := Finset.mem_singleton.mp ha
  subst a
  cases p with
  | nil => exact (hp.1 rfl).elim
  | cons a p =>
    have hav : a = v := by simpa using hp.2.1
    subst a
    cases p with
    | nil =>
      have hvb : v = b := by simpa using hp.2.2.1
      exact (hv (hvb.symm ▸ hb)).elim
    | cons w r =>
      by_cases hvw : E v w
      · exact pathBlocked_of_forward_to_ancestral hS hpa hv hvw hp hb
      · have hwv : E w v :=
          ((List.isChain_cons_cons.mp hp.2.2.2).1).resolve_left hvw
        have hwpa : w ∈ paG E v := mem_paG.mpr hwv
        cases r with
        | nil =>
          have hwb : w = b := by simpa using hp.2.2.1
          exact (hbpa (hwb ▸ hwpa)).elim
        | cons y r =>
          exact ⟨[], v, w, y, r, rfl, Or.inl ⟨fun hc => hvw hc.1, hwpa⟩⟩

namespace DAG

variable (G : DAG V) [∀ v, Fintype (G.Val v)]

omit [∀ v, Fintype (G.Val v)] in
/-- Variables on an ancestor-closed set read only factors belonging to that set. -/
lemma nodes_agree_ancestorClosed
    (S : Finset V) (hS : AncClosed G.edge S)
    (ω₁ ω₂ : latentSpace G)
    (h : ∀ i : Index G, i.1 ∈ S → ω₁ i = ω₂ i) :
    nodes G S ω₁ = nodes G S ω₂ := by
  funext w
  apply node_agree G
  intro i hi
  apply h
  rcases hi with hi | hi
  · exact hS.of_path hi w.property
  · exact hi.symm ▸ w.property

/-- A new vertex is structurally independent of an ancestral prefix, given its
parents. This is the ordered local Markov property of the constructed FSM. -/
lemma structural_ordered_localMarkov
    (S : Finset V) (hS : AncClosed G.edge S) (v : V) (hv : v ∉ S)
    (hpa : paG G.edge v ⊆ S) :
    StructIndep (nodes G {v}) (nodes G S) (nodes G (paG G.edge v)) := by
  let J : Finset (Index G) := Finset.univ.filter (fun i => i.1 ∈ S)
  have hparents (ω₁ ω₂ : latentSpace G)
      (h : ∀ i : Index G, i.1 ∈ S → ω₁ i = ω₂ i) :
      nodes G (paG G.edge v) ω₁ = nodes G (paG G.edge v) ω₂ := by
    funext u
    exact congrFun (nodes_agree_ancestorClosed G S hS ω₁ ω₂ h) ⟨u, hpa u.property⟩
  intro z
  let C := {ω | nodes G (paG G.edge v) ω = z}
  have hX : ℋ (nodes G {v}) C ⊆ nodeIndices G v := by
    apply history_minimal
    constructor
    · intro ω₁ ω₂ _ h₂
      have he := hparents (merge (nodeIndices G v) ω₁ ω₂) ω₂ (fun i hi => by
        apply merge_not_mem
        intro hm
        exact hv (mem_nodeIndices.mp hm ▸ hi))
      exact he.trans h₂
    · intro ω₁ ω₂ h₁ h₂ hagree
      have hp := h₁.trans h₂.symm
      change (fun u : ↥(paG G.edge v) => node G u ω₁) =
        (fun u : ↥(paG G.edge v) => node G u ω₂) at hp
      have he : node G v ω₁ = node G v ω₂ := by
        rw [node_spec G, node_spec G, hp]
        exact hagree ⟨v, _⟩ (mem_nodeIndices.mpr rfl)
      funext w
      obtain ⟨w, hw⟩ := w
      have hwv : w = v := Finset.mem_singleton.mp hw
      subst w
      exact he
  have hY : ℋ (nodes G S) C ⊆ J := by
    apply history_minimal
    constructor
    · intro ω₁ ω₂ h₁ _
      have he := hparents (merge J ω₁ ω₂) ω₁ (fun i hi => by
        apply merge_mem
        simp [J, hi])
      exact he.trans h₁
    · intro ω₁ ω₂ _ _ hagree
      exact nodes_agree_ancestorClosed G S hS ω₁ ω₂
        (fun i hi => hagree i (by simp [J, hi]))
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  simp only [Finset.mem_inter] at hi
  have hnode := mem_nodeIndices.mp (hX hi.1)
  have hmem := hY hi.2
  have hiS : i.1 ∈ S := (Finset.mem_filter.mp hmem).2
  exact hv (hnode ▸ hiS)

end DAG

/-- The event specifying the values of all vertices in `S`. -/
def assignmentEvent (S : Finset V) (x : ValProd Val) : Set (ValProd Val) :=
  {y | ∀ v ∈ S, y v = x v}

/-- The probability of a partial assignment. -/
noncomputable def assignmentProb (P : PMF (ValProd Val)) (S : Finset V)
    (x : ValProd Val) : ENNReal :=
  ∑ y ∈ Finset.univ.filter (fun y => y ∈ assignmentEvent S x), P y

omit [∀ v, Nontrivial (Val v)] in
lemma assignmentProb_mono (P : PMF (ValProd Val)) {S T : Finset V}
    (hST : S ⊆ T) (x : ValProd Val) : assignmentProb P T x ≤ assignmentProb P S x := by
  unfold assignmentProb
  apply Finset.sum_le_sum_of_subset
  intro y hy
  rw [Finset.mem_filter] at hy ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have ht : ∀ v ∈ T, y v = x v := hy.2
  exact fun v hv => ht v (hST hv)

omit [∀ v, Nontrivial (Val v)] in
lemma assignmentProb_le_one (P : PMF (ValProd Val)) (S : Finset V) (x : ValProd Val) :
    assignmentProb P S x ≤ 1 := by
  calc
    _ ≤ ∑ y, P y := Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)
    _ = 1 := by simpa only [tsum_fintype] using P.tsum_coe

omit [∀ v, Nontrivial (Val v)] in
lemma assignmentProb_empty (P : PMF (ValProd Val)) (x : ValProd Val) :
    assignmentProb P ∅ x = 1 := by
  simpa [assignmentProb, assignmentEvent, tsum_fintype] using P.tsum_coe

omit [∀ v, Nontrivial (Val v)] in
lemma assignmentProb_univ (P : PMF (ValProd Val)) (x : ValProd Val) :
    assignmentProb P Finset.univ x = P x := by
  have he : Finset.univ.filter (fun y => y ∈ assignmentEvent Finset.univ x) = {x} := by
    ext y
    simp [assignmentEvent, funext_iff]
  simp only [assignmentProb, he, Finset.sum_singleton]

omit [∀ v, Nontrivial (Val v)] in
lemma condFactorG_eq_assignmentProb (E : V → V → Prop) (P : PMF (ValProd Val))
    (v : V) (x : ValProd Val) :
    condFactorG P E v x =
      assignmentProb P (insert v (paG E v)) x / assignmentProb P (paG E v) x := by
  unfold condFactorG assignmentProb
  apply congrArg₂ (· / ·) <;>
    apply Finset.sum_congr _ (fun _ _ => rfl) <;>
    ext y <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;>
    simp [assignmentEvent]


omit [∀ v, Nontrivial (Val v)] in
/-- Conditional independence gives the chain rule for adjoining one vertex to
an assignment. The identity also holds when the conditioning event is null. -/
lemma assignmentProb_chain (P : PMF (ValProd Val)) (v : V) (S T : Finset V)
    (hTS : T ⊆ S) (h : CondIndepSets P (fun v x => x v) {v} S T)
    (x : ValProd Val) :
    assignmentProb P (insert v S) x =
      (assignmentProb P (insert v T) x / assignmentProb P T x) * assignmentProb P S x := by
  have he (U : Finset V) :
      {y : ValProd Val | (fun u : ↥U => y u) = (fun u : ↥U => x u)} =
        assignmentEvent U x := by
    ext y
    simp [assignmentEvent, funext_iff]
  have hi (U : Finset V) : assignmentEvent {v} x ∩ assignmentEvent U x =
      assignmentEvent (insert v U) x := by
    ext y
    simp [assignmentEvent]
  have hsub : assignmentEvent S x ∩ assignmentEvent T x = assignmentEvent S x := by
    apply Set.inter_eq_left.mpr
    exact fun y hy u hu => hy u (hTS hu)
  have hc := h (fun u => x u) (fun u => x u) (fun u => x u)
  change CondIndepEvents P
    {y | (fun u : ↥({v} : Finset V) => y u) = (fun u : ↥({v} : Finset V) => x u)}
    {y | (fun u : ↥S => y u) = (fun u : ↥S => x u)}
    {y | (fun u : ↥T => y u) = (fun u : ↥T => x u)} at hc
  rw [he, he, he] at hc
  simp only [CondIndepEvents, PMF.toOuterMeasure_apply_eq_sum_filter] at hc
  simp only [Set.inter_assoc] at hc
  simp only [hsub, hi] at hc
  have hcross : assignmentProb P (insert v T) x * assignmentProb P S x =
      assignmentProb P (insert v S) x * assignmentProb P T x := by
    exact hc
  by_cases hzero : assignmentProb P T x = 0
  · have hSzero : assignmentProb P S x = 0 :=
      le_antisymm ((assignmentProb_mono P hTS x).trans hzero.le) zero_le
    have hS'zero : assignmentProb P (insert v S) x = 0 :=
      le_antisymm ((assignmentProb_mono P (Finset.subset_insert v S) x).trans hSzero.le)
        zero_le
    simp [hS'zero, hSzero]
  · have hfinite : assignmentProb P T x ≠ ⊤ :=
      ne_of_lt ((assignmentProb_le_one P T x).trans_lt ENNReal.one_lt_top)
    calc
      assignmentProb P (insert v S) x =
          (assignmentProb P (insert v T) x * assignmentProb P S x) / assignmentProb P T x := by
        apply (ENNReal.eq_div_iff hzero hfinite).mpr
        rw [mul_comm]
        exact hcross.symm
      _ = _ := by simp only [div_eq_mul_inv, mul_right_comm]

/-- The ordered local Markov property: after an ancestral prefix, a new node
is independent of that prefix given its parents. -/
def OrderedLocalMarkov (E : V → V → Prop) (P : PMF (ValProd Val)) : Prop :=
  ∀ S, AncClosed E S → ∀ v, v ∉ S → paG E v ⊆ S →
    CondIndepSets P (fun v x => x v) {v} S (paG E v)

/-- A factorizing distribution has the ordered local Markov property.
This follows from structural independence in the constructed factored space. -/
lemma FactorizesOverG.orderedLocalMarkov {E : V → V → Prop} (hG : Acyclic E)
    {P : PMF (ValProd Val)} (hP : FactorizesOverG E P) : OrderedLocalMarkov E P := by
  intro S hS v hv hpa
  exact (DAG.structIndep_iff_forall_factorizes (⟨E, Val, hG⟩ : DAG V) {v} S (paG E v)).mp
    (DAG.structural_ordered_localMarkov (⟨E, Val, hG⟩ : DAG V) S hS v hv hpa) P hP

omit [∀ v, Nontrivial (Val v)] in
/-- The ordered local Markov property implies the DAG factorization, by the
chain rule along an ancestral ordering. No positivity assumption is needed. -/
lemma OrderedLocalMarkov.factorizes {E : V → V → Prop} (hG : Acyclic E)
    {P : PMF (ValProd Val)} (hP : OrderedLocalMarkov E P) : FactorizesOverG E P := by
  intro x
  suffices H : ∀ n : ℕ, ∀ S : Finset V, (Finset.univ \ S).card = n → AncClosed E S →
      assignmentProb P S x = ∏ v ∈ S, condFactorG P E v x →
      P x = ∏ v : V, condFactorG P E v x by
    apply H _ ∅ rfl (by simp [AncClosed])
    simp [assignmentProb_empty]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hcard hS hprod
    by_cases hfull : S = Finset.univ
    · simpa [hfull, assignmentProb_univ] using hprod
    · have hne : (Finset.univ \ S).Nonempty := by
        apply Finset.nonempty_iff_ne_empty.mpr
        intro he
        exact hfull (Finset.Subset.antisymm (Finset.subset_univ S)
          (Finset.sdiff_eq_empty_iff_subset.mp he))
      obtain ⟨v, hv, hpa⟩ := exists_min_notMem E hG hS hne
      have hS' : AncClosed E (insert v S) := by
        intro w hw u hu
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Finset.mem_insert_of_mem (hpa u hu)
        · exact Finset.mem_insert_of_mem (hS w hw u hu)
      have hcard' : (Finset.univ \ insert v S).card < n := by
        rw [← hcard]
        apply Finset.card_lt_card
        refine ⟨?_, ?_⟩
        · intro w hw
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
            at hw ⊢
          exact hw.2
        · intro hsub
          have := hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
          simp at this
      apply ih _ hcard' (insert v S) rfl hS'
      rw [assignmentProb_chain P v S (paG E v) hpa (hP S hS v hv hpa) x,
        ← condFactorG_eq_assignmentProb E P v x, hprod, Finset.prod_insert hv]

/-- DAG factorization is equivalent to the ordered local Markov property,
including for distributions that assign zero probability to some assignments. -/
lemma factorizesOverG_iff_orderedLocalMarkov (E : V → V → Prop) (hG : Acyclic E)
    (P : PMF (ValProd Val)) : FactorizesOverG E P ↔ OrderedLocalMarkov E P :=
  ⟨fun h => h.orderedLocalMarkov hG, fun h => h.factorizes hG⟩

namespace DAG

variable {G : DAG V}

/-- A bundled perfect map satisfies the ordered local Markov property. -/
lemma IsPerfectMapDAG.orderedLocalMarkov {P : PMF G.valueSpace}
    (hP : G.IsPerfectMapDAG P) : OrderedLocalMarkov G.edge P := by
  intro S hS v hv hpa
  apply (hP {v} S (paG G.edge v)).mp
  exact dSeparated_orderedLocal G.edge S hS v hv hpa

variable [∀ v, Fintype (G.Val v)]

/-- A perfect-map distribution factorizes over its bundled graph. -/
lemma IsPerfectMapDAG.factorizes {P : PMF G.valueSpace}
    (hP : G.IsPerfectMapDAG P) : G.Factorizes P :=
  hP.orderedLocalMarkov.factorizes G.acyclic

end DAG

end BayesianNetwork

end

section

/-!
# Structural separation by a coloring of the DAG

When every unconditioned parent has its child's color, latent coordinates can
be merged by color without changing the conditioning event.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*} [Fintype V]
variable {Val : V → Type*} [∀ v, Fintype (Val v)] [∀ v, Nontrivial (Val v)]

/-- Each unconditioned parent has the color of its child. -/
def CompatibleColoring (E : V → V → Prop) (S C : Finset V) (color : V → Bool) : Prop :=
  ∀ v ∈ S, ∀ u ∈ paG E v, u ∉ C → color u = color v

namespace DAG

variable (G : DAG V) [∀ v, Fintype (G.Val v)]

/-- Latent coordinates assigned the first color. -/
noncomputable def colorFactors  (color : V → Bool) : Finset (Index G) :=
  Finset.univ.filter (fun i => color i.1 = true)

/-- Merging latent coordinates by color copies each node value from its
assigned outcome, provided the two outcomes agree on the conditioning set. -/
lemma node_merge_coloring
    (S C : Finset V) (hS : AncClosed G.edge S) (color : V → Bool)
    (hcolor : CompatibleColoring G.edge S C color)
    (ω₁ ω₂ : latentSpace G)
    (hC : nodes G C ω₁ = nodes G C ω₂) :
    ∀ v ∈ S, node G v (merge (colorFactors G color) ω₁ ω₂) =
      if color v then node G v ω₁ else node G v ω₂ := by
  intro v
  induction v using (G.ancestor_wellFounded).induction with
  | h v ih =>
    intro hv
    have hp (u : ↥(paG G.edge v)) :
        node G u (merge (colorFactors G color) ω₁ ω₂) =
          if color v then node G u ω₁ else node G u ω₂ := by
      have hu := ih u (Relation.TransGen.single (mem_paG.mp u.property))
        (hS v hv u u.property)
      by_cases huC : (u : V) ∈ C
      · have he := congrFun hC ⟨u, huC⟩
        change node G u ω₁ = node G u ω₂ at he
        rw [hu, he]
        split <;> split <;> rfl
      · rw [hu, hcolor v hv u u.property huC]
    cases hc : color v
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      rw [node_spec G, node_spec G, funext hp]
      apply merge_not_mem
      simp [colorFactors, hc]
    · simp only [hc, ↓reduceIte] at hp ⊢
      rw [node_spec G, node_spec G, funext hp]
      apply merge_mem
      simp [colorFactors, hc]

/-- Variables of one color are generated by the latent coordinates of that
color on every fiber of the conditioning variable. -/
lemma coloring_generates
    (S A C : Finset V) (hS : AncClosed G.edge S) (hAS : A ⊆ S) (hCS : C ⊆ S)
    (color : V → Bool) (hcolor : CompatibleColoring G.edge S C color)
    (hA : ∀ v ∈ A, v ∉ C → color v = true) (z : (v : ↥C) → G.Val v) :
    Generates (colorFactors G color) (nodes G A) {ω | nodes G C ω = z} := by
  have hcopy (U : Finset V) (hUS : U ⊆ S) (hU : ∀ v ∈ U, v ∉ C → color v = true)
      (ω₁ ω₂ : latentSpace G)
      (h₁ : nodes G C ω₁ = z) (h₂ : nodes G C ω₂ = z) :
      nodes G U (merge (colorFactors G color) ω₁ ω₂) = nodes G U ω₁ := by
    have hC := h₁.trans h₂.symm
    funext v
    change node G v (merge (colorFactors G color) ω₁ ω₂) = node G v ω₁
    have hs := node_merge_coloring G S C hS color hcolor ω₁ ω₂ hC v (hUS v.property)
    by_cases hvC : (v : V) ∈ C
    · have he := congrFun hC ⟨v, hvC⟩
      change node G v ω₁ = node G v ω₂ at he
      rw [hs, he]
      split <;> rfl
    · rw [hs, hU v v.property hvC]
      rfl
  constructor
  · intro ω₁ ω₂ h₁ h₂
    exact (hcopy C hCS (fun v hv hn => (hn hv).elim) ω₁ ω₂ h₁ h₂).trans h₁
  · intro ω₁ ω₂ h₁ h₂ hagree
    have hm := hcopy A hAS hA ω₁ ω₂ h₁ h₂
    rw [merge_eq_of_agree hagree] at hm
    exact hm.symm

/-- A compatible coloring which separates the endpoint sets proves their
structural independence given the conditioning set. -/
lemma structIndep_of_coloring
    (S A B C : Finset V) (hS : AncClosed G.edge S) (hAS : A ⊆ S) (hBS : B ⊆ S) (hCS : C ⊆ S)
    (color : V → Bool) (hcolor : CompatibleColoring G.edge S C color)
    (hA : ∀ v ∈ A, v ∉ C → color v = true)
    (hB : ∀ v ∈ B, v ∉ C → color v = false) :
    StructIndep (nodes G A) (nodes G B) (nodes G C) := by
  intro z
  have hX := history_minimal (nodes G A) {ω | nodes G C ω = z}
    (colorFactors G color) (coloring_generates G S A C hS hAS hCS color hcolor hA z)
  have hcolor' : CompatibleColoring G.edge S C (fun v => (color v).not) := by
    intro v hv u hu hn
    exact congrArg Bool.not (hcolor v hv u hu hn)
  have hB' : ∀ v ∈ B, v ∉ C → (color v).not = true := by
    intro v hv hn
    simp [hB v hv hn]
  have hY := history_minimal (nodes G B) {ω | nodes G C ω = z}
    (colorFactors G (fun v => (color v).not))
    (coloring_generates G S B C hS hBS hCS _ hcolor' hB' z)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  simp only [Finset.mem_inter] at hi
  have hc : color i.1 = true := by simpa [colorFactors] using hX hi.1
  have hnc : (color i.1).not = true := by simpa [colorFactors] using hY hi.2
  simp [hc] at hnc

end DAG

end BayesianNetwork

end

section

/-!
# Active paths and d-separation

Path operations for the graphical part of the DAG/FSM equivalence. The existing
list representation permits repeated vertices; the lemmas here track activity
through path operations explicitly.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*}

/-- An interior vertex is active when a collider has a conditioned descendant,
and a non-collider is not conditioned on. -/
def ActiveTriple (E : V → V → Prop) (C : Finset V) (x w y : V) : Prop :=
  (IsCollider E x w y → DescOrSelfIn E C w) ∧
    (¬ IsCollider E x w y → w ∉ C)

/-- Reversing a triple preserves its activity. -/
lemma activeTriple_reverse_iff (E : V → V → Prop) (C : Finset V) (x w y : V) :
    ActiveTriple E C y w x ↔ ActiveTriple E C x w y := by
  simp only [ActiveTriple, IsCollider, and_comm]

/-- A path is active when its endpoints and every interior triple are active. -/
def IsActivePath (E : V → V → Prop) (C : Finset V) (a b : V) (p : List V) : Prop :=
  IsPath E a b p ∧ a ∉ C ∧ b ∉ C ∧ ¬ PathBlocked E C p

/-- D-connection is witnessed by an active path between the two sets. -/
lemma not_dSeparated_iff (E : V → V → Prop) (A B C : Finset V) :
    ¬ DSeparated E A B C ↔ ∃ a ∈ A, ∃ b ∈ B, ∃ p, IsActivePath E C a b p := by
  simp only [DSeparated, not_forall, IsActivePath]
  constructor
  · rintro ⟨a, ha, haC, b, hb, hbC, p, hp, hactive⟩
    exact ⟨a, ha, b, hb, p, hp, haC, hbC, hactive⟩
  · rintro ⟨a, ha, b, hb, p, hp, haC, hbC, hactive⟩
    exact ⟨a, ha, haC, b, hb, hbC, p, hp, hactive⟩

/-- Conditioning endpoints may be removed from both endpoint sets. -/
lemma dSeparated_sdiff_conditioning (E : V → V → Prop) (A B C : Finset V) :
    DSeparated E A B C ↔ DSeparated E (A \ C) (B \ C) C := by
  constructor
  · intro h a ha _ b hb _
    exact h a (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2
      b (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hb).2
  · intro h a ha haC b hb hbC
    exact h a (Finset.mem_sdiff.mpr ⟨ha, haC⟩) haC
      b (Finset.mem_sdiff.mpr ⟨hb, hbC⟩) hbC

lemma PathBlocked.append_left {E : V → V → Prop} {C : Finset V} {p : List V}
    (h : PathBlocked E C p) (q : List V) : PathBlocked E C (q ++ p) := by
  obtain ⟨l, x, w, y, r, he, hb⟩ := h
  exact ⟨q ++ l, x, w, y, r, by simp [he, List.append_assoc], hb⟩

lemma PathBlocked.append_right {E : V → V → Prop} {C : Finset V} {p : List V}
    (h : PathBlocked E C p) (q : List V) : PathBlocked E C (p ++ q) := by
  obtain ⟨l, x, w, y, r, he, hb⟩ := h
  exact ⟨l, x, w, y, r ++ q, by simp [he, List.append_assoc], hb⟩

/-- A blocked triple remains blocked when the path is reversed. -/
lemma PathBlocked.reverse {E : V → V → Prop} {C : Finset V} {p : List V}
    (h : PathBlocked E C p) : PathBlocked E C p.reverse := by
  obtain ⟨l, x, w, y, r, he, hb⟩ := h
  refine ⟨r.reverse, y, w, x, l.reverse, ?_, ?_⟩
  · simp [he, List.reverse_append, List.append_assoc]
  · simpa only [IsCollider, and_comm] using hb

lemma pathBlocked_reverse_iff (E : V → V → Prop) (C : Finset V) (p : List V) :
    PathBlocked E C p.reverse ↔ PathBlocked E C p :=
  ⟨fun h => by simpa using h.reverse, PathBlocked.reverse⟩

/-- An unblocked path is exactly a list whose interior triples are active. -/
lemma not_pathBlocked_iff (E : V → V → Prop) (C : Finset V) (p : List V) :
    ¬ PathBlocked E C p ↔
      ∀ l x w y r, p = l ++ x :: w :: y :: r → ActiveTriple E C x w y := by
  simp only [PathBlocked, not_exists, not_and, not_or, ActiveTriple]
  constructor
  · intro h l x w y r he
    have ht := h l x w y r he
    exact ⟨fun hc => Classical.not_not.mp (ht.2 hc), ht.1⟩
  · intro h l x w y r he
    have ht := h l x w y r he
    exact ⟨ht.2, fun hc hn => hn (ht.1 hc)⟩

/-- Activity of the first triple and of the tail characterizes activity of a
list with at least three vertices. -/
lemma not_pathBlocked_cons_cons_cons (E : V → V → Prop) (C : Finset V)
    (a b c : V) (r : List V) :
    ¬ PathBlocked E C (a :: b :: c :: r) ↔
      ActiveTriple E C a b c ∧ ¬ PathBlocked E C (b :: c :: r) := by
  constructor
  · intro h
    exact ⟨(not_pathBlocked_iff E C _).mp h [] a b c r rfl,
      fun ht => h (ht.cons a)⟩
  · rintro ⟨habc, ht⟩
    rw [not_pathBlocked_iff]
    intro l x w y s he
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact habc
    | cons z l =>
      have he' : b :: c :: r = l ++ x :: w :: y :: s := (List.cons.inj he).2
      exact (not_pathBlocked_iff E C _).mp ht l x w y s he'

/-- Having a conditioned descendant propagates backwards along an edge. -/
lemma DescOrSelfIn.of_edge {E : V → V → Prop} {C : Finset V} {a b : V}
    (hab : E a b) (hb : DescOrSelfIn E C b) : DescOrSelfIn E C a := by
  rcases hb with hb | ⟨d, hd, hbd⟩
  · exact Or.inr ⟨b, hb, Relation.TransGen.single hab⟩
  · exact Or.inr ⟨d, hd, (Relation.TransGen.single hab).trans hbd⟩

/-- An active triple entered along a forward edge must leave along a forward
edge if its middle vertex has no conditioned descendant. -/
lemma ActiveTriple.forward {E : V → V → Prop} {C : Finset V} {a w y : V}
    (h : ActiveTriple E C a w y) (haw : E a w)
    (hwy : E w y ∨ E y w) (hw : ¬ DescOrSelfIn E C w) : E w y := by
  rcases hwy with hwy | hyw
  · exact hwy
  · exact (hw (h.1 ⟨haw, hyw⟩)).elim

/-- Without a conditioned descendant, an active path that starts with a
forward edge follows directed edges all the way to its endpoint. -/
lemma active_forward_reaches {E : V → V → Prop} {C : Finset V}
    {a w b : V} {r : List V} (ha : ¬ DescOrSelfIn E C a) (haw : E a w)
    (hp : IsPath E a b (a :: w :: r)) (hactive : ¬ PathBlocked E C (a :: w :: r)) :
    Relation.TransGen E a b := by
  induction r generalizing a w with
  | nil =>
    have hwb : w = b := by simpa using hp.2.2.1
    exact hwb ▸ Relation.TransGen.single haw
  | cons y r ih =>
    have hw : ¬ DescOrSelfIn E C w := fun h => ha (h.of_edge haw)
    have htail : IsPath E w b (w :: y :: r) :=
      ⟨by simp, rfl, by simpa only [List.getLast?_cons_cons] using hp.2.2.1,
        (List.isChain_cons_cons.mp hp.2.2.2).2⟩
    have ht := (not_pathBlocked_cons_cons_cons E C a w y r).mp hactive
    have hwy := ht.1.forward haw (List.isChain_cons_cons.mp htail.2.2.2).1 hw
    exact (Relation.TransGen.single haw).trans (ih hw hwy htail ht.2)

/-- Deleting a loop preserves the activity of the triple at the join. -/
lemma activeTriple_erase_loop {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} (x w y : V) (m r : List V)
    (hchain : List.IsChain (fun a b => E a b ∨ E b a) (x :: w :: (m ++ w :: y :: r)))
    (hactive : ¬ PathBlocked E C (x :: w :: (m ++ w :: y :: r))) :
    ActiveTriple E C x w y := by
  cases m with
  | nil =>
    have hww : E w w := by
      have h := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).1
      exact h.elim id id
    exact (hG w (Relation.TransGen.single hww)).elim
  | cons u m =>
    have hfirst := (not_pathBlocked_cons_cons_cons E C x w u _).mp hactive
    have hwu := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).1
    constructor
    · intro hc
      by_contra hw
      have hout : E w u := hfirst.1.forward hc.1 hwu hw
      have hloopchain : List.IsChain (fun a b => E a b ∨ E b a)
          (w :: u :: (m ++ [w])) := by
        exact (List.isChain_cons_split.mp (List.isChain_cons_cons.mp hchain).2).1
      have hloopactive : ¬ PathBlocked E C (w :: u :: (m ++ [w])) := by
        intro h
        apply hactive
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          (h.append_right (y :: r)).cons x
      have hloop : IsPath E w w (w :: u :: (m ++ [w])) :=
        ⟨by simp, rfl, by
          change ((w :: u :: m) ++ [w]).getLast? = some w
          rw [List.getLast?_append]
          rfl, hloopchain⟩
      exact hG w (active_forward_reaches hw hout hloop hloopactive)
    · intro hnc hwC
      have hleft : E x w := by
        by_contra hn
        exact hfirst.1.2 (fun hc => hn hc.1) hwC
      let t := u :: m
      have ht : t ≠ [] := by simp [t]
      have hlast : ActiveTriple E C (t.getLast ht) w y := by
        apply (not_pathBlocked_iff E C _).mp hactive (x :: w :: t.dropLast)
          (t.getLast ht) w y r
        change x :: w :: (t ++ w :: y :: r) =
          x :: w :: (t.dropLast ++ t.getLast ht :: w :: y :: r)
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          congrArg (fun q => x :: w :: (q ++ w :: y :: r))
            (List.dropLast_append_getLast ht).symm
      have hright : E y w := by
        by_contra hn
        exact hlast.2 (fun hc => hn hc.2) hwC
      exact hnc ⟨hleft, hright⟩

lemma PathBlocked.length_ge_three {E : V → V → Prop} {C : Finset V} {p : List V}
    (h : PathBlocked E C p) : 3 ≤ p.length := by
  obtain ⟨l, x, w, y, r, rfl, _⟩ := h
  simp only [List.length_append, List.length_cons]
  omega

/-- Removing the segment between two occurrences of a vertex preserves
activity throughout the remaining list. -/
lemma not_pathBlocked_erase_loop {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} (l m r : List V) (w : V)
    (hchain : List.IsChain (fun a b => E a b ∨ E b a) (l ++ w :: (m ++ w :: r)))
    (hactive : ¬ PathBlocked E C (l ++ w :: (m ++ w :: r))) :
    ¬ PathBlocked E C (l ++ w :: r) := by
  revert hchain hactive
  induction l with
  | nil =>
    intro _ hactive h
    apply hactive
    simpa using h.append_left (w :: m)
  | cons x l ih =>
    intro hchain hactive
    cases l with
    | nil =>
      cases r with
      | nil =>
        intro h
        have := h.length_ge_three
        simp at this
      | cons y r =>
        apply (not_pathBlocked_cons_cons_cons E C x w y r).mpr
        refine ⟨activeTriple_erase_loop hG x w y m r hchain hactive, ?_⟩
        intro h
        apply hactive
        simpa using h.append_left (x :: w :: m)
    | cons z l =>
      have htailchain := (List.isChain_cons_cons.mp hchain).2
      have htailactive : ¬ PathBlocked E C (z :: (l ++ w :: (m ++ w :: r))) :=
        fun h => hactive (h.cons x)
      have htail := ih htailchain htailactive
      cases l with
      | nil =>
        exact (not_pathBlocked_cons_cons_cons E C x z w r).mpr
          ⟨((not_pathBlocked_cons_cons_cons E C x z w _).mp hactive).1, htail⟩
      | cons t l =>
        exact (not_pathBlocked_cons_cons_cons E C x z t _).mpr
          ⟨((not_pathBlocked_cons_cons_cons E C x z t _).mp hactive).1, htail⟩

/-- Removing a repeated-vertex segment preserves adjacency and endpoints. -/
lemma IsPath.erase_loop {E : V → V → Prop} {a b w : V} {l m r : List V}
    (h : IsPath E a b (l ++ w :: (m ++ w :: r))) : IsPath E a b (l ++ w :: r) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · cases l <;> simpa using h.2.1
  · have he : (l ++ w :: (m ++ w :: r)).getLast? = (l ++ w :: r).getLast? := by
      cases r <;> simp [List.getLast?_append, List.getLast?_cons]
    exact he ▸ h.2.2.1
  · have hsplit := List.isChain_split.mp h.2.2.2
    apply List.isChain_split.mpr
    exact ⟨hsplit.1, (List.isChain_cons_split.mp hsplit.2).2⟩

/-- Loop deletion preserves an active path on a DAG. -/
lemma IsActivePath.erase_loop {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b w : V} {l m r : List V}
    (h : IsActivePath E C a b (l ++ w :: (m ++ w :: r))) :
    IsActivePath E C a b (l ++ w :: r) :=
  ⟨h.1.erase_loop, h.2.1, h.2.2.1,
    not_pathBlocked_erase_loop hG l m r w h.1.2.2.2 h.2.2.2⟩

/-- A list with a repeated vertex contains a segment between two occurrences
of that vertex. -/
lemma exists_loop_of_not_nodup (p : List V) (h : ¬ p.Nodup) :
    ∃ l w m r, p = l ++ w :: (m ++ w :: r) := by
  induction p with
  | nil => simp at h
  | cons a p ih =>
    by_cases ha : a ∈ p
    · obtain ⟨m, r, he⟩ := List.mem_iff_append.mp ha
      exact ⟨[], a, m, r, by simp [he]⟩
    · have hn : ¬ p.Nodup := fun hn => h (List.nodup_cons.mpr ⟨ha, hn⟩)
      obtain ⟨l, w, m, r, he⟩ := ih hn
      exact ⟨a :: l, w, m, r, by simp [he]⟩

/-- Every active walk in a DAG has an active path with no repeated vertices. -/
lemma IsActivePath.exists_nodup {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b : V} {p : List V} (h : IsActivePath E C a b p) :
    ∃ q, IsActivePath E C a b q ∧ q.Nodup := by
  suffices H : ∀ n : ℕ, ∀ p : List V, p.length = n → IsActivePath E C a b p →
      ∃ q, IsActivePath E C a b q ∧ q.Nodup from H p.length p rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hlen hp
    by_cases hd : p.Nodup
    · exact ⟨p, hp, hd⟩
    · obtain ⟨l, w, m, r, rfl⟩ := exists_loop_of_not_nodup p hd
      have hshort : (l ++ w :: r).length < n := by
        rw [← hlen]
        simp only [List.length_append, List.length_cons]
        omega
      exact ih _ hshort _ rfl (hp.erase_loop hG)

/-- The walk-based definition of d-separation agrees with testing only paths
whose vertices are all distinct. -/
lemma dSeparated_iff_simple_paths (E : V → V → Prop) (hG : Acyclic E)
    (A B C : Finset V) :
    DSeparated E A B C ↔
      ∀ a ∈ A, a ∉ C → ∀ b ∈ B, b ∉ C → ∀ p,
        IsPath E a b p → p.Nodup → PathBlocked E C p := by
  constructor
  · intro h a ha haC b hb hbC p hp _
    exact h a ha haC b hb hbC p hp
  · intro h a ha haC b hb hbC p hp
    by_contra hn
    obtain ⟨q, hq, hnodup⟩ :=
      (show IsActivePath E C a b p from ⟨hp, haC, hbC, hn⟩).exists_nodup hG
    exact hq.2.2.2 (h a ha haC b hb hbC q hq.1 hnodup)

end BayesianNetwork

end

section

/-!
# Ancestral moral graphs

The graph used to test d-separation keeps the ancestors of the queried vertices,
joins parents with a common child, and removes conditioned vertices.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*} [Fintype V]

/-- A set together with all its ancestors. -/
noncomputable def ancestralClosure (E : V → V → Prop) (S : Finset V) : Finset V :=
  Finset.univ.filter (DescOrSelfIn E S)

lemma mem_ancestralClosure (E : V → V → Prop) (S : Finset V) (v : V) :
    v ∈ ancestralClosure E S ↔ DescOrSelfIn E S v := by simp [ancestralClosure]

lemma subset_ancestralClosure (E : V → V → Prop) (S : Finset V) :
    S ⊆ ancestralClosure E S := fun _ hv => (mem_ancestralClosure E S _).mpr (Or.inl hv)

lemma ancestralClosure_ancClosed (E : V → V → Prop) (S : Finset V) :
    AncClosed E (ancestralClosure E S) := by
  intro w hw u hu
  rw [mem_ancestralClosure] at hw ⊢
  exact hw.of_edge (mem_paG.mp hu)

/-- Every active path stays within any ancestral set containing its endpoints
and the conditioning set. -/
lemma IsActivePath.mem_ancestorClosed {E : V → V → Prop} {S C : Finset V}
    (hS : AncClosed E S) (hCS : C ⊆ S) {a b : V} {p : List V}
    (h : IsActivePath E C a b p) (ha : a ∈ S) (hb : b ∈ S) :
    ∀ v ∈ p, v ∈ S := by
  have H : ∀ (p : List V) (a : V), IsPath E a b p → ¬ PathBlocked E C p →
      a ∈ S → ∀ v ∈ p, v ∈ S := by
    intro p
    induction p with
    | nil => intros; simp_all
    | cons x p ih =>
      intro a hp hactive ha
      have hxa : x = a := by simpa using hp.2.1
      subst x
      cases p with
      | nil => simpa using ha
      | cons w r =>
        have htail : IsPath E w b (w :: r) :=
          ⟨by simp, rfl, by simpa only [List.getLast?_cons_cons] using hp.2.2.1,
            (List.isChain_cons_cons.mp hp.2.2.2).2⟩
        have htailactive : ¬ PathBlocked E C (w :: r) := fun h => hactive (h.cons a)
        have hw : w ∈ S := by
          by_contra hw
          cases r with
          | nil =>
            have hwb : w = b := by simpa using htail.2.2.1
            exact hw (hwb.symm ▸ hb)
          | cons y r =>
            have haw : E a w :=
              ((List.isChain_cons_cons.mp hp.2.2.2).1).resolve_right
                (fun hwa => hw (hS a ha w (mem_paG.mpr hwa)))
            have hn : ¬ DescOrSelfIn E C w := by
              rintro (hwC | ⟨d, hd, hwd⟩)
              · exact hw (hCS hwC)
              · exact hw (hS.of_path hwd (hCS hd))
            have ht := ((not_pathBlocked_cons_cons_cons E C a w y r).mp hactive).1
            have hwy := ht.forward haw (List.isChain_cons_cons.mp htail.2.2.2).1 hn
            exact htailactive (pathBlocked_of_forward_to_ancestral hS hCS hw hwy htail hb)
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ha
        · exact ih w htail htailactive hw v hv
  exact H p a h.1 h.2.2.2 ha

/-- In particular, all vertices of an active path are ancestors of an endpoint
or of a conditioned vertex. -/
lemma IsActivePath.mem_ancestralClosure {E : V → V → Prop} {A B C : Finset V}
    {a b : V} {p : List V} (h : IsActivePath E C a b p) (ha : a ∈ A) (hb : b ∈ B) :
    ∀ v ∈ p, v ∈ ancestralClosure E (A ∪ B ∪ C) := by
  apply h.mem_ancestorClosed (ancestralClosure_ancClosed E (A ∪ B ∪ C))
  · intro v hv
    exact subset_ancestralClosure E _ (by simp [hv])
  · exact subset_ancestralClosure E _ (by simp [ha])
  · exact subset_ancestralClosure E _ (by simp [hb])

omit [Fintype V] in
/-- Two distinct vertices are joined in the moral graph when they are joined
by an edge or have a common child in the retained ancestral set. -/
def MoralEdge (E : V → V → Prop) (S : Finset V) (x y : V) : Prop :=
  x ≠ y ∧ (E x y ∨ E y x ∨ ∃ w ∈ S, E x w ∧ E y w)

omit [Fintype V] in
/-- Connectivity in the moral graph on `S` after removing `C`. -/
def MoralConnected (E : V → V → Prop) (S C : Finset V) (a b : V) : Prop :=
  a ∈ S \ C ∧ b ∈ S \ C ∧
    Relation.ReflTransGen (fun x y => x ∈ S \ C ∧ y ∈ S \ C ∧ MoralEdge E S x y) a b

omit [Fintype V] in
lemma MoralConnected.refl (E : V → V → Prop) (S C : Finset V) {a : V}
    (ha : a ∈ S \ C) : MoralConnected E S C a a := ⟨ha, ha, .refl⟩

omit [Fintype V] in
lemma MoralConnected.trans {E : V → V → Prop} {S C : Finset V} {a b d : V}
    (hab : MoralConnected E S C a b) (hbd : MoralConnected E S C b d) :
    MoralConnected E S C a d := ⟨hab.1, hbd.2.1, hab.2.2.trans hbd.2.2⟩

omit [Fintype V] in
lemma MoralConnected.of_link {E : V → V → Prop} {S C : Finset V} {a b : V}
    (ha : a ∈ S \ C) (hb : b ∈ S \ C)
    (hlink : E a b ∨ E b a ∨ ∃ w ∈ S, E a w ∧ E b w) : MoralConnected E S C a b := by
  by_cases heq : a = b
  · subst b
    exact .refl E S C ha
  · exact ⟨ha, hb, Relation.ReflTransGen.single ⟨ha, hb, heq, hlink⟩⟩

omit [Fintype V] in
/-- An active path gives a connection in the ancestral moral graph after
conditioned vertices are removed. -/
lemma IsActivePath.moralConnected {E : V → V → Prop} (hG : Acyclic E)
    {S C : Finset V} {a b : V} {p : List V} (h : IsActivePath E C a b p)
    (hmem : ∀ v ∈ p, v ∈ S) : MoralConnected E S C a b := by
  have H : ∀ n : ℕ, ∀ p : List V, p.length = n → ∀ a,
      IsActivePath E C a b p → (∀ v ∈ p, v ∈ S) → MoralConnected E S C a b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hlen a hp hmem
      cases p with
      | nil => exact (hp.1.1 rfl).elim
      | cons x p =>
        have hxa : x = a := by simpa using hp.1.2.1
        subst x
        have ha : a ∈ S \ C := Finset.mem_sdiff.mpr ⟨hmem a (by simp), hp.2.1⟩
        cases p with
        | nil =>
          have hab : a = b := by simpa using hp.1.2.2.1
          subst b
          exact .refl E S C ha
        | cons w r =>
          have htail : IsPath E w b (w :: r) :=
            ⟨by simp, rfl, by simpa only [List.getLast?_cons_cons] using hp.1.2.2.1,
              (List.isChain_cons_cons.mp hp.1.2.2.2).2⟩
          have htailactive : ¬ PathBlocked E C (w :: r) := fun h => hp.2.2.2 (h.cons a)
          by_cases hwC : w ∈ C
          · cases r with
            | nil =>
              have hwb : w = b := by simpa using htail.2.2.1
              exact (hp.2.2.1 (hwb ▸ hwC)).elim
            | cons y r =>
              have ht := (not_pathBlocked_cons_cons_cons E C a w y r).mp hp.2.2.2
              have hc : IsCollider E a w y := by
                by_contra hn
                exact ht.1.2 hn hwC
              have hyC : y ∉ C := by
                cases r with
                | nil =>
                  have hyb : y = b := by simpa using htail.2.2.1
                  exact hyb.symm ▸ hp.2.2.1
                | cons z r =>
                  apply ((not_pathBlocked_cons_cons_cons E C w y z r).mp ht.2).1.2
                  intro hycoll
                  exact hG w ((Relation.TransGen.single hycoll.1).trans
                    (Relation.TransGen.single hc.2))
              have hy : y ∈ S \ C := Finset.mem_sdiff.mpr ⟨hmem y (by simp), hyC⟩
              apply (MoralConnected.of_link ha hy (Or.inr (Or.inr
                ⟨w, hmem w (by simp), hc⟩))).trans
              have hshort : (y :: r).length < n := by
                rw [← hlen]
                simp only [List.length_cons]
                omega
              apply ih _ hshort _ rfl y
              · exact ⟨⟨by simp, rfl,
                  by simpa only [List.getLast?_cons_cons] using htail.2.2.1,
                  (List.isChain_cons_cons.mp htail.2.2.2).2⟩,
                  hyC, hp.2.2.1, fun h => ht.2 (h.cons w)⟩
              · intro v hv
                exact hmem v (by simp only [List.mem_cons] at hv ⊢; tauto)
          · have hw : w ∈ S \ C := Finset.mem_sdiff.mpr ⟨hmem w (by simp), hwC⟩
            have hlink : E a w ∨ E w a ∨ ∃ t ∈ S, E a t ∧ E w t :=
              ((List.isChain_cons_cons.mp hp.1.2.2.2).1).imp_right Or.inl
            apply (MoralConnected.of_link ha hw hlink).trans
            have hshort : (w :: r).length < n := by
              rw [← hlen]
              simp only [List.length_cons]
              omega
            apply ih _ hshort _ rfl w ⟨htail, hwC, hp.2.2.1, htailactive⟩
            intro v hv
            exact hmem v (List.mem_cons_of_mem a hv)
  exact H p.length p rfl a h hmem

/-- Moral separation in the ancestral graph implies d-separation. -/
lemma dSeparated_of_moral_separation (E : V → V → Prop) (hG : Acyclic E)
    (A B C : Finset V)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ MoralConnected E (ancestralClosure E (A ∪ B ∪ C)) C a b) :
    DSeparated E A B C := by
  by_contra hn
  obtain ⟨a, ha, b, hb, p, hp⟩ := (not_dSeparated_iff E A B C).mp hn
  exact hsep a ha b hb (hp.moralConnected hG (hp.mem_ancestralClosure ha hb))

end BayesianNetwork

end

section

/-!
# Extending active paths

Path operations used to recover d-connection from moral-graph connectivity.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*}

lemma IsPath.reverse {E : V → V → Prop} {a b : V} {p : List V}
    (h : IsPath E a b p) : IsPath E b a p.reverse := by
  refine ⟨by simpa using h.1, by simpa using h.2.2.1, by simpa using h.2.1, ?_⟩
  rw [List.isChain_reverse]
  exact h.2.2.2.imp (fun _ _ he => he.symm)

lemma IsActivePath.reverse {E : V → V → Prop} {C : Finset V} {a b : V} {p : List V}
    (h : IsActivePath E C a b p) : IsActivePath E C b a p.reverse :=
  ⟨h.1.reverse, h.2.2.1, h.2.1, fun hb => h.2.2.2 ((pathBlocked_reverse_iff E C p).mp hb)⟩

lemma IsActivePath.singleton (E : V → V → Prop) (C : Finset V) {a : V}
    (ha : a ∉ C) : IsActivePath E C a a [a] := by
  refine ⟨by simp [IsPath], ha, ha, ?_⟩
  intro h
  have := h.length_ge_three
  simp at this

/-- Appending a vertex creates only one potentially new interior triple. -/
lemma not_pathBlocked_snoc {E : V → V → Prop} {C : Finset V} {p : List V} {b y : V}
    (hlast : p.getLast? = some b) (hactive : ¬ PathBlocked E C p)
    (hjoin : ∀ l z, p = l ++ [z, b] → ActiveTriple E C z b y) :
    ¬ PathBlocked E C (p ++ [y]) := by
  revert hlast hactive hjoin
  induction p generalizing b with
  | nil => intro hlast; simp at hlast
  | cons x p ih =>
    intro hlast hactive hjoin
    cases p with
    | nil =>
      intro h
      have := h.length_ge_three
      simp at this
    | cons z r =>
      cases r with
      | nil =>
        have hzb : z = b := by simpa using hlast
        subst z
        apply (not_pathBlocked_cons_cons_cons E C x b y []).mpr
        refine ⟨hjoin [] x rfl, ?_⟩
        intro h
        have := h.length_ge_three
        simp at this
      | cons w r =>
        have ht := (not_pathBlocked_cons_cons_cons E C x z w r).mp hactive
        apply (not_pathBlocked_cons_cons_cons E C x z w (r ++ [y])).mpr
        refine ⟨ht.1, ih (b := b) (by simpa only [List.getLast?_cons_cons] using hlast) ht.2 ?_⟩
        intro l q he
        exact hjoin (x :: l) q (by simp [he])

lemma IsPath.snoc {E : V → V → Prop} {a b y : V} {p : List V}
    (h : IsPath E a b p) (hby : E b y ∨ E y b) : IsPath E a y (p ++ [y]) := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp h.2.2.1
  refine ⟨by simp, ?_, List.getLast?_concat, ?_⟩
  · cases l <;> simpa using h.2.1
  · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      (List.isChain_split.mpr ⟨h.2.2.2, List.isChain_pair.mpr hby⟩ :
        List.IsChain (fun x y => E x y ∨ E y x) (l ++ b :: [y]))

/-- An outgoing edge at the old endpoint cannot create a collider there. -/
lemma not_pathBlocked_snoc_child {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b y : V} {p : List V} (hp : IsPath E a b p)
    (hactive : ¬ PathBlocked E C p) (hb : b ∉ C) (hby : E b y) :
    ¬ PathBlocked E C (p ++ [y]) := by
  apply not_pathBlocked_snoc hp.2.2.1 hactive
  intro l z _
  refine ⟨fun hc => ?_, fun _ => hb⟩
  exact (hG b ((Relation.TransGen.single hby).trans (Relation.TransGen.single hc.2))).elim

/-- An active path can be extended along an outgoing edge to an
unconditioned vertex. -/
lemma IsActivePath.snoc_child {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b y : V} {p : List V} (h : IsActivePath E C a b p)
    (hby : E b y) (hy : y ∉ C) : IsActivePath E C a y (p ++ [y]) :=
  ⟨h.1.snoc (Or.inl hby), h.2.1, hy,
    not_pathBlocked_snoc_child hG h.1 h.2.2.2 h.2.2.1 hby⟩

/-- An incoming edge may extend a path when the old endpoint has a
conditioned descendant, so any newly formed collider is active. -/
lemma IsActivePath.snoc_parent {E : V → V → Prop}
    {C : Finset V} {a b y : V} {p : List V} (h : IsActivePath E C a b p)
    (hyb : E y b) (hb : DescOrSelfIn E C b) (hy : y ∉ C) :
    IsActivePath E C a y (p ++ [y]) := by
  refine ⟨h.1.snoc (Or.inr hyb), h.2.1, hy, ?_⟩
  exact not_pathBlocked_snoc h.1.2.2.1 h.2.2.2 (fun _ _ _ => ⟨fun _ => hb, fun _ => h.2.2.1⟩)

/-- An active collider connects a path endpoint to another parent. The
collider itself is allowed to be conditioned on. -/
lemma IsActivePath.snoc_collider {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b w y : V} {p : List V} (h : IsActivePath E C a b p)
    (hbw : E b w) (hyw : E y w) (hw : DescOrSelfIn E C w) (hy : y ∉ C) :
    IsActivePath E C a y (p ++ [w, y]) := by
  have hpw := h.1.snoc (Or.inl hbw)
  have haw := not_pathBlocked_snoc_child hG h.1 h.2.2.2 h.2.2.1 hbw
  have hpwy := hpw.snoc (Or.inr hyw)
  have hactive : ¬ PathBlocked E C ((p ++ [w]) ++ [y]) := by
    apply not_pathBlocked_snoc hpw.2.2.1 haw
    intro l z he
    have hep : p = l ++ [z] := by
      have he' : p ++ [w] = (l ++ [z]) ++ [w] := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using he
      exact (List.append_singleton_inj.mp he').1
    have hzb : z = b := by
      have hl := h.1.2.2.1
      rw [hep, List.getLast?_concat] at hl
      exact Option.some.inj hl
    subst z
    exact ⟨fun _ => hw, fun hn => (hn ⟨hbw, hyw⟩).elim⟩
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    (show IsActivePath E C a y ((p ++ [w]) ++ [y]) from ⟨hpwy, h.2.1, hy, hactive⟩)

/-- A conditioned descendant propagates backwards along a directed path,
including a path of length zero. -/
lemma DescOrSelfIn.of_reaches {E : V → V → Prop} {C : Finset V} {a b : V}
    (hab : Relation.ReflTransGen E a b) (hb : DescOrSelfIn E C b) : DescOrSelfIn E C a := by
  revert hb
  induction hab with
  | refl => exact fun h => h
  | @tail b c hab hbc ih => exact fun h => ih (h.of_edge hbc)

/-- If the endpoint has no conditioned descendant, an active path can be
extended along any directed path from that endpoint. -/
lemma IsActivePath.extend_forward {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b d : V} {p : List V} (h : IsActivePath E C a b p)
    (hb : ¬ DescOrSelfIn E C b) (hbd : Relation.ReflTransGen E b d) :
    ∃ q, IsActivePath E C a d q := by
  induction hbd with
  | refl => exact ⟨p, h⟩
  | @tail d e hbd hde ih =>
    obtain ⟨q, hq⟩ := ih
    have he : e ∉ C := fun he => hb (DescOrSelfIn.of_reaches (hbd.tail hde) (Or.inl he))
    exact ⟨q ++ [e], hq.snoc_child hG hde he⟩

/-- A directed path whose start has no conditioned descendant is active. -/
lemma exists_activePath_of_reaches {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b : V} (ha : ¬ DescOrSelfIn E C a) (hab : Relation.ReflTransGen E a b) :
    ∃ p, IsActivePath E C a b p :=
  (IsActivePath.singleton E C (fun h => ha (Or.inl h))).extend_forward hG ha hab

end BayesianNetwork

end

section

/-!
# From moral connectivity to an active path

A connection in the ancestral moral graph gives d-connection. The proof tracks
vertices reachable by active paths, including the case where a moral edge's
common child is an ancestor of an endpoint rather than a conditioned vertex.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*}

/-- A vertex reachable from an endpoint set by an active path. -/
def ActiveReachable (E : V → V → Prop) (C A : Finset V) (v : V) : Prop :=
  ∃ a ∈ A, ∃ p, IsActivePath E C a v p

lemma descOrSelfIn_iff_exists_reaches (E : V → V → Prop) (S : Finset V) (v : V) :
    DescOrSelfIn E S v ↔ ∃ d ∈ S, Relation.ReflTransGen E v d := by
  constructor
  · rintro (hv | ⟨d, hd, hpath⟩)
    · exact ⟨v, hv, .refl⟩
    · exact ⟨d, hd, hpath.to_reflTransGen⟩
  · rintro ⟨d, hd, hpath⟩
    exact DescOrSelfIn.of_reaches hpath (Or.inl hd)

lemma descOrSelfIn_union (E : V → V → Prop) (A B : Finset V) (v : V) :
    DescOrSelfIn E (A ∪ B) v ↔ DescOrSelfIn E A v ∨ DescOrSelfIn E B v := by
  simp only [descOrSelfIn_iff_exists_reaches, Finset.mem_union, or_and_right, exists_or]

lemma ActiveReachable.of_mem (E : V → V → Prop) (C A : Finset V) {a : V}
    (ha : a ∈ A) (haC : a ∉ C) : ActiveReachable E C A a :=
  ⟨a, ha, [a], IsActivePath.singleton E C haC⟩

lemma ActiveReachable.not_dSeparated {E : V → V → Prop} {A B C : Finset V} {b : V}
    (h : ActiveReachable E C A b) (hb : b ∈ B) : ¬ DSeparated E A B C := by
  obtain ⟨a, ha, p, hp⟩ := h
  exact (not_dSeparated_iff E A B C).mpr ⟨a, ha, b, hb, p, hp⟩

lemma ActiveReachable.snoc_child {E : V → V → Prop} (hG : Acyclic E)
    {A C : Finset V} {x y : V} (h : ActiveReachable E C A x)
    (hxy : E x y) (hy : y ∉ C) : ActiveReachable E C A y := by
  obtain ⟨a, ha, p, hp⟩ := h
  exact ⟨a, ha, p ++ [y], hp.snoc_child hG hxy hy⟩

lemma ActiveReachable.snoc_parent {E : V → V → Prop}
    {A C : Finset V} {x y : V} (h : ActiveReachable E C A x)
    (hyx : E y x) (hx : DescOrSelfIn E C x) (hy : y ∉ C) : ActiveReachable E C A y := by
  obtain ⟨a, ha, p, hp⟩ := h
  exact ⟨a, ha, p ++ [y], hp.snoc_parent hyx hx hy⟩

lemma ActiveReachable.snoc_collider {E : V → V → Prop} (hG : Acyclic E)
    {A C : Finset V} {x w y : V} (h : ActiveReachable E C A x)
    (hxw : E x w) (hyw : E y w) (hw : DescOrSelfIn E C w) (hy : y ∉ C) :
    ActiveReachable E C A y := by
  obtain ⟨a, ha, p, hp⟩ := h
  exact ⟨a, ha, p ++ [w, y], hp.snoc_collider hG hxw hyw hw hy⟩

/-- Reaching an unconditioned ancestor of the other endpoint set already
gives d-connection, when that ancestor has no conditioned descendant. -/
lemma ActiveReachable.not_dSeparated_of_descendant {E : V → V → Prop} (hG : Acyclic E)
    {A B C : Finset V} {x : V} (h : ActiveReachable E C A x)
    (hx : ¬ DescOrSelfIn E C x) (hB : DescOrSelfIn E B x) : ¬ DSeparated E A B C := by
  obtain ⟨a, ha, p, hp⟩ := h
  obtain ⟨b, hb, hxb⟩ := (descOrSelfIn_iff_exists_reaches E B x).mp hB
  obtain ⟨q, hq⟩ := hp.extend_forward hG hx hxb
  exact (not_dSeparated_iff E A B C).mpr ⟨a, ha, b, hb, q, hq⟩

/-- A parent of an unconditioned ancestor of the endpoint set is reachable
from that set. The parent may have other conditioned descendants. -/
lemma activeReachable_parent_of_ancestor {E : V → V → Prop} (hG : Acyclic E)
    {A C : Finset V} {x y : V} (hyx : E y x) (hy : y ∉ C)
    (hx : ¬ DescOrSelfIn E C x) (hA : DescOrSelfIn E A x) : ActiveReachable E C A y := by
  obtain ⟨a, ha, hxa⟩ := (descOrSelfIn_iff_exists_reaches E A x).mp hA
  have hp : IsActivePath E C y x [y, x] :=
    (IsActivePath.singleton E C hy).snoc_child hG hyx (fun h => hx (Or.inl h))
  obtain ⟨q, hq⟩ := hp.extend_forward hG hx hxa
  exact ⟨a, ha, q.reverse, hq.reverse⟩

variable [Fintype V]

/-- Every retained ancestor without a conditioned descendant has a
descendant in one of the endpoint sets. -/
lemma ancestralClosure_endpoint_cases {E : V → V → Prop} {A B C : Finset V} {v : V}
    (hv : v ∈ ancestralClosure E (A ∪ B ∪ C)) (hC : ¬ DescOrSelfIn E C v) :
    DescOrSelfIn E A v ∨ DescOrSelfIn E B v := by
  rw [mem_ancestralClosure, descOrSelfIn_union, descOrSelfIn_union] at hv
  exact hv.resolve_right hC

/-- Under d-separation, an edge in the ancestral moral graph preserves
reachability by active paths from the first endpoint set. -/
lemma ActiveReachable.moral_step {E : V → V → Prop} (hG : Acyclic E)
    {A B C : Finset V} (hsep : DSeparated E A B C) {x y : V}
    (hx : x ∈ ancestralClosure E (A ∪ B ∪ C) \ C)
    (hy : y ∈ ancestralClosure E (A ∪ B ∪ C) \ C)
    (hedge : MoralEdge E (ancestralClosure E (A ∪ B ∪ C)) x y)
    (h : ActiveReachable E C A x) : ActiveReachable E C A y := by
  have hyC : y ∉ C := (Finset.mem_sdiff.mp hy).2
  rcases hedge.2 with hxy | hyx | ⟨w, hw, hxw, hyw⟩
  · exact h.snoc_child hG hxy hyC
  · by_cases hxC : DescOrSelfIn E C x
    · exact h.snoc_parent hyx hxC hyC
    · rcases ancestralClosure_endpoint_cases (Finset.mem_sdiff.mp hx).1 hxC with hxA | hxB
      · exact activeReachable_parent_of_ancestor hG hyx hyC hxC hxA
      · exact (h.not_dSeparated_of_descendant hG hxC hxB hsep).elim
  · by_cases hwC : DescOrSelfIn E C w
    · exact h.snoc_collider hG hxw hyw hwC hyC
    · rcases ancestralClosure_endpoint_cases hw hwC with hwA | hwB
      · exact activeReachable_parent_of_ancestor hG hyw hyC hwC hwA
      · have hwC' : w ∉ C := fun h => hwC (Or.inl h)
        exact ((h.snoc_child hG hxw hwC').not_dSeparated_of_descendant hG hwC hwB hsep).elim

/-- Connectivity in the ancestral moral graph implies d-connection. -/
lemma MoralConnected.not_dSeparated {E : V → V → Prop} (hG : Acyclic E)
    {A B C : Finset V} {a b : V}
    (h : MoralConnected E (ancestralClosure E (A ∪ B ∪ C)) C a b)
    (ha : a ∈ A) (hb : b ∈ B) : ¬ DSeparated E A B C := by
  intro hsep
  have H : ∀ v, Relation.ReflTransGen
      (fun x y => x ∈ ancestralClosure E (A ∪ B ∪ C) \ C ∧
        y ∈ ancestralClosure E (A ∪ B ∪ C) \ C ∧
        MoralEdge E (ancestralClosure E (A ∪ B ∪ C)) x y) a v →
      ActiveReachable E C A v := by
    intro v hv
    induction hv with
    | refl => exact .of_mem E C A ha (Finset.mem_sdiff.mp h.1).2
    | tail _ hxy ih => exact ih.moral_step hG hsep hxy.1 hxy.2.1 hxy.2.2
  exact (H b h.2.2).not_dSeparated hb hsep

/-- D-separation is ordinary separation in the ancestral moral graph with
the conditioned vertices removed. This includes overlapping endpoint sets. -/
lemma dSeparated_iff_moral_separation (E : V → V → Prop) (hG : Acyclic E)
    (A B C : Finset V) :
    DSeparated E A B C ↔
      ∀ a ∈ A, ∀ b ∈ B, ¬ MoralConnected E (ancestralClosure E (A ∪ B ∪ C)) C a b := by
  constructor
  · intro h a ha b hb hm
    exact hm.not_dSeparated hG ha hb h
  · exact dSeparated_of_moral_separation E hG A B C

end BayesianNetwork

end

section

/-!
# From moral separation to structural independence

Moral components determine a compatible coloring. The coloring then separates
the histories of the queried variables within every conditioning fiber.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*} [Fintype V]

/-- Moral separation gives a compatible coloring which separates the two
endpoint sets outside the conditioning set. -/
lemma exists_coloring_of_moral_separation (E : V → V → Prop)
    (S A B C : Finset V) (hS : AncClosed E S) (hAS : A ⊆ S)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ MoralConnected E S C a b) :
    ∃ color : V → Bool, CompatibleColoring E S C color ∧
      (∀ v ∈ A, v ∉ C → color v = true) ∧ (∀ v ∈ B, v ∉ C → color v = false) := by
  let L : V → Prop := fun v => ∃ a ∈ A, MoralConnected E S C a v
  have htransport {x y : V} (hy : y ∈ S \ C)
      (hlink : E x y ∨ E y x ∨ ∃ w ∈ S, E x w ∧ E y w) : L x → L y := by
    rintro ⟨a, ha, hx⟩
    exact ⟨a, ha, hx.trans (MoralConnected.of_link hx.2.1 hy hlink)⟩
  let color : V → Bool := fun v =>
    if v ∈ C then decide (∃ u ∈ paG E v, u ∉ C ∧ L u) else decide (L v)
  refine ⟨color, ?_, ?_, ?_⟩
  · intro v hv u hu huC
    have huS : u ∈ S \ C := Finset.mem_sdiff.mpr ⟨hS v hv u hu, huC⟩
    have huv : E u v := mem_paG.mp hu
    by_cases hvC : v ∈ C
    · simp only [color, if_neg huC, if_pos hvC]
      rw [decide_eq_decide]
      constructor
      · exact fun h => ⟨u, hu, huC, h⟩
      · rintro ⟨p, hp, _, hpL⟩
        exact htransport huS (Or.inr (Or.inr ⟨v, hv, mem_paG.mp hp, huv⟩)) hpL
    · simp only [color, if_neg huC, if_neg hvC]
      rw [decide_eq_decide]
      exact ⟨htransport (Finset.mem_sdiff.mpr ⟨hv, hvC⟩) (Or.inl huv),
        htransport huS (Or.inr (Or.inl huv))⟩
  · intro v hv hvC
    have hvL : L v := ⟨v, hv, MoralConnected.refl E S C (Finset.mem_sdiff.mpr ⟨hAS hv, hvC⟩)⟩
    simp [color, hvC, hvL]
  · intro v hv hvC
    have hvL : ¬ L v := by
      rintro ⟨a, ha, h⟩
      exact hsep a ha v hv h
    simp [color, hvC, hvL]

namespace DAG

variable (G : DAG V) [∀ v, Fintype (G.Val v)]

/-- Moral separation implies structural independence in the constructed FSM. -/
lemma structIndep_of_moral_separation
    (A B C : Finset V)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ MoralConnected G.edge (ancestralClosure G.edge (A ∪ B ∪ C)) C a b) :
    StructIndep (nodes G A) (nodes G B) (nodes G C) := by
  let S := ancestralClosure G.edge (A ∪ B ∪ C)
  have hS : AncClosed G.edge S := ancestralClosure_ancClosed G.edge _
  have hAS : A ⊆ S := fun v hv => subset_ancestralClosure G.edge _ (by simp [hv])
  have hBS : B ⊆ S := fun v hv => subset_ancestralClosure G.edge _ (by simp [hv])
  have hCS : C ⊆ S := fun v hv => subset_ancestralClosure G.edge _ (by simp [hv])
  obtain ⟨color, hc, ha, hb⟩ := exists_coloring_of_moral_separation G.edge S A B C hS hAS hsep
  exact structIndep_of_coloring G S A B C hS hAS hBS hCS color hc ha hb

/-- D-separation is sound for structural independence in the constructed FSM. -/
lemma DSeparated.structIndep
    {A B C : Finset V} (h : G.DSeparated A B C) :
    StructIndep (nodes G A) (nodes G B) (nodes G C) :=
  structIndep_of_moral_separation G A B C ((dSeparated_iff_moral_separation G.edge G.acyclic A B C).mp h)

end DAG

end BayesianNetwork

end

section

/-!
# Splicing paths and measuring colliders

Splicing two unblocked lists at a shared vertex introduces just one new
interior triple. A weighted collider count records the corresponding change
in the path's cost.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*}

/-- Paths meeting at a shared endpoint can be concatenated without repeating
that endpoint in the list. -/
lemma IsPath.splice {E : V → V → Prop} {a w b : V} {p q : List V}
    (hp : IsPath E a w (p ++ [w])) (hq : IsPath E w b (w :: q)) :
    IsPath E a b (p ++ w :: q) := by
  refine ⟨by simp, ?_, ?_, List.isChain_split.mpr ⟨hp.2.2.2, hq.2.2.2⟩⟩
  · cases p <;> simpa using hp.2.1
  · cases q <;> simpa using hq.2.2.1

/-- Replacing one neighbor of an active triple by a parent preserves
activity when the middle vertex has a conditioned descendant. -/
lemma ActiveTriple.replace_left_by_parent {E : V → V → Prop} {C : Finset V}
    {x w y z : V} (h : ActiveTriple E C x w y) (hzw : E z w)
    (hw : DescOrSelfIn E C w) : ActiveTriple E C z w y := by
  refine ⟨fun _ => hw, ?_⟩
  intro hn hwC
  have hyw : E y w := by
    by_contra hyw
    exact h.2 (fun hc => hyw hc.2) hwC
  exact hn ⟨hzw, hyw⟩

/-- Joining two unblocked lists at their shared vertex preserves activity
provided every possible triple at the join is active. The shared vertex may
belong to the conditioning set. -/
lemma not_pathBlocked_splice {E : V → V → Prop} {C : Finset V}
    (p : List V) (w : V) (q : List V)
    (hp : ¬ PathBlocked E C (p ++ [w])) (hq : ¬ PathBlocked E C (w :: q))
    (hjoin : ∀ l x y r, p = l ++ [x] → q = y :: r → ActiveTriple E C x w y) :
    ¬ PathBlocked E C (p ++ w :: q) := by
  induction p using List.reverseRecOn generalizing w q with
  | nil => exact hq
  | append_singleton p x ih =>
    cases q with
    | nil => exact hp
    | cons y r =>
      have hp' : ¬ PathBlocked E C (p ++ [x]) := by
        intro hb
        exact hp (hb.append_right [w])
      have hq' : ¬ PathBlocked E C (x :: w :: y :: r) :=
        (not_pathBlocked_cons_cons_cons E C x w y r).mpr
          ⟨hjoin p x y r rfl rfl, hq⟩
      have hj : ∀ l z t s, p = l ++ [z] → w :: y :: r = t :: s →
          ActiveTriple E C z x t := by
        intro l z t s he ht
        have htw : t = w := (List.cons.inj ht).1.symm
        subst t
        apply (not_pathBlocked_iff E C _).mp hp l z x w []
        simp [he, List.append_assoc]
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih x (w :: y :: r) hp' hq' hj

/-- The sum of a prescribed nonnegative weight over the interior colliders. -/
noncomputable def colliderCost (E : V → V → Prop) (weight : V → ℕ) : List V → ℕ
  | x :: w :: y :: r =>
      (if IsCollider E x w y then weight w else 0) + colliderCost E weight (w :: y :: r)
  | _ => 0

/-- Splitting at an interior triple separates the costs of the two pieces
and the collider contribution of the shared vertex. -/
lemma colliderCost_split (E : V → V → Prop) (weight : V → ℕ)
    (l : List V) (x w y : V) (r : List V) :
    colliderCost E weight (l ++ x :: w :: y :: r) =
      colliderCost E weight (l ++ [x, w]) +
        (if IsCollider E x w y then weight w else 0) +
          colliderCost E weight (w :: y :: r) := by
  induction l using List.reverseRecOn generalizing x w y r with
  | nil => simp [colliderCost]
  | append_singleton l z ih =>
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [ih z x w (y :: r), ih z x w []]
    simp [colliderCost, Nat.add_assoc]

/-- Reversal does not change the weighted collider count. -/
lemma colliderCost_reverse (E : V → V → Prop) (weight : V → ℕ) (p : List V) :
    colliderCost E weight p.reverse = colliderCost E weight p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    cases p with
    | nil => rfl
    | cons w p =>
      cases p with
      | nil => rfl
      | cons y r =>
        have ht : colliderCost E weight (r.reverse ++ [y, w]) =
            colliderCost E weight (w :: y :: r) := by
          simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] using ih
        simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
        rw [colliderCost_split E weight r.reverse y w x [], ht]
        by_cases hc : IsCollider E x w y
        · have hr : IsCollider E y w x := ⟨hc.2, hc.1⟩
          simp only [colliderCost, if_pos hc, if_pos hr, Nat.add_zero, Nat.add_comm]
        · have hr : ¬ IsCollider E y w x := fun h => hc ⟨h.2, h.1⟩
          simp only [colliderCost, if_neg hc, if_neg hr, Nat.add_zero, Nat.zero_add]

/-- A directed path in a DAG has no colliders. -/
lemma colliderCost_eq_zero_of_directed {E : V → V → Prop} (hG : Acyclic E)
    (weight : V → ℕ) {p : List V} (hp : List.IsChain E p) :
    colliderCost E weight p = 0 := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    cases p with
    | nil => rfl
    | cons w p =>
      cases p with
      | nil => rfl
      | cons y r =>
        have ht := (List.isChain_cons_cons.mp hp).2
        have hwy := (List.isChain_cons_cons.mp ht).1
        have hn : ¬ IsCollider E x w y := fun hc =>
          hG w ((Relation.TransGen.single hwy).trans (Relation.TransGen.single hc.2))
        simp only [colliderCost, if_neg hn, zero_add]
        exact ih ht

/-- Attaching a directed continuation at the endpoint adds no collider cost. -/
lemma colliderCost_attach_directed_eq {E : V → V → Prop} (hG : Acyclic E)
    (weight : V → ℕ) (l : List V) (x c : V) (q : List V)
    (hroute : List.IsChain E (c :: q)) :
    colliderCost E weight (l ++ x :: c :: q) = colliderCost E weight (l ++ [x, c]) := by
  cases q with
  | nil => rfl
  | cons z q =>
    have hcz := (List.isChain_cons_cons.mp hroute).1
    have hn : ¬ IsCollider E x c z := fun h =>
      hG c ((Relation.TransGen.single hcz).trans (Relation.TransGen.single h.2))
    rw [colliderCost_split E weight l x c z q, if_neg hn,
      colliderCost_eq_zero_of_directed hG weight hroute, Nat.add_zero]

/-- Removing a prefix cannot increase the sum of collider weights. -/
lemma colliderCost_suffix_le (E : V → V → Prop) (weight : V → ℕ) (l p : List V) :
    colliderCost E weight p ≤ colliderCost E weight (l ++ p) := by
  have hcons (x : V) (q : List V) : colliderCost E weight q ≤ colliderCost E weight (x :: q) := by
    cases q with
    | nil => simp [colliderCost]
    | cons y q =>
      cases q with
      | nil => simp [colliderCost]
      | cons z r =>
        change colliderCost E weight (y :: z :: r) ≤
          (if IsCollider E x y z then weight y else 0) + colliderCost E weight (y :: z :: r)
        omega
  induction l with
  | nil => exact le_rfl
  | cons x l ih => exact ih.trans (hcons x (l ++ p))

/-- A directed prefix can contribute only the collider weight at its join
with an arbitrary continuation. -/
lemma colliderCost_directed_prefix_le {E : V → V → Prop} (hG : Acyclic E)
    (weight : V → ℕ) (p : List V) (v y : V) (r : List V)
    (hp : List.IsChain E (p ++ [v])) :
    colliderCost E weight (p ++ v :: y :: r) ≤
      weight v + colliderCost E weight (v :: y :: r) := by
  cases p using List.reverseRecOn with
  | nil => simp
  | append_singleton p x =>
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [colliderCost_split E weight p x v y r]
    have hz : colliderCost E weight (p ++ [x, v]) = 0 :=
      colliderCost_eq_zero_of_directed hG weight (by simpa only [List.append_assoc,
        List.cons_append, List.nil_append] using hp)
    rw [hz, Nat.zero_add]
    split_ifs <;> omega

/-- Replacing a segment starting at a collider by a directed route to a
vertex of smaller weight strictly lowers the path's collider cost. -/
lemma colliderCost_shortcut_lt {E : V → V → Prop} (hG : Acyclic E)
    (weight : V → ℕ) (l m q r : List V) (x c u v y : V)
    (hc : IsCollider E x c u) (hroute : List.IsChain E (c :: (q ++ [v])))
    (hlt : weight v < weight c) :
    colliderCost E weight (l ++ x :: c :: (q ++ v :: y :: r)) <
      colliderCost E weight (l ++ x :: c :: u :: (m ++ v :: y :: r)) := by
  have hold : colliderCost E weight (l ++ [x, c]) + weight c +
      colliderCost E weight (v :: y :: r) ≤
        colliderCost E weight (l ++ x :: c :: u :: (m ++ v :: y :: r)) := by
    rw [colliderCost_split E weight l x c u (m ++ v :: y :: r), if_pos hc]
    exact Nat.add_le_add_left (colliderCost_suffix_le E weight (c :: u :: m) (v :: y :: r)) _
  have hnew : colliderCost E weight (l ++ x :: c :: (q ++ v :: y :: r)) ≤
      colliderCost E weight (l ++ [x, c]) + weight v + colliderCost E weight (v :: y :: r) := by
    have hbound := colliderCost_directed_prefix_le hG weight (c :: q) v y r hroute
    cases q with
    | nil =>
      have hcv := List.isChain_pair.mp hroute
      have hn : ¬ IsCollider E x c v := fun h =>
        hG c ((Relation.TransGen.single hcv).trans (Relation.TransGen.single h.2))
      rw [List.nil_append, colliderCost_split E weight l x c v (y :: r), if_neg hn, Nat.add_zero]
      simpa only [List.cons_append, List.nil_append, Nat.add_assoc] using
        Nat.add_le_add_left hbound (colliderCost E weight (l ++ [x, c]))
    | cons z q =>
      have hcz := (List.isChain_cons_cons.mp hroute).1
      have hn : ¬ IsCollider E x c z := fun h =>
        hG c ((Relation.TransGen.single hcz).trans (Relation.TransGen.single h.2))
      rw [List.cons_append, colliderCost_split E weight l x c z (q ++ v :: y :: r), if_neg hn, Nat.add_zero]
      simpa only [List.cons_append, Nat.add_assoc] using
        Nat.add_le_add_left hbound (colliderCost E weight (l ++ [x, c]))
  omega

/-- Among the simple active paths with given endpoints there is one of
minimum collider cost. No restriction is imposed on the choice of weights. -/
lemma IsActivePath.exists_min_colliderCost {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b : V} {p : List V} (h : IsActivePath E C a b p)
    (weight : V → ℕ) :
    ∃ q, IsActivePath E C a b q ∧ q.Nodup ∧
      ∀ r, IsActivePath E C a b r → r.Nodup →
        colliderCost E weight q ≤ colliderCost E weight r := by
  obtain ⟨q, hq, hnodup⟩ := h.exists_nodup hG
  let Q : ℕ → Prop := fun n =>
    ∃ r, IsActivePath E C a b r ∧ r.Nodup ∧ colliderCost E weight r = n
  have hex : ∃ n, Q n := ⟨colliderCost E weight q, q, hq, hnodup, rfl⟩
  obtain ⟨r, hr, hn, hcost⟩ := Nat.find_spec hex
  refine ⟨r, hr, hn, fun s hs hsn => ?_⟩
  rw [hcost]
  exact Nat.find_min' hex ⟨s, hs, hsn, rfl⟩

end BayesianNetwork

end

section

/-!
# Shortest routes that activate colliders

The distance to the conditioning set decreases by one along a shortest
activation route. These distances supply weights for minimizing active paths.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*}

/-- Directed reachability in exactly the specified number of edges. -/
def ReachesIn (E : V → V → Prop) : ℕ → V → V → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, E a c ∧ ReachesIn E n c b

lemma exists_reachesIn_iff (E : V → V → Prop) (a b : V) :
    (∃ n, ReachesIn E n a b) ↔ Relation.ReflTransGen E a b := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing a with
    | zero => exact hn ▸ Relation.ReflTransGen.refl
    | succ n ih =>
      obtain ⟨c, hac, hcb⟩ := hn
      exact (ih c hcb).head hac
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head hac _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, hac, hn⟩

lemma descOrSelfIn_iff_reachesIn (E : V → V → Prop) (C : Finset V) (v : V) :
    DescOrSelfIn E C v ↔ ∃ n, ∃ c ∈ C, ReachesIn E n v c := by
  rw [descOrSelfIn_iff_exists_reaches]
  simp only [← exists_reachesIn_iff]
  constructor
  · rintro ⟨c, hc, n, hn⟩
    exact ⟨n, c, hc, hn⟩
  · rintro ⟨n, c, hc, hn⟩
    exact ⟨c, hc, n, hn⟩

/-- The shortest directed distance to the conditioning set. It is zero for
vertices without any conditioned descendant, where it will not be used. -/
noncomputable def activationDepth (E : V → V → Prop) (C : Finset V) (v : V) : ℕ :=
  if h : ∃ n, ∃ c ∈ C, ReachesIn E n v c then Nat.find h else 0

lemma activationDepth_spec {E : V → V → Prop} {C : Finset V} {v : V}
    (hv : DescOrSelfIn E C v) :
    ∃ c ∈ C, ReachesIn E (activationDepth E C v) v c := by
  have h := (descOrSelfIn_iff_reachesIn E C v).mp hv
  simpa only [activationDepth, dif_pos h] using Nat.find_spec h

lemma activationDepth_le {E : V → V → Prop} {C : Finset V} {v c : V} {n : ℕ}
    (hc : c ∈ C) (hn : ReachesIn E n v c) : activationDepth E C v ≤ n := by
  have h : ∃ n, ∃ c ∈ C, ReachesIn E n v c := ⟨n, c, hc, hn⟩
  simpa only [activationDepth, dif_pos h] using Nat.find_min' h ⟨c, hc, hn⟩

lemma activationDepth_eq_zero {E : V → V → Prop} {C : Finset V} {v : V}
    (hv : v ∈ C) : activationDepth E C v = 0 :=
  Nat.eq_zero_of_le_zero (activationDepth_le hv (show ReachesIn E 0 v v from rfl))

lemma activationDepth_pos {E : V → V → Prop} {C : Finset V} {v : V}
    (hv : DescOrSelfIn E C v) (hn : v ∉ C) : 0 < activationDepth E C v := by
  obtain ⟨c, hc, hp⟩ := activationDepth_spec hv
  by_contra h
  have he : activationDepth E C v = 0 := by omega
  rw [he] at hp
  exact hn (hp ▸ hc)

/-- A reachable, unconditioned vertex has a child exactly one step closer to
the conditioning set. -/
lemma exists_activation_step {E : V → V → Prop} {C : Finset V} {v : V}
    (hv : DescOrSelfIn E C v) (hn : v ∉ C) :
    ∃ w, E v w ∧ DescOrSelfIn E C w ∧
      activationDepth E C w + 1 = activationDepth E C v := by
  obtain ⟨c, hc, hp⟩ := activationDepth_spec hv
  have hpos := activationDepth_pos hv hn
  cases hd : activationDepth E C v with
  | zero => omega
  | succ n =>
    rw [hd] at hp
    obtain ⟨w, hvw, hwc⟩ := hp
    have hw : DescOrSelfIn E C w :=
      (descOrSelfIn_iff_reachesIn E C w).mpr ⟨n, c, hc, hwc⟩
    have hwle := activationDepth_le hc hwc
    obtain ⟨d, hdC, hwd⟩ := activationDepth_spec hw
    have hvle := activationDepth_le hdC
      (show ReachesIn E (activationDepth E C w + 1) v d from ⟨w, hvw, hwd⟩)
    exact ⟨w, hvw, hw, by omega⟩

/-- A shortest activation route follows directed edges and decreases the
distance to the conditioning set at every step. -/
lemma exists_activation_route {E : V → V → Prop} {C : Finset V} {v : V}
    (hv : DescOrSelfIn E C v) :
    ∃ p c, c ∈ C ∧ (v :: p).getLast? = some c ∧
      List.IsChain (fun a b => E a b ∧ activationDepth E C b + 1 = activationDepth E C a) (v :: p) ∧
        p.length = activationDepth E C v := by
  suffices H : ∀ n, ∀ v, activationDepth E C v = n → DescOrSelfIn E C v →
      ∃ p c, c ∈ C ∧ (v :: p).getLast? = some c ∧
        List.IsChain (fun a b => E a b ∧ activationDepth E C b + 1 = activationDepth E C a) (v :: p) ∧
          p.length = activationDepth E C v by
    exact H _ v rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hdepth hv
    by_cases hc : v ∈ C
    · exact ⟨[], v, hc, rfl, by simp, (activationDepth_eq_zero hc).symm⟩
    · obtain ⟨w, hvw, hw, hstep⟩ := exists_activation_step hv hc
      obtain ⟨p, c, hcC, hlast, hchain, hlen⟩ := ih (activationDepth E C w) (by omega) w rfl hw
      refine ⟨w :: p, c, hcC, ?_, List.isChain_cons_cons.mpr ⟨⟨hvw, hstep⟩, hchain⟩, ?_⟩
      · simpa only [List.getLast?_cons_cons] using hlast
      · simp only [List.length_cons, hlen]
        exact hstep

/-- A route whose activation depth decreases at each step has no repeated vertices. -/
lemma activation_chain_nodup {E : V → V → Prop} {C : Finset V} {p : List V}
    (hp : List.IsChain
      (fun a b => E a b ∧ activationDepth E C b + 1 = activationDepth E C a) p) : p.Nodup := by
  let R : V → V → Prop := fun a b => activationDepth E C b < activationDepth E C a
  let : Trans R R R := ⟨fun hab hbc => Nat.lt_trans hbc hab⟩
  have hchain : List.IsChain R p := hp.imp (fun a b h => by dsimp [R]; omega)
  have hpair := List.isChain_iff_pairwise.mp hchain
  exact hpair.imp (fun {a b} h he => by subst b; exact (Nat.lt_irrefl _ h).elim)

/-- The terminal vertex of a nonempty activation route has strictly smaller
depth than its initial vertex. -/
lemma activation_chain_depth_lt {E : V → V → Prop} {C : Finset V}
    {a b : V} {p : List V}
    (hp : List.IsChain
      (fun x y => E x y ∧ activationDepth E C y + 1 = activationDepth E C x)
      (a :: (p ++ [b]))) : activationDepth E C b < activationDepth E C a := by
  let R : V → V → Prop := fun x y => activationDepth E C y < activationDepth E C x
  let : Trans R R R := ⟨fun hxy hyz => Nat.lt_trans hyz hxy⟩
  have hr : List.IsChain R (a :: (p ++ [b])) := hp.imp (fun x y h => by dsimp [R]; omega)
  exact hr.rel_cons (by simp)

/-- Every vertex before the end of a shortest activation route is unconditioned. -/
lemma activation_chain_not_mem {E : V → V → Prop} {C : Finset V} {p : List V}
    (hp : List.IsChain
      (fun a b => E a b ∧ activationDepth E C b + 1 = activationDepth E C a) p)
    {l r : List V} {a b : V} (he : p = l ++ a :: b :: r) : a ∉ C := by
  have ht := (List.isChain_split.mp (he ▸ hp)).2
  have hab := (List.isChain_cons_cons.mp ht).1
  intro ha
  have hz := activationDepth_eq_zero (E := E) ha
  omega

/-- A shortest activation route has no blocked interior triple. Its final
vertex may be conditioned on. -/
lemma not_pathBlocked_activation_route {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {p : List V}
    (hp : List.IsChain
      (fun a b => E a b ∧ activationDepth E C b + 1 = activationDepth E C a) p) :
    ¬ PathBlocked E C p := by
  rw [not_pathBlocked_iff]
  intro l x w y r he
  have ht := (List.isChain_split.mp (he ▸ hp)).2
  have hwy := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp ht).2).1.1
  refine ⟨fun hc => ?_, fun _ => ?_⟩
  · exact (hG w ((Relation.TransGen.single hwy).trans (Relation.TransGen.single hc.2))).elim
  · apply activation_chain_not_mem hp (l := l ++ [x]) (a := w) (b := y) (r := r)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using he

/-- An activation route can continue any unblocked prefix through its shared
endpoint, without requiring the route's final vertex to be unconditioned. -/
lemma not_pathBlocked_attach_activation_route {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} (p : List V) (c : V) (q : List V)
    (hp : ¬ PathBlocked E C (p ++ [c]))
    (hroute : List.IsChain
      (fun a b => E a b ∧ activationDepth E C b + 1 = activationDepth E C a) (c :: q)) :
    ¬ PathBlocked E C (p ++ c :: q) := by
  apply not_pathBlocked_splice p c q hp (not_pathBlocked_activation_route hG hroute)
  intro l x y r _ he
  have hr : List.IsChain
      (fun a b => E a b ∧ activationDepth E C b + 1 = activationDepth E C a) (c :: y :: r) :=
    he ▸ hroute
  have hcy := (List.isChain_cons_cons.mp hr).1.1
  refine ⟨fun hc => ?_, fun _ => activation_chain_not_mem hr (l := []) rfl⟩
  exact (hG c ((Relation.TransGen.single hcy).trans (Relation.TransGen.single hc.2))).elim

end BayesianNetwork

end

section

/-!
# Shortcuts along activation routes

Replacing part of an unblocked path by an activation route preserves activity
at both joins. At the second join a conditioned vertex remains a collider.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*}

/-- Inserting a disjoint list between two pieces of a list preserves distinct vertices. -/
lemma nodup_insert_disjoint {p q r : List V} (hpr : (p ++ r).Nodup)
    (hq : q.Nodup) (hdis : List.Disjoint q (p ++ r)) : (p ++ q ++ r).Nodup := by
  obtain ⟨hp, hr, hpr⟩ := List.nodup_append'.mp hpr
  have hqr : List.Disjoint q r := fun {z} hzq hzr => hdis hzq (List.mem_append_right p hzr)
  have hpqr : List.Disjoint p (q ++ r) := by
    intro z hzp hz
    rcases List.mem_append.mp hz with hzq | hzr
    · exact hdis hzq (List.mem_append_left r hzp)
    · exact hpr hzp hzr
  simpa only [List.append_assoc] using hp.append (hq.append hr hqr) hpqr

/-- Replacing a segment by a directed route preserves adjacency and endpoints. -/
lemma IsPath.shortcut {E : V → V → Prop} {a b : V}
    (l m q r : List V) (x c u v y : V)
    (hp : IsPath E a b (l ++ x :: c :: u :: (m ++ v :: y :: r)))
    (hroute : List.IsChain E (c :: (q ++ [v]))) :
    IsPath E a b (l ++ x :: c :: (q ++ v :: y :: r)) := by
  let R : V → V → Prop := fun z w => E z w ∨ E w z
  have hprefix : List.IsChain R (l ++ [x, c]) := by
    have h : List.IsChain R ((l ++ [x]) ++ c :: u :: (m ++ v :: y :: r)) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp.2.2.2
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using (List.isChain_split.mp h).1
  have htail : List.IsChain R (v :: y :: r) := by
    have h : List.IsChain R ((l ++ x :: c :: u :: m) ++ v :: y :: r) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp.2.2.2
    exact (List.isChain_split.mp h).2
  have hleft : List.IsChain R ((l ++ x :: c :: q) ++ [v]) := by
    have h : List.IsChain R ((l ++ [x]) ++ c :: (q ++ [v])) := List.isChain_split.mpr
      ⟨by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hprefix,
        hroute.imp (fun _ _ h => Or.inl h)⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
  have hchain : List.IsChain R (l ++ x :: c :: (q ++ v :: y :: r)) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      (List.isChain_split.mpr ⟨hleft, htail⟩ : List.IsChain R ((l ++ x :: c :: q) ++ v :: y :: r))
  have hlast : (v :: y :: r).getLast? = some b := by
    have h : ((l ++ x :: c :: u :: m) ++ (v :: y :: r)).getLast? = some b := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp.2.2.1
    simpa only [List.getLast?_append_of_ne_nil _ (l₂ := v :: y :: r) (by simp)] using h
  refine ⟨by simp, ?_, ?_, hchain⟩
  · cases l <;> simpa using hp.2.1
  · have h : ((l ++ x :: c :: q) ++ (v :: y :: r)).getLast? = some b := by
      simpa only [List.getLast?_append_of_ne_nil _ (l₂ := v :: y :: r) (by simp)] using hlast
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

/-- An activation route can replace a segment of an unblocked path. The
vertex where it rejoins the path may itself belong to the conditioning set. -/
lemma not_pathBlocked_shortcut {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} (l m q r : List V) (x c u v y : V)
    (hp : ¬ PathBlocked E C (l ++ x :: c :: u :: (m ++ v :: y :: r)))
    (hroute : List.IsChain
      (fun a b => E a b ∧ activationDepth E C b + 1 = activationDepth E C a)
      (c :: (q ++ [v])))
    (hv : DescOrSelfIn E C v) :
    ¬ PathBlocked E C (l ++ x :: c :: (q ++ v :: y :: r)) := by
  have hprefix : ¬ PathBlocked E C (l ++ [x, c]) := by
    intro hb
    apply hp
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      hb.append_right (u :: (m ++ v :: y :: r))
  have hleft : ¬ PathBlocked E C ((l ++ x :: c :: q) ++ [v]) := by
    have hjoin : ∀ k z t s, l ++ [x] = k ++ [z] → q ++ [v] = t :: s →
        ActiveTriple E C z c t := by
      intro k z t s _ ht
      have hcroute : List.IsChain
          (fun a b => E a b ∧ activationDepth E C b + 1 = activationDepth E C a)
          (c :: t :: s) := by simpa only [ht] using hroute
      have hct := (List.isChain_cons_cons.mp hcroute).1.1
      have hcC := activation_chain_not_mem hcroute (l := []) (r := s) rfl
      refine ⟨fun hcol => ?_, fun _ => hcC⟩
      exact (hG c ((Relation.TransGen.single hct).trans (Relation.TransGen.single hcol.2))).elim
    have hs := not_pathBlocked_splice (l ++ [x]) c (q ++ [v])
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hprefix)
      (not_pathBlocked_activation_route hG hroute) hjoin
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hs
  have hright : ¬ PathBlocked E C (v :: y :: r) := by
    intro hb
    apply hp
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      hb.append_left (l ++ x :: c :: u :: m)
  have hlast : ∃ z, ActiveTriple E C z v y := by
    cases m using List.reverseRecOn with
    | nil =>
      refine ⟨u, (not_pathBlocked_iff E C _).mp hp (l ++ [x, c]) u v y r ?_⟩
      simp [List.append_assoc]
    | append_singleton m z =>
      refine ⟨z, (not_pathBlocked_iff E C _).mp hp (l ++ x :: c :: u :: m) z v y r ?_⟩
      simp [List.append_assoc]
  obtain ⟨z₀, hz₀⟩ := hlast
  have hjoin : ∀ k z t s, l ++ x :: c :: q = k ++ [z] → y :: r = t :: s →
      ActiveTriple E C z v t := by
    intro k z t s he ht
    have hty : t = y := (List.cons.inj ht).1.symm
    subst t
    apply hz₀.replace_left_by_parent ?_ hv
    have hlast := congrArg List.getLast? he
    cases q using List.reverseRecOn with
    | nil =>
      have hcz : c = z := by simpa using hlast
      subst z
      exact (List.isChain_pair.mp hroute).1
    | append_singleton q w =>
      have hlast' : ((l ++ x :: c :: q) ++ [w]).getLast? = some z := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append,
          List.getLast?_concat] using hlast
      have hwz : w = z := by simpa only [List.getLast?_concat, Option.some.injEq] using hlast'
      subst z
      have hr : List.IsChain
          (fun a b => E a b ∧ activationDepth E C b + 1 = activationDepth E C a)
          ((c :: q) ++ [w, v]) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hroute
      exact (List.isChain_pair.mp (List.isChain_split.mp hr).2).1
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    not_pathBlocked_splice (l ++ x :: c :: q) v (y :: r) hleft hright hjoin

/-- An activation shortcut preserves the full active-path predicate. -/
lemma IsActivePath.shortcut {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b : V} (l m q r : List V) (x c u v y : V)
    (hp : IsActivePath E C a b (l ++ x :: c :: u :: (m ++ v :: y :: r)))
    (hroute : List.IsChain
      (fun z w => E z w ∧ activationDepth E C w + 1 = activationDepth E C z)
      (c :: (q ++ [v])))
    (hv : DescOrSelfIn E C v) :
    IsActivePath E C a b (l ++ x :: c :: (q ++ v :: y :: r)) :=
  ⟨hp.1.shortcut l m q r x c u v y (hroute.imp (fun _ _ h => h.1)),
    hp.2.1, hp.2.2.1, not_pathBlocked_shortcut hG l m q r x c u v y hp.2.2.2 hroute hv⟩

/-- A shortcut introduces no repeated vertices if the route's interior is
disjoint from the original simple path. -/
lemma activation_shortcut_nodup {E : V → V → Prop} {C : Finset V}
    (l m q r : List V) (x c u v y : V)
    (hp : (l ++ x :: c :: u :: (m ++ v :: y :: r)).Nodup)
    (hroute : List.IsChain
      (fun z w => E z w ∧ activationDepth E C w + 1 = activationDepth E C z)
      (c :: (q ++ [v])))
    (hdis : List.Disjoint q (l ++ x :: c :: u :: (m ++ v :: y :: r))) :
    (l ++ x :: c :: (q ++ v :: y :: r)).Nodup := by
  have hsub : List.Sublist ((l ++ [x, c]) ++ (v :: y :: r))
      (l ++ x :: c :: u :: (m ++ v :: y :: r)) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      (List.sublist_append_right (u :: m) (v :: y :: r)).append_left (l ++ [x, c])
  have hq : q.Nodup := (List.nodup_cons.mp (activation_chain_nodup hroute)).2.of_append_left
  have hdis' : List.Disjoint q ((l ++ [x, c]) ++ (v :: y :: r)) :=
    fun {z} hzq hzr => hdis hzq (hsub.subset hzr)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    nodup_insert_disjoint (hp.sublist hsub) hq hdis'

/-- A first-intersection shortcut from a collider to an interior vertex
produces a strictly cheaper simple active path. -/
lemma IsActivePath.exists_cheaper_activation_shortcut {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b : V} (l m q r : List V) (x c u v y : V)
    (hp : IsActivePath E C a b (l ++ x :: c :: u :: (m ++ v :: y :: r)))
    (hn : (l ++ x :: c :: u :: (m ++ v :: y :: r)).Nodup)
    (hc : IsCollider E x c u)
    (hroute : List.IsChain
      (fun z w => E z w ∧ activationDepth E C w + 1 = activationDepth E C z)
      (c :: (q ++ [v])))
    (hv : DescOrSelfIn E C v)
    (hdis : List.Disjoint q (l ++ x :: c :: u :: (m ++ v :: y :: r))) :
    ∃ p, IsActivePath E C a b p ∧ p.Nodup ∧
      colliderCost E (fun z => activationDepth E C z + 1) p <
        colliderCost E (fun z => activationDepth E C z + 1)
          (l ++ x :: c :: u :: (m ++ v :: y :: r)) := by
  refine ⟨l ++ x :: c :: (q ++ v :: y :: r), hp.shortcut hG l m q r x c u v y hroute hv,
    activation_shortcut_nodup l m q r x c u v y hn hroute hdis, ?_⟩
  apply colliderCost_shortcut_lt hG _ l m q r x c u v y hc (hroute.imp (fun _ _ h => h.1))
  have hlt := activation_chain_depth_lt hroute
  omega

/-- A shortcut from a collider to the terminal endpoint also gives a cheaper
simple active path. There is no new collider at the terminal endpoint. -/
lemma IsActivePath.exists_cheaper_endpoint_shortcut {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b : V} (l m q : List V) (x c u : V)
    (hp : IsActivePath E C a b (l ++ x :: c :: u :: (m ++ [b])))
    (hn : (l ++ x :: c :: u :: (m ++ [b])).Nodup)
    (hc : IsCollider E x c u)
    (hroute : List.IsChain
      (fun z w => E z w ∧ activationDepth E C w + 1 = activationDepth E C z)
      (c :: (q ++ [b])))
    (hdis : List.Disjoint q (l ++ x :: c :: u :: (m ++ [b]))) :
    ∃ p, IsActivePath E C a b p ∧ p.Nodup ∧
      colliderCost E (fun z => activationDepth E C z + 1) p <
        colliderCost E (fun z => activationDepth E C z + 1)
          (l ++ x :: c :: u :: (m ++ [b])) := by
  let p := l ++ x :: c :: (q ++ [b])
  have hprefix : List.IsChain (fun z w => E z w ∨ E w z) ((l ++ [x]) ++ [c]) := by
    have h : List.IsChain (fun z w => E z w ∨ E w z) ((l ++ [x]) ++ c :: u :: (m ++ [b])) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp.1.2.2.2
    exact (List.isChain_split.mp h).1
  have hchain : List.IsChain (fun z w => E z w ∨ E w z) p := by
    have h : List.IsChain (fun z w => E z w ∨ E w z) ((l ++ [x]) ++ c :: (q ++ [b])) :=
      List.isChain_split.mpr ⟨hprefix, hroute.imp (fun _ _ h => Or.inl h.1)⟩
    simpa only [p, List.append_assoc, List.cons_append, List.nil_append] using h
  have hlast : p.getLast? = some b := by
    have h : ((l ++ x :: c :: q) ++ [b]).getLast? = some b := List.getLast?_concat
    simpa only [p, List.append_assoc, List.cons_append, List.nil_append] using h
  have hpath : IsPath E a b p := by
    refine ⟨by simp [p], ?_, hlast, hchain⟩
    cases l <;> simpa [p] using hp.1.2.1
  have hprefixActive : ¬ PathBlocked E C ((l ++ [x]) ++ [c]) := by
    intro hb
    apply hp.2.2.2
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hb.append_right (u :: (m ++ [b]))
  have hactive : IsActivePath E C a b p := by
    refine ⟨hpath, hp.2.1, hp.2.2.1, ?_⟩
    simpa only [p, List.append_assoc, List.cons_append, List.nil_append] using
      not_pathBlocked_attach_activation_route hG (l ++ [x]) c (q ++ [b]) hprefixActive hroute
  have hsub : List.Sublist ((l ++ [x, c]) ++ [b]) (l ++ x :: c :: u :: (m ++ [b])) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      (List.sublist_append_right (u :: m) [b]).append_left (l ++ [x, c])
  have hq : q.Nodup := (List.nodup_cons.mp (activation_chain_nodup hroute)).2.of_append_left
  have hdis' : List.Disjoint q ((l ++ [x, c]) ++ [b]) := fun {z} hzq hzr => hdis hzq (hsub.subset hzr)
  have hnodup : p.Nodup := by
    simpa only [p, List.append_assoc, List.cons_append, List.nil_append] using
      nodup_insert_disjoint (hn.sublist hsub) hq hdis'
  refine ⟨p, hactive, hnodup, ?_⟩
  rw [show colliderCost E (fun z => activationDepth E C z + 1) p =
      colliderCost E (fun z => activationDepth E C z + 1) (l ++ [x, c]) from
        colliderCost_attach_directed_eq hG _ l x c (q ++ [b]) (hroute.imp (fun _ _ h => h.1))]
  rw [colliderCost_split E (fun z => activationDepth E C z + 1) l x c u (m ++ [b]), if_pos hc]
  omega

end BayesianNetwork

end

section

/-!
# Joining activation branches

Two directed activation routes that meet can replace the intervening part of
an active path. Their meeting vertex is the only possible new collider.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*}

/-- The last edge of a nonempty directed route points into its terminal vertex,
including after an arbitrary prefix has been attached. -/
lemma directed_route_last_edge {E : V → V → Prop} (p q k : List V) (c w z : V)
    (hroute : List.IsChain E (c :: (q ++ [w])))
    (he : p ++ c :: q = k ++ [z]) : E z w := by
  have hlast := congrArg List.getLast? he
  cases q using List.reverseRecOn with
  | nil =>
    have hcz : c = z := by simpa using hlast
    subst z
    exact List.isChain_pair.mp hroute
  | append_singleton q v =>
    have hlast' : ((p ++ c :: q) ++ [v]).getLast? = some z := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append,
        List.getLast?_concat] using hlast
    have hvz : v = z := by simpa only [List.getLast?_concat, Option.some.injEq] using hlast'
    subst z
    have hr : List.IsChain E ((c :: q) ++ [v, w]) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hroute
    exact List.isChain_pair.mp (List.isChain_split.mp hr).2

/-- Joining two lists can add at most the collider weight of their shared vertex. -/
lemma colliderCost_splice_le (E : V → V → Prop) (weight : V → ℕ)
    (p : List V) (w : V) (q : List V) :
    colliderCost E weight (p ++ w :: q) ≤
      colliderCost E weight (p ++ [w]) + weight w + colliderCost E weight (w :: q) := by
  cases p using List.reverseRecOn with
  | nil => simp only [List.nil_append, colliderCost]; omega
  | append_singleton p x =>
    cases q with
    | nil => simp only [colliderCost]; omega
    | cons y q =>
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [colliderCost_split E weight p x w y q]
      split_ifs <;> omega

/-- A directed route can continue a path through its terminal endpoint. -/
lemma IsPath.attach_directed {E : V → V → Prop} {a c w : V} {p q : List V}
    (hp : IsPath E a c (p ++ [c])) (hroute : List.IsChain E (c :: (q ++ [w]))) :
    IsPath E a w (p ++ c :: (q ++ [w])) := by
  apply hp.splice
  refine ⟨by simp, by simp, ?_, hroute.imp (fun _ _ h => Or.inl h)⟩
  have h : ((c :: q) ++ [w]).getLast? = some w := List.getLast?_concat
  simpa only [List.cons_append] using h

/-- Two activation routes may be joined at a vertex with a conditioned descendant.
The resulting path is unblocked whenever its retained prefix and suffix are. -/
lemma not_pathBlocked_join_activation_routes {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} (p q s r : List V) (c d w : V)
    (hp : ¬ PathBlocked E C (p ++ [c])) (hr : ¬ PathBlocked E C (d :: r))
    (hq : List.IsChain
      (fun z v => E z v ∧ activationDepth E C v + 1 = activationDepth E C z) (c :: (q ++ [w])))
    (hs : List.IsChain
      (fun z v => E z v ∧ activationDepth E C v + 1 = activationDepth E C z) (d :: (s ++ [w])))
    (hw : DescOrSelfIn E C w) :
    ¬ PathBlocked E C ((p ++ c :: q) ++ w :: (s.reverse ++ d :: r)) := by
  have hleft : ¬ PathBlocked E C ((p ++ c :: q) ++ [w]) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      not_pathBlocked_attach_activation_route hG p c (q ++ [w]) hp hq
  have hrightRev : ¬ PathBlocked E C ((r.reverse ++ d :: s) ++ [w]) := by
    have hr' : ¬ PathBlocked E C (r.reverse ++ [d]) := by
      simpa only [List.reverse_cons] using (pathBlocked_reverse_iff E C (d :: r)).not.mpr hr
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      not_pathBlocked_attach_activation_route hG r.reverse d (s ++ [w]) hr' hs
  have hright : ¬ PathBlocked E C (w :: (s.reverse ++ d :: r)) := by
    simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_reverse,
      List.append_assoc, List.cons_append, List.nil_append] using
      (pathBlocked_reverse_iff E C ((r.reverse ++ d :: s) ++ [w])).not.mpr hrightRev
  apply not_pathBlocked_splice (p ++ c :: q) w (s.reverse ++ d :: r) hleft hright
  intro k x y t he ht
  have hxw : E x w := directed_route_last_edge p q k c w x (hq.imp (fun _ _ h => h.1)) he
  have hyw : E y w := by
    have he' : r.reverse ++ d :: s = t.reverse ++ [y] := by
      have h := congrArg List.reverse ht
      simpa only [List.reverse_append, List.reverse_cons, List.reverse_reverse,
        List.append_assoc, List.cons_append, List.nil_append] using h
    exact directed_route_last_edge r.reverse s t.reverse d w y (hs.imp (fun _ _ h => h.1)) he'
  exact ⟨fun _ => hw, fun hn => (hn ⟨hxw, hyw⟩).elim⟩

/-- The cost of joining two directed routes is bounded by the retained prefix,
the retained suffix, and one collider at the meeting point. -/
lemma colliderCost_join_directed_routes_le {E : V → V → Prop} (hG : Acyclic E)
    (weight : V → ℕ) (l q s r : List V) (x c d y w : V)
    (hq : List.IsChain E (c :: (q ++ [w])))
    (hs : List.IsChain E (d :: (s ++ [w]))) :
    colliderCost E weight ((l ++ x :: c :: q) ++ w :: (s.reverse ++ d :: y :: r)) ≤
      colliderCost E weight (l ++ [x, c]) + weight w + colliderCost E weight (d :: y :: r) := by
  have hleft : colliderCost E weight ((l ++ x :: c :: q) ++ [w]) =
      colliderCost E weight (l ++ [x, c]) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      colliderCost_attach_directed_eq hG weight l x c (q ++ [w]) hq
  have hright : colliderCost E weight (w :: (s.reverse ++ d :: y :: r)) =
      colliderCost E weight (d :: y :: r) := by
    have h := colliderCost_attach_directed_eq hG weight r.reverse y d (s ++ [w]) hs
    have hrev := colliderCost_reverse E weight ((r.reverse ++ y :: d :: s) ++ [w])
    have hrev' := colliderCost_reverse E weight (d :: y :: r)
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_reverse,
      List.append_assoc, List.cons_append, List.nil_append] at hrev hrev'
    rw [hrev, h, ← hrev']
  simpa only [hleft, hright] using
    colliderCost_splice_le E weight (l ++ x :: c :: q) w (s.reverse ++ d :: y :: r)

/-- Directed branches meeting at a common endpoint connect the endpoints of
any retained prefix and suffix. -/
lemma IsPath.join_directed_routes {E : V → V → Prop} {a b c d w : V}
    {p q s r : List V} (hp : IsPath E a c (p ++ [c]))
    (hr : IsPath E d b (d :: r))
    (hq : List.IsChain E (c :: (q ++ [w])))
    (hs : List.IsChain E (d :: (s ++ [w]))) :
    IsPath E a b ((p ++ c :: q) ++ w :: (s.reverse ++ d :: r)) := by
  have hleft : IsPath E a w ((p ++ c :: q) ++ [w]) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp.attach_directed hq
  have hr' : IsPath E b d (r.reverse ++ [d]) := by
    simpa only [List.reverse_cons] using hr.reverse
  have hright : IsPath E w b (w :: (s.reverse ++ d :: r)) := by
    simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_reverse,
      List.append_assoc, List.cons_append, List.nil_append] using (hr'.attach_directed hs).reverse
  exact hleft.splice hright

/-- Replacing a segment beginning at a collider by two meeting activation
branches gives a cheaper simple active path when the new interior is disjoint
from the retained path and has no repetitions. -/
lemma IsActivePath.exists_cheaper_branch_shortcut {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b : V} (l m q s r : List V) (x c u d y w : V)
    (hp : IsActivePath E C a b (l ++ x :: c :: u :: (m ++ d :: y :: r)))
    (hn : (l ++ x :: c :: u :: (m ++ d :: y :: r)).Nodup)
    (hc : IsCollider E x c u)
    (hq : List.IsChain
      (fun z v => E z v ∧ activationDepth E C v + 1 = activationDepth E C z) (c :: (q ++ [w])))
    (hs : List.IsChain
      (fun z v => E z v ∧ activationDepth E C v + 1 = activationDepth E C z) (d :: (s ++ [w])))
    (hw : DescOrSelfIn E C w)
    (hnew : (q ++ w :: s.reverse).Nodup)
    (hdis : List.Disjoint (q ++ w :: s.reverse) (l ++ x :: c :: u :: (m ++ d :: y :: r))) :
    ∃ p, IsActivePath E C a b p ∧ p.Nodup ∧
      colliderCost E (fun z => activationDepth E C z + 1) p <
        colliderCost E (fun z => activationDepth E C z + 1)
          (l ++ x :: c :: u :: (m ++ d :: y :: r)) := by
  let p := (l ++ x :: c :: q) ++ w :: (s.reverse ++ d :: y :: r)
  have hprefixChain : List.IsChain (fun z v => E z v ∨ E v z) ((l ++ [x]) ++ [c]) := by
    have h : List.IsChain (fun z v => E z v ∨ E v z)
        ((l ++ [x]) ++ c :: u :: (m ++ d :: y :: r)) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp.1.2.2.2
    exact (List.isChain_split.mp h).1
  have hprefix : IsPath E a c ((l ++ [x]) ++ [c]) := by
    refine ⟨by simp, ?_, List.getLast?_concat, hprefixChain⟩
    cases l <;> simpa using hp.1.2.1
  have hsuffix : IsPath E d b (d :: y :: r) := by
    have h : List.IsChain (fun z v => E z v ∨ E v z)
        ((l ++ x :: c :: u :: m) ++ d :: y :: r) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp.1.2.2.2
    refine ⟨by simp, by simp, ?_, (List.isChain_split.mp h).2⟩
    have hlast : ((l ++ x :: c :: u :: m) ++ (d :: y :: r)).getLast? = some b := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp.1.2.2.1
    simpa only [List.getLast?_append_of_ne_nil _ (l₂ := d :: y :: r) (by simp)] using hlast
  have hpath : IsPath E a b p := by
    simpa only [p, List.append_assoc, List.cons_append, List.nil_append] using
      hprefix.join_directed_routes hsuffix (hq.imp (fun _ _ h => h.1)) (hs.imp (fun _ _ h => h.1))
  have hprefixActive : ¬ PathBlocked E C ((l ++ [x]) ++ [c]) := by
    intro hb
    apply hp.2.2.2
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      hb.append_right (u :: (m ++ d :: y :: r))
  have hsuffixActive : ¬ PathBlocked E C (d :: y :: r) := by
    intro hb
    apply hp.2.2.2
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      hb.append_left (l ++ x :: c :: u :: m)
  have hactive : IsActivePath E C a b p := by
    refine ⟨hpath, hp.2.1, hp.2.2.1, ?_⟩
    simpa only [p, List.append_assoc, List.cons_append, List.nil_append] using
      not_pathBlocked_join_activation_routes hG (l ++ [x]) q s (y :: r) c d w
        hprefixActive hsuffixActive hq hs hw
  have hsub : List.Sublist ((l ++ [x, c]) ++ d :: y :: r)
      (l ++ x :: c :: u :: (m ++ d :: y :: r)) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      (List.sublist_append_right (u :: m) (d :: y :: r)).append_left (l ++ [x, c])
  have hdis' : List.Disjoint (q ++ w :: s.reverse) ((l ++ [x, c]) ++ d :: y :: r) :=
    fun {z} hzq hzr => hdis hzq (hsub.subset hzr)
  have hnodup : p.Nodup := by
    simpa only [p, List.append_assoc, List.cons_append, List.nil_append] using
      nodup_insert_disjoint (hn.sublist hsub) hnew hdis'
  refine ⟨p, hactive, hnodup, ?_⟩
  have hupper := colliderCost_join_directed_routes_le hG
    (fun z => activationDepth E C z + 1) l q s r x c d y w
      (hq.imp (fun _ _ h => h.1)) (hs.imp (fun _ _ h => h.1))
  have hlower : colliderCost E (fun z => activationDepth E C z + 1) (l ++ [x, c]) +
      (activationDepth E C c + 1) + colliderCost E (fun z => activationDepth E C z + 1) (d :: y :: r) ≤
        colliderCost E (fun z => activationDepth E C z + 1) (l ++ x :: c :: u :: (m ++ d :: y :: r)) := by
    rw [colliderCost_split E (fun z => activationDepth E C z + 1) l x c u (m ++ d :: y :: r), if_pos hc]
    exact Nat.add_le_add_left
      (colliderCost_suffix_le E (fun z => activationDepth E C z + 1) (c :: u :: m) (d :: y :: r)) _
  have hlt := activation_chain_depth_lt hq
  change colliderCost E (fun z => activationDepth E C z + 1)
    ((l ++ x :: c :: q) ++ w :: (s.reverse ++ d :: y :: r)) < _
  omega

end BayesianNetwork

end

section

/-!
# Activation routes of minimum-cost active paths

A shortest activation route leaving a collider cannot meet the primary path
again: its first intersection would give a cheaper simple active path.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*}

/-- Split a list at its first intersection with another list. -/
lemma first_intersection (s p : List V) (h : ∃ v ∈ s, v ∈ p) :
    ∃ q v t, s = q ++ v :: t ∧ v ∈ p ∧ List.Disjoint q p := by
  induction s with
  | nil => simp at h
  | cons x s ih =>
    by_cases hx : x ∈ p
    · exact ⟨[], x, s, rfl, hx, by simp⟩
    · have hs : ∃ v ∈ s, v ∈ p := by
        obtain ⟨v, hv, hvp⟩ := h
        rcases List.mem_cons.mp hv with rfl | hv
        · exact (hx hvp).elim
        · exact ⟨v, hv, hvp⟩
      obtain ⟨q, v, t, he, hv, hd⟩ := ih hs
      refine ⟨x :: q, v, t, by simp [he], hv, ?_⟩
      intro z hz hzp
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx hzp
      · exact hd hz hzp

/-- A directed list containing at least one edge gives strict reachability
between its endpoints. -/
lemma transGen_of_directed_route {E : V → V → Prop} {a b : V} {q : List V}
    (h : List.IsChain E (a :: (q ++ [b]))) : Relation.TransGen E a b := by
  let : Trans (Relation.TransGen E) (Relation.TransGen E) (Relation.TransGen E) :=
    ⟨fun h₁ h₂ => h₁.trans h₂⟩
  have ht := h.imp (fun _ _ he => Relation.TransGen.single he)
  exact ht.rel_cons (by simp)

/-- A vertex on a directed route to a conditioned vertex has a conditioned descendant. -/
lemma descOrSelfIn_of_directed_chain {E : V → V → Prop} {C : Finset V}
    {v d : V} {q : List V} (hq : List.IsChain E (v :: q))
    (hdq : d ∈ v :: q) (hd : d ∈ C) : DescOrSelfIn E C v := by
  rcases List.mem_cons.mp hdq with rfl | hdq
  · exact Or.inl hd
  · let : Trans (Relation.ReflTransGen E) (Relation.ReflTransGen E) (Relation.ReflTransGen E) :=
      ⟨fun h₁ h₂ => h₁.trans h₂⟩
    have ht := hq.imp (fun _ _ he => Relation.ReflTransGen.single he)
    exact DescOrSelfIn.of_reaches (ht.rel_cons hdq) (Or.inl hd)

/-- An intersection beyond the collider's next neighbor gives a cheaper
simple active path, whether the target is interior or terminal. -/
lemma IsActivePath.exists_cheaper_right_intersection {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b : V} (l r q : List V) (x c u v : V)
    (hp : IsActivePath E C a b (l ++ x :: c :: u :: r))
    (hn : (l ++ x :: c :: u :: r).Nodup) (hc : IsCollider E x c u)
    (hroute : List.IsChain
      (fun z w => E z w ∧ activationDepth E C w + 1 = activationDepth E C z) (c :: (q ++ [v])))
    (hv : DescOrSelfIn E C v) (hvr : v ∈ r)
    (hdis : List.Disjoint q (l ++ x :: c :: u :: r)) :
    ∃ p, IsActivePath E C a b p ∧ p.Nodup ∧
      colliderCost E (fun z => activationDepth E C z + 1) p <
        colliderCost E (fun z => activationDepth E C z + 1) (l ++ x :: c :: u :: r) := by
  obtain ⟨m, t, rfl⟩ := List.mem_iff_append.mp hvr
  cases t with
  | nil =>
    have hlast : ((l ++ x :: c :: u :: m) ++ [v]).getLast? = some b := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hp.1.2.2.1
    have hvb : v = b := by simpa only [List.getLast?_concat, Option.some.injEq] using hlast
    subst v
    exact hp.exists_cheaper_endpoint_shortcut hG l m q x c u hn hc hroute hdis
  | cons y t =>
    exact hp.exists_cheaper_activation_shortcut hG l m q t x c u v y hn hc hroute hv hdis

/-- The tail of a shortest activation route from a collider on a minimum-cost
simple active path is disjoint from that path. -/
lemma activation_route_disjoint_of_minimal {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b : V} {p : List V}
    (hp : IsActivePath E C a b p) (hn : p.Nodup)
    (hmin : ∀ q, IsActivePath E C a b q → q.Nodup →
      colliderCost E (fun z => activationDepth E C z + 1) p ≤
        colliderCost E (fun z => activationDepth E C z + 1) q)
    (l r : List V) (x c u : V) (he : p = l ++ x :: c :: u :: r) (hc : IsCollider E x c u)
    (s : List V) (d : V)
    (hroute : List.IsChain
      (fun z w => E z w ∧ activationDepth E C w + 1 = activationDepth E C z) (c :: s))
    (hlast : (c :: s).getLast? = some d) (hd : d ∈ C) : List.Disjoint s p := by
  intro v hvs hvp
  obtain ⟨q, w, t, hs, hw, hdis⟩ := first_intersection s p ⟨v, hvs, hvp⟩
  have hr : List.IsChain
      (fun z w => E z w ∧ activationDepth E C w + 1 = activationDepth E C z)
      ((c :: q) ++ w :: t) := by
    simpa only [hs, List.cons_append] using hroute
  have hprefix : List.IsChain
      (fun z w => E z w ∧ activationDepth E C w + 1 = activationDepth E C z)
      (c :: (q ++ [w])) := by
    simpa only [List.cons_append] using (List.isChain_split.mp hr).1
  have hlast' : (w :: t).getLast? = some d := by
    have h : ((c :: q) ++ w :: t).getLast? = some d := by
      simpa only [hs, List.cons_append] using hlast
    simpa only [List.getLast?_append_of_ne_nil _ (l₂ := w :: t) (by simp)] using h
  have hwd : DescOrSelfIn E C w := descOrSelfIn_of_directed_chain
    ((List.isChain_split.mp hr).2.imp (fun _ _ h => h.1))
    (List.mem_of_mem_getLast? (by simp [hlast'])) hd
  have hreach := transGen_of_directed_route (hprefix.imp (fun _ _ h => h.1))
  have hwc : w ≠ c := by intro h; subst w; exact hG c hreach
  have hwx : w ≠ x := by intro h; subst w; exact hG c (hreach.trans (Relation.TransGen.single hc.1))
  have hwu : w ≠ u := by intro h; subst w; exact hG c (hreach.trans (Relation.TransGen.single hc.2))
  rw [he] at hw
  rcases List.mem_append.mp hw with hwl | hwr
  · have hrev : p.reverse = r.reverse ++ u :: c :: x :: l.reverse := by
      simp [he, List.reverse_append, List.append_assoc]
    have hp' : IsActivePath E C b a (r.reverse ++ u :: c :: x :: l.reverse) := hrev ▸ hp.reverse
    have hn' : (r.reverse ++ u :: c :: x :: l.reverse).Nodup := hrev ▸ (List.nodup_reverse.mpr hn)
    have hdis' : List.Disjoint q (r.reverse ++ u :: c :: x :: l.reverse) := by
      intro z hzq hzr
      apply hdis hzq
      have hz : z ∈ p.reverse := hrev.symm ▸ hzr
      simpa using hz
    obtain ⟨q', hq', hqn, hcost⟩ := hp'.exists_cheaper_right_intersection hG
      r.reverse l.reverse q u c x w hn' ⟨hc.2, hc.1⟩ hprefix hwd (by simpa using hwl) hdis'
    have hle := hmin q'.reverse hq'.reverse (List.nodup_reverse.mpr hqn)
    rw [colliderCost_reverse] at hle
    rw [← hrev, colliderCost_reverse] at hcost
    omega
  · simp only [List.mem_cons] at hwr
    rcases hwr with hx | hc' | hu | hwr
    · exact hwx hx
    · exact hwc hc'
    · exact hwu hu
    · obtain ⟨q', hq', hqn, hcost⟩ := (he ▸ hp).exists_cheaper_right_intersection hG
        l r q x c u w (he ▸ hn) hc hprefix hwd hwr (he ▸ hdis)
      have hle := hmin q' hq' hqn
      rw [he] at hle
      omega

end BayesianNetwork

end

section

/-!
# Disjoint activation branches

Activation routes of a minimum-cost simple active path cannot meet. Joining
them at their first intersection would produce a cheaper simple active path.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*}

/-- Joining two simple lists at their first intersection gives a simple list. -/
lemma nodup_first_join {q s t v : List V} {w : V}
    (hq : (q ++ w :: t).Nodup) (hs : (s ++ w :: v).Nodup)
    (hdis : List.Disjoint q (s ++ w :: v)) : (q ++ w :: s.reverse).Nodup := by
  have hq' : q.Nodup := hq.of_append_left
  have hs' : (s ++ [w]).Nodup := by
    have h : ((s ++ [w]) ++ v).Nodup := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hs
    exact h.of_append_left
  have hright : (w :: s.reverse).Nodup := by
    simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.cons_append, List.nil_append] using List.nodup_reverse.mpr hs'
  apply hq'.append hright
  intro z hzq hzr
  apply hdis hzq
  rcases List.mem_cons.mp hzr with rfl | hzs
  · simp
  · exact List.mem_append_left _ (by simpa using hzs)

/-- Branches rooted at two ordered interior vertices of a minimum-cost path
are disjoint if their tails avoid the primary path. The first root is a collider. -/
lemma activation_branches_disjoint_ordered_of_minimal {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b : V} (l m r : List V) (x c u d y : V)
    (hp : IsActivePath E C a b (l ++ x :: c :: u :: (m ++ d :: y :: r)))
    (hn : (l ++ x :: c :: u :: (m ++ d :: y :: r)).Nodup)
    (hmin : ∀ p, IsActivePath E C a b p → p.Nodup →
      colliderCost E (fun z => activationDepth E C z + 1) (l ++ x :: c :: u :: (m ++ d :: y :: r)) ≤
        colliderCost E (fun z => activationDepth E C z + 1) p)
    (hc : IsCollider E x c u) (q s : List V) (e : V)
    (hq : List.IsChain
      (fun z v => E z v ∧ activationDepth E C v + 1 = activationDepth E C z) (c :: q))
    (hs : List.IsChain
      (fun z v => E z v ∧ activationDepth E C v + 1 = activationDepth E C z) (d :: s))
    (hlast : (c :: q).getLast? = some e) (he : e ∈ C)
    (hdisq : List.Disjoint q (l ++ x :: c :: u :: (m ++ d :: y :: r)))
    (hdiss : List.Disjoint s (l ++ x :: c :: u :: (m ++ d :: y :: r))) : List.Disjoint q s := by
  intro v hvq hvs
  obtain ⟨q₁, w, q₂, hqq, hws, hfirst⟩ := first_intersection q s ⟨v, hvq, hvs⟩
  obtain ⟨s₁, s₂, hss⟩ := List.mem_iff_append.mp hws
  subst q s
  have hq' : List.IsChain
      (fun z v => E z v ∧ activationDepth E C v + 1 = activationDepth E C z)
      ((c :: q₁) ++ w :: q₂) := hq
  have hs' : List.IsChain
      (fun z v => E z v ∧ activationDepth E C v + 1 = activationDepth E C z)
      ((d :: s₁) ++ w :: s₂) := hs
  have hqprefix : List.IsChain
      (fun z v => E z v ∧ activationDepth E C v + 1 = activationDepth E C z)
      (c :: (q₁ ++ [w])) := (List.isChain_split.mp hq').1
  have hsprefix : List.IsChain
      (fun z v => E z v ∧ activationDepth E C v + 1 = activationDepth E C z)
      (d :: (s₁ ++ [w])) := (List.isChain_split.mp hs').1
  have hlast' : (w :: q₂).getLast? = some e := by
    have h : ((c :: q₁) ++ w :: q₂).getLast? = some e := hlast
    simpa only [List.getLast?_append_of_ne_nil _ (l₂ := w :: q₂) (by simp)] using h
  have hw : DescOrSelfIn E C w := descOrSelfIn_of_directed_chain
    ((List.isChain_split.mp hq').2.imp (fun _ _ h => h.1))
    (List.mem_of_mem_getLast? (by simp [hlast'])) he
  have hnew : (q₁ ++ w :: s₁.reverse).Nodup := nodup_first_join
    (List.nodup_cons.mp (activation_chain_nodup hq)).2
    (List.nodup_cons.mp (activation_chain_nodup hs)).2 hfirst
  have hdis : List.Disjoint (q₁ ++ w :: s₁.reverse) (l ++ x :: c :: u :: (m ++ d :: y :: r)) := by
    intro z hz hzp
    rcases List.mem_append.mp hz with hzq | hzs
    · exact hdisq (List.mem_append_left _ hzq) hzp
    · rcases List.mem_cons.mp hzs with rfl | hzs
      · exact hdisq (by simp) hzp
      · exact hdiss (List.mem_append_left _ (by simpa using hzs)) hzp
  obtain ⟨p, hp', hn', hcost⟩ := hp.exists_cheaper_branch_shortcut hG l m q₁ s₁ r x c u d y w
    hn hc hqprefix hsprefix hw hnew hdis
  have hle := hmin p hp' hn'
  omega

/-- A collider occurring at an interior vertex of a particular path. -/
def IsColliderOn (E : V → V → Prop) (p : List V) (c : V) : Prop :=
  ∃ l x y r, p = l ++ x :: c :: y :: r ∧ IsCollider E x c y

/-- A vertex occurs at a unique position in a list with no repetitions. -/
lemma nodup_split_unique {l r l' r' : List V} {a : V}
    (hn : (l ++ a :: r).Nodup) (he : l ++ a :: r = l' ++ a :: r') :
    l = l' ∧ r = r' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => exact ⟨rfl, (List.cons.inj he).2⟩
    | cons b l' =>
      have hab : a = b := (List.cons.inj he).1
      subst b
      have hr : r = l' ++ a :: r' := (List.cons.inj he).2
      exact ((List.nodup_cons.mp hn).1 (by simp [hr])).elim
  | cons b l ih =>
    cases l' with
    | nil =>
      have hba : b = a := (List.cons.inj he).1
      subst b
      exact ((List.nodup_cons.mp hn).1 (by simp)).elim
    | cons b' l' =>
      have hbb : b = b' := (List.cons.inj he).1
      subst b'
      obtain ⟨hl, hr⟩ := ih (List.nodup_cons.mp hn).2 (List.cons.inj he).2
      exact ⟨by rw [hl], hr⟩

lemma IsColliderOn.mem {E : V → V → Prop} {p : List V} {c : V}
    (hc : IsColliderOn E p c) : c ∈ p := by
  obtain ⟨l, x, y, r, rfl, _⟩ := hc
  simp

lemma IsColliderOn.reverse {E : V → V → Prop} {p : List V} {c : V}
    (hc : IsColliderOn E p c) : IsColliderOn E p.reverse c := by
  obtain ⟨l, x, y, r, rfl, hc⟩ := hc
  exact ⟨r.reverse, y, x, l.reverse, by simp [List.reverse_append, List.append_assoc], hc.2, hc.1⟩

/-- Every neighbor after a collider on a simple path is a parent of it. -/
lemma IsColliderOn.parent_of_successor {E : V → V → Prop} {p : List V} {c z : V}
    (hc : IsColliderOn E p c) (hn : p.Nodup) (l r : List V)
    (he : p = l ++ c :: z :: r) : E z c := by
  obtain ⟨k, x, y, t, hp, hc⟩ := hc
  have hsplit : l ++ c :: z :: r = (k ++ [x]) ++ c :: y :: t := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using he.symm.trans hp
  have htail := (nodup_split_unique (he ▸ hn) hsplit).2
  have hzy : z = y := (List.cons.inj htail).1
  exact hzy ▸ hc.2

/-- Every neighbor before a collider on a simple path is a parent of it. -/
lemma IsColliderOn.parent_of_predecessor {E : V → V → Prop} {p : List V} {c z : V}
    (hc : IsColliderOn E p c) (hn : p.Nodup) (l r : List V)
    (he : p = l ++ z :: c :: r) : E z c := by
  apply hc.reverse.parent_of_successor (List.nodup_reverse.mpr hn) r.reverse l.reverse
  simp [he, List.reverse_append, List.append_assoc]

/-- A collider cannot be the terminal vertex of a simple path. -/
lemma IsColliderOn.not_terminal {E : V → V → Prop} {p : List V} {c : V}
    (hc : IsColliderOn E p c) (hn : p.Nodup) (l : List V) : p ≠ l ++ [c] := by
  intro he
  obtain ⟨k, x, y, t, hp, _⟩ := hc
  have hsplit : l ++ c :: [] = (k ++ [x]) ++ c :: y :: t := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using he.symm.trans hp
  have htail := (nodup_split_unique (he ▸ hn) hsplit).2
  cases htail

/-- The ordered branch argument applies to any later collider, including one
next to the terminal endpoint. -/
lemma activation_branches_disjoint_right_of_minimal {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b : V} (l r : List V) (x c u d : V)
    (hp : IsActivePath E C a b (l ++ x :: c :: u :: r))
    (hn : (l ++ x :: c :: u :: r).Nodup)
    (hmin : ∀ p, IsActivePath E C a b p → p.Nodup →
      colliderCost E (fun z => activationDepth E C z + 1) (l ++ x :: c :: u :: r) ≤
        colliderCost E (fun z => activationDepth E C z + 1) p)
    (hc : IsCollider E x c u) (hd : IsColliderOn E (l ++ x :: c :: u :: r) d) (hdr : d ∈ r)
    (q s : List V) (e : V)
    (hq : List.IsChain
      (fun z v => E z v ∧ activationDepth E C v + 1 = activationDepth E C z) (c :: q))
    (hs : List.IsChain
      (fun z v => E z v ∧ activationDepth E C v + 1 = activationDepth E C z) (d :: s))
    (hlast : (c :: q).getLast? = some e) (he : e ∈ C)
    (hdisq : List.Disjoint q (l ++ x :: c :: u :: r))
    (hdiss : List.Disjoint s (l ++ x :: c :: u :: r)) : List.Disjoint q s := by
  obtain ⟨m, t, rfl⟩ := List.mem_iff_append.mp hdr
  cases t with
  | nil =>
    exact (hd.not_terminal hn (l ++ x :: c :: u :: m)
      (by simp only [List.append_assoc, List.cons_append])).elim
  | cons y r =>
    exact activation_branches_disjoint_ordered_of_minimal hG l m r x c u d y
      hp hn hmin hc q s e hq hs hlast he hdisq hdiss

/-- Shortest activation routes of distinct colliders on a minimum-cost simple
active path have disjoint tails. -/
lemma activation_branches_disjoint_of_minimal {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b c d : V} {p : List V}
    (hp : IsActivePath E C a b p) (hn : p.Nodup)
    (hmin : ∀ q, IsActivePath E C a b q → q.Nodup →
      colliderCost E (fun z => activationDepth E C z + 1) p ≤
        colliderCost E (fun z => activationDepth E C z + 1) q)
    (hc : IsColliderOn E p c) (hd : IsColliderOn E p d) (hcd : c ≠ d)
    (q s : List V) (e f : V)
    (hq : List.IsChain
      (fun z v => E z v ∧ activationDepth E C v + 1 = activationDepth E C z) (c :: q))
    (hs : List.IsChain
      (fun z v => E z v ∧ activationDepth E C v + 1 = activationDepth E C z) (d :: s))
    (hlastq : (c :: q).getLast? = some e) (he : e ∈ C)
    (hlasts : (d :: s).getLast? = some f) (hf : f ∈ C) : List.Disjoint q s := by
  obtain ⟨l, x, u, r, hpform, hcxu⟩ := hc
  have hdisq := activation_route_disjoint_of_minimal hG hp hn hmin l r x c u hpform hcxu q e hq hlastq he
  have hdiss : List.Disjoint s p := by
    obtain ⟨k, v, y, t, hdform, hvdy⟩ := hd
    exact activation_route_disjoint_of_minimal hG hp hn hmin k t v d y hdform hvdy s f hs hlasts hf
  have hdx : d ≠ x := by
    intro h
    subst d
    have hcx := hd.parent_of_successor hn l (u :: r) hpform
    exact hG x ((Relation.TransGen.single hcxu.1).trans (Relation.TransGen.single hcx))
  have hdu : d ≠ u := by
    intro h
    subst d
    have hcu := hd.parent_of_predecessor hn (l ++ [x]) r
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpform)
    exact hG u ((Relation.TransGen.single hcxu.2).trans (Relation.TransGen.single hcu))
  have hdmem : d ∈ l ++ x :: c :: u :: r := hpform ▸ hd.mem
  rcases List.mem_append.mp hdmem with hdl | hdr
  · have hrev : p.reverse = r.reverse ++ u :: c :: x :: l.reverse := by
      simp [hpform, List.reverse_append, List.append_assoc]
    have hp' : IsActivePath E C b a (r.reverse ++ u :: c :: x :: l.reverse) := hrev ▸ hp.reverse
    have hn' : (r.reverse ++ u :: c :: x :: l.reverse).Nodup := hrev ▸ List.nodup_reverse.mpr hn
    have hmin' : ∀ t, IsActivePath E C b a t → t.Nodup →
        colliderCost E (fun z => activationDepth E C z + 1) (r.reverse ++ u :: c :: x :: l.reverse) ≤
          colliderCost E (fun z => activationDepth E C z + 1) t := by
      intro t ht htn
      have h := hmin t.reverse ht.reverse (List.nodup_reverse.mpr htn)
      simpa only [← hrev, colliderCost_reverse] using h
    have hdisq' : List.Disjoint q (r.reverse ++ u :: c :: x :: l.reverse) := by
      intro z hzq hzp
      apply hdisq hzq
      have hz : z ∈ p.reverse := hrev.symm ▸ hzp
      simpa using hz
    have hdiss' : List.Disjoint s (r.reverse ++ u :: c :: x :: l.reverse) := by
      intro z hzs hzp
      apply hdiss hzs
      have hz : z ∈ p.reverse := hrev.symm ▸ hzp
      simpa using hz
    exact activation_branches_disjoint_right_of_minimal hG r.reverse l.reverse u c x d
      hp' hn' hmin' ⟨hcxu.2, hcxu.1⟩ (hrev ▸ hd.reverse) (by simpa using hdl)
      q s e hq hs hlastq he hdisq' hdiss'
  · simp only [List.mem_cons] at hdr
    rcases hdr with hdx' | hdc | hdu' | hdr
    · exact (hdx hdx').elim
    · exact (hcd hdc.symm).elim
    · exact (hdu hdu').elim
    · exact activation_branches_disjoint_right_of_minimal hG l r x c u d
        (hpform ▸ hp) (hpform ▸ hn) (hpform ▸ hmin) hcxu (hpform ▸ hd) hdr
        q s e hq hs hlastq he (hpform ▸ hdisq) (hpform ▸ hdiss)

end BayesianNetwork

end

section

/-!
# Parents along a simple path

A non-collider has at most one parent among its path neighbors. Such a parent
is itself a non-collider. These facts determine the copying mechanisms along
the primary path of the binary witness.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*}

/-- Two vertices occurring consecutively, in the specified order. -/
def ConsecutiveOn (p : List V) (u v : V) : Prop :=
  ∃ l r, p = l ++ u :: v :: r

/-- A parent of a vertex that is also its neighbor along a particular path. -/
def PathParent (E : V → V → Prop) (p : List V) (u v : V) : Prop :=
  E u v ∧ (ConsecutiveOn p u v ∨ ConsecutiveOn p v u)

lemma ConsecutiveOn.mem_left {p : List V} {u v : V} (h : ConsecutiveOn p u v) : u ∈ p := by
  obtain ⟨l, r, rfl⟩ := h
  simp

lemma ConsecutiveOn.mem_right {p : List V} {u v : V} (h : ConsecutiveOn p u v) : v ∈ p := by
  obtain ⟨l, r, rfl⟩ := h
  simp

lemma ConsecutiveOn.successor_unique {p : List V} {u v w : V} (hn : p.Nodup)
    (hv : ConsecutiveOn p u v) (hw : ConsecutiveOn p u w) : v = w := by
  obtain ⟨l, r, he⟩ := hv
  obtain ⟨k, s, hf⟩ := hw
  exact (List.cons.inj (nodup_split_unique (he ▸ hn) (he.symm.trans hf)).2).1

lemma ConsecutiveOn.predecessor_unique {p : List V} {u v w : V} (hn : p.Nodup)
    (hv : ConsecutiveOn p v u) (hw : ConsecutiveOn p w u) : v = w := by
  obtain ⟨l, r, he⟩ := hv
  obtain ⟨k, s, hf⟩ := hw
  have hsplit : (l ++ [v]) ++ u :: r = (k ++ [w]) ++ u :: s := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using he.symm.trans hf
  have hnodup : ((l ++ [v]) ++ u :: r).Nodup := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using he ▸ hn
  have hprefix := (nodup_split_unique hnodup hsplit).1
  simpa only [List.getLast?_concat, Option.some.injEq] using congrArg List.getLast? hprefix

/-- Parents on both sides make an interior vertex a collider. -/
lemma isColliderOn_of_parent_sides {E : V → V → Prop} {p : List V} {u v w : V}
    (hn : p.Nodup) (hu : ConsecutiveOn p u v) (hw : ConsecutiveOn p v w)
    (huv : E u v) (hwv : E w v) : IsColliderOn E p v := by
  obtain ⟨l, r, he⟩ := hu
  obtain ⟨k, s, hf⟩ := hw
  have hsplit : (l ++ [u]) ++ v :: r = k ++ v :: w :: s := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using he.symm.trans hf
  have hnodup : ((l ++ [u]) ++ v :: r).Nodup := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using he ▸ hn
  have htail := (nodup_split_unique hnodup hsplit).2
  exact ⟨l, u, w, s, by rw [he, htail], huv, hwv⟩

/-- A non-collider has at most one parent among its path neighbors. -/
lemma PathParent.unique {E : V → V → Prop} {p : List V} {u v w : V}
    (hn : p.Nodup) (hv : ¬ IsColliderOn E p v)
    (hu : PathParent E p u v) (hw : PathParent E p w v) : u = w := by
  rcases hu.2 with hleft | hright
  · rcases hw.2 with hleft' | hright'
    · exact hleft.predecessor_unique hn hleft'
    · exact (hv (isColliderOn_of_parent_sides hn hleft hright' hu.1 hw.1)).elim
  · rcases hw.2 with hleft' | hright'
    · exact (hv (isColliderOn_of_parent_sides hn hleft' hright hw.1 hu.1)).elim
    · exact hright.successor_unique hn hright'

/-- The parent on a path edge cannot itself be a collider in an acyclic graph. -/
lemma PathParent.not_collider {E : V → V → Prop} (hG : Acyclic E) {p : List V} {u v : V}
    (hn : p.Nodup) (hu : PathParent E p u v) : ¬ IsColliderOn E p u := by
  intro hc
  have hvu : E v u := by
    rcases hu.2 with ⟨l, r, he⟩ | ⟨l, r, he⟩
    · exact hc.parent_of_successor hn l r he
    · exact hc.parent_of_predecessor hn l r he
  exact hG u ((Relation.TransGen.single hu.1).trans (Relation.TransGen.single hvu))

lemma PathParent.mem_parent {E : V → V → Prop} {p : List V} {u v : V}
    (h : PathParent E p u v) : u ∈ p :=
  h.2.elim ConsecutiveOn.mem_left ConsecutiveOn.mem_right

lemma PathParent.mem_child {E : V → V → Prop} {p : List V} {u v : V}
    (h : PathParent E p u v) : v ∈ p :=
  h.2.elim ConsecutiveOn.mem_right ConsecutiveOn.mem_left

end BayesianNetwork

end

section

/-!
# Active paths with disjoint activation branches

Every active path admits a simple witness whose colliders have pairwise
disjoint shortest directed routes to the conditioning set. Each route meets
the primary path only at its root.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*}

/-- A shortest directed route from a vertex to the conditioning set. The root
is listed separately from the tail, so a conditioned root has an empty tail. -/
structure ActivationRoute (E : V → V → Prop) (C : Finset V) (root : V) where
  tail : List V
  endpoint : V
  endpoint_mem : endpoint ∈ C
  last : (root :: tail).getLast? = some endpoint
  chain : List.IsChain
    (fun u v => E u v ∧ activationDepth E C v + 1 = activationDepth E C u) (root :: tail)

/-- An active path and disjoint directed branches activating all its colliders. -/
structure ActivePathWitness (E : V → V → Prop) (C : Finset V) (a b : V) where
  path : List V
  active : IsActivePath E C a b path
  nodup : path.Nodup
  route : (c : {v // IsColliderOn E path v}) → ActivationRoute E C c.val
  avoids_path : ∀ c, List.Disjoint (route c).tail path
  disjoint : ∀ c d, c ≠ d → List.Disjoint (route c).tail (route d).tail

/-- Every collider of an active path has a conditioned descendant. -/
lemma IsActivePath.collider_descOrSelfIn {E : V → V → Prop} {C : Finset V}
    {a b c : V} {p : List V} (hp : IsActivePath E C a b p)
    (hc : IsColliderOn E p c) : DescOrSelfIn E C c := by
  obtain ⟨l, x, y, r, he, hcol⟩ := hc
  exact ((not_pathBlocked_iff E C p).mp hp.2.2.2 l x c y r he).1 hcol

/-- A vertex with a conditioned descendant has a shortest activation route. -/
lemma exists_activationRoute {E : V → V → Prop} {C : Finset V} {c : V}
    (hc : DescOrSelfIn E C c) : Nonempty (ActivationRoute E C c) := by
  obtain ⟨p, d, hd, hlast, hchain, _⟩ := exists_activation_route hc
  exact ⟨⟨p, d, hd, hlast, hchain⟩⟩

/-- Every active path has a simple witness with disjoint activation branches. -/
lemma IsActivePath.exists_witness {E : V → V → Prop} (hG : Acyclic E)
    {C : Finset V} {a b : V} {p : List V} (hp : IsActivePath E C a b p) :
    Nonempty (ActivePathWitness E C a b) := by
  obtain ⟨q, hq, hqn, hmin⟩ := hp.exists_min_colliderCost hG (fun z => activationDepth E C z + 1)
  let routes : (c : {v // IsColliderOn E q v}) → ActivationRoute E C c.val :=
    fun c => Classical.choice (exists_activationRoute (hq.collider_descOrSelfIn c.property))
  refine ⟨⟨q, hq, hqn, routes, ?_, ?_⟩⟩
  · intro c
    obtain ⟨l, x, y, r, he, hc⟩ := c.property
    exact activation_route_disjoint_of_minimal hG hq hqn hmin l r x c.val y he hc
      (routes c).tail (routes c).endpoint (routes c).chain (routes c).last (routes c).endpoint_mem
  · intro c d hcd
    have hval : c.val ≠ d.val := fun h => hcd (Subtype.ext h)
    exact activation_branches_disjoint_of_minimal hG hq hqn hmin c.property d.property hval
      (routes c).tail (routes d).tail (routes c).endpoint (routes d).endpoint
      (routes c).chain (routes d).chain (routes c).last (routes c).endpoint_mem
      (routes d).last (routes d).endpoint_mem

/-- D-connection has a simple active witness with disjoint activation branches. -/
lemma not_dSeparated_iff_exists_witness {E : V → V → Prop} (hG : Acyclic E) (A B C : Finset V) :
    ¬ DSeparated E A B C ↔ ∃ a ∈ A, ∃ b ∈ B, Nonempty (ActivePathWitness E C a b) := by
  rw [not_dSeparated_iff]
  constructor
  · rintro ⟨a, ha, b, hb, p, hp⟩
    exact ⟨a, ha, b, hb, hp.exists_witness hG⟩
  · rintro ⟨a, ha, b, hb, ⟨w⟩⟩
    exact ⟨a, ha, b, hb, w.path, w.active⟩

end BayesianNetwork

end

section

/-!
# Parents on activation branches

The disjoint activation routes of an active-path witness assign each branch
vertex a unique parent. Their edges can therefore carry copying mechanisms.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*}

lemma ConsecutiveOn.edge {p : List V} {u v : V} {R : V → V → Prop}
    (h : ConsecutiveOn p u v) (hp : p.IsChain R) : R u v := by
  obtain ⟨l, r, rfl⟩ := h
  exact (List.isChain_cons_cons.mp hp.right_of_append).1

lemma ConsecutiveOn.mem_tail {p : List V} {root u v : V}
    (h : ConsecutiveOn (root :: p) u v) : v ∈ p := by
  obtain ⟨l, r, he⟩ := h
  cases l with
  | nil => simp only [List.nil_append, List.cons.injEq] at he; simp [he.2]
  | cons z l =>
    have ht := (List.cons.inj he).2
    rw [ht]
    simp

/-- Equality on successive entries propagates to the last entry of a list. -/
lemma eq_last_of_consecutive {α : Type*} (x : V → α) (root endpoint : V)
    (p : List V) (hlast : (root :: p).getLast? = some endpoint)
    (hcopy : ∀ u v, ConsecutiveOn (root :: p) u v → x u = x v) :
    x root = x endpoint := by
  induction p generalizing root with
  | nil => simpa using congrArg (Option.map x) hlast
  | cons v p ih =>
    apply (hcopy root v ⟨[], p, rfl⟩).trans
    apply ih v (by simpa using hlast)
    intro u z hz
    obtain ⟨l, r, he⟩ := hz
    exact hcopy u z ⟨root :: l, r, by simp [he]⟩

namespace ActivePathWitness

variable {E : V → V → Prop} {C : Finset V} {a b : V}

/-- An edge traversed by one of the witness's directed activation routes. -/
def BranchParent (w : ActivePathWitness E C a b) (u v : V) : Prop :=
  ∃ c, ConsecutiveOn (c.val :: (w.route c).tail) u v

lemma BranchParent.edge {w : ActivePathWitness E C a b} {u v : V}
    (h : w.BranchParent u v) : E u v := by
  obtain ⟨c, hc⟩ := h
  exact (hc.edge (w.route c).chain).1

lemma BranchParent.child_not_mem_path {w : ActivePathWitness E C a b} {u v : V}
    (h : w.BranchParent u v) : v ∉ w.path := by
  obtain ⟨c, hc⟩ := h
  exact w.avoids_path c hc.mem_tail

/-- Disjoint branches and simple routes give each branch vertex a unique parent. -/
lemma BranchParent.unique {w : ActivePathWitness E C a b} {u v z : V}
    (hu : w.BranchParent u v) (hz : w.BranchParent z v) : u = z := by
  obtain ⟨c, hc⟩ := hu
  obtain ⟨d, hd⟩ := hz
  have hcd : c = d := by
    by_contra hne
    exact w.disjoint c d hne hc.mem_tail hd.mem_tail
  subst d
  exact hc.predecessor_unique (activation_chain_nodup (w.route c).chain) hd

/-- A branch parent is either its collider root or another off-path vertex. -/
lemma BranchParent.parent_collider_or_not_mem_path
    {w : ActivePathWitness E C a b} {u v : V} (h : w.BranchParent u v) :
    IsColliderOn E w.path u ∨ u ∉ w.path := by
  obtain ⟨c, hc⟩ := h
  rcases List.mem_cons.mp hc.mem_left with he | ht
  · exact Or.inl (he ▸ c.property)
  · exact Or.inr (w.avoids_path c ht)

/-- Copying along activation branches carries the conditioned zero value
back to every collider, including colliders already in the conditioning set. -/
lemma collider_eq_false_of_branch_copy (w : ActivePathWitness E C a b)
    (x : V → Bool) (hC : ∀ v ∈ C, x v = false)
    (hcopy : ∀ u v, w.BranchParent u v → x v = x u)
    (c : {v // IsColliderOn E w.path v}) : x c.val = false := by
  apply (eq_last_of_consecutive x c.val (w.route c).endpoint
    (w.route c).tail (w.route c).last ?_).trans
  · exact hC _ (w.route c).endpoint_mem
  · intro u v huv
    exact (hcopy u v ⟨c, huv⟩).symm

end ActivePathWitness

end BayesianNetwork

end

section

/-!
# Binary local mechanisms

Fair bits, constants, copying, and exclusive-or gates define normalized DAG
kernels. An assignment has positive probability exactly when it satisfies every
deterministic local equation.
-/

open Classical Finset BigOperators

namespace BayesianNetwork

variable {V : Type*} [Fintype V]

/-- A binary node either samples a fair bit or applies a deterministic function
to its parents. Parent functions may ignore any of the available edges. -/
inductive BinaryMechanism (E : V → V → Prop) (v : V) where
  | fair
  | deterministic (value : (↥(paG E v) → Bool) → Bool)

/-- The normalized conditional table of a binary mechanism. -/
noncomputable def BinaryMechanism.kernel {E : V → V → Prop} {v : V}
    (m : BinaryMechanism E v) (parents : ↥(paG E v) → Bool) : PMF Bool :=
  match m with
  | .fair => uniformPMF Bool
  | .deterministic f => PMF.pure (f parents)

/-- The local equation imposed by a mechanism. Fair nodes impose no equation. -/
def BinaryMechanism.Allows {E : V → V → Prop} {v : V}
    (m : BinaryMechanism E v) (x : V → Bool) : Prop :=
  match m with
  | .fair => True
  | .deterministic f => x v = f (fun u => x u)

/-- A constant-false node. -/
def BinaryMechanism.zero (E : V → V → Prop) (v : V) : BinaryMechanism E v :=
  .deterministic (fun _ => false)

/-- A node copying one of its parents. -/
def BinaryMechanism.copy {E : V → V → Prop} {u v : V} (h : E u v) : BinaryMechanism E v :=
  .deterministic (fun x => x ⟨u, mem_paG.mpr h⟩)

/-- A node computing exclusive-or of two of its parents. -/
def BinaryMechanism.xor {E : V → V → Prop} {u v w : V} (hu : E u v) (hw : E w v) : BinaryMechanism E v :=
  .deterministic (fun x => Bool.xor (x ⟨u, mem_paG.mpr hu⟩) (x ⟨w, mem_paG.mpr hw⟩))

/-- A table entry is nonzero exactly when the local equation holds. -/
lemma BinaryMechanism.kernel_ne_zero_iff {E : V → V → Prop} {v : V}
    (m : BinaryMechanism E v) (x : V → Bool) :
    m.kernel (fun u => x u) (x v) ≠ 0 ↔ m.Allows x := by
  cases m with
  | fair => simp [kernel, Allows, uniformPMF_apply]
  | deterministic f => simp [kernel, Allows, PMF.pure_apply, eq_comm]

/-- The distribution obtained from a family of binary mechanisms. -/
noncomputable def binaryDistribution (E : V → V → Prop) (hG : Acyclic E) (m : (v : V) → BinaryMechanism E v) :
    PMF (V → Bool) := (⟨E, fun _ => Bool, hG⟩ : DAG V).kernelDistribution (fun v => (m v).kernel)

/-- Binary mechanisms always define a distribution factorizing over the DAG. -/
lemma binaryDistribution_factorizes (E : V → V → Prop) (hG : Acyclic E)
    (m : (v : V) → BinaryMechanism E v) : FactorizesOverG E (binaryDistribution E hG m) :=
  DAG.kernelDistribution_factorizes (⟨E, fun _ => Bool, hG⟩ : DAG V) _

/-- The support consists exactly of the assignments satisfying all local equations. -/
lemma binaryDistribution_ne_zero_iff (E : V → V → Prop) (hG : Acyclic E)
    (m : (v : V) → BinaryMechanism E v) (x : V → Bool) :
    binaryDistribution E hG m x ≠ 0 ↔ ∀ v, (m v).Allows x := by
  rw [binaryDistribution, DAG.kernelDistribution_apply (⟨E, fun _ => Bool, hG⟩ : DAG V)]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const, BinaryMechanism.kernel_ne_zero_iff]

/-- If conditioning forces two endpoints to agree, while both bit values occur
with nonzero probability, the endpoint sets are conditionally dependent. -/
lemma not_condIndepSets_of_support_correlation (P : PMF (V → Bool))
    (A B C : Finset V) (a b : V) (ha : a ∈ A) (hb : b ∈ B)
    (hzero : P (fun _ => false) ≠ 0)
    (m : V → Bool) (hm : P m ≠ 0) (hmb : m b = true)
    (hmC : ∀ v ∈ C, m v = false)
    (hequal : ∀ x, P x ≠ 0 → (∀ v ∈ C, x v = false) → x a = x b) :
    ¬ CondIndepSets P (fun v x => x v) A B C := by
  classical
  intro hCI
  let A0 : Set (V → Bool) := {x | (fun v : ↥A => x v) = (fun _ => false)}
  let B1 : Set (V → Bool) := {x | (fun v : ↥B => x v) = (fun v : ↥B => m v)}
  let C0 : Set (V → Bool) := {x | (fun v : ↥C => x v) = (fun _ => false)}
  have hA : (∑ x ∈ Finset.univ.filter (· ∈ A0 ∩ C0), P x) ≠ 0 := by
    intro hz
    exact hzero ((Finset.sum_eq_zero_iff.mp hz) (fun _ => false) (by simp [A0, C0]))
  have hB : (∑ x ∈ Finset.univ.filter (· ∈ B1 ∩ C0), P x) ≠ 0 := by
    intro hz
    apply hm
    apply (Finset.sum_eq_zero_iff.mp hz) m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff]
    exact ⟨rfl, funext (fun v => hmC v v.property)⟩
  have hAB : (∑ x ∈ Finset.univ.filter (· ∈ A0 ∩ B1 ∩ C0), P x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    by_contra hxP
    have hx' := (Finset.mem_filter.mp hx).2
    have hxa : x a = false := congrFun hx'.1.1 ⟨a, ha⟩
    have hxb : x b = m b := congrFun hx'.1.2 ⟨b, hb⟩
    have hxC : ∀ v ∈ C, x v = false := fun v hv => congrFun hx'.2 ⟨v, hv⟩
    exact Bool.false_ne_true (hxa.symm.trans ((hequal x hxP hxC).trans (hxb.trans hmb)))
  have h := hCI (fun _ => false) (fun v => m v) (fun _ => false)
  change CondIndepEvents (Ω := V → Bool) P A0 B1 C0 at h
  simp only [CondIndepEvents, PMF.toOuterMeasure_apply_eq_sum_filter] at h
  have hn : (∑ x ∈ Finset.univ.filter (· ∈ A0 ∩ C0), P x) *
      (∑ x ∈ Finset.univ.filter (· ∈ B1 ∩ C0), P x) =
      (∑ x ∈ Finset.univ.filter (· ∈ A0 ∩ B1 ∩ C0), P x) *
      (∑ x ∈ Finset.univ.filter (· ∈ C0), P x) := by
    convert h using 1 <;> congr 2 <;> ext x <;> simp
  have hright : (∑ x ∈ Finset.univ.filter (· ∈ A0 ∩ B1 ∩ C0), P x) *
      (∑ x ∈ Finset.univ.filter (· ∈ C0), P x) = 0 := by rw [hAB, zero_mul]
  exact mul_ne_zero hA hB (hn.trans hright)

end BayesianNetwork

end

section

/-!
# Binary mechanisms from an active path

Colliders compute XOR, other path vertices copy their path parent or sample a
fair bit, and activation branches copy towards the conditioning set.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*}

/-- The two incoming neighbors at a collider, in path order. -/
noncomputable def colliderNeighbors {E : V → V → Prop} {p : List V} {v : V}
    (hc : IsColliderOn E p v) :
    {uw : V × V // PathParent E p uw.1 v ∧ PathParent E p uw.2 v ∧
      ConsecutiveOn p uw.1 v ∧ ConsecutiveOn p v uw.2} := by
  apply Classical.choice
  obtain ⟨l, u, z, r, he, hu, hz⟩ := hc
  have hleft : ConsecutiveOn p u v := ⟨l, z :: r, he⟩
  have hright : ConsecutiveOn p v z := ⟨l ++ [u], r, by simpa using he⟩
  exact ⟨⟨(u, z), ⟨hu, Or.inl hleft⟩, ⟨hz, Or.inr hright⟩, hleft, hright⟩⟩

namespace ActivePathWitness

variable [Fintype V] {E : V → V → Prop} {C : Finset V} {a b : V}

/-- Local mechanisms carrying a bit along the path and activating its colliders. -/
noncomputable def mechanism (w : ActivePathWitness E C a b) (v : V) :
    BinaryMechanism E v :=
  if hc : IsColliderOn E w.path v then
    let ns := colliderNeighbors hc
    .xor ns.property.1.1 ns.property.2.1.1
  else if v ∈ w.path then
    if hp : ∃ u, PathParent E w.path u v then
      .copy hp.choose_spec.1
    else .fair
  else if hp : ∃ u, w.BranchParent u v then
    .copy hp.choose_spec.edge
  else .zero E v

/-- The nonzero signal is true exactly at the path's non-colliders. -/
noncomputable def signal (w : ActivePathWitness E C a b) (v : V) : Bool :=
  decide (v ∈ w.path ∧ ¬ IsColliderOn E w.path v)

omit [Fintype V] in
lemma conditioned_vertex_isCollider (w : ActivePathWitness E C a b) {v : V}
    (hv : v ∈ w.path) (hC : v ∈ C) : IsColliderOn E w.path v := by
  obtain ⟨l, r, he, _⟩ := List.eq_append_cons_of_mem hv
  cases l using List.reverseRecOn with
  | nil =>
    have hva : v = a := by simpa [he] using w.active.1.2.1
    exact (w.active.2.1 (hva ▸ hC)).elim
  | append_singleton l u =>
    cases r with
    | nil =>
      have hvb : v = b := by simpa [he] using w.active.1.2.2.1
      exact (w.active.2.2.1 (hvb ▸ hC)).elim
    | cons z r =>
      have he' : w.path = l ++ u :: v :: z :: r := by simpa using he
      refine ⟨l, u, z, r, he', ?_⟩
      by_contra hn
      exact ((not_pathBlocked_iff E C w.path).mp w.active.2.2.2 l u v z r he').2 hn hC

omit [Fintype V] in
lemma signal_conditioned (w : ActivePathWitness E C a b) {v : V} (hv : v ∈ C) :
    w.signal v = false := by
  by_cases hp : v ∈ w.path
  · simp [signal, w.conditioned_vertex_isCollider hp hv]
  · simp [signal, hp]

omit [Fintype V] in
lemma signal_terminal (w : ActivePathWitness E C a b) : w.signal b = true := by
  have hm := List.mem_of_getLast? w.active.1.2.2.1
  have hn : ¬ IsColliderOn E w.path b := by
    intro hc
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp w.active.1.2.2.1
    exact hc.not_terminal w.nodup l hl
  simp [signal, hm, hn]

omit [Fintype V] in
lemma signal_pathParent (w : ActivePathWitness E C a b) (hG : Acyclic E)
    {u v : V} (hp : PathParent E w.path u v) : w.signal u = true := by
  simp [signal, hp.mem_parent, hp.not_collider hG w.nodup]

omit [Fintype V] in
lemma signal_branchParent (w : ActivePathWitness E C a b)
    {u v : V} (hp : w.BranchParent u v) : w.signal u = false := by
  rcases hp.parent_collider_or_not_mem_path with hc | hn
  · simp [signal, hc]
  · simp [signal, hn]

/-- All deterministic gates preserve the all-zero assignment. -/
lemma mechanism_allows_zero (w : ActivePathWitness E C a b) (v : V) :
    (w.mechanism v).Allows (fun _ => false) := by
  unfold mechanism
  split
  · rfl
  · split
    · split <;> trivial
    · split <;> rfl

/-- A second solution has all path non-colliders true and every other vertex false. -/
lemma mechanism_allows_signal (w : ActivePathWitness E C a b) (hG : Acyclic E)
    (v : V) : (w.mechanism v).Allows w.signal := by
  unfold mechanism
  split
  · rename_i hc
    change w.signal v = Bool.xor (w.signal (colliderNeighbors hc).val.1)
      (w.signal (colliderNeighbors hc).val.2)
    rw [w.signal_pathParent hG (colliderNeighbors hc).property.1,
      w.signal_pathParent hG (colliderNeighbors hc).property.2.1]
    simp [signal, hc]
  · rename_i hc
    split
    · rename_i hv
      split
      · rename_i hp
        change w.signal v = w.signal hp.choose
        rw [w.signal_pathParent hG hp.choose_spec]
        simp [signal, hv, hc]
      · trivial
    · rename_i hv
      split
      · rename_i hp
        change w.signal v = w.signal hp.choose
        rw [w.signal_branchParent hp.choose_spec]
        simp [signal, hv]
      · change w.signal v = false
        simp [signal, hv]

lemma distribution_zero_ne_zero (w : ActivePathWitness E C a b) (hG : Acyclic E) :
    binaryDistribution E hG w.mechanism (fun _ => false) ≠ 0 :=
  (binaryDistribution_ne_zero_iff E hG w.mechanism _).mpr w.mechanism_allows_zero

lemma distribution_signal_ne_zero (w : ActivePathWitness E C a b) (hG : Acyclic E) :
    binaryDistribution E hG w.mechanism w.signal ≠ 0 :=
  (binaryDistribution_ne_zero_iff E hG w.mechanism _).mpr (w.mechanism_allows_signal hG)

/-- Every allowed assignment obeys copying on each activation branch. -/
lemma allows_branch_copy (w : ActivePathWitness E C a b) {x : V → Bool}
    (hx : ∀ v, (w.mechanism v).Allows x) {u v : V} (hp : w.BranchParent u v) :
    x v = x u := by
  have hv := hp.child_not_mem_path
  have hc : ¬ IsColliderOn E w.path v := fun h => hv h.mem
  have hex : ∃ z, w.BranchParent z v := ⟨u, hp⟩
  have heq : hex.choose = u := hex.choose_spec.unique hp
  have h := hx v
  simpa [mechanism, hc, hv, hex, BinaryMechanism.copy, BinaryMechanism.Allows, heq] using h

/-- Copying also holds on incoming path edges at non-colliders. -/
lemma allows_path_copy (w : ActivePathWitness E C a b) {x : V → Bool}
    (hx : ∀ v, (w.mechanism v).Allows x) {u v : V}
    (hc : ¬ IsColliderOn E w.path v) (hp : PathParent E w.path u v) : x v = x u := by
  have hex : ∃ z, PathParent E w.path z v := ⟨u, hp⟩
  have heq : hex.choose = u := hex.choose_spec.unique w.nodup hc hp
  have h := hx v
  simpa [mechanism, hc, hp.mem_child, hex, BinaryMechanism.copy,
    BinaryMechanism.Allows, heq] using h

/-- A supported assignment with zero conditioning values has zero colliders. -/
lemma supported_collider_eq_false (w : ActivePathWitness E C a b) (hG : Acyclic E)
    {x : V → Bool} (hx : binaryDistribution E hG w.mechanism x ≠ 0)
    (hC : ∀ v ∈ C, x v = false) (c : {v // IsColliderOn E w.path v}) :
    x c.val = false := by
  apply w.collider_eq_false_of_branch_copy x hC
  intro u v hp
  exact w.allows_branch_copy ((binaryDistribution_ne_zero_iff E hG _ _).mp hx) hp

/-- A zero XOR gate equates its two incoming bits. -/
lemma allows_collider_neighbors (w : ActivePathWitness E C a b) {x : V → Bool}
    (hx : ∀ v, (w.mechanism v).Allows x) {v : V}
    (hc : IsColliderOn E w.path v) (hz : x v = false) :
    x (colliderNeighbors hc).val.1 = x (colliderNeighbors hc).val.2 := by
  have h := hx v
  simp only [mechanism, dif_pos hc, BinaryMechanism.xor, BinaryMechanism.Allows] at h
  rw [hz] at h
  cases hl : x (colliderNeighbors hc).val.1 <;>
    cases hr : x (colliderNeighbors hc).val.2 <;> simp [hl, hr] at h ⊢

/-- At a collider, transmit its first incoming bit instead of its zero output. -/
noncomputable def transmitted (w : ActivePathWitness E C a b) (x : V → Bool) (v : V) : Bool :=
  if hc : IsColliderOn E w.path v then x (colliderNeighbors hc).val.1 else x v

lemma transmitted_eq_parent (w : ActivePathWitness E C a b) {x : V → Bool}
    (hx : ∀ v, (w.mechanism v).Allows x) {u v : V}
    (hc : IsColliderOn E w.path v) (hz : x v = false)
    (hp : PathParent E w.path u v) : w.transmitted x v = x u := by
  rw [transmitted, dif_pos hc]
  rcases hp.2 with hl | hr
  · exact congrArg x ((colliderNeighbors hc).property.2.2.1.predecessor_unique w.nodup hl)
  · exact (w.allows_collider_neighbors hx hc hz).trans
      (congrArg x ((colliderNeighbors hc).property.2.2.2.successor_unique w.nodup hr))

lemma transmitted_consecutive (w : ActivePathWitness E C a b) (hG : Acyclic E)
    {x : V → Bool} (hx : ∀ v, (w.mechanism v).Allows x)
    (hz : ∀ v, IsColliderOn E w.path v → x v = false)
    {u v : V} (hp : ConsecutiveOn w.path u v) :
    w.transmitted x u = w.transmitted x v := by
  by_cases hu : IsColliderOn E w.path u
  · have hpar : PathParent E w.path v u := by
      obtain ⟨l, r, he⟩ := hp
      exact ⟨hu.parent_of_successor w.nodup l r he, Or.inr ⟨l, r, he⟩⟩
    rw [w.transmitted_eq_parent hx hu (hz u hu) hpar]
    simp [transmitted, hpar.not_collider hG w.nodup]
  · by_cases hv : IsColliderOn E w.path v
    · have hpar : PathParent E w.path u v := by
        obtain ⟨l, r, he⟩ := hp
        exact ⟨hv.parent_of_predecessor w.nodup l r he, Or.inl ⟨l, r, he⟩⟩
      rw [w.transmitted_eq_parent hx hv (hz v hv) hpar]
      simp [transmitted, hu]
    · simp only [transmitted, dif_neg hu, dif_neg hv]
      rcases hp.edge w.active.1.2.2.2 with he | he
      · exact (w.allows_path_copy hx hv ⟨he, Or.inl hp⟩).symm
      · exact w.allows_path_copy hx hu ⟨he, Or.inr hp⟩

/-- Conditioning all branch endpoints to zero equates the path endpoints. -/
lemma supported_endpoints_eq (w : ActivePathWitness E C a b) (hG : Acyclic E)
    {x : V → Bool} (hx : binaryDistribution E hG w.mechanism x ≠ 0)
    (hC : ∀ v ∈ C, x v = false) : x a = x b := by
  have hallow := (binaryDistribution_ne_zero_iff E hG _ _).mp hx
  have hz : ∀ v, IsColliderOn E w.path v → x v = false :=
    fun v hc => w.supported_collider_eq_false hG hx hC ⟨v, hc⟩
  have hb : ¬ IsColliderOn E w.path b := by
    intro hc
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp w.active.1.2.2.1
    exact hc.not_terminal w.nodup l hl
  have ha : ¬ IsColliderOn E w.path a := by
    intro hc
    have hlast : w.path.reverse.getLast? = some a := by
      simpa using w.active.1.2.1
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hlast
    exact hc.reverse.not_terminal (List.nodup_reverse.mpr w.nodup) l hl
  have heq : w.transmitted x a = w.transmitted x b := by
    cases hp : w.path with
    | nil => exact (w.active.1.1 hp).elim
    | cons u p =>
      have hua : u = a := by simpa [hp] using w.active.1.2.1
      subst u
      apply eq_last_of_consecutive (w.transmitted x) a b p
        (by simpa [hp] using w.active.1.2.2.1)
      intro u v huv
      exact w.transmitted_consecutive hG hallow hz (hp ▸ huv)
  simpa [transmitted, ha, hb] using heq

/-- Every active witness yields a binary factorizing conditional-dependence witness. -/
lemma exists_binary_counterexample (w : ActivePathWitness E C a b) (hG : Acyclic E)
    (A B : Finset V) (ha : a ∈ A) (hb : b ∈ B) :
    ∃ P : PMF (V → Bool), FactorizesOverG E P ∧
      ¬ CondIndepSets P (fun v x => x v) A B C := by
  refine ⟨binaryDistribution E hG w.mechanism, binaryDistribution_factorizes E hG _, ?_⟩
  exact not_condIndepSets_of_support_correlation _ A B C a b ha hb
    (w.distribution_zero_ne_zero hG) w.signal (w.distribution_signal_ne_zero hG)
    w.signal_terminal (fun _ hv => w.signal_conditioned hv)
    (fun _ hx hC => w.supported_endpoints_eq hG hx hC)

end ActivePathWitness

end BayesianNetwork

end

section

/-!
# Graphical separation and perfect maps

Final statements for the canonical factored-space construction of a DAG.
-/

open Classical Finset

namespace BayesianNetwork

variable {V : Type*} [Fintype V]
variable {Val : V → Type*} [∀ v, Fintype (Val v)] [∀ v, Nontrivial (Val v)]

namespace DAG

variable (G : DAG V) [∀ v, Fintype (G.Val v)] [∀ v, Nontrivial (G.Val v)]

/-- Graphical separation and structural independence agree for all triples,
including overlapping sets, with conditioned endpoints blocking paths. -/
lemma dseparation_structuralindependence (V₁ V₂ V₃ : Finset V) :
    G.DSeparated V₁ V₂ V₃ ↔ StructIndep (G.nodes V₁) (G.nodes V₂) (G.nodes V₃) := by
  constructor
  · exact fun h => h.structIndep G
  · intro h
    suffices hcomplete : ¬ G.DSeparated V₁ V₂ V₃ →
        ∃ P : PMF (V → Bool), FactorizesOverG G.edge P ∧
          ¬ CondIndepSets P (fun v x => x v) V₁ V₂ V₃ by
      by_contra hn
      obtain ⟨P, hP, hnot⟩ := exists_counterexample_of_binary (Val := G.Val)
        G.edge G.acyclic V₁ V₂ V₃ (hcomplete hn)
      exact hnot ((structIndep_iff_forall_factorizes G V₁ V₂ V₃).mp h P hP)
    intro hconnected
    obtain ⟨a, ha, b, hb, ⟨w⟩⟩ :=
      (not_dSeparated_iff_exists_witness G.acyclic V₁ V₂ V₃).mp hconnected
    exact w.exists_binary_counterexample G.acyclic V₁ V₂ ha hb

/-- The model constructed from a perfect-map DAG is a perfect map for its node variables. -/
lemma IsPerfectMapOf.toFactoredSpaceModel {P : PMF G.valueSpace} (hP : G.IsPerfectMapOf P) :
    G.toFactoredSpaceModel.IsPerfectMapOf P G.node := by
  refine ⟨(G.factorizes_iff_isModelOf P).mp (IsPerfectMapDAG.factorizes hP), fun _ _ => rfl, ?_⟩
  intro A B C
  exact (hP A B C).symm.trans (G.dseparation_structuralindependence A B C)

/-- The coordinate specialization of the perfect-map property for the canonical model. -/
lemma IsPerfectMapDAG.perfectMapFSM {P : PMF G.valueSpace}
    (hP : G.IsPerfectMapDAG P) : G.IsPerfectMapFSM P := by
  obtain ⟨hmodel, _, hindep⟩ := IsPerfectMapOf.toFactoredSpaceModel G hP
  exact ⟨hmodel, hindep⟩

/-- Both clauses of the paper's perfect-map theorem. The counterexample uses
prescribed vertex values and retains all overlapping node-set triples. -/
lemma perfectmap (P : PMF G.valueSpace) :
    (G.IsPerfectMapOf P → G.toFactoredSpaceModel.IsPerfectMapOf P G.node) ∧
    (∃ (W : Type) (_ : Fintype W) (Val : W → Type) (_ : ∀ w, Fintype (Val w))
        (_ : ∀ w, Nontrivial (Val w)) (Q : PMF (ValProd Val))
        (I : Type) (_ : Fintype I) (M : FactoredSpaceModel.{0, 0, 0} I (FactoredSpaceModels.BayesianNetwork.ValProd Val))
        (_ : ∀ i, Fintype (M.space.Factor i)) (Y : ∀ w, M.space → Val w),
      M.IsPerfectMapOf Q Y ∧ ¬ ∃ H : DAG W, H.IsPerfectMapOn Q) :=
  ⟨fun h => h.toFactoredSpaceModel G, exists_perfectMapFSM_not_DAG⟩

end DAG
end BayesianNetwork

end

private theorem factorizes_iff_local {I : Type*} [Fintype I] (dec : DecidableEq I)
    (Ω : FactoredSpaceModels.FactoredSpace I) [∀ i, Fintype (Ω.Factor i)] (P : PMF Ω) :
    @FactoredSpaceModels.Factorizes I _ dec Ω _ P ↔ _root_.Factorizes (Ω := ⟨Ω.Factor⟩) P := by
  obtain rfl := Subsingleton.elim dec (Classical.typeDecidableEq I)
  rfl

private theorem structIndep_iff_local {I : Type*} [Fintype I] (dec : DecidableEq I)
    (Ω : FactoredSpaceModels.FactoredSpace I) {α β γ : Type*}
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    @FactoredSpaceModels.StructIndep I _ dec Ω α β γ X Y Z ↔
      _root_.StructIndep (Ω := ⟨Ω.Factor⟩) X Y Z := by
  obtain rfl := Subsingleton.elim dec (Classical.typeDecidableEq I)
  rfl


variable {V : Type*} [Fintype V]

variable (G : FactoredSpaceModels.BayesianNetwork.DAG V) [∀ v, Fintype (G.Val v)] [∀ v, Nontrivial (G.Val v)]

open Classical in
theorem solution (P : PMF G.valueSpace) :
    (G.IsPerfectMapOf P → G.toFactoredSpaceModel.IsPerfectMapOf P G.node) ∧
    (∃ (W : Type) (_ : Fintype W) (Val : W → Type) (_ : ∀ w, Fintype (Val w))
        (_ : ∀ w, Nontrivial (Val w)) (Q : PMF (FactoredSpaceModels.BayesianNetwork.ValProd Val))
        (I : Type) (_ : Fintype I) (M : FactoredSpaceModels.FactoredSpaceModel.{0, 0, 0} I (FactoredSpaceModels.BayesianNetwork.ValProd Val))
        (_ : ∀ i, Fintype (M.space.Factor i)) (Y : ∀ w, M.space → Val w),
      M.IsPerfectMapOf Q Y ∧ ¬ ∃ H : FactoredSpaceModels.BayesianNetwork.DAG W, H.IsPerfectMapOn Q) := by
  let G' : _root_.BayesianNetwork.DAG V := ⟨G.edge, G.Val, G.acyclic⟩
  let (v : V) : Fintype (G'.Val v) := inferInstanceAs (Fintype (G.Val v))
  let (v : V) : Nontrivial (G'.Val v) := inferInstanceAs (Nontrivial (G.Val v))
  obtain ⟨hc, hex⟩ := _root_.BayesianNetwork.DAG.perfectmap G' P
  constructor
  · intro h
    obtain ⟨⟨Q, hQ, hpush⟩, hobs, hind⟩ := hc h
    refine ⟨⟨Q, ?_, hpush⟩, hobs, ?_⟩
    · exact (factorizes_iff_local _ G.latentSpace Q).mpr hQ
    · intro A B C
      exact (hind A B C).trans (structIndep_iff_local _ G.latentSpace _ _ _).symm
  · obtain ⟨W, _, val, _, _, Q, I, _, M, _, X, hM, hno⟩ := hex
    let N : FactoredSpaceModels.FactoredSpaceModel I ((v : W) → val v) := ⟨⟨M.space.Factor⟩, M.O⟩
    refine ⟨W, inferInstance, val, inferInstance, inferInstance, Q, I, inferInstance, N,
      inferInstanceAs (∀ i, Fintype (M.space.Factor i)), X, ⟨hM.1, hM.2⟩, ?_⟩
    rintro ⟨H, hH⟩
    exact hno ⟨⟨H.edge, H.Val, H.acyclic⟩, hH⟩

