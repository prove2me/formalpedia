-- Prove2me | Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace
-- name    : DensityHalesJewett_Subspace
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:42:02.366587+00:00
-- url     : https://prove2.me/theorems/9521e2b9-1692-509e-accf-3a55548be5b4
-- title:
--   Subspace
-- statement:
--   Definitions and structural lemmas for Subspace, from Gabriel Dahia (gdahia/DensityHalesJewett; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned The density Hales-Jewett theorem and Szemeredi's theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Subspace.lean

module
public import Definitions.hex_ad.hex_56.Def_DensityHalesJewett_Word
public import Mathlib.Logic.Equiv.Fin.Basic
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.mem_fiber


set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset Function
open Combinatorics
namespace DensityHalesJewett
namespace Subspace
variable {η α ι : Type*}
lemma injective (V : Combinatorics.Subspace η α ι) :
    Function.Injective V := by
  intro x y hxy
  funext e
  obtain ⟨i, hi⟩ := V.proper e
  simpa only [V.apply_inr hi] using congrFun hxy i
def range [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) : Finset (ι → α) :=
  Finset.univ.image V
@[simp]
lemma mem_range [Fintype (η → α)] [DecidableEq (ι → α)]
    {V : Combinatorics.Subspace η α ι} {w : ι → α} :
    w ∈ range V ↔ ∃ x, V x = w := by
  simp [range]
def IsContained (V : Combinatorics.Subspace η α ι) (A : Finset (ι → α)) : Prop :=
  ∀ x, V x ∈ A
def compose (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α η) :
    Combinatorics.Subspace θ α ι where
  idxFun i := (V.idxFun i).elim Sum.inl W.idxFun
  proper e := by
    obtain ⟨j, hj⟩ := W.proper e
    obtain ⟨i, hi⟩ := V.proper j
    refine ⟨i, ?_⟩
    simp only [hi, Sum.elim_inr, hj]
@[simp]
lemma compose_apply (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α η)
    (x : θ → α) : compose V W x = V (W x) := by
  funext i
  cases hi : V.idxFun i <;> simp [compose, Combinatorics.Subspace.coe_apply, hi]
def repeatInitial {m M : ℕ} (α : Type*) (hm : 1 ≤ m) (hmM : m ≤ M) :
    Combinatorics.Subspace (Fin m) α (Fin M) where
  idxFun i := Sum.inr <|
    if hi : i.val < m then ⟨i.val, hi⟩ else ⟨0, Nat.zero_lt_of_lt hm⟩
  proper e := by
    refine ⟨Fin.castLE hmM e, ?_⟩
    simp only [Fin.castLE, e.isLt, ↓reduceDIte]
@[simp]
lemma repeatInitial_map {β : Type*} {m M : ℕ} (α : Type*) (hm : 1 ≤ m) (hmM : m ≤ M)
    (f : β → α) (x : Fin m → β) :
    repeatInitial α hm hmM (f ∘ x) = f ∘ repeatInitial β hm hmM x := by
  funext i
  simp only [Function.comp_apply, (repeatInitial α hm hmM).apply_inr rfl,
    (repeatInitial β hm hmM).apply_inr rfl]
def concat (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α κ) :
    Combinatorics.Subspace (η ⊕ θ) α (ι ⊕ κ) where
  idxFun := Sum.elim
    (fun i ↦ (V.idxFun i).elim Sum.inl (fun e ↦ Sum.inr <| Sum.inl e))
    (fun i ↦ (W.idxFun i).elim Sum.inl (fun e ↦ Sum.inr <| Sum.inr e))
  proper e := by
    cases e with
    | inl e =>
      obtain ⟨i, hi⟩ := V.proper e
      refine ⟨Sum.inl i, ?_⟩
      simp only [hi, Sum.elim_inl, Sum.elim_inr]
    | inr e =>
      obtain ⟨i, hi⟩ := W.proper e
      refine ⟨Sum.inr i, ?_⟩
      simp only [hi, Sum.elim_inr]
@[simp]
lemma concat_apply (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α κ)
    (x : η → α) (y : θ → α) : concat V W (Sum.elim x y) =
      Sum.elim (V x) (W y) := by
  funext i
  cases i with
  | inl i => cases hi : V.idxFun i <;> simp [concat, Combinatorics.Subspace.coe_apply, hi]
  | inr i => cases hi : W.idxFun i <;> simp [concat, Combinatorics.Subspace.coe_apply, hi]
def lineToSubspaceFinOne (l : Combinatorics.Line α ι) :
    Combinatorics.Subspace (Fin 1) α ι :=
  l.toSubspaceUnit.reindex finOneEquiv.symm (Equiv.refl _) (Equiv.refl _)
@[simp]
lemma lineToSubspaceFinOne_apply (l : Combinatorics.Line α ι) (x : Fin 1 → α) :
    lineToSubspaceFinOne l x = l (x 0) := by
  funext i
  simp [lineToSubspaceFinOne, Fin.eq_zero]
def relativeDensity [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (A : Finset (ι → α)) : ℚ≥0 :=
  (Finset.univ.filter fun x ↦ V x ∈ A).dens
def Lines [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) :=
  {l : Combinatorics.Line α ι // ∀ a, l a ∈ range V}
def composeLine (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    Combinatorics.Line α ι where
  idxFun i := (V.idxFun i).elim some l.idxFun
  proper := by
    obtain ⟨e, he⟩ := l.proper
    obtain ⟨i, hi⟩ := V.proper e
    refine ⟨i, ?_⟩
    simp only [hi, Sum.elim_inr, he]
@[simp]
lemma composeLine_apply (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η)
    (a : α) : composeLine V l a = V (l a) := by
  funext i
  cases hi : V.idxFun i <;>
    simp [composeLine, Combinatorics.Line.coe_apply, Combinatorics.Subspace.coe_apply, hi]
def composeLineToLines [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) : Lines V :=
  ⟨composeLine V l, fun a ↦ mem_range.mpr ⟨l a, (composeLine_apply V l a).symm⟩⟩
noncomputable def parameterWord [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (q : Lines V) (a : α) : η → α :=
  Classical.choose <| mem_range.mp (q.2 a)
lemma parameterWord_apply [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (q : Lines V) (a : α) :
    V (parameterWord V q a) = q.1 a :=
  Classical.choose_spec <| mem_range.mp (q.2 a)
noncomputable def properCoordinate (V : Combinatorics.Subspace η α ι) (e : η) : ι :=
  Classical.choose <| V.proper e
lemma properCoordinate_spec (V : Combinatorics.Subspace η α ι) (e : η) :
    V.idxFun (properCoordinate V e) = Sum.inr e :=
  Classical.choose_spec <| V.proper e
noncomputable def uncomposeLine [Fintype (η → α)] [DecidableEq (ι → α)] [Nontrivial α]
    (V : Combinatorics.Subspace η α ι) (q : Lines V) : Combinatorics.Line α η where
  idxFun e := q.1.idxFun (properCoordinate V e)
  proper := by
    obtain ⟨j, hj⟩ := q.1.proper
    cases hVj : V.idxFun j with
    | inl b =>
      obtain ⟨a, hab⟩ := exists_ne b
      refine absurd ?_ hab
      rw [← q.1.apply_none a j hj, ← parameterWord_apply V q a]
      exact V.apply_inl hVj
    | inr e =>
      cases hq : q.1.idxFun (properCoordinate V e) with
      | none => exact ⟨e, hq⟩
      | some c =>
        obtain ⟨a, hac⟩ := exists_ne c
        exact absurd (by rw [← q.1.apply_none a j hj, ← q.1.apply_some hq,
          ← parameterWord_apply V q a, V.apply_inr (properCoordinate_spec V e),
          V.apply_inr hVj]) hac
lemma uncomposeLine_apply [Fintype (η → α)] [DecidableEq (ι → α)] [Nontrivial α]
    (V : Combinatorics.Subspace η α ι) (q : Lines V) (a : α) :
    V (uncomposeLine V q a) = q.1 a := by
  funext i
  cases hi : V.idxFun i with
  | inl b => rw [V.apply_inl hi, ← parameterWord_apply V q a, V.apply_inl hi]
  | inr e =>
    rw [V.apply_inr hi]
    change q.1 a (properCoordinate V e) = q.1 a i
    rw [← parameterWord_apply V q a, V.apply_inr (properCoordinate_spec V e), V.apply_inr hi]
noncomputable def linesEquiv [Fintype (η → α)] [DecidableEq (ι → α)]
    [Nontrivial α] (V : Combinatorics.Subspace η α ι) :
    Combinatorics.Line α η ≃ Lines V where
  toFun := composeLineToLines V
  invFun := uncomposeLine V
  left_inv := by
    intro l
    apply Combinatorics.Line.coe_injective
    funext a
    apply injective V
    rw [uncomposeLine_apply]
    exact composeLine_apply V l a
  right_inv := by
    intro q
    apply Subtype.ext
    change composeLine V (uncomposeLine V q) = q.1
    apply Combinatorics.Line.coe_injective
    funext a
    rw [composeLine_apply]
    exact uncomposeLine_apply V q a
noncomputable def mapLine [Fintype (η → α)] [DecidableEq (ι → α)]
    [Nontrivial α] (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    Combinatorics.Line α ι :=
  (linesEquiv V l).1
def restrictAlphabet {β : Type*} [Fintype (η → β)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (e : β ↪ α) : Finset (ι → α) :=
  Finset.univ.image fun x ↦ V (e ∘ x)
end Subspace
end DensityHalesJewett


