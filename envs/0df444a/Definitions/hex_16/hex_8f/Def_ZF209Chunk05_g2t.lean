-- Prove2me | Definitions.hex_16.hex_8f.Def_ZF209Chunk05_g2t
-- name    : ZF209Chunk05_g2t
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T03:49:47.273879+00:00
-- url     : https://prove2.me/theorems/168fb91a-c1f8-5251-b32b-190224f00ea1
-- title:
--   ZF209Chunk05_g2t
-- statement:
--   ZF209Chunk05_g2t is the next chunk in the ZF209 development, following the published chunk 04_g2r. It continues the first-order logic development, importing only the published 04_g2r predecessor.

module

public import Definitions.hex_87.hex_ee.Def_ZF209Chunk04_g2r
public import Mathlib.Order.PFilter
public import Mathlib.Data.Set.Countable
public import Mathlib.Logic.Equiv.List
public import Mathlib.Logic.Encodable.Basic

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
@[expose] public section

section
/-! unit: Foundation.FirstOrder.LK.Eq (from Vendor/Foundation/FirstOrder/LK/Eq.lean) -/


section

namespace FFL

namespace FirstOrder

universe u v

variable {L : Language} {ξ : Type*} [Semiformula.Operator.Eq L]

lemma consequence_iff_eq {T : Theory L} [𝗘𝗤 L ⪯ T] {σ : Sentence L} :
    T ⊨[Tarski.Struc.{v, u} L] σ ↔
      (∀ (M : Type v) [Nonempty M] [Tarski.Structure L M] [Tarski.Structure.Eq L M],
        M↓[L] ⊧* T → M↓[L] ⊧ σ) :=
  consequence_iff_eq_of_models_eq (fun _ _ _ hM ↦ models_of_subtheory hM)

lemma consequence_iff_eq' {T : Theory L} [𝗘𝗤 L ⪯ T] {σ : Sentence L} :
    T ⊨[Tarski.Struc.{v, u} L] σ ↔
      (∀ (M : Type v) [Nonempty M] [Tarski.Structure L M] [Tarski.Structure.Eq L M]
        [M↓[L] ⊧* T], M↓[L] ⊧ σ) := by
  rw [consequence_iff_eq]

lemma satisfiable_iff_eq {T : Theory L} [𝗘𝗤 L ⪯ T] :
    Semantics.Satisfiable (Tarski.Struc.{v, u} L) T ↔
      (∃ (M : Type v) (_ : Nonempty M) (_ : Tarski.Structure L M) (_ : Tarski.Structure.Eq L M),
        M↓[L] ⊧* T) :=
  satisfiable_iff_eq_of_models_eq (fun _ _ _ hM ↦ models_of_subtheory hM)

instance {T : Theory L} [𝗘𝗤 L ⪯ T] (sat : Semantics.Satisfiable (Tarski.Struc.{v, u} L) T) :
    (ModelOfSat sat)↓[L] ⊧* 𝗘𝗤 L := models_of_subtheory (ModelOfSat.models sat)

def ModelOfSatEq {T : Theory L} [𝗘𝗤 L ⪯ T]
    (sat : Semantics.Satisfiable (Tarski.Struc.{v, u} L) T) : Type _ :=
  Tarski.Structure.Eq.QuotEq L (ModelOfSat sat)

namespace ModelOfSatEq

variable {T : Theory L} [𝗘𝗤 L ⪯ T] (sat : Semantics.Satisfiable (Tarski.Struc.{v, u} L) T)

noncomputable instance : Nonempty (ModelOfSatEq sat) := Tarski.Structure.Eq.QuotEq.inhabited

noncomputable instance struc : Tarski.Structure L (ModelOfSatEq sat) :=
  Tarski.Structure.Eq.QuotEq.struc

noncomputable instance : Tarski.Structure.Eq L (ModelOfSatEq sat) :=
  Tarski.Structure.Eq.QuotEq.structureEq

lemma models : (ModelOfSatEq sat)↓[L] ⊧* T :=
  have e : ModelOfSatEq sat ≡ₑ[L] ModelOfSat sat :=
    Tarski.Structure.Eq.QuotEq.elementaryEquiv L (ModelOfSat sat)
  e.modelsTheory.mpr (ModelOfSat.models _)

instance mod : (ModelOfSatEq sat)↓[L] ⊧* T := models sat

open Semiterm Semiformula

noncomputable instance [Operator.Zero L] : Zero (ModelOfSatEq sat) :=
  ⟨(@Operator.Zero.zero L _).val ![]⟩

instance strucZero [Operator.Zero L] : Tarski.Structure.Zero L (ModelOfSatEq sat) := ⟨rfl⟩

noncomputable instance [Operator.One L] : One (ModelOfSatEq sat) :=
  ⟨(@Operator.One.one L _).val ![]⟩

instance [Operator.One L] : Tarski.Structure.One L (ModelOfSatEq sat) := ⟨rfl⟩

noncomputable instance [Operator.Add L] : Add (ModelOfSatEq sat) :=
  ⟨fun x y ↦ (@Operator.Add.add L _).val ![x, y]⟩

instance [Operator.Add L] : Tarski.Structure.Add L (ModelOfSatEq sat) := ⟨fun _ _ ↦ rfl⟩

noncomputable instance [Operator.Mul L] : Mul (ModelOfSatEq sat) :=
  ⟨fun x y ↦ (@Operator.Mul.mul L _).val ![x, y]⟩

instance [Operator.Mul L] : Tarski.Structure.Mul L (ModelOfSatEq sat) := ⟨fun _ _ ↦ rfl⟩

instance [Operator.LT L] : LT (ModelOfSatEq sat) :=
  ⟨fun x y ↦ (@Operator.LT.lt L _).val ![x, y]⟩

instance [Operator.LT L] : Tarski.Structure.LT L (ModelOfSatEq sat) := ⟨fun _ _ ↦ iff_of_eq rfl⟩

instance [Operator.Mem L] : Membership (ModelOfSatEq sat) (ModelOfSatEq sat) :=
  ⟨fun x y ↦ (@Operator.Mem.mem L _).val ![y, x]⟩

instance [Operator.Mem L] : Tarski.Structure.Mem L (ModelOfSatEq sat) := ⟨fun _ _ ↦ iff_of_eq rfl⟩

end ModelOfSatEq

end FirstOrder

end FFL

end
end

section
/-! unit: Foundation.FirstOrder.Tarski.Model (from Vendor/Foundation/FirstOrder/Tarski/Model.lean) -/
section
set_option autoImplicit true

namespace FFL

namespace FirstOrder

universe u u₁ u₂ v v'

namespace Tarski.Structure

structure Model (L : Language) (M : Type*) where
  intro : M

namespace Model

variable [Tarski.Structure L M]

def equiv (L : Language) (M : Type*) : M ≃ Model L M where
  toFun := fun x => ⟨x⟩
  invFun := Model.intro
  left_inv := by intro x; simp
  right_inv := by rintro ⟨x⟩; simp

instance : Tarski.Structure L (Model L M) := Tarski.Structure.ofEquiv (equiv L M)

instance [h : Nonempty M] : Nonempty (Model L M) := by
  rcases h with ⟨x⟩; exact ⟨equiv L M x⟩

instance elementaryEquiv (L : Language) (M : Type*) [Nonempty M] [Tarski.Structure L M] :
    M ≡ₑ[L] Model L M :=
  ElementaryEquiv.ofEquiv _

section

open Semiterm Semiformula

instance [Operator.Zero L] : Zero (Model L M) := ⟨(@Operator.Zero.zero L _).val ![]⟩

instance [Operator.Zero L] : Tarski.Structure.Zero L (Model L M) := ⟨rfl⟩

instance [Operator.One L] : One (Model L M) := ⟨(@Operator.One.one L _).val ![]⟩

instance [Operator.One L] : Tarski.Structure.One L (Model L M) := ⟨rfl⟩

instance [Operator.Add L] : Add (Model L M) :=
  ⟨fun x y => (@Operator.Add.add L _).val ![x, y]⟩

instance [Operator.Add L] : Tarski.Structure.Add L (Model L M) := ⟨fun _ _ => rfl⟩

instance [Operator.Mul L] : Mul (Model L M) :=
  ⟨fun x y => (@Operator.Mul.mul L _).val ![x, y]⟩

instance [Operator.Mul L] : Tarski.Structure.Mul L (Model L M) := ⟨fun _ _ => rfl⟩

instance [Operator.Exp L] : Exp (Model L M) :=
  ⟨fun x => (@Operator.Exp.exp L _).val ![x]⟩

instance [Operator.Exp L] : Tarski.Structure.Exp L (Model L M) := ⟨fun _ => rfl⟩

instance [Operator.Eq L] [Tarski.Structure.Eq L M] : Tarski.Structure.Eq L (Model L M) :=
  ⟨fun x y => by simp [operator_val_ofEquiv_iff]⟩

instance [Operator.LT L] : LT (Model L M) :=
  ⟨fun x y => (@Operator.LT.lt L _).val ![x, y]⟩

instance [Operator.LT L] : Tarski.Structure.LT L (Model L M) := ⟨fun _ _ => iff_of_eq rfl⟩

instance [Operator.Mem L] : Membership (Model L M) (Model L M) :=
  ⟨fun x y => (@Operator.Mem.mem L _).val ![y, x]⟩

instance [Operator.Mem L] : Tarski.Structure.Mem L (Model L M) := ⟨fun _ _ => iff_of_eq rfl⟩

end

end Model

section ofFunc

variable (F : ℕ → Type*) {M : Type*} (fF : {k : ℕ} → (f : F k) → (Fin k → M) → M)

abbrev ofFunc : Tarski.Structure (Language.ofFunc F) M where
  func := fun _ f v => fF f v
  rel  := fun _ r _ => r.elim

lemma func_ofFunc {k} (f : F k) (v : Fin k → M) : (ofFunc F fF).func f v = fF f v := rfl

end ofFunc

section add

variable (L₁ : Language.{u₁}) (L₂ : Language.{u₂}) (M : Type*) [str₁ : Tarski.Structure L₁ M]
    [str₂ : Tarski.Structure L₂ M]

instance add : Tarski.Structure (L₁.add L₂) M where
  func := fun _ f v =>
    match f with
    | Sum.inl f => func f v
    | Sum.inr f => func f v
  rel := fun _ r v =>
    match r with
    | Sum.inl r => rel r v
    | Sum.inr r => rel r v

variable {L₁ L₂ M}

@[simp] lemma func_sigma_inl {k} (f : L₁.Func k) (v : Fin k → M) :
    (add L₁ L₂ M).func (Sum.inl f) v = func f v := rfl

@[simp] lemma func_sigma_inr {k} (f : L₂.Func k) (v : Fin k → M) :
    (add L₁ L₂ M).func (Sum.inr f) v = func f v := rfl

@[simp] lemma rel_sigma_inl {k} (r : L₁.Rel k) (v : Fin k → M) :
    (add L₁ L₂ M).rel (Sum.inl r) v ↔ rel r v := iff_of_eq rfl

@[simp] lemma rel_sigma_inr {k} (r : L₂.Rel k) (v : Fin k → M) :
    (add L₁ L₂ M).rel (Sum.inr r) v ↔ rel r v := iff_of_eq rfl

lemma lMap_add₁ : (add L₁ L₂ M).lMap (Language.Hom.add₁ L₁ L₂) = str₁ := rfl

lemma lMap_add₂ : (add L₁ L₂ M).lMap (Language.Hom.add₂ L₁ L₂) = str₂ := rfl

@[simp] lemma val_lMap_add₁ {n} (t : Semiterm L₁ μ n) (e : Fin n → M) (f : μ → M) :
    Semiterm.val (s := add L₁ L₂ M) e f (t.lMap (Language.Hom.add₁ L₁ L₂)) =
        t.val (s := str₁) e f := by
  rw [Semiterm.val_lMap, lMap_add₁]

@[simp] lemma val_lMap_add₂ {n} (t : Semiterm L₂ μ n) (e : Fin n → M) (f : μ → M) :
    Semiterm.val (s := add L₁ L₂ M) e f (t.lMap (Language.Hom.add₂ L₁ L₂)) =
        t.val (s := str₂) e f := by
  rw [Semiterm.val_lMap, lMap_add₂]

@[simp] lemma eval_lMap_add₁ {n} (φ : Semiformula L₁ μ n) (e : Fin n → M) (f : μ → M) :
    (Semiformula.lMap (Language.Hom.add₁ L₁ L₂) φ).Eval (s := add L₁ L₂ M) e f
    ↔ φ.Eval (s := str₁) e f := by
  rw [Semiformula.eval_lMap, lMap_add₁]

@[simp] lemma eval_lMap_add₂ {n} (φ : Semiformula L₂ μ n) (e : Fin n → M) (f : μ → M) :
    (Semiformula.lMap (Language.Hom.add₂ L₁ L₂) φ).Eval (s := add L₁ L₂ M) e f
    ↔ φ.Eval (s := str₂) e f := by
  rw [Semiformula.eval_lMap, lMap_add₂]

end add

section sigma

variable (L : ι → Language) (M : Type*) [str : (i : ι) → Tarski.Structure (L i) M]

instance sigma : Tarski.Structure (Language.sigma L) M where
  func := fun _ ⟨_, f⟩ v ↦ func f v
  rel  := fun _ ⟨_, r⟩ v ↦ rel r v

@[simp] lemma func_sigma {k} (f : (L i).Func k) (v : Fin k → M) :
    (sigma L M).func ⟨i, f⟩ v = func f v := rfl

@[simp] lemma rel_sigma {k} (r : (L i).Rel k) (v : Fin k → M) :
    (sigma L M).rel ⟨i, r⟩ v ↔ rel r v := iff_of_eq rfl

lemma lMap_sigma : (sigma L M).lMap (Language.Hom.sigma L i) = str i := rfl

@[simp] lemma val_lMap_sigma {n} (t : Semiterm (L i) μ n) (e : Fin n → M) (f : μ → M) :
    Semiterm.val (s := sigma L M) e f (t.lMap (Language.Hom.sigma L i)) =
        t.val (s := str i) e f := by
  rw [Semiterm.val_lMap, lMap_sigma]

@[simp] lemma eval_lMap_sigma {n} (φ : Semiformula (L i) μ n) (e : Fin n → M) (f : μ → M) :
    (Semiformula.lMap (Language.Hom.sigma L i) φ).Eval (s := sigma L M) e f
    ↔ φ.Eval (s := str i) e f := by
  rw [Semiformula.eval_lMap, lMap_sigma]

end sigma

end Tarski.Structure

section ULift

variable {L : Language.{u}} {M : Type v} [Tarski.Structure L M]

instance : Tarski.Structure L (ULift.{v'} M) where
  func _ f v := ⟨Tarski.Structure.func f (ULift.down ∘ v)⟩
  rel _ r v := Tarski.Structure.rel r (ULift.down ∘ v)

@[simp] lemma Tarski.Structure.func_uLift {k} (f : L.Func k) (v : Fin k → ULift.{v'} M) :
    Tarski.Structure.func f v = ⟨Tarski.Structure.func f (ULift.down ∘ v)⟩ := rfl

@[simp] lemma Tarski.Structure.rel_uLift {k} (r : L.Rel k) (v : Fin k → ULift.{v'} M) :
    Tarski.Structure.rel r v = Tarski.Structure.rel r (ULift.down ∘ v) := rfl

lemma Semiterm.val_uLift {e : Fin n → ULift.{v'} M} {f : ξ → ULift.{v'} M} {t : Semiterm L ξ n} :
    Semiterm.val e f t = ⟨Semiterm.val (ULift.down ∘ e) (ULift.down ∘ f) t⟩ := by
  induction t <;> simp [*, Function.comp_def]

lemma Semiformula.eval_uLift {e : Fin n → ULift.{v'} M} {f : ξ → ULift.{v'} M}
    {φ : Semiformula L ξ n} :
    φ.Eval e f ↔ φ.Eval (ULift.down ∘ e) (ULift.down ∘ f) := by
  induction φ using Semiformula.rec' <;>
    simp [*, Semiterm.val_uLift, Matrix.comp_vecCons', Function.comp_def]

variable (L M)

lemma uLift_elementaryEquiv [Nonempty M] : ULift.{v'} M ≡ₑ[L] M := ⟨by
  intro σ; simp [models_iff, Semiformula.eval_uLift, Matrix.empty_eq, Empty.eq_elim]⟩

end ULift

end FirstOrder

end FFL

end
end

section
/-! unit: Foundation.Vorspiel.Order.Dense (from Vendor/Foundation/Vorspiel/Order/Dense.lean) -/


section

namespace Nat

lemma monotone_of_succ_monotone {r : ℕ → ℕ → Prop} (rfx : Std.Refl r) (tr : IsTrans ℕ r)
    (succ : ∀ n, r n (n + 1)) {n m : ℕ} : n ≤ m → r n m := by
  revert n m
  suffices ∀ n d, r n (n + d) by
    intro n m hnm
    have := this n (m - n)
    grind
  intro n d
  induction d
  case zero => simp [rfx.refl n]
  case succ d ih =>
    simpa using! tr.trans _ _ _ ih (succ (n + d))

end Nat

namespace DirectedOn

variable {α : Type*} {r : α → α → Prop}

private lemma vector_le {n : ℕ} (tr : IsTrans α r) {s : Set α} (hs : s.Nonempty)
    (h : DirectedOn r s) (v : Fin n → α) (hv : ∀ i, v i ∈ s) :
    ∃ z ∈ s, ∀ i, r (v i) z :=
  match n with
  | 0     => by
    rcases hs with ⟨x, hx⟩; exact ⟨x, hx, fun i ↦ IsEmpty.elim inferInstance i⟩
  | n + 1 => by
    have : ∃ z ∈ s, ∀ i : Fin n, r (v i.succ) z :=
      h.vector_le tr hs (n := n) (fun i ↦ v i.succ) fun i ↦ hv i.succ
    rcases this with ⟨x, hx, hr⟩
    have : ∃ z ∈ s, r x z ∧ r (v 0) z := h x hx (v 0) (hv 0)
    rcases this with ⟨z, hz, hrxz, hrz⟩
    refine ⟨z, hz, ?_⟩
    intro i
    cases i using Fin.cases
    case zero => assumption
    case succ i =>
      exact tr.trans _ _ _ (hr i) hrxz

lemma fintype_colimit {ι : Type*} [Finite ι] (tr : IsTrans α r)
    {s : Set α} (hs : s.Nonempty) (h : DirectedOn r s) (v : ι → α) (hv : ∀ i, v i ∈ s) :
    ∃ z ∈ s, ∀ i, r (v i) z := by
  have : Fintype ι := Fintype.ofFinite ι
  let f : Fin (Fintype.card ι) → α := fun x ↦ v ((Fintype.equivFin ι).symm x)
  rcases DirectedOn.vector_le tr hs h f (by intro; simp [f, hv]) with ⟨z, hzs, hz⟩
  exact ⟨z, hzs, fun i ↦ by simpa [f] using hz ((Fintype.equivFin ι) i)⟩

end DirectedOn

namespace Order

variable {α : Type*} [Preorder α]

/-! ### Compatibility and incompatibility -/

def IsCompatiblePair (a b : α) : Prop := ∃ c, c ≤ a ∧ c ≤ b


@[simp, refl] protected lemma IsCompatiblePair.refl (a : α) : IsCompatiblePair a a := ⟨a, by simp⟩

@[symm] protected lemma IsCompatiblePair.symm_iff {a b : α} : IsCompatiblePair a b ↔ IsCompatiblePair b a := by
  constructor
  · rintro ⟨c, hca, hcb⟩; exact ⟨c, hcb, hca⟩
  · rintro ⟨c, hcb, hca⟩; exact ⟨c, hca, hcb⟩

alias ⟨IsCompatiblePair.symm, _⟩ := IsCompatiblePair.symm_iff

@[grind <-] lemma IsCompatiblePair.of_le {a b : α} (h : a ≤ b) : IsCompatiblePair a b := ⟨a, by simp [h]⟩

def IsIncompatiblePair (a b : α) : Prop := ¬(IsCompatiblePair a b)


lemma isIncompatiblePair_iff {a b : α} : IsIncompatiblePair a b ↔ ∀ c ≤ a, ¬c ≤ b := by
  simp [IsIncompatiblePair, IsCompatiblePair]

@[simp] lemma IsIncompatiblePair.antirefl (a : α) : ¬(IsIncompatiblePair a a) := by simp [IsIncompatiblePair]

lemma IsIncompatiblePair.symm_iff {a b : α} : IsIncompatiblePair a b ↔ IsIncompatiblePair b a := by
  contrapose; simpa [IsIncompatiblePair] using IsCompatiblePair.symm_iff

alias ⟨IsIncompatiblePair.symm, _⟩ := IsIncompatiblePair.symm_iff

lemma IsIncompatiblePair.lower {a a' b b' : α} (h : IsIncompatiblePair a b) (ha'a : a' ≤ a) (hb'b : b' ≤ b) :
    IsIncompatiblePair a' b' := by
  rintro ⟨c, hca, hcb⟩
  exact h ⟨c, le_trans hca ha'a, le_trans hcb hb'b⟩

@[simp, grind =] lemma not_isCompatiblePair_iff_isIncompatiblePair {a b : α} :
    ¬(IsCompatiblePair a b) ↔ IsIncompatiblePair a b := by
  rfl

@[simp, grind =] lemma not_isIncompatiblePair_iff_isCompatiblePair {a b : α} :
    ¬(IsIncompatiblePair a b) ↔ IsCompatiblePair a b := by
  simp [IsIncompatiblePair, IsCompatiblePair]

/-! ### Density -/

def IsDense (s : Set α) : Prop := ∀ p, ∃ q ≤ p, q ∈ s

def IsDenseBelow (s : Set α) (a : α) : Prop := ∀ p ≤ a, ∃ q ≤ p, q ∈ s

variable (α)

@[ext] structure DenseSet where
  set : Set α
  is_dense : IsDense set

variable {α}

namespace DenseSet

instance : SetLike (DenseSet α) α where
  coe s := s.set
  coe_injective s t e := by ext; simp_all

noncomputable def choose (d : DenseSet α) (a : α) : α := (d.is_dense a).choose

@[simp] lemma choose_le (d : DenseSet α) (a : α) : d.choose a ≤ a := (d.is_dense a).choose_spec.1

@[simp] lemma choose_mem (d : DenseSet α) (a : α) : d.choose a ∈ d := (d.is_dense a).choose_spec.2

end DenseSet

namespace PFilter

def ofDescendingChain (s : ℕ → α) (hs : ∀ i j, i ≤ j → s i ≥ s j) : PFilter α :=
  IsPFilter.toPFilter <| Order.IsPFilter.of_def (F := {x | ∃ i, s i ≤ x})
    ⟨s 0, 0, by rfl⟩
    (by rintro x₁ ⟨i₁, h₁⟩ x₂ ⟨i₂, h₂⟩
        wlog hi : i₁ ≤ i₂
        · have z : i₂ ≤ i₁ := by exact Nat.le_of_not_ge hi
          rcases this s hs x₂ i₂ h₂ x₁ i₁ h₁ (Nat.le_of_not_ge hi) with ⟨z, hz⟩
          exact ⟨z, hz.1, hz.2.2, hz.2.1⟩
        exact ⟨s i₂, ⟨i₂, by rfl⟩, le_trans (hs i₁ i₂ hi) h₁, by simp [h₂]⟩)
    (by rintro x y hxy ⟨i, hix⟩
        exact ⟨i, le_trans hix hxy⟩)

@[simp] lemma mem_descendingChain_iff (s : ℕ → α) (hs : ∀ i j, i ≤ j → s i ≥ s j) (x : α) :
    x ∈ ofDescendingChain s hs ↔ ∃ i, s i ≤ x := by rfl

class IsGeneric (F : PFilter α) (𝓓 : Set (DenseSet α)) where
  isGeneric : ∀ d ∈ 𝓓, ∃ a ∈ F, a ∈ d

@[simp] instance IsGeneric.empty (F : PFilter α) : F.IsGeneric ∅ := ⟨by simp⟩

theorem exists_genericFilter_of_countable
    (𝓓 : Set (DenseSet α)) (ctb : Set.Countable 𝓓) (a : α) :
    ∃ G : PFilter α, G.IsGeneric 𝓓 ∧ a ∈ G := by
  by_cases emp : 𝓓.Nonempty
  case neg =>
    exact ⟨principal a, by simp [Set.not_nonempty_iff_eq_empty.mp emp], by simp⟩
  have : ∃ D : ℕ → 𝓓, Function.Surjective D := ctb.exists_surjective emp
  rcases this with ⟨D, hD⟩
  let s (n : ℕ) : α := n.rec a fun i ↦ (D i).val.choose
  have hs : ∀ i j, i ≤ j → s i ≥ s j := fun i j hij ↦
    Nat.monotone_of_succ_monotone (r := fun i j ↦ s i ≥ s j)
      ⟨fun _ ↦ le_refl _⟩
      ⟨fun _ _ _ ↦ ge_trans⟩
      (by simp [s]) hij
  refine ⟨ofDescendingChain s hs, ⟨?_⟩, ?_⟩
  · intro d hd
    rcases show ∃ i, D i = ⟨d, hd⟩ from hD ⟨d, hd⟩ with ⟨i, hi⟩
    refine ⟨s (i + 1), ?_, ?_⟩
    · simp only [mem_descendingChain_iff]
      exact ⟨i + 1, by rfl⟩
    · simp [s, hi]
  · suffices ∃ i, s i ≤ a by simpa
    refine ⟨0, by simp [s]⟩

end PFilter

end Order
end

section
/-! unit: Foundation.FirstOrder.LK.Completeness.CounterModel (from Vendor/Foundation/FirstOrder/LK/Completeness/CounterModel.lean) -/


/-! # Completeness theorem -/

section
set_option autoImplicit true

/-! ### Generic filters -/

namespace FFL.FirstOrder.LK.Derivation.Canonical

open scoped FFL.FirstOrder.Derivation.Canonical

open Order

variable {K : Language}

local notation "ℙ" => ConsistentSequent K

def decidablePoints (φ : Proposition K) : DenseSet ℙ where
  set := {p | p ⊩ᶜ φ ∨ p ⊩ᶜ ∼φ}
  is_dense := by
    classical
    intro p
    have : p ⊩ᶜ φ ⋎ ∼φ := IsWeaklyForced.complete.mpr Entailment.lem p
    have : ∀ q ≤ p, ∃ r ≤ q, r ⊩ᶜ φ ∨ r ⊩ᶜ ∼φ := by simpa using this
    simpa using this p (by rfl)

@[simp] lemma mem_decidablePoints_def (p : ℙ) (φ : Proposition K) :
    p ∈ decidablePoints φ ↔ p ⊩ᶜ φ ∨ p ⊩ᶜ ∼φ := by rfl

def henkinPoints (φ : Semiproposition K 1) : DenseSet ℙ where
  set := {p | ∀ q ≤ p, q ⊩ᶜ ∃¹ φ → ∃ t, q ⊩ᶜ (φ ⇜ ![t])}
  is_dense := by
    classical
    intro p
    suffices ∃ q ≤ p, ∀ q_1 ≤ q, (∀ q ≤ q_1, ∃ r ≤ q, ∃ t, r ⊩ᶜ (φ ⇜ ![t])) → ∃ t, q_1 ⊩ᶜ (φ ⇜ ![t]) by
      simpa only [IsWeaklyForced.exs, Set.mem_ofPred_eq]
    have : p ⊩ᶜ (∃¹ φ) ⋎ (∀¹ ∼φ) := IsWeaklyForced.complete.mpr Entailment.lem p
    have : ∀ q ≤ p, ∃ r ≤ q,
        (∀ q ≤ r, ∃ r ≤ q, ∃ t, r ⊩ᶜ (φ ⇜ ![t])) ∨ (∀ t, ∀ q ≤ r, ¬q ⊩ᶜ (φ ⇜ ![t])) := by simpa using this
    rcases this p (by rfl) with ⟨q, hqp, (h | h)⟩
    · rcases h q (by rfl) with ⟨r, hrq, t, ht⟩
      refine ⟨r, le_trans hrq hqp, fun s hsr _ ↦ ⟨t, IsWeaklyForced.monotone hsr ht⟩⟩
    · refine ⟨q, hqp, ?_⟩
      intro r hrq hA
      rcases hA r (by rfl) with ⟨s, hsr, u, hu⟩
      have : ¬s ⊩ᶜ (φ ⇜ ![u]) := h u s (le_trans hsr hrq)
      contradiction

@[simp] lemma mem_henkinPoints_def (p : ℙ) (φ : Semiproposition K 1) :
    p ∈ henkinPoints φ ↔ ∀ q ≤ p, q ⊩ᶜ ∃¹ φ → ∃ t, q ⊩ᶜ (φ ⇜ ![t]) := by rfl

abbrev denseSets : Set (DenseSet ℙ) := Set.range decidablePoints ∪ Set.range henkinPoints

variable [K.Encodable]

theorem exists_genericFilter (p : ℙ) :
    ∃ G : PFilter ℙ, G.IsGeneric denseSets ∧ p ∈ G :=
  PFilter.exists_genericFilter_of_countable denseSets
    (Set.countable_union.mpr
      ⟨Set.countable_range decidablePoints, Set.countable_range henkinPoints⟩) p

noncomputable def genericFilter (p : ℙ) : PFilter ℙ := Classical.choose (exists_genericFilter p)

instance genericFilter_isGeneric (p : ℙ) : (genericFilter p).IsGeneric denseSets :=
  Classical.choose_spec (exists_genericFilter p) |>.1

@[simp] lemma mem_genericFilter (p : ℙ) : p ∈ genericFilter p :=
  Classical.choose_spec (exists_genericFilter p) |>.2

def GenericForces (p : ℙ) (φ : Proposition K) : Prop := ∃ q ∈ genericFilter p, q ⊩ᶜ φ

local infix: 60 " ⊫ " => GenericForces

lemma GenericForces.em (p : ℙ) (φ : Proposition K) : p ⊫ φ ∨ p ⊫ ∼φ := by
  have : ∃ q ∈ genericFilter p, q ∈ decidablePoints φ :=
    (genericFilter_isGeneric p).isGeneric (decidablePoints φ) (by simp)
  rcases this with ⟨q, hqG, hq⟩
  have : q ⊩ᶜ φ ∨ q ⊩ᶜ ∼φ := by simpa using hq
  rcases this with (em | em)
  · left; refine ⟨q, hqG, em⟩
  · right; refine ⟨q, hqG, em⟩

@[simp] lemma GenericForces.neg {p : ℙ} {φ : Proposition K} : p ⊫ ∼φ ↔ ¬p ⊫ φ := by
  suffices p ⊫ ∼φ → p ⊫ φ → False by
    have := GenericForces.em p φ
    grind
  rintro ⟨q₀, hG₀, h₀⟩
  rintro ⟨q₁, hG₁, h₁⟩
  rcases (genericFilter p).directed _ hG₀ _ hG₁ with ⟨r, hG, hr₀, hr₁⟩
  have : r ⊩ᶜ φ := h₁.monotone hr₁
  have : ¬r ⊩ᶜ φ := IsWeaklyForced.not.mp h₀ r (by assumption)
  contradiction

@[simp] lemma GenericForces.verum (p : ℙ) : p ⊫ ⊤ :=
  ⟨p, by simp⟩

@[simp] lemma GenericForces.not_falsum (p : ℙ) : ¬p ⊫ ⊥ := by
  rintro ⟨q, hq⟩; simp_all

@[simp] lemma GenericForces.nrel {p : ℙ} : p ⊫ .nrel R v ↔ ¬p ⊫ .rel R v := calc
  p ⊫ .nrel R v ↔ p ⊫ ∼(.rel R v) := by simp
  _         ↔ ¬p ⊫ .rel R v := by rw [GenericForces.neg]

lemma GenericForces.henkin {p : ℙ} {φ : Semiproposition K 1} : p ⊫ ∃¹ φ → ∃ t, p ⊫ (φ ⇜ ![t]) := by
  have : ∃ q ∈ genericFilter p, ∀ r ≤ q, r ⊩ᶜ ∃¹ φ → ∃ t, r ⊩ᶜ (φ ⇜ ![t]) :=
    (genericFilter_isGeneric p).isGeneric (henkinPoints φ) (by simp)
  rcases this with ⟨q, hqG, H⟩
  rintro ⟨r, hrG, hr⟩
  rcases (genericFilter p).directed _ hqG _ hrG with ⟨z, hGz, hzq, hzr⟩
  have : ∃ t, z ⊩ᶜ (φ ⇜ ![t]) := H z hzq (hr.monotone hzr)
  rcases this with ⟨t, hzt⟩
  refine ⟨t, ⟨z, hGz, hzt⟩⟩

@[simp] lemma GenericForces.exs {p : ℙ} : p ⊫ ∃¹ φ ↔ ∃ t, p ⊫ (φ ⇜ ![t]) := by
  constructor
  · exact GenericForces.henkin
  · rintro ⟨t, q, hqG, h⟩
    refine ⟨q, hqG, ?_⟩
    suffices ∀ r ≤ q, ∃ s ≤ r, ∃ t, s ⊩ᶜ (φ ⇜ ![t]) by simpa
    intro r hrq
    refine ⟨r, by simp, t, h.monotone hrq⟩

@[simp] lemma GenericForces.fal {p : ℙ} : p ⊫ ∀¹ φ ↔ ∀ t, p ⊫ (φ ⇜ ![t]) := calc
  p ⊫ ∀¹ φ ↔ p ⊫ ∼(∃¹ ∼φ) := by simp
  _         ↔ ¬p ⊫ ∃¹ ∼φ := by rw [GenericForces.neg]
  _         ↔ ∀ t, p ⊫ (φ ⇜ ![t]) := by simp [GenericForces.exs]

@[simp] lemma GenericForces.and {p : ℙ} {φ ψ : Proposition K} : p ⊫ φ ⋏ ψ ↔ p ⊫ φ ∧ p ⊫ ψ := by
  constructor
  · rintro ⟨q, hqG, hq⟩
    have : q ⊩ᶜ φ ∧ q ⊩ᶜ ψ := by simpa using hq
    rcases this with ⟨hφ, hψ⟩
    exact ⟨⟨q, hqG, hφ⟩, ⟨q, hqG, hψ⟩⟩
  · rintro ⟨⟨q₁, hG₁, h₁⟩, ⟨q₂, hG₂, h₂⟩⟩
    rcases (genericFilter p).directed _ hG₁ _ hG₂ with ⟨r, hGr, hr₁, hr₂⟩
    refine ⟨r, hGr, ?_⟩
    have : r ⊩ᶜ φ := h₁.monotone hr₁
    have : r ⊩ᶜ ψ := h₂.monotone hr₂
    simp_all

@[simp] lemma GenericForces.or {p : ℙ} {φ ψ : Proposition K} : p ⊫ φ ⋎ ψ ↔ p ⊫ φ ∨ p ⊫ ψ := calc
  p ⊫ φ ⋎ ψ ↔ p ⊫ ∼(∼φ ⋏ ∼ψ) := by simp
  _         ↔ ¬p ⊫ ∼φ ⋏ ∼ψ := by rw [GenericForces.neg]
  _         ↔ p ⊫ φ ∨ p ⊫ ψ := by simp; tauto

abbrev termModelOf (p : ℙ) : Tarski.Structure K (Term K ℕ) where
  func _ f v := .func f v
  rel _ R v := p ⊫ .rel R v

@[simp] lemma termModel_func_def (f : K.Func k) (v : Fin k → (Term K ℕ)) :
    (termModelOf p).func f v = Semiterm.func f v := rfl

@[simp] lemma termModel_rel_def (R : K.Rel k) (v) :
    (termModelOf p).rel R v ↔ p ⊫ .rel R v := by rfl

@[simp] lemma termModel_val_eq (t : Semiterm K ξ n) (fv : ξ → (Term K ℕ))
    (bv : Fin n → (Term K ℕ)) :
    t.val (s := termModelOf p) bv fv = Rew.bind bv fv t := by
  induction t <;> simp [*, Function.comp_def]

lemma forcing_lemma (φ : Semiformula K ξ n) {fv : ξ → (Term K ℕ)} {bv : Fin n → (Term K ℕ)} :
    φ.Eval (s := termModelOf p) bv fv ↔ p ⊫ Rew.bind bv fv ▹ φ :=
  have e (t : Term K ℕ) (φ : Semiformula K ξ (n + 1)) :
      (((Rew.bind bv fv).q ▹ φ) ⇜ ![t]) = Rew.bind (t :> bv) fv ▹ φ := by
    unfold Rewriting.subst; rw [←TransitiveRewriting.comp_app]
    congr; ext x
    · cases x using Fin.cases <;> simp [Rew.comp_app]
    · simp [Rew.comp_app]
  match φ with
  | .rel R v | .nrel R v => by simp [Function.comp_def]
  | ⊤ | ⊥ => by simp
  | φ ⋏ ψ | φ ⋎ ψ => by simp [forcing_lemma φ, forcing_lemma ψ]
  | ∀¹ φ | ∃¹ φ => by simp [e, forcing_lemma φ]

lemma refl (φ : Proposition K) (h : 𝐋𝐊¹ ⊬ ∼φ) :
    φ.Evalf (s := termModelOf (ConsistentSequent.ofUnprovable φ h)) (&·) :=
  (forcing_lemma φ).mpr
    ⟨ConsistentSequent.ofUnprovable φ h, by simp, by simpa using IsWeaklyForced.refl φ h⟩

end LK.Derivation.Canonical

/-! ### Completeness theorem -/

namespace LK

open LK.Derivation.Canonical

variable {L : Language}

lemma satisfiable_of_irrefutable (σ : Sentence L) (h : 𝐋𝐊¹ ⊬ ∼(σ : Proposition L)) :
    Satisfiable {σ} := by
  classical
  let K := σ.sublanguage
  let π : Sentence K := σ.toSubLanguageSelf
  have : 𝐋𝐊¹ ⊬ ∼(π : Proposition K) := fun h ↦ by
    have : 𝐋𝐊¹ ⊢ ∼(σ : Proposition L) := by
      simpa [Semiformula.lMap_emb, π] using LK.Proof.lMap L.unsub h
    contradiction
  have : Satisfiable {π} :=
    ⟨⟨_, inferInstance, termModelOf (ConsistentSequent.ofUnprovable π (by simpa using this))⟩, by
      simpa [models_iff] using refl (π : Proposition K) (by simpa using this)⟩
  simpa [Theory.lMap, π] using satisfiable_lMap L.unsub this

end LK

namespace Theory

open FFL.Entailment

variable {L : Language.{u}} {T : Theory L}

/-- Completeness theorem (I) -/
theorem small_satisfiable_of_consistent :
    Consistent T → Satisfiable T := fun consistent ↦ compact.mpr fun u hu ↦ by
  let σ := ⋀u.toList
  have : T ⊢ σ := Conj₂_intro fun φ hφ ↦ by_axm <| hu (by simpa using hφ)
  have : 𝐋𝐊¹ ⊬ ∼(σ : Proposition L) := fun h ↦
    have : T ⊢ ∼σ := Theory.Proof.of_LK_provable (φ := ∼σ) (by simpa using h)
    have : T ⊢ ⊥ := neg_mdp this (by assumption)
    consistent_iff_unprovable_bot.mp consistent this
  have : Satisfiable {σ} := LK.satisfiable_of_irrefutable σ this
  simpa [σ] using this

lemma satisfiable_iff_consistent :
    Semantics.Satisfiable (Tarski.Struc.{max u w} L) T ↔ Consistent T := by
  constructor
  · exact consistent_of_satisfiable
  · intro h
    let ⟨M, _, _, h⟩ := satisfiable_iff.mp (small_satisfiable_of_consistent h)
    exact satisfiable_iff.mpr
      ⟨ULift.{w} M, inferInstance, inferInstance, ((uLift_elementaryEquiv L M).modelsTheory).mpr h⟩

/-- Completeness theorem (II) -/
theorem Proof.complete :
    T ⊨[Tarski.Struc.{max u w} L] φ → T ⊢ φ := by
  classical
  contrapose!
  intro h
  have : Consistent (insert (∼φ) T) := unprovable_iff_consistent_adjoin.mp h
  have : Semantics.Satisfiable (Tarski.Struc.{max u w} L) (insert (∼φ) T) :=
    satisfiable_iff_consistent.mpr this
  rcases this with ⟨⟨M, i, s⟩, hM⟩
  have : ¬M↓[L] ⊧ φ ∧ M↓[L] ⊧* T := by simpa using hM
  simpa [consequence_iff] using ⟨M, i.some, s, this.2, this.1⟩

theorem Proof.small_complete : T ⊨ φ → T ⊢ φ := Proof.complete

theorem Proof.complete_iff : T ⊨ φ ↔ T ⊢ φ := ⟨fun h ↦ Proof.complete h, Proof.sound⟩

instance Proof.isComplete (T : Theory L) :
    Complete T (Semantics.models (Tarski.Struc.{max u w} L) T) := ⟨Proof.complete⟩

lemma satisfiable_iff_satisfiable :
    Semantics.Satisfiable (Tarski.Struc.{max u w} L) T ↔ Satisfiable T := by
  simp [satisfiable_iff_consistent.{u, w}, satisfiable_iff_consistent.{u, u}]

lemma consequence_iff_consequence : T ⊨[Tarski.Struc.{max u w} L] φ ↔ T ⊨ φ := by
  simp [consequence_iff_unsatisfiable, satisfiable_iff_satisfiable.{u, w}]

end Theory

/-! ### Corollaries -/

namespace ModelsTheory

variable {L : Language.{u}} (M : Type w) [Nonempty M] [Tarski.Structure L M] (T U V : Theory L)

lemma of_provably_subtheory [le : T ⪯ U] (h : M↓[L] ⊧* U) : M↓[L] ⊧* T := ⟨fun φ hφ ↦
  have : U ⊢ φ := le.pbl (Entailment.by_axm hφ)
  consequence_iff'.{u, w}.mp (Theory.Proof.sound this) M⟩

lemma of_add_left [M↓[L] ⊧* T ∪ U] : M↓[L] ⊧* T :=
  models_of_ss inferInstance (show T ⊆ T ∪ U from by simp)

lemma of_add_right [M↓[L] ⊧* T ∪ U] : M↓[L] ⊧* U :=
  models_of_ss inferInstance (show U ⊆ T ∪ U from by simp)

end ModelsTheory

variable {L : Language.{u}} [L.Eq] {T : Theory L} [𝗘𝗤 L ⪯ T]

lemma Theory.Proof.complete_on_eq_models
    (φ : Sentence L)
    (H : ∀ (M : Type (max u v))
      [Nonempty M]
      [Tarski.Structure L M] [Tarski.Structure.Eq L M]
      [M↓[L] ⊧* T],
      M↓[L] ⊧ φ) :
    T ⊢ φ :=
  have : T ⊨ φ := Theory.consequence_iff_consequence.mp <| consequence_iff_eq.mpr fun M _ _ _ hT ↦
    letI : (Tarski.Structure.Model L M)↓[L] ⊧* T :=
      Tarski.Structure.ElementaryEquiv.modelsTheory.mp hT
    Tarski.Structure.ElementaryEquiv.models.mpr (H (Tarski.Structure.Model L M))
  Theory.Proof.complete this

end FFL.FirstOrder
end

section
/-! unit: Foundation.FirstOrder.LK.Completeness (from Vendor/Foundation/FirstOrder/LK/Completeness.lean) -/

end

section
/-! unit: Foundation.FirstOrder.Arithmetic.LE (from Vendor/Foundation/FirstOrder/Arithmetic/LE.lean) -/


section
namespace FFL

namespace FirstOrder

universe u w

variable {L : Language.{u}} [Semiformula.Operator.Eq L] [Semiformula.Operator.LT L]

open Semiformula

def LT.le : Operator L 2 := Semiformula.Operator.Eq.eq.or Semiformula.Operator.LT.lt

lemma le_eq {μ : Type*} {n : ℕ} (t₁ t₂ : Semiterm L μ n) :
    LT.le.operator ![t₁, t₂] = (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(t₁), (t₂)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(t₁), (t₂)])) := by
  simp [Operator.operator, Operator.or, LT.le, ←TransitiveRewriting.comp_app]

namespace Order
variable {T : Theory L} [𝗘𝗤 L ⪯ T]

omit [𝗘𝗤 L ⪯ T] in
theorem leIffEqOrLt : T ⊢ (∀¹ (∀¹ ((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 1), (Semiterm.bvar 0)]) 🡘 (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.bvar 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 1), (Semiterm.bvar 0)]))))) :=
  Theory.Proof.small_complete
    <| consequence_iff.mpr fun _ ↦ by simp [models_iff, Semiformula.Operator.LE.def_of_Eq_of_LT]

lemma complete (φ : Sentence L)
  (H : ∀ (M : Type (max u w))
      [Nonempty M] [LT M]
      [Tarski.Structure L M] [Tarski.Structure.Eq L M] [Tarski.Structure.LT L M]
      [M↓[L] ⊧* T],
      M↓[L] ⊧ φ) :
    T ⊢ φ := Theory.Proof.complete <| consequence_iff_eq.mpr fun M _ _ _ hT ↦
  letI : (Tarski.Structure.Model L M)↓[L] ⊧* T :=
    Tarski.Structure.ElementaryEquiv.modelsTheory.mp hT
  Tarski.Structure.ElementaryEquiv.models.mpr (H (Tarski.Structure.Model L M))

end Order

end FirstOrder

end FFL
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Basic.Misc (from Vendor/Foundation/FirstOrder/Arithmetic/Basic/Misc.lean) -/


section
/-! # Preperations for arithmetic

- *NOTE*:
  To avoid the duplicate definitions of `Tarski.Structure ℒₒᵣ` for models,
  we basically use `ORingStructure`, and generated `standardStructure` instead of
  `Tarski.Structure ℒₒᵣ` itself.
-/

namespace FFL

class ORingStructure (α : Type*) extends Zero α, One α, Add α, Mul α, LT α

instance {α : Type*} [Zero α] [One α] [Add α] [Mul α] [LT α] : ORingStructure α where

namespace ORingStructure

variable {α : Type*} [ORingStructure α]

def numeral : ℕ → α
  |     0 => 0
  |     1 => 1
  | n + 2 => numeral (n + 1) + 1

@[simp] lemma zero_eq_zero : (numeral 0 : α) = 0 := rfl

@[simp] lemma one_eq_one : (numeral 1 : α) = 1 := rfl

end ORingStructure

@[simp] lemma Nat.numeral_eq : (n : ℕ) → ORingStructure.numeral n = n
  |     0 => rfl
  |     1 => rfl
  | n + 2 => by simp [ORingStructure.numeral, Nat.numeral_eq (n + 1)]

namespace FirstOrder

abbrev ArithmeticTheory := Theory ℒₒᵣ

abbrev ArithmeticSemiterm (ξ : Type*) (n : ℕ) := Semiterm ℒₒᵣ ξ n

abbrev ArithmeticTerm (ξ : Type*) := Term ℒₒᵣ ξ

abbrev ArithmeticSemiformula (ξ : Type*) (n : ℕ) := Semiformula ℒₒᵣ ξ n

abbrev ArithmeticFormula (ξ : Type*) := Formula ℒₒᵣ ξ

abbrev ArithmeticSemisentence (n : ℕ) := Semisentence ℒₒᵣ n

abbrev ArithmeticSentence := Sentence ℒₒᵣ

abbrev ArithmeticSemiproposition (n : ℕ) := Semiproposition ℒₒᵣ n

abbrev ArithmeticProposition := Proposition ℒₒᵣ

section ToString

variable {L : Language} [L.ORing]

variable {ξ : Type*} {n : ℕ} [ToString ξ]

def Semiterm.toStringORing : ArithmeticSemiterm ξ n → String
  |                        #x => "x_{" ++ toString (n - 1 - (x : ℕ)) ++ "}"
  |                        &x => "a_{" ++ toString x ++ "}"
  | func Language.Zero.zero _ => "0"
  |   func Language.One.one _ => "1"
  |   func Language.Add.add v =>
    "(" ++ toStringORing (v 0) ++ " + " ++ toStringORing (v 1) ++ ")"
  |   func Language.Mul.mul v =>
    "(" ++ toStringORing (v 0) ++ " \\cdot " ++ toStringORing (v 1) ++ ")"

instance : Repr (ArithmeticSemiterm ξ n) := ⟨fun t _ ↦ t.toStringORing⟩

instance : ToString (ArithmeticSemiterm ξ n) := ⟨Semiterm.toStringORing⟩

def Semiformula.toStringORing : ∀ {n}, ArithmeticSemiformula ξ n → String
  | _,                             ⊤ => "\\top"
  | _,                             ⊥ => "\\bot"
  | _,          rel Language.Eq.eq v => (v 0).toStringORing ++ " = " ++ (v 1).toStringORing
  | _,          rel Language.LT.lt v => (v 0).toStringORing ++ " < " ++ (v 1).toStringORing
  | _,         nrel Language.Eq.eq v => (v 0).toStringORing ++ " \\not = " ++ (v 1).toStringORing
  | _,         nrel Language.LT.lt v => (v 0).toStringORing ++ " \\not < " ++ (v 1).toStringORing
  | _,                         φ ⋏ ψ =>
    "[" ++ φ.toStringORing ++ "]" ++ " \\land " ++ "[" ++ ψ.toStringORing ++ "]"
  | _,                         φ ⋎ ψ =>
    "[" ++ φ.toStringORing ++ "]" ++ " \\lor "  ++ "[" ++ ψ.toStringORing ++ "]"
  | n, ∀¹ (rel Language.LT.lt v 🡒 φ) =>
    "(\\forall x_{" ++ toString n ++ "} < " ++ (v 1).toStringORing ++ ") " ++
      "[" ++ φ.toStringORing ++ "]"
  | n, ∃¹ (rel Language.LT.lt v ⋏ φ) =>
    "(\\exists x_{" ++ toString n ++ "} < " ++ (v 1).toStringORing ++ ") " ++
      "[" ++ φ.toStringORing ++ "]"
  | n,                          ∀¹ φ =>
    "(\\forall x_{" ++ toString n ++ "}) " ++ "[" ++ φ.toStringORing ++ "]"
  | n,                          ∃¹ φ =>
    "(\\exists x_{" ++ toString n ++ "}) " ++ "[" ++ φ.toStringORing ++ "]"

instance : Repr (ArithmeticSemiformula ξ n) := ⟨fun φ _ ↦ φ.toStringORing⟩

instance : ToString (ArithmeticSemiformula ξ n) := ⟨Semiformula.toStringORing⟩

end ToString

namespace Arithmetic

open Encodable Semiterm.Operator.GödelNumber

variable {α} [Encodable α]

instance : Semiterm.Operator.GödelNumber ℒₒᵣ α :=
  Semiterm.Operator.GödelNumber.ofEncodable

lemma gödelNumber_def (a : α) :
  gödelNumber a = Semiterm.Operator.encode ℒₒᵣ a := rfl

lemma gödelNumber'_def {ξ : Type*} {n : ℕ} (a : α) :
  (⌜a⌝ : ArithmeticSemiterm ξ n) = Semiterm.Operator.encode ℒₒᵣ a := rfl

lemma gödelNumber'_eq_coe_encode {ξ : Type*} {n : ℕ} (a : α) :
  (⌜a⌝ : ArithmeticSemiterm ξ n) = ↑(Encodable.encode a) := rfl

@[simp] lemma encode_encode_eq (a : α) :
    (gödelNumber (encode a) : Semiterm.Const ℒₒᵣ) = gödelNumber a := by
  simp [Semiterm.Operator.encode, gödelNumber_def]

@[simp] lemma rew_gödelNumber' {ξ₁ : Type*} {n₁ : ℕ} {ξ₂ : Type*} {n₂ : ℕ}
    (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂) (a : α) :
    ω ⌜a⌝ = ⌜a⌝ := by
  simp [gödelNumber'_def]

end Arithmetic

/-! ### Semantics of arithmetic  -/

class Tarski.Structure.ORing (L : Language) [L.ORing] (M : Type*) [ORingStructure M]
    [Tarski.Structure L M] extends
  Tarski.Structure.Zero L M, Tarski.Structure.One L M, Tarski.Structure.Add L M,
  Tarski.Structure.Mul L M, Tarski.Structure.Eq L M, Tarski.Structure.LT L M

attribute [instance] Tarski.Structure.ORing.mk

namespace Tarski.Structure

open Semiterm Semiformula

variable {L : Language} [Operator.Zero L] [Operator.One L] [Operator.Add L] {M : Type*}
  [ORingStructure M] [Tarski.Structure L M] [Tarski.Structure.Zero L M]
  [Tarski.Structure.One L M] [Tarski.Structure.Add L M]

@[simp] lemma numeral_eq_numeral :
    (z : ℕ) → (Semiterm.Operator.numeral L z).val ![] = (ORingStructure.numeral z : M)
  | 0     => by simp [ORingStructure.numeral, Semiterm.Operator.numeral_zero]
  | 1     => by simp [ORingStructure.numeral, Semiterm.Operator.numeral_one]
  | z + 2 => by simp [ORingStructure.numeral, Semiterm.Operator.numeral_add_two,
                  Semiterm.Operator.val_comp, Matrix.fun_eq_vec_two, numeral_eq_numeral (z + 1)]

end Tarski.Structure

namespace Semiformula

variable {L : Language} [L.LT] [L.Zero] [L.One] [L.Add] {ξ : Type*} {n : ℕ}

def ballLTSucc (t : Semiterm L ξ n) (φ : Semiformula L ξ (n + 1)) : Semiformula L ξ n :=
  φ.ballLT (Semiterm.Operator.Add.add.operator ![(t), (Semiterm.numeral 1)])

def bexsLTSucc (t : Semiterm L ξ n) (φ : Semiformula L ξ (n + 1)) : Semiformula L ξ n :=
  φ.bexsLT (Semiterm.Operator.Add.add.operator ![(t), (Semiterm.numeral 1)])

variable {M : Type*} {s : Tarski.Structure L M} [LT M] [One M] [Add M] [Tarski.Structure.LT L M]
  [Tarski.Structure.One L M] [Tarski.Structure.Add L M]

lemma eval_ballLTSucc {φ : Semiformula L ξ (n + 1)} {t : Semiterm L ξ n} {fv bv} :
    (φ.ballLTSucc t).Eval (M := M) fv bv ↔
      ∀ x < t.val (M := M) fv bv + 1, φ.Eval (M := M) (x :> fv) bv := by
  simp [ballLTSucc, Semiterm.Operator.numeral]

lemma eval_bexsLTSucc {φ : Semiformula L ξ (n + 1)} {t : Semiterm L ξ n} {fv bv} :
    (φ.bexsLTSucc t).Eval (M := M) fv bv ↔
      ∃ x < t.val (M := M) fv bv + 1, φ.Eval (M := M) (x :> fv) bv := by
  simp [bexsLTSucc, Semiterm.Operator.numeral]

end Semiformula

namespace BinderNotation


end BinderNotation

end FirstOrder

end FFL
end

section
/-! unit: Foundation.FirstOrder.Syntax.Classical.Padding (from Vendor/Foundation/FirstOrder/Syntax/Classical/Padding.lean) -/

/-!
# Padding

Padding, as in Craig's interpolation theorem.
-/

section

namespace FFL.FirstOrder

variable {L : Language} {ξ : Type*} {n : ℕ}

namespace Semiformula

variable {k m : ℕ}

def padding (φ : Semiformula L ξ n) (k : ℕ) := φ ⋏ (List.replicate k ⊤).conj

def getPaddingAux : Semiformula L ξ n → Option ℕ
  |     ⊤ => some 0
  | ⊤ ⋏ φ => φ.getPaddingAux.map fun x ↦ x + 1
  |     _ => none

def getPadding : Semiformula L ξ n → Option ℕ
  | _ ⋏ φ => φ.getPaddingAux
  |     _ => none

def getPaddingFormula : Semiformula L ξ n → Option (Semiformula L ξ n)
  | φ ⋏ _ => some φ
  |     _ => none

@[simp] lemma getPadding_padding (φ : Semiformula L ξ n) : (φ.padding k).getPadding = some k := by
  suffices (List.replicate k (⊤ : Semiformula L ξ n)).conj.getPaddingAux = some k by
    simpa [getPadding, padding]
  induction k <;> simp [List.replicate_succ, getPaddingAux, *]

@[simp] lemma getPaddingFormula_padding (φ : Semiformula L ξ n) :
    (φ.padding k).getPaddingFormula = some φ := by
  simp [padding, getPaddingFormula]

@[simp] lemma padding_injective_iff {φ ψ : Semiformula L ξ n} :
    φ.padding k = ψ.padding m ↔ φ = ψ ∧ k = m :=
  ⟨fun h ↦ ⟨by simpa using congr_arg getPaddingFormula h, by simpa using congr_arg getPadding h⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩

@[simp] lemma rew_padding {ξ' : Type*} {n' : ℕ} (ω : Rew L ξ n ξ' n') (φ : Semiformula L ξ n) :
    ω ▹ φ.padding k = (ω ▹ φ).padding k := by
  simp [padding]
  induction k <;> simp [List.replicate_succ, *]

end Semiformula

open Entailment

@[simp] theorem Entailment.padding_iff [L.DecidableEq] {S : Type*}
    [Entailment S (Formula L ξ)] {𝓢 : S} [Entailment.Minimal 𝓢] (φ k) :
    𝓢 ⊢ φ.padding k 🡘 φ := by
  classical
  apply E_intro
  · apply and₁
  · apply right_K_intro
    · apply C_id
    · apply dhyp
      apply Conj_intro
      intro φ hφ
      have : k ≠ 0 ∧ φ = ⊤ := by simpa using hφ
      exact this.2 ▸ verum

end FFL.FirstOrder

end
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Basic.Model (from Vendor/Foundation/FirstOrder/Arithmetic/Basic/Model.lean) -/


section
namespace FFL.FirstOrder.Arithmetic

private lemma complete_aux (T : ArithmeticTheory) [𝗘𝗤 ℒₒᵣ ⪯ T] (φ : ArithmeticSentence)
    (H : ∀ (M : Type*)
           [ORingStructure M]
           [Tarski.Structure ℒₒᵣ M]
           [Tarski.Structure.ORing ℒₒᵣ M]
           [M↓[ℒₒᵣ] ⊧* T],
           M↓[ℒₒᵣ] ⊧ φ) :
    T ⊢ φ := Theory.Proof.complete <| consequence_iff_eq.mpr fun M _ _ _ hT ↦
  letI : (Tarski.Structure.Model ℒₒᵣ M)↓[ℒₒᵣ] ⊧* T :=
    Tarski.Structure.ElementaryEquiv.modelsTheory.mp hT
  Tarski.Structure.ElementaryEquiv.models.mpr (H (Tarski.Structure.Model ℒₒᵣ M))

open Language

section semantics

variable (M : Type*) [ORingStructure M]

instance standardModel : Tarski.Structure ℒₒᵣ M where
  func := fun _ f ↦
    match f with
    | ORing.Func.zero => fun _ ↦ 0
    |  ORing.Func.one => fun _ ↦ 1
    |  ORing.Func.add => fun v ↦ v 0 + v 1
    |  ORing.Func.mul => fun v ↦ v 0 * v 1
  rel := fun _ r ↦
    match r with
    | ORing.Rel.eq => fun v ↦ v 0 = v 1
    | ORing.Rel.lt => fun v ↦ v 0 < v 1

instance : Tarski.Structure.Eq ℒₒᵣ M where
  eq a b := by
    unfold standardModel
    simp [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]

instance : Tarski.Structure.Zero ℒₒᵣ M := ⟨rfl⟩

instance : Tarski.Structure.One ℒₒᵣ M := ⟨rfl⟩

instance : Tarski.Structure.Add ℒₒᵣ M := ⟨fun _ _ ↦ rfl⟩

instance : Tarski.Structure.Mul ℒₒᵣ M := ⟨fun _ _ ↦ rfl⟩

instance : Tarski.Structure.Eq ℒₒᵣ M := ⟨fun _ _ ↦ iff_of_eq rfl⟩

instance : Tarski.Structure.LT ℒₒᵣ M := ⟨fun _ _ ↦ iff_of_eq rfl⟩

instance : ORing ℒₒᵣ := ORing.mk

lemma standardModel_unique' (s : Tarski.Structure ℒₒᵣ M)
    (hZero : Tarski.Structure.Zero ℒₒᵣ M) (hOne : Tarski.Structure.One ℒₒᵣ M)
    (hAdd : Tarski.Structure.Add ℒₒᵣ M) (hMul : Tarski.Structure.Mul ℒₒᵣ M)
    (hEq : Tarski.Structure.Eq ℒₒᵣ M) (hLT : Tarski.Structure.LT ℒₒᵣ M) : s = standardModel M :=
  Tarski.Structure.ext
  (funext₃ fun k f _ ↦
    match k, f with
    | _, Language.Zero.zero => by simp [Matrix.empty_eq]
    | _,   Language.One.one => by simp [Matrix.empty_eq]
    | _,   Language.Add.add => by simp
    | _,   Language.Mul.mul => by simp)
  (funext₃ fun k r _ =>
    match k, r with
    | _, Language.Eq.eq => by simp
    | _, Language.LT.lt => by simp)

lemma standardModel_unique (s : Tarski.Structure ℒₒᵣ M)
    [hZero : Tarski.Structure.Zero ℒₒᵣ M] [hOne : Tarski.Structure.One ℒₒᵣ M]
    [hAdd : Tarski.Structure.Add ℒₒᵣ M] [hMul : Tarski.Structure.Mul ℒₒᵣ M]
    [hEq : Tarski.Structure.Eq ℒₒᵣ M] [hLT : Tarski.Structure.LT ℒₒᵣ M] : s = standardModel M :=
  standardModel_unique' M s hZero hOne hAdd hMul hEq hLT

end semantics

/-- provable_of_models -/
lemma complete (T : ArithmeticTheory) [𝗘𝗤 ℒₒᵣ ⪯ T] (φ : ArithmeticSentence)
    (H : ∀ (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T], M↓[ℒₒᵣ] ⊧ φ) :
    T ⊢ φ := complete_aux T φ fun M _ s _ _ ↦ by
  rcases standardModel_unique M s
  exact H M

lemma provable_iff_of_models_iff {T : ArithmeticTheory} [𝗘𝗤 ℒₒᵣ ⪯ T] {n}
    {φ ψ : ArithmeticSemisentence n}
    (h : ∀ (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* T] (e : Fin n → V),
      V ⊧/e φ ↔ V ⊧/e ψ) :
    T ⊢ ∀¹* (φ 🡘 ψ) := by
  apply Arithmetic.complete T _
  intro V _ _
  simpa [models_iff] using h V

lemma models_iff_of_provable_iff {T : ArithmeticTheory} [𝗘𝗤 ℒₒᵣ ⪯ T] {n}
    {φ ψ : ArithmeticSemisentence n} (h : T ⊢ ∀¹* (φ 🡘 ψ)) (V : Type*)
    [ORingStructure V] [V↓[ℒₒᵣ] ⊧* T] (e : Fin n → V) :
    V ⊧/e φ ↔ V ⊧/e ψ := by
  have h' := consequence_iff.mp (Theory.Proof.sound h) V inferInstance
  simp only [models_iff, Semiformula.eval_allClosure] at h'
  simpa using h' e

lemma weakerThan_of_models (T S : ArithmeticTheory) [𝗘𝗤 ℒₒᵣ ⪯ S]
    (H : ∀ (M : Type*)
           [ORingStructure M]
           [M↓[ℒₒᵣ] ⊧* S],
           M↓[ℒₒᵣ] ⊧* T) : T ⪯ S :=
  Entailment.weakerThan_iff.mpr fun h ↦ complete _ _ fun M _ _ ↦ Theory.Proof.sound h (H M)

lemma equiv_of_models {T S : ArithmeticTheory} [𝗘𝗤 ℒₒᵣ ⪯ S] [𝗘𝗤 ℒₒᵣ ⪯ T]
    (hTS : ∀ (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* S], M↓[ℒₒᵣ] ⊧* T)
    (hST : ∀ (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T], M↓[ℒₒᵣ] ⊧* S) : T ≊ S :=
  Entailment.Equiv.antisymm ⟨weakerThan_of_models T S hTS, weakerThan_of_models S T hST⟩

end Arithmetic

class ArithmeticTheory.SoundOn (T : ArithmeticTheory) (F : ArithmeticSentence → Prop) where
  sound : ∀ {σ}, T ⊢ σ → F σ → ℕ↓[ℒₒᵣ] ⊧ σ

namespace ArithmeticTheory

variable (T : ArithmeticTheory) (F : ArithmeticSentence → Prop)

instance [ℕ↓[ℒₒᵣ] ⊧* T] : T.SoundOn F :=
  ⟨fun b _ ↦ consequence_iff.mp (Theory.Proof.sound b) ℕ inferInstance⟩

lemma SoundOn.of_weakerThan (F : ArithmeticSentence → Prop) (T U : ArithmeticTheory)
    [U ⪯ T] [T.SoundOn F] :
    U.SoundOn F :=
  ⟨fun h ↦ SoundOn.sound (Entailment.WeakerThan.pbl (𝓢 := U) (𝓣 := T) h)⟩

lemma consistent_of_sound [SoundOn T F] (hF : F ⊥) : Entailment.Consistent T :=
  Entailment.consistent_iff_unprovable_bot.mpr fun b ↦ SoundOn.sound b hF

end ArithmeticTheory

end FFL.FirstOrder
end

section
/-! unit: Foundation.FirstOrder.Syntax.Classical.Bounding (from Vendor/Foundation/FirstOrder/Syntax/Classical/Bounding.lean) -/


section

namespace FFL.FirstOrder

structure Bounding (L : Language) where
  set : Set (Semiformula.Operator L 2)

namespace Bounding

def strict (L : Language) : Bounding L := ⟨∅⟩

def lt (L : Language) [L.LT] : Bounding L :=
  ⟨{Semiformula.Operator.LT.lt}⟩

def mem (L : Language) [L.Mem] : Bounding L :=
  ⟨{Semiformula.Operator.Mem.mem}⟩

notation "ℬ[" L "]" => strict L
notation "ℬ[<, " L "]" => lt L
notation "ℬ[∈, " L "]" => mem L

variable {L : Language}

instance : SetLike (Bounding L) (Semiformula.Operator L 2) where
  coe ℬ := ℬ.set
  coe_injective := by rintro ⟨s⟩ ⟨t⟩; simp

open Semiformula

variable {ξ ξ₁ ξ₂ : Type*} {n : ℕ} (ℬ : Bounding L)

class SymbolLike (ξ₁ ξ₂ : Type*) : Prop where
  symbolLike {R : Semiformula.Operator L 2} (hR : R ∈ ℬ) : R.SymbolLike ξ₁ ξ₂

instance lt.symbolLike [L.LT] : ℬ[<, L].SymbolLike ξ₁ ξ₂ where
  symbolLike hR := by
    simpa only [Bounding.lt, Set.mem_singleton_iff] using hR ▸ inferInstance

instance mem.symbolLike [L.Mem] : ℬ[∈, L].SymbolLike ξ₁ ξ₂ where
  symbolLike hR := by
    simpa only [Bounding.mem, Set.mem_singleton_iff] using hR ▸ inferInstance

inductive Closure (ℬ : Bounding L) : {n : ℕ} → Semiformula L ξ n → Prop
  | verum (n : ℕ) : ℬ.Closure (⊤ : Semiformula L ξ n)
  | falsum (n : ℕ) : ℬ.Closure (⊥ : Semiformula L ξ n)
  | rel {n k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : ℬ.Closure (.rel r v)
  | nrel {n k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : ℬ.Closure (.nrel r v)
  | and {n : ℕ} {φ ψ : Semiformula L ξ n} : ℬ.Closure φ → ℬ.Closure ψ → ℬ.Closure (φ ⋏ ψ)
  | or {n : ℕ} {φ ψ : Semiformula L ξ n} : ℬ.Closure φ → ℬ.Closure ψ → ℬ.Closure (φ ⋎ ψ)
  | ball {n : ℕ} {R : Semiformula.Operator L 2} {φ : Semiformula L ξ (n + 1)}
    {t : Semiterm L ξ (n + 1)} :
    R ∈ ℬ → t.Positive → ℬ.Closure φ → ℬ.Closure (∀¹[R.operator ![#0, t]] φ)
  | bexs {n : ℕ} {R : Semiformula.Operator L 2} {φ : Semiformula L ξ (n + 1)}
    {t : Semiterm L ξ (n + 1)} :
    R ∈ ℬ → t.Positive → ℬ.Closure φ → ℬ.Closure (∃¹[R.operator ![#0, t]] φ)

variable {ℬ}

namespace Closure

attribute [simp] verum falsum rel nrel

variable {R : Semiformula.Operator L 2} {n n₁ n₂ : ℕ}

@[simp] lemma and_iff {φ ψ : Semiformula L ξ n} :
    ℬ.Closure (φ ⋏ ψ) ↔ ℬ.Closure φ ∧ ℬ.Closure ψ :=
  ⟨fun | .and hp hq => ⟨hp, hq⟩, fun ⟨hp, hq⟩ => .and hp hq⟩

@[simp] lemma or_iff {φ ψ : Semiformula L ξ n} :
    ℬ.Closure (φ ⋎ ψ) ↔ ℬ.Closure φ ∧ ℬ.Closure ψ :=
  ⟨fun | .or hp hq => ⟨hp, hq⟩, fun ⟨hp, hq⟩ => .or hp hq⟩

lemma neg {φ : Semiformula L ξ n} : ℬ.Closure φ → ℬ.Closure (∼φ) := by
  intro h;
  induction h <;> try (solve | simp [*]);
  case ball hR ht _ ih => simpa only [neg_ball] using bexs hR ht ih;
  case bexs hR ht _ ih => simpa only [neg_bexs] using ball hR ht ih;

@[simp] lemma neg_iff {φ : Semiformula L ξ n} : ℬ.Closure (∼φ) ↔ ℬ.Closure φ :=
  ⟨fun h ↦ by simpa using h.neg, neg (ℬ := ℬ)⟩

@[simp] lemma ball_iff {φ : Semiformula L ξ (n + 1)} {t : Semiterm L ξ (n + 1)}
    (hR : R ∈ ℬ) (ht : t.Positive) : ℬ.Closure (∀¹[R.operator ![#0, t]] φ) ↔ ℬ.Closure φ := by
  constructor;
  · generalize hq : (∀¹[R.operator ![#0, t]] φ) = ψ
    intro h;
    cases h <;> simp only [FFL.FirstOrder.ball, FFL.FirstOrder.bexs,
      all_inj, imp_inj, reduceCtorEq] at hq;
    case ball hR' ht h =>
      rcases hq with ⟨_, rfl⟩;
      exact h;
  · exact ball hR ht

@[simp] lemma bexs_iff {φ : Semiformula L ξ (n + 1)} {t : Semiterm L ξ (n + 1)}
    (hR : R ∈ ℬ) (ht : t.Positive) : ℬ.Closure (∃¹[R.operator ![#0, t]] φ) ↔ ℬ.Closure φ := by
  constructor;
  · generalize hq : (∃¹[R.operator ![#0, t]] φ) = ψ
    intro h;
    cases h <;> simp only [FFL.FirstOrder.ball, FFL.FirstOrder.bexs,
      exs_inj, Semiformula.and_inj, reduceCtorEq] at hq;
    case bexs hR' ht h =>
      rcases hq with ⟨_, rfl⟩;
      exact h;
  · exact bexs hR ht

lemma rew (ω : Rew L ξ₁ n₁ ξ₂ n₂) {φ : Semiformula L ξ₁ n₁} :
    ℬ.Closure φ → ℬ.Closure (ω ▹ φ) := by
  intro h;
  induction h generalizing n₂ <;> simp [*];

lemma operator_preimage [SymbolLike ℬ ξ₁ ξ₂]
    {ω : Rew L ξ₁ n₁ ξ₂ n₂}
    {χ : Semiformula L ξ₁ (n₁ + 1)} {t : Semiterm L ξ₂ (n₂ + 1)}
    (hR : R ∈ ℬ) (hχ : ω.q ▹ χ = R.operator ![#0, t]) (ht : t.Positive) :
    ∃ u : Semiterm L ξ₁ (n₁ + 1), χ = R.operator ![#0, u] ∧ u.Positive := by
  obtain ⟨v, hχ, hv⟩ := ((inferInstance : SymbolLike ℬ ξ₁ ξ₂).symbolLike hR).symbolLike ω.q hχ;
  have hv0 : v 0 = #0 :=
    (Rew.q_eq_zero_iff (ω := ω) (t := v 0)).mp (by simpa using hv 0);
  have hv1 : ω.q (v 1) = t := by simpa using hv 1;
  use v 1;
  and_intros;
  · calc
      χ = R.operator v := hχ
      _ = R.operator ![#0, v 1] := by
        rw [Matrix.fun_eq_vec_two v, hv0];
        simp;
  · rw [← Rew.q_positive_iff (ω := ω) (t := v 1), hv1]
    exact ht;

@[simp] lemma rew_iff [SymbolLike ℬ ξ₁ ξ₂]
    {ω : Rew L ξ₁ n₁ ξ₂ n₂} {φ : Semiformula L ξ₁ n₁} :
    ℬ.Closure (ω ▹ φ) ↔ ℬ.Closure φ := by
  constructor;
  · generalize eq : ω ▹ φ = ψ
    intro h;
    induction h generalizing φ n₁
      <;> simp only [Semiformula.eq_top_iff, Semiformula.eq_bot_iff, Semiformula.eq_rel_iff,
        Semiformula.eq_nrel_iff, Semiformula.eq_ball_iff, Semiformula.eq_bexs_iff,
        Semiformula.eq_and_iff, Semiformula.eq_or_iff, exists_and_left] at eq;
    case verum => rcases eq with rfl; simp;
    case falsum => rcases eq with rfl; simp;
    case rel => rcases eq with ⟨v, rfl, rfl⟩; simp;
    case nrel => rcases eq with ⟨v, rfl, rfl⟩; simp;
    case and ihp ihq =>
      rcases eq with ⟨φ₁, rfl, φ₂, rfl, rfl⟩;
      exact .and (ihp rfl) (ihq rfl);
    case or ihp ihq =>
      rcases eq with ⟨φ₁, rfl, φ₂, rfl, rfl⟩;
      exact .or (ihp rfl) (ihq rfl);
    case ball t hR ht _ ih =>
      rcases eq with ⟨χ, hχ, φ, hφ, rfl⟩;
      obtain ⟨u, rfl, hu⟩ := operator_preimage (ℬ := ℬ) hR hχ ht;
      exact .ball hR hu (ih hφ);
    case bexs t hR ht _ ih =>
      rcases eq with ⟨χ, hχ, φ, hφ, rfl⟩;
      obtain ⟨u, rfl, hu⟩ := operator_preimage (ℬ := ℬ) hR hχ ht;
      exact .bexs hR hu (ih hφ);
  · exact rew (ℬ := ℬ) _

end Closure

@[simp] lemma strict_closure_iff_open {φ : Semiformula L ξ n} :
    ℬ[L].Closure φ ↔ φ.Open := by
  constructor
  · intro h
    induction h <;> try simp_all [Bounding.strict]
    case ball R φ t hR ht hp ih =>
      change R ∈ (∅ : Set (Semiformula.Operator L 2)) at hR
      simp at hR
    case bexs R φ t hR ht hp ih =>
      change R ∈ (∅ : Set (Semiformula.Operator L 2)) at hR
      simp at hR
  · intro h
    induction φ using Semiformula.rec' <;> simp_all [Semiformula.Open]

/-! The bounding principle for `R`. -/
def principle (R : Operator L 2) (φ : Semiformula L ξ 2) : Formula L ξ :=
  (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator R ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (∃¹ (φ ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))) (∃¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator R ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator R ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (φ ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))))))))

def schema (ℬ : Bounding L) (C : Semisentence L 2 → Prop) : Theory L :=
  Set.image2 principle {R | R ∈ ℬ} {φ | C φ}

def inductionPrinciple (R : Operator L 2) (φ : Semiformula L ξ 1) : Formula L ξ :=
  (@HArrow.hArrow _ _ _ Arrow.instHArrow (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator R ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (φ ⇜ ((Semiterm.bvar 0) :> (![]))))) (φ ⇜ ((Semiterm.bvar 0) :> (![]))))) (∀¹ (φ ⇜ ((Semiterm.bvar 0) :> (![])))))

def inductionSchema (ℬ : Bounding L) (C : Semisentence L 1 → Prop) : Theory L :=
  Set.image2 inductionPrinciple {R | R ∈ ℬ} {φ | C φ}

/-- A formula bundled with a proof that it lies in `ℬ.Closure`. -/
protected structure Semiformula (ℬ : Bounding L) (ξ : Type*) (n : ℕ) where
  val : FirstOrder.Semiformula L ξ n
  bounded : ℬ.Closure val

protected abbrev Semisentence (ℬ : Bounding L) (n : ℕ) := ℬ.Semiformula Empty n

namespace Semiformula

variable {n₁ n₂ : ℕ}

def rew (φ : ℬ.Semiformula ξ₁ n₁) (ω : Rew L ξ₁ n₁ ξ₂ n₂) : ℬ.Semiformula ξ₂ n₂ :=
  ⟨ω ▹ φ.val, φ.bounded.rew ω⟩

@[simp] lemma val_rew (φ : ℬ.Semiformula ξ₁ n₁) (ω : Rew L ξ₁ n₁ ξ₂ n₂) :
    (φ.rew ω).val = ω ▹ φ.val := rfl

end Semiformula

end Bounding

end FFL.FirstOrder
end


