-- Prove2me | Definitions.hex_1c.hex_cd.Def_ZF209Chunk44_g2u
-- name    : ZF209Chunk44_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:55:42.485056+00:00
-- url     : https://prove2.me/theorems/1ccdb3e3-ab17-524a-ad7c-13339ffa011e
-- title:
--   ZF209Chunk44_g2u
-- statement:
--   ZF209Chunk44_g2u is a chunk in the ZF209 exact-theory development, the 44 successor importing the published Def_ZF209Chunk43_g2u module (public), Def_ZF209AesopInit, and Mathlib.Combinatorics.Colex. It continues the kernel, codes, connectives, model and halting machinery required for the 209-stage construction.

module

public import Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
public import Definitions.hex_12.hex_66.Def_ZF209Chunk43_g2u
public import Mathlib.Combinatorics.Colex

set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section

section
/-! unit: Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Typed (from Vendor/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Formula/Typed.lean) -/


section
/-!
# Typed Formalized Semiformula/Formula
-/

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

lemma sub_succ_lt_self {a b : V} (h : b < a) : a - (b + 1) < a := by
  simp [tsub_lt_iff_left (succ_le_iff_lt.mpr h)]

lemma sub_succ_lt_selfs {a b : V} (h : b < a) : a - (a - (b + 1) + 1) = b := by
  rw [←Arithmetic.sub_sub]
  apply sub_remove_left
  apply sub_remove_left
  rw [←add_sub_of_le (succ_le_iff_lt.mpr h)]
  simp

section typed_formula

variable (V L)

structure Semiformula (n : ℕ) where
  val : V
  isSemiformula : IsSemiformula L ↑n val

attribute [simp] Semiformula.isSemiformula

abbrev Formula := Semiformula (V := V) L 0

variable {L V}

variable {k n m : ℕ}

@[simp] lemma Semiformula.isSemiformula_zero (φ : Formula V L) :
    IsSemiformula L 0 φ.val := by simpa using φ.isSemiformula

@[simp] lemma Semiformula.isSemiformula_one (φ : Semiformula V L 1) :
    IsSemiformula L 1 φ.val := by simpa using φ.isSemiformula

@[simp] lemma Semiformula.isSemiformula_succ (φ : Semiformula V L (n + 1)) :
    IsSemiformula L (↑n + 1 : V) φ.val := by simpa using φ.isSemiformula

@[simp] lemma Semiformula.isUFormula (φ : Semiformula V L n) : IsUFormula L φ.val :=
  φ.isSemiformula.isUFormula

noncomputable def Semiformula.rel (R : L.Rel k) (v : SemitermVec V L k n) : Semiformula V L n :=
  ⟨^rel ↑k ⌜R⌝ v.val, by simp⟩

noncomputable def Semiformula.nrel (R : L.Rel k) (v : SemitermVec V L k n) : Semiformula V L n :=
  ⟨^nrel ↑k ⌜R⌝ v.val, by simp⟩

@[simp] lemma Semiformula.rel_val (R : L.Rel k) (v : SemitermVec V L k n) :
    (Semiformula.rel R v).val = ^rel ↑k ⌜R⌝ v.val := rfl

@[simp] lemma Semiformula.nrel_val (R : L.Rel k) (v : SemitermVec V L k n) :
    (Semiformula.nrel R v).val = ^nrel ↑k ⌜R⌝ v.val := rfl

noncomputable scoped instance : LogicalConnective (Semiformula V L n) where
  wedge (φ ψ) := ⟨φ.val ^⋏ ψ.val, by simp⟩
  vee (φ ψ) := ⟨φ.val ^⋎ ψ.val, by simp⟩
  arrow (φ ψ) := ⟨imp L φ.val ψ.val, by simp⟩
  tilde (φ) := ⟨neg L φ.val, by simp⟩

noncomputable scoped instance : LogicalNeutral (Semiformula V L n) where
  top := ⟨^⊤, by simp⟩
  bot := ⟨^⊥, by simp⟩

noncomputable instance : LCWQ (Semiformula V L) where
  connectives := inferInstance
  neutrals := inferInstance
  all φ := ⟨^∀ φ.val, by simp⟩
  exs φ := ⟨^∃ φ.val, by simp⟩

noncomputable def verums (k : V) : Semiformula V L n := ⟨qqVerums k, by simp⟩

namespace Semiformula

@[simp] lemma val_verum : (⊤ : Semiformula V L n).val = ^⊤ := rfl

@[simp] lemma val_falsum : (⊥ : Semiformula V L n).val = ^⊥ := rfl

@[simp] lemma val_and (φ ψ : Semiformula V L n) :
    (φ ⋏ ψ).val = φ.val ^⋏ ψ.val := rfl

@[simp] lemma val_or (φ ψ : Semiformula V L n) :
    (φ ⋎ ψ).val = φ.val ^⋎ ψ.val := rfl

@[simp] lemma val_neg (φ : Semiformula V L n) :
    (∼φ).val = neg L φ.val := rfl

@[simp] lemma val_imp (φ ψ : Semiformula V L n) :
    (φ 🡒 ψ).val = imp L φ.val ψ.val := rfl

@[simp] lemma val_all (φ : Semiformula V L (n + 1)) :
    (∀¹ φ).val = ^∀ φ.val := rfl

@[simp] lemma val_exs (φ : Semiformula V L (n + 1)) :
    (∃¹ φ).val = ^∃ φ.val := rfl

@[simp] lemma val_iff (φ ψ : Semiformula V L n) :
    (φ 🡘 ψ).val = iff L φ.val ψ.val := rfl

lemma val_inj {φ ψ : Semiformula V L n} :
    φ.val = ψ.val ↔ φ = ψ := by rcases φ; rcases ψ; simp

@[ext] lemma ext {φ ψ : Semiformula V L n} (h : φ.val = ψ.val) : φ = ψ := val_inj.mp h

@[simp] lemma and_inj {φ₁ φ₂ ψ₁ ψ₂ : Semiformula V L n} :
    φ₁ ⋏ φ₂ = ψ₁ ⋏ ψ₂ ↔ φ₁ = ψ₁ ∧ φ₂ = ψ₂ := by simp [Semiformula.ext_iff]

@[simp] lemma or_inj {φ₁ φ₂ ψ₁ ψ₂ : Semiformula V L n} :
    φ₁ ⋎ φ₂ = ψ₁ ⋎ ψ₂ ↔ φ₁ = ψ₁ ∧ φ₂ = ψ₂ := by simp [Semiformula.ext_iff]

@[simp] lemma all_inj {φ ψ : Semiformula V L (n + 1)} :
    ∀¹ φ = ∀¹ ψ ↔ φ = ψ := by simp [Semiformula.ext_iff]

@[simp] lemma exs_inj {φ ψ : Semiformula V L (n + 1)} :
    ∃¹ φ = ∃¹ ψ ↔ φ = ψ := by simp [Semiformula.ext_iff]

@[simp] lemma val_verums (k : V) : (verums k : Semiformula V L n).val = qqVerums k := rfl

@[simp] lemma verums_zero : (verums 0 : Semiformula V L n) = ⊤ := by ext; simp

@[simp] lemma verums_succ (k : V) : (verums (k + 1) : Semiformula V L n) = ⊤ ⋏ verums k := by
  ext; simp

instance : TildeInvolutive (Semiformula V L n) where
  tilde_involutive _ := by ext; simp

instance : LogicalConnective.DeMorgan (Semiformula V L n) where
  and _ _ := by ext; simp
  or _ _ := by ext; simp
  imply _ _ := by ext; simp; rfl

instance : LogicalNeutral.DeMorgan (Semiformula V L n) where
  verum := by ext; simp
  falsum := by ext; simp

@[simp] lemma neg_all (φ : Semiformula V L (n + 1)) : ∼(∀¹ φ) = ∃¹ (∼φ) := by ext; simp
@[simp] lemma neg_ex (φ : Semiformula V L (n + 1)) : ∼(∃¹ φ) = ∀¹ (∼φ) := by ext; simp

@[simp] lemma neg_rel (R : L.Rel k) (v : SemitermVec V L k n) :
    ∼Semiformula.rel R v = Semiformula.nrel R v := by ext; simp
@[simp] lemma neg_nrel (R : L.Rel k) (v : SemitermVec V L k n) :
    ∼Semiformula.nrel R v = Semiformula.rel R v := by ext; simp

lemma imp_def (φ ψ : Semiformula V L n) : φ 🡒 ψ = ∼φ ⋎ ψ := by ext; simp [imp]

noncomputable def shift (φ : Semiformula V L n) : Semiformula V L n :=
  ⟨Bootstrapping.shift L φ.val, φ.isSemiformula.shift⟩

noncomputable def subst (w : SemitermVec V L n m) (φ : Semiformula V L n) : Semiformula V L m :=
  ⟨Bootstrapping.subst L w.val φ.val, φ.isSemiformula.subst w.isSemitermVec⟩

@[simp] lemma val_shift (φ : Semiformula V L n) : φ.shift.val = Bootstrapping.shift L φ.val := rfl
@[simp] lemma val_substs (φ : Semiformula V L n) (w : SemitermVec V L n m) :
    (φ.subst w).val = Bootstrapping.subst L w.val φ.val := rfl

@[simp] lemma shift_verum : (⊤ : Semiformula V L n).shift = ⊤ := by ext; simp [shift]
@[simp] lemma shift_falsum : (⊥ : Semiformula V L n).shift = ⊥ := by ext; simp [shift]
@[simp] lemma shift_and (φ ψ : Semiformula V L n) : (φ ⋏ ψ).shift = φ.shift ⋏ ψ.shift := by
  ext; simp [shift]
@[simp] lemma shift_or (φ ψ : Semiformula V L n) : (φ ⋎ ψ).shift = φ.shift ⋎ ψ.shift := by
  ext; simp [shift]
@[simp] lemma shift_all (φ : Semiformula V L (n + 1)) : (∀¹ φ).shift = ∀¹ φ.shift := by
  ext; simp [shift]
@[simp] lemma shift_exs (φ : Semiformula V L (n + 1)) : (∃¹ φ).shift = ∃¹ φ.shift := by
  ext; simp [shift]
@[simp] lemma shift_rel (R : L.Rel k) (v : SemitermVec V L k n) :
    (rel R v).shift = rel R (Semiterm.shift⨟ v) := by ext; simp
@[simp] lemma shift_nrel (R : L.Rel k) (v : SemitermVec V L k n) :
    (nrel R v).shift = nrel R (Semiterm.shift⨟ v) := by ext; simp

@[simp] lemma neg_inj {φ ψ : Semiformula V L n} :
    ∼φ = ∼ψ ↔ φ = ψ :=
  ⟨by intro h; simpa using congr_arg (∼·) h, by rintro rfl; rfl⟩

@[simp] lemma imp_inj {φ₁ φ₂ ψ₁ ψ₂ : Semiformula V L n} :
    φ₁ 🡒 φ₂ = ψ₁ 🡒 ψ₂ ↔ φ₁ = ψ₁ ∧ φ₂ = ψ₂ := by simp [imp_def]

@[simp] lemma shift_neg (φ : Semiformula V L n) : (∼φ).shift = ∼(φ.shift) := by
  ext; simp [shift, val_neg]; simp [Bootstrapping.shift_neg φ.isSemiformula]

@[simp] lemma shift_imp (φ ψ : Semiformula V L n) : (φ 🡒 ψ).shift = φ.shift 🡒 ψ.shift := by
  simp [imp_def]
@[simp] lemma shift_iff (φ ψ : Semiformula V L n) : (φ 🡘 ψ).shift = φ.shift 🡘 ψ.shift := by
  simp [LogicalConnective.iff]

@[simp] lemma substs_verum (w : SemitermVec V L n m) : (⊤ : Semiformula V L n).subst w = ⊤ := by
  ext; simp [subst]
@[simp] lemma substs_falsum (w : SemitermVec V L n m) : (⊥ : Semiformula V L n).subst w = ⊥ := by
  ext; simp [subst]
@[simp] lemma substs_and (w : SemitermVec V L n m) (φ ψ : Semiformula V L n) :
    (φ ⋏ ψ).subst w = φ.subst w ⋏ ψ.subst w := by ext; simp [subst]
@[simp] lemma substs_or (w : SemitermVec V L n m) (φ ψ : Semiformula V L n) :
    (φ ⋎ ψ).subst w = φ.subst w ⋎ ψ.subst w := by ext; simp [subst]
@[simp] lemma substs_all (w : SemitermVec V L n m) (φ : Semiformula V L (n + 1)) :
    (∀¹ φ).subst w = ∀¹ (φ.subst w.q) := by
  ext; simp [subst, Semiterm.bvar, qVec, SemitermVec.q, w.isSemitermVec.lh]
@[simp] lemma substs_ex (w : SemitermVec V L n m) (φ : Semiformula V L (n + 1)) :
    (∃¹ φ).subst w = ∃¹ (φ.subst w.q) := by
  ext; simp [subst, Semiterm.bvar, qVec, SemitermVec.q, w.isSemitermVec.lh]
@[simp] lemma substs_rel (w : SemitermVec V L n m) (R : L.Rel k) (v : SemitermVec V L k n) :
    (rel R v).subst w = rel R ((Semiterm.subst w)⨟ v) := by ext; simp
@[simp] lemma substs_nrel (w : SemitermVec V L n m) (R : L.Rel k) (v : SemitermVec V L k n) :
    (nrel R v).subst w = nrel R ((Semiterm.subst w)⨟ v) := by ext; simp

@[simp] lemma substs_neg (w : SemitermVec V L n m) (φ : Semiformula V L n) :
    (∼φ).subst w = ∼(φ.subst w) := by
  ext; simp [subst, val_neg, Bootstrapping.substs_neg φ.isSemiformula w.isSemitermVec]
@[simp] lemma substs_imp (w : SemitermVec V L n m) (φ ψ : Semiformula V L n) :
    (φ 🡒 ψ).subst w = φ.subst w 🡒 ψ.subst w := by
  simp [imp_def]
@[simp] lemma substs_imply (w : SemitermVec V L n m) (φ ψ : Semiformula V L n) :
    (φ 🡘 ψ).subst w = φ.subst w 🡘 ψ.subst w := by
  simp [LogicalConnective.iff]

@[simp] lemma substs_ball (t) (w : SemitermVec V L n m) (φ : Semiformula V L (n + 1)) :
    (∀¹[t] φ).subst w = ∀¹[t.subst w.q] (φ.subst w.q) := by
  simp [ball]
@[simp] lemma substs_bexs (t) (w : SemitermVec V L n m) (φ : Semiformula V L (n + 1)) :
    (∃¹[t] φ).subst w = ∃¹[t.subst w.q] (φ.subst w.q) := by
  simp [bexs]

lemma subst_eq_self {n : ℕ} (w : SemitermVec V L n n) (φ : Semiformula V L n)
    (H : ∀ i, w i = Semiterm.bvar i) :
    φ.subst w = φ := by
  suffices ∀ i < ↑n, w.val.[i] = ^#i by
    ext; simp only [Semiformula.val_substs]
    rw [Bootstrapping.subst_eq_self φ.isSemiformula w.isSemitermVec]; simpa
  intro i hi
  rcases eq_fin_of_lt_nat hi with ⟨i, rfl⟩
  simpa using congr_arg Semiterm.val <| H i

@[simp] lemma subst_eq_self₁ (φ : Semiformula V L 1) :
    φ.subst ![Semiterm.bvar 0] = φ := by
  apply subst_eq_self
  simp

@[simp] lemma subst_nil_eq_self (w : SemitermVec V L 0 0) (φ : Semiformula V L 0) :
    φ.subst w = φ := subst_eq_self _ _ (by simp)

lemma shift_substs (w : SemitermVec V L n m) (φ : Semiformula V L n) :
    (φ.subst w).shift = φ.shift.subst (Semiterm.shift⨟ w) := by
  ext; simp [Bootstrapping.shift_substs φ.isSemiformula w.isSemitermVec]

lemma substs_substs {n m l : ℕ}
    (v : SemitermVec V L m l) (w : SemitermVec V L n m) (φ : Semiformula V L n) :
    (φ.subst w).subst v = φ.subst ((Semiterm.subst v)⨟ w) := by
  ext; simp [Bootstrapping.substs_substs φ.isSemiformula v.isSemitermVec w.isSemitermVec]

noncomputable def free (φ : Semiformula V L 1) : Formula V L := φ.shift.subst ![Semiterm.fvar 0]

@[simp] lemma free_val (φ : Semiformula V L 1) : φ.free.val = Bootstrapping.free L φ.val := by
  simp [free]; rfl

noncomputable def free1 (φ : Semiformula V L 2) : Semiformula V L 1 :=
  φ.shift.subst ![Semiterm.fvar 0, Semiterm.bvar 0]

@[simp] lemma free1_val (φ : Semiformula V L 2) : φ.free1.val = Bootstrapping.free1 L φ.val := by
  simp [free1]; rfl

open Bootstrapping.Arithmetic

noncomputable def substItrConj (w : SemitermVec V ℒₒᵣ m n) (φ : Semiformula V ℒₒᵣ (m + 1)) (z : V) :
    Semiformula V ℒₒᵣ n :=
  ⟨^⋀ Bootstrapping.Arithmetic.substItr w.val φ.val z, by
    have : IsSemiformula ℒₒᵣ (↑m + 1 : V) φ.val := by simp
    exact this.substItrConj w.isSemitermVec z⟩

noncomputable def substItrDisj (w : SemitermVec V ℒₒᵣ m n) (φ : Semiformula V ℒₒᵣ (m + 1)) (z : V) :
    Semiformula V ℒₒᵣ n :=
  ⟨^⋁ Bootstrapping.Arithmetic.substItr w.val φ.val z, by
    have : IsSemiformula ℒₒᵣ (↑m + 1 : V) φ.val := by simp
    exact this.substItrDisj w.isSemitermVec z⟩

@[simp] lemma substItrConj_val (w : SemitermVec V ℒₒᵣ m n) (φ : Semiformula V ℒₒᵣ (m + 1)) (z : V) :
    (φ.substItrConj w z).val = ^⋀ Bootstrapping.Arithmetic.substItr w.val φ.val z := rfl

@[simp] lemma substItrDisj_val (w : SemitermVec V ℒₒᵣ m n) (φ : Semiformula V ℒₒᵣ (m + 1)) (z : V) :
    (φ.substItrDisj w z).val = ^⋁ Bootstrapping.Arithmetic.substItr w.val φ.val z := rfl

@[simp] lemma substItrConj_zero (w : SemitermVec V ℒₒᵣ m n) (φ : Semiformula V ℒₒᵣ (m + 1)) :
    φ.substItrConj w 0 = ⊤ := by ext; simp

@[simp] lemma substItrConj_succ (w : SemitermVec V ℒₒᵣ m n) (φ : Semiformula V ℒₒᵣ (m + 1))
    (z : V) :
    φ.substItrConj w (z + 1) = φ.subst (typedNumeral z :> w) ⋏ φ.substItrConj w z := by
  ext; simp

@[simp] lemma substItrConj_one (w : SemitermVec V ℒₒᵣ m n) (φ : Semiformula V ℒₒᵣ (m + 1)) :
    φ.substItrConj w 1 = φ.subst (typedNumeral 0 :> w) ⋏ ⊤ := by
  simpa using substItrConj_succ w φ 0

@[simp] lemma substItrDisj_zero (w : SemitermVec V ℒₒᵣ m n) (φ : Semiformula V ℒₒᵣ (m + 1)) :
    φ.substItrDisj w 0 = ⊥ := by ext; simp

@[simp] lemma substItrDisj_succ (w : SemitermVec V ℒₒᵣ m n) (φ : Semiformula V ℒₒᵣ (m + 1))
    (z : V) :
    φ.substItrDisj w (z + 1) = φ.subst (typedNumeral z :> w) ⋎ φ.substItrDisj w z := by
  ext; simp

@[simp] lemma substItrDisj_one (w : SemitermVec V ℒₒᵣ m n) (φ : Semiformula V ℒₒᵣ (m + 1)) :
    φ.substItrDisj w 1 = φ.subst (typedNumeral 0 :> w) ⋎ ⊥ := by
  simpa using substItrDisj_succ w φ 0

@[simp] lemma substItrConj_neg (w : SemitermVec V ℒₒᵣ m n) (φ : Semiformula V ℒₒᵣ (m + 1)) (z : V) :
    ∼(φ.substItrConj w z) = (∼φ).substItrDisj w z := by
  ext; simp [substItrConj, substItrDisj, neg_conj_substItr φ.isSemiformula w.isSemitermVec]

@[simp] lemma substItrDisj_neg (w : SemitermVec V ℒₒᵣ m n) (φ : Semiformula V ℒₒᵣ (m + 1)) (z : V) :
    ∼(φ.substItrDisj w z) = (∼φ).substItrConj w z := by
  ext; simp [substItrConj, substItrDisj, neg_disj_substItr φ.isSemiformula w.isSemitermVec]

@[simp] lemma substItrConj_substs
    (v : SemitermVec V ℒₒᵣ n k) (w : SemitermVec V ℒₒᵣ m n)
    (φ : Semiformula V ℒₒᵣ (m + 1)) (z : V) :
    (φ.substItrConj w z).subst v = φ.substItrConj ((Semiterm.subst v)⨟ w) z := by
  ext; simp only [substItrConj, val_substs, SemitermVec.val_substs]
  rw [substs_conj_substItr φ.isSemiformula w.isSemitermVec v.isSemitermVec]; rfl

@[simp] lemma substItrDisj_substs
    (v : SemitermVec V ℒₒᵣ n k) (w : SemitermVec V ℒₒᵣ m n)
    (φ : Semiformula V ℒₒᵣ (m + 1)) (z : V) :
    (φ.substItrDisj w z).subst v = φ.substItrDisj ((Semiterm.subst v)⨟ w) z := by
  ext; simp only [substItrDisj, val_substs, SemitermVec.val_substs]
  rw [substs_disj_substItr φ.isSemiformula w.isSemitermVec v.isSemitermVec]; rfl

@[simp] lemma substItrConj_shift
    (w : SemitermVec V ℒₒᵣ m n) (φ : Semiformula V ℒₒᵣ (m + 1)) (z : V) :
    (φ.substItrConj w z).shift = φ.shift.substItrConj (Semiterm.shift⨟ w) z := by
  ext; simp only [substItrConj, val_shift, SemitermVec.val_shift]
  rw [shift_conj_substItr φ.isSemiformula w.isSemitermVec]; rfl

@[simp] lemma substItrDisj_shift
    (w : SemitermVec V ℒₒᵣ m n) (φ : Semiformula V ℒₒᵣ (m + 1)) (z : V) :
    (φ.substItrDisj w z).shift = φ.shift.substItrDisj (Semiterm.shift⨟ w) z := by
  ext; simp only [substItrDisj, val_shift, SemitermVec.val_shift]
  rw [shift_disj_substItr φ.isSemiformula w.isSemitermVec]; rfl

@[simp] lemma substItrConj_free
    (w : SemitermVec V ℒₒᵣ m 1) (φ : Semiformula V ℒₒᵣ (m + 1)) (z : V) :
    (φ.substItrConj w z).free = φ.shift.substItrConj (Semiterm.free⨟ w) z := by
  unfold free; simp [Matrix.vecMap_vecMap_comp']; rfl

@[simp] lemma substItrDisj_free
    (w : SemitermVec V ℒₒᵣ m 1) (φ : Semiformula V ℒₒᵣ (m + 1)) (z : V) :
    (φ.substItrDisj w z).free = φ.shift.substItrDisj (Semiterm.free⨟ w) z := by
  unfold free; simp [Matrix.vecMap_vecMap_comp']; rfl

end Semiformula

end typed_formula

/-
section typed_isfvfree

namespace Semiformula

def FVFree (φ : Semiformula V L n) : Prop := L.IsFVFree n φ.val

lemma FVFree.iff {φ : Semiformula V L n} : φ.FVFree ↔ φ.shift = φ := by
  simp [FVFree, Language.IsFVFree, ext_iff]

@[simp] lemma Fvfree.verum : (⊤ : Semiformula V L n).FVFree := by simp [FVFree]

@[simp] lemma Fvfree.falsum : (⊥ : Semiformula V L n).FVFree := by simp [FVFree]

@[simp] lemma Fvfree.and {φ ψ : Semiformula V L n} :
    (φ ⋏ ψ).FVFree ↔ φ.FVFree ∧ ψ.FVFree := by
  simp [FVFree.iff, FVFree.iff]

@[simp] lemma Fvfree.or {φ ψ : Semiformula V L n} : (φ ⋎ ψ).FVFree ↔ φ.FVFree ∧ ψ.FVFree := by
  simp [FVFree.iff]

@[simp] lemma Fvfree.neg {φ : Semiformula V L n} : (∼φ).FVFree ↔ φ.FVFree := by
  simp [FVFree.iff]

@[simp] lemma Fvfree.all {φ : Semiformula V L (n + 1)} : ∀¹ φ.FVFree ↔ φ.FVFree := by
  simp [FVFree.iff]

@[simp] lemma Fvfree.exs {φ : Semiformula V L (n + 1)} : ∃¹ φ.FVFree ↔ φ.FVFree := by
  simp [FVFree.iff]

@[simp] lemma Fvfree.imp {φ ψ : Semiformula V L n} : (φ 🡒 ψ).FVFree ↔ φ.FVFree ∧ ψ.FVFree := by
  simp [FVFree.iff]

end Semiformula

end typed_isfvfree
-/

open Bootstrapping.Arithmetic

variable {k n m : ℕ}

noncomputable def Semiterm.equals (t u : Semiterm V ℒₒᵣ n) : Semiformula V ℒₒᵣ n :=
  ⟨t.val ^= u.val, by simp [qqEQ]⟩

noncomputable def Semiterm.notEquals (t u : Semiterm V ℒₒᵣ n) : Semiformula V ℒₒᵣ n :=
  ⟨t.val ^≠ u.val, by simp [qqNEQ]⟩

noncomputable def Semiterm.lessThan (t u : Semiterm V ℒₒᵣ n) : Semiformula V ℒₒᵣ n :=
  ⟨t.val ^< u.val, by simp [qqLT]⟩

noncomputable def Semiterm.notLessThan (t u : Semiterm V ℒₒᵣ n) : Semiformula V ℒₒᵣ n :=
  ⟨t.val ^≮ u.val, by simp [qqNLT]⟩

scoped infix:46 " ≐ " => Semiterm.equals

scoped infix:46 " ≉ " => Semiterm.notEquals

scoped infix:46 " <' " => Semiterm.lessThan

scoped infix:46 " ≮' " => Semiterm.notLessThan

noncomputable def Semiformula.ball (t : Semiterm V ℒₒᵣ n) (φ : Semiformula V ℒₒᵣ (n + 1)) :
    Semiformula V ℒₒᵣ n :=
  ∀¹ ((Semiterm.bvar 0 ≮' t.bShift) ⋎ φ)

noncomputable def Semiformula.bexs (t : Semiterm V ℒₒᵣ n) (φ : Semiformula V ℒₒᵣ (n + 1)) :
    Semiformula V ℒₒᵣ n :=
  ∃¹ ((Semiterm.bvar 0 <' t.bShift) ⋏ φ)

namespace Arithmetic

-- `Arithmetic` is intentionally re-opened here even though the ambient namespace
-- already contains it; renaming would break the widely-used public API
-- (`Bootstrapping.Arithmetic.*`). Suppress the new dupNamespace linter for the
-- declarations in this namespace (the option is scoped by `namespace`/`end` and
-- reverts automatically at `end Arithmetic`).
set_option linter.dupNamespace false

variable {n m : ℕ}

@[simp] lemma rel_eq_eq (v : Fin 2 → Semiterm V ℒₒᵣ n) :
    Semiformula.rel (Language.Eq.eq : (ℒₒᵣ).Rel 2) v = (v 0 ≐ v 1) := by
  ext; rfl

@[simp] lemma nrel_eq_eq (v : Fin 2 → Semiterm V ℒₒᵣ n) :
    Semiformula.nrel (Language.Eq.eq : (ℒₒᵣ).Rel 2) v = (v 0 ≉ v 1) := by
  ext; rfl

@[simp] lemma rel_lt_eq (v : Fin 2 → Semiterm V ℒₒᵣ n) :
    Semiformula.rel (Language.LT.lt : (ℒₒᵣ).Rel 2) v = (v 0 <' v 1) := by
  ext; rfl

@[simp] lemma nrel_lt_eq (v : Fin 2 → Semiterm V ℒₒᵣ n) :
    Semiformula.nrel (Language.LT.lt : (ℒₒᵣ).Rel 2) v = (v 0 ≮' v 1) := by
  ext; rfl

@[simp] lemma val_equals (t u : Semiterm V ℒₒᵣ n) : (t ≐ u).val = t.val ^= u.val := rfl
@[simp] lemma val_notEquals (t u : Semiterm V ℒₒᵣ n) : (t ≉ u).val = t.val ^≠ u.val := rfl
@[simp] lemma val_lessThan (t u : Semiterm V ℒₒᵣ n) : (t <' u).val = t.val ^< u.val := rfl
@[simp] lemma val_notLessThan (t u : Semiterm V ℒₒᵣ n) : (t ≮' u).val = t.val ^≮ u.val := rfl

@[simp] lemma equals_iff {t₁ t₂ u₁ u₂ : Semiterm V ℒₒᵣ n} :
    (t₁ ≐ u₁) = (t₂ ≐ u₂) ↔ t₁ = t₂ ∧ u₁ = u₂ := by
  simp [Semiformula.ext_iff, Semiterm.ext_iff, qqEQ]

@[simp] lemma notequals_iff {t₁ t₂ u₁ u₂ : Semiterm V ℒₒᵣ n} :
    (t₁ ≉ u₁) = (t₂ ≉ u₂) ↔ t₁ = t₂ ∧ u₁ = u₂ := by
  simp [Semiformula.ext_iff, Semiterm.ext_iff, qqNEQ]

@[simp] lemma lessThan_iff {t₁ t₂ u₁ u₂ : Semiterm V ℒₒᵣ n} :
    (t₁ <' u₁) = (t₂ <' u₂) ↔ t₁ = t₂ ∧ u₁ = u₂ := by
  simp [Semiformula.ext_iff, Semiterm.ext_iff, qqLT]

@[simp] lemma notLessThan_iff {t₁ t₂ u₁ u₂ : Semiterm V ℒₒᵣ n} :
    (t₁ ≮' u₁) = (t₂ ≮' u₂) ↔ t₁ = t₂ ∧ u₁ = u₂ := by
  simp [Semiformula.ext_iff, Semiterm.ext_iff, qqNLT]

@[simp] lemma neg_equals (t₁ t₂ : Semiterm V ℒₒᵣ n) :
    ∼(t₁ ≐ t₂) = (t₁ ≉ t₂) := by
  ext; simp [Semiterm.equals, Semiterm.notEquals, qqEQ, qqNEQ]

@[simp] lemma neg_notEquals (t₁ t₂ : Semiterm V ℒₒᵣ n) :
    ∼(t₁ ≉ t₂) = (t₁ ≐ t₂) := by
  ext; simp [Semiterm.equals, Semiterm.notEquals, qqEQ, qqNEQ]

@[simp] lemma neg_lessThan (t₁ t₂ : Semiterm V ℒₒᵣ n) :
    ∼(t₁ <' t₂) = (t₁ ≮' t₂) := by
  ext; simp [Semiterm.lessThan, Semiterm.notLessThan, qqLT, qqNLT]

@[simp] lemma neg_notLessThan (t₁ t₂ : Semiterm V ℒₒᵣ n) :
    ∼(t₁ ≮' t₂) = (t₁ <' t₂) := by
  ext; simp [Semiterm.lessThan, Semiterm.notLessThan, qqLT, qqNLT]

@[simp] lemma shift_equals (t₁ t₂ : Semiterm V ℒₒᵣ n) :
    (t₁ ≐ t₂).shift = (t₁.shift ≐ t₂.shift) := by
  ext; simp [Semiterm.equals, Semiterm.shift, Semiformula.shift, qqEQ]

@[simp] lemma shift_notEquals (t₁ t₂ : Semiterm V ℒₒᵣ n) :
    (t₁ ≉ t₂).shift = (t₁.shift ≉ t₂.shift) := by
  ext; simp [Semiterm.notEquals, Semiterm.shift, Semiformula.shift, qqNEQ]

@[simp] lemma shift_lessThan (t₁ t₂ : Semiterm V ℒₒᵣ n) :
    (t₁ <' t₂).shift = (t₁.shift <' t₂.shift) := by
  ext; simp [Semiterm.lessThan, Semiterm.shift, Semiformula.shift, qqLT]

@[simp] lemma shift_notLessThan (t₁ t₂ : Semiterm V ℒₒᵣ n) :
    (t₁ ≮' t₂).shift = (t₁.shift ≮' t₂.shift) := by
  ext; simp [Semiterm.notLessThan, Semiterm.shift, Semiformula.shift, qqNLT]

@[simp] lemma substs_equals (w : SemitermVec V ℒₒᵣ n m) (t₁ t₂ : Semiterm V ℒₒᵣ n) :
    (t₁ ≐ t₂).subst w = (t₁.subst w ≐ t₂.subst w) := by
  ext; simp [Semiterm.equals, Semiterm.subst, Semiformula.subst, qqEQ]

@[simp] lemma substs_notEquals (w : SemitermVec V ℒₒᵣ n m) (t₁ t₂ : Semiterm V ℒₒᵣ n) :
    (t₁ ≉ t₂).subst w = (t₁.subst w ≉ t₂.subst w) := by
  ext; simp [Semiterm.notEquals, Semiterm.subst, Semiformula.subst, qqNEQ]

@[simp] lemma substs_lessThan (w : SemitermVec V ℒₒᵣ n m) (t₁ t₂ : Semiterm V ℒₒᵣ n) :
    (t₁ <' t₂).subst w = (t₁.subst w <' t₂.subst w) := by
  ext; simp [Semiterm.lessThan, Semiterm.subst, Semiformula.subst, qqLT]

@[simp] lemma substs_notLessThan (w : SemitermVec V ℒₒᵣ n m) (t₁ t₂ : Semiterm V ℒₒᵣ n) :
    (t₁ ≮' t₂).subst w = (t₁.subst w ≮' t₂.subst w) := by
  ext; simp [Semiterm.notLessThan, Semiterm.subst, Semiformula.subst, qqNLT]

@[simp] lemma val_ball (t : Semiterm V ℒₒᵣ n) (φ : Semiformula V ℒₒᵣ (n + 1)) :
    (φ.ball t).val = ^∀ (^#0 ^≮ termBShift ℒₒᵣ t.val) ^⋎ φ.val := by
  simp [Semiformula.ball]

@[simp] lemma val_bexs (t : Semiterm V ℒₒᵣ n) (φ : Semiformula V ℒₒᵣ (n + 1)) :
    (φ.bexs t).val = ^∃ (^#0 ^< termBShift ℒₒᵣ t.val) ^⋏ φ.val := by
  simp [Semiformula.bexs]

lemma neg_ball (t : Semiterm V ℒₒᵣ n) (φ : Semiformula V ℒₒᵣ (n + 1)) :
    ∼(φ.ball t) = (∼φ).bexs t := by
  ext; simp [neg_all, neg_or, qqNLT, qqLT, t.isSemiterm.termBShift.isUTerm]

lemma neg_bexs (t : Semiterm V ℒₒᵣ n) (φ : Semiformula V ℒₒᵣ (n + 1)) :
    ∼(φ.bexs t) = (∼φ).ball t := by
  ext; simp [neg_ex, neg_and, qqNLT, qqLT, t.isSemiterm.termBShift.isUTerm]

@[simp] lemma shifts_ball (t : Semiterm V ℒₒᵣ n) (φ : Semiformula V ℒₒᵣ (n + 1)) :
    (φ.ball t).shift = φ.shift.ball t.shift := by
  simp [Semiformula.ball, Semiterm.bShift_shift_comm]

@[simp] lemma shifts_bexs (t : Semiterm V ℒₒᵣ n) (φ : Semiformula V ℒₒᵣ (n + 1)) :
    (φ.bexs t).shift = φ.shift.bexs t.shift := by
  simp [Semiformula.bexs, Semiterm.bShift_shift_comm]

@[simp] lemma substs_ball (w : SemitermVec V ℒₒᵣ n m) (t : Semiterm V ℒₒᵣ n)
    (φ : Semiformula V ℒₒᵣ (n + 1)) :
    (φ.ball t).subst w = (φ.subst w.q).ball (t.subst w) := by
  simp [Semiformula.ball]

@[simp] lemma substs_bexs (w : SemitermVec V ℒₒᵣ n m) (t : Semiterm V ℒₒᵣ n)
    (φ : Semiformula V ℒₒᵣ (n + 1)) :
    (φ.bexs t).subst w = (φ.subst w.q).bexs (t.subst w) := by
  simp [Semiformula.bexs]

end Arithmetic

lemma Semiformula.ball_eqss_imp (t : Semiterm V ℒₒᵣ n) (φ : Semiformula V ℒₒᵣ (n + 1)) :
    φ.ball t = ∀¹ ((Semiterm.bvar 0 <' t.bShift) 🡒 φ) := by simp [Semiformula.ball, imp_def]

end FFL.FirstOrder.Arithmetic.Bootstrapping
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Coding (from Vendor/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Term/Coding.lean) -/


section
open Encodable FFL FirstOrder Arithmetic PeanoMinus Bootstrapping

namespace FFL.FirstOrder.Semiterm

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

variable (V) {n : ℕ}

noncomputable def typedQuote : SyntacticSemiterm L n → Bootstrapping.Semiterm V L n
  |       #x => Bootstrapping.Semiterm.bvar x
  |       &x => Bootstrapping.Semiterm.fvar x
  | func f v => Bootstrapping.Semiterm.func f fun i ↦ (v i).typedQuote

noncomputable instance : GödelQuote (SyntacticSemiterm L n) (Bootstrapping.Semiterm V L n) where
  quote := typedQuote V

variable {V}

@[simp] lemma typed_quote_bvar (x : Fin n) :
    (⌜(#x : SyntacticSemiterm L n)⌝ : Bootstrapping.Semiterm V L n) =
      Bootstrapping.Semiterm.bvar x := rfl

@[simp] lemma typed_quote_fvar (x : ℕ) :
    (⌜(&x : SyntacticSemiterm L n)⌝ : Bootstrapping.Semiterm V L n) =
      Bootstrapping.Semiterm.fvar ↑x := rfl

@[simp] lemma typed_quote_func {k : ℕ} (f : L.Func k) (v : Fin k → SyntacticSemiterm L n) :
    (⌜func f v⌝ : Bootstrapping.Semiterm V L n) = Bootstrapping.Semiterm.func f fun i ↦ ⌜v i⌝ := rfl

@[simp] lemma typed_quote_shift (t : SyntacticSemiterm L n) :
    (⌜Rew.shift t⌝ : Bootstrapping.Semiterm V L n) =
      Bootstrapping.Semiterm.shift (⌜t⌝ : Bootstrapping.Semiterm V L n) := by
  induction t <;> simp [Rew.func, *]; rfl

@[simp] lemma typed_quote_bShift (t : SyntacticSemiterm L n) :
    (⌜Rew.bShift t⌝ : Bootstrapping.Semiterm V L (n + 1)) =
      Bootstrapping.Semiterm.bShift (⌜t⌝ : Bootstrapping.Semiterm V L n) := by
  induction t <;> simp [Rew.func, *]; rfl

@[simp] lemma typed_quote_substs {n m} (t : SyntacticSemiterm L n)
    (w : Fin n → SyntacticSemiterm L m) :
    (⌜Rew.subst w t⌝ : Bootstrapping.Semiterm V L m) =
      Bootstrapping.Semiterm.subst (fun i ↦ ⌜w i⌝) ⌜t⌝ := by
  induction t <;> simp [Rew.func, *]; rfl

open Bootstrapping.Arithmetic

@[simp] lemma typed_quote_add (t u : SyntacticSemiterm ℒₒᵣ n) :
    (⌜((Semiterm.Operator.Add.add.operator ![(t), (u)]) : SyntacticSemiterm ℒₒᵣ n)⌝ : Bootstrapping.Semiterm V ℒₒᵣ n) = ⌜t⌝ + ⌜u⌝ := rfl

@[simp] lemma typed_quote_mul (t u : SyntacticSemiterm ℒₒᵣ n) :
    (⌜((Semiterm.Operator.Mul.mul.operator ![(t), (u)]) : SyntacticSemiterm ℒₒᵣ n)⌝ : Bootstrapping.Semiterm V ℒₒᵣ n) = ⌜t⌝ * ⌜u⌝ := rfl

lemma typed_quote_numeral_eq_numeral_one :
    (⌜((1 : ℕ) : SyntacticSemiterm ℒₒᵣ n)⌝ : Bootstrapping.Semiterm V ℒₒᵣ n) = typedNumeral 1 := by
  simp [Bootstrapping.Arithmetic.typedNumeral,
    Bootstrapping.Arithmetic.one, Bootstrapping.Arithmetic.qqFunc_absolute, qqFuncN_eq_qqFunc]
  rfl

@[simp] lemma typed_quote_numeral_eq_numeral (k : ℕ) :
    (⌜(↑k : SyntacticSemiterm ℒₒᵣ n)⌝ : Bootstrapping.Semiterm V ℒₒᵣ n) = typedNumeral ↑k := by
  match k with
  |         0 =>
    simp [Bootstrapping.Arithmetic.typedNumeral,
      Bootstrapping.Arithmetic.zero, Bootstrapping.Arithmetic.qqFunc_absolute, qqFuncN_eq_qqFunc]
    rfl
  |         1 => simp [typed_quote_numeral_eq_numeral_one]
  | k + 1 + 1 =>
    calc (⌜(↑(k + 1 + 1) : SyntacticSemiterm ℒₒᵣ n)⌝ : Bootstrapping.Semiterm V ℒₒᵣ n)
      _ = ⌜(↑(k + 1) : SyntacticSemiterm ℒₒᵣ n)⌝ + ⌜((1 : ℕ) : SyntacticSemiterm ℒₒᵣ n)⌝ := rfl
      _ = typedNumeral ↑(k + 1) + typedNumeral 1 := by
        simp [typed_quote_numeral_eq_numeral (k + 1), typed_quote_numeral_eq_numeral_one]
      _ = typedNumeral (↑k + 1 + 1)              := by simp

lemma typed_quote_inj {t u : SyntacticSemiterm L n} :
    (⌜t⌝ : Bootstrapping.Semiterm V L n) = ⌜u⌝ → t = u :=
  match t, u with
  |         #x,         #y => by simp
  |         &x,         &y => by simp
  | func f₁ v₁, func f₂ v₂ => by
    simp only [typed_quote_func, Bootstrapping.Semiterm.func, Semiterm.mk.injEq, qqFunc_inj,
      Nat.cast_inj, func.injEq, and_imp]
    rintro rfl
    simp only [quote_func_inj, heq_eq_eq, true_and]
    rintro rfl
    suffices ((fun i ↦ ⌜v₁ i⌝) = fun i ↦ ⌜v₂ i⌝) → v₁ = v₂ by
      simpa [←SemitermVec.val_inj]
    intro h
    ext i
    exact typed_quote_inj (congr_fun h i)
  |         #_,         &_
  |         #_,   func _ _
  |         &_,         #_
  |         &_,   func _ _
  |   func _ _,         #_
  |   func _ _,         &_ => by
    simp [Bootstrapping.Semiterm.bvar, Bootstrapping.Semiterm.fvar, Bootstrapping.Semiterm.func,
      qqBvar, qqFvar, qqFunc]

@[simp] lemma typed_quote_inj_iff {t u : SyntacticSemiterm L n} :
    (⌜t⌝ : Bootstrapping.Semiterm V L n) = ⌜u⌝ ↔ t = u := ⟨typed_quote_inj, by rintro rfl; rfl⟩

noncomputable instance : GödelQuote (SyntacticSemiterm L n) V where
  quote t := (⌜t⌝ : Bootstrapping.Semiterm V L n).val

theorem quote_def (t : SyntacticSemiterm L n) :
    (⌜t⌝ : V) = (⌜t⌝ : Bootstrapping.Semiterm V L n).val := rfl

private lemma quote_eq_encode'_aux {k : ℕ} (v : Fin k → Semiterm L ℕ n)
    (H : ∀ i, (⌜v i⌝ : Bootstrapping.Semiterm V L n).val = encode ↑(v i)) :
    (SemitermVec.val fun i ↦ (⌜v i⌝ : Bootstrapping.Semiterm V L n)) =
      ↑(Matrix.vecToNat fun i ↦ encode (v i)) := by
  induction k
  case zero => simp
  case succ k ih =>
    suffices
        (⌜v 0⌝ : Bootstrapping.Semiterm V L n).val = encode ↑(v 0) ∧
        SemitermVec.val (fun i ↦ ⌜v i.succ⌝) = ↑(Matrix.vecToNat fun i ↦ encode (v i.succ) : V) by
      simpa [Matrix.vecToNat, coe_pair_eq_pair_coe, adjoin_def, Matrix.vecHead, Matrix.vecTail,
        Function.comp_def]
    constructor
    · exact H 0
    · exact ih (fun i ↦ v i.succ) (fun i ↦ by simpa using H i.succ)

lemma quote_eq_encode (t : SyntacticSemiterm L n) : (⌜t⌝ : V) = ↑(encode t) := by
  match t with
  |       #x => simp [quote_def, encode_eq_toNat, toNat, qqBvar, coe_pair_eq_pair_coe]
  |       &x => simp [quote_def, encode_eq_toNat, toNat, qqFvar, coe_pair_eq_pair_coe]
  | func f v =>
    suffices (⌜f⌝ : V) = ↑(encode f) ∧
        (SemitermVec.val (V := V) fun i ↦ ⌜v i⌝) = ↑(Matrix.vecToNat fun i ↦ encode (v i)) by
      simpa [quote_def, encode_eq_toNat, toNat, Bootstrapping.Semiterm.func, qqFunc,
        coe_pair_eq_pair_coe]
    constructor
    · rfl
    · exact quote_eq_encode'_aux _ fun i ↦ quote_eq_encode (v i)

lemma quote_eq_encode' {k : ℕ} (v : Fin k → Semiterm L ℕ n) :
    (SemitermVec.val fun i ↦ (⌜v i⌝ : Bootstrapping.Semiterm V L n)) =
      ↑(Matrix.vecToNat fun i ↦ encode (v i)) :=
  quote_eq_encode'_aux _ fun i ↦ quote_eq_encode (v i)

lemma quote_eq_encode_standard (t : SyntacticSemiterm L n) : (⌜t⌝ : ℕ) = encode t := by
  simp [quote_eq_encode]

lemma coe_quote_eq_quote (t : SyntacticSemiterm L n) : (↑(⌜t⌝ : ℕ) : V) = ⌜t⌝ := by
  simp [quote_eq_encode]

lemma coe_quote_eq_quote' (t : SyntacticSemiterm L n) :
    (↑(⌜t⌝ : Bootstrapping.Semiterm ℕ L n).val : V) = (⌜t⌝ : Bootstrapping.Semiterm V L n).val :=
  coe_quote_eq_quote t

@[simp] lemma quote_bvar (x : Fin n) : (⌜(#x : SyntacticSemiterm L n)⌝ : V) = ^#↑x := rfl

@[simp] lemma quote_fvar (x : ℕ) : (⌜(&x : SyntacticSemiterm L n)⌝ : V) = ^&↑x := rfl

@[simp] lemma quote_func {k : ℕ} (f : L.Func k) (v : Fin k → SyntacticSemiterm L n) :
    (⌜func f v⌝ : V) =
      ^func ↑k ⌜f⌝ (SemitermVec.val fun i ↦ (⌜v i⌝ : Bootstrapping.Semiterm V L n)) := rfl

variable (V)

noncomputable instance : GödelQuote (ClosedSemiterm L n) (Bootstrapping.Semiterm V L n) where
  quote t := ⌜(Rew.emb t : SyntacticSemiterm L n)⌝

variable {V}

theorem empty_typed_quote_def (t : ClosedSemiterm L n) :
    (⌜t⌝ : Bootstrapping.Semiterm V L n) = ⌜(Rew.emb t : SyntacticSemiterm L n)⌝ := rfl

@[simp] lemma empty_typed_quote_bvar (x : Fin n) :
    (⌜(#x : ClosedSemiterm L n)⌝ : Bootstrapping.Semiterm V L n) =
      Bootstrapping.Semiterm.bvar x := rfl

@[simp] lemma empty_typed_quote_func {k : ℕ} (f : L.Func k) (v : Fin k → ClosedSemiterm L n) :
    (⌜func f v⌝ : Bootstrapping.Semiterm V L n) = Bootstrapping.Semiterm.func f fun i ↦ ⌜v i⌝ := rfl

@[simp] lemma empty_typed_quote_add (t u : ClosedSemiterm ℒₒᵣ n) :
    (⌜((Semiterm.Operator.Add.add.operator ![(t), (u)]) : ClosedSemiterm ℒₒᵣ n)⌝ : Bootstrapping.Semiterm V ℒₒᵣ n) = ⌜t⌝ + ⌜u⌝ := rfl

@[simp] lemma empty_typed_quote_mul (t u : ClosedSemiterm ℒₒᵣ n) :
    (⌜((Semiterm.Operator.Mul.mul.operator ![(t), (u)]) : ClosedSemiterm ℒₒᵣ n)⌝ : Bootstrapping.Semiterm V ℒₒᵣ n) = ⌜t⌝ * ⌜u⌝ := rfl

@[simp] lemma empty_typed_quote_numeral_eq_numeral (k : ℕ) :
    (⌜(↑k : ClosedSemiterm ℒₒᵣ n)⌝ : Bootstrapping.Semiterm V ℒₒᵣ n) = typedNumeral ↑k := by
  simp [empty_typed_quote_def]

noncomputable instance : GödelQuote (ClosedSemiterm L n) V where
  quote t := ⌜(Rew.emb t : SyntacticSemiterm L n)⌝

lemma empty_quote_def (t : ClosedSemiterm L n) :
    (⌜t⌝ : V) = ⌜(Rew.emb t : SyntacticSemiterm L n)⌝ := rfl

theorem empty_quote_eq (t : ClosedSemiterm L n) :
    (⌜t⌝ : V) = (⌜t⌝ : Bootstrapping.Semiterm V L n).val := rfl

lemma empty_quote_eq_encode (t : ClosedSemiterm L n) : (⌜t⌝ : V) = ↑(encode t) := by
  simp [empty_quote_def, quote_eq_encode]

@[simp] lemma empty_quote_isUTerm (t : ClosedSemiterm L n) : IsUTerm L (⌜t⌝ : V) := by
  simp [empty_quote_eq]

@[simp] lemma empty_quote_bvar (x : Fin n) : (⌜(#x : ClosedSemiterm L n)⌝ : V) = ^#↑x := rfl

@[simp] lemma empty_quote_bShift (t : ClosedSemiterm L n) :
    (⌜Rew.bShift t⌝ : V) = termBShift L ⌜t⌝ := by
  simp [empty_quote_def, ← Rew.emb_bShift_term, quote_def]

@[simp] lemma coe_quote {ξ n m} (t : SyntacticSemiterm L n) :
    ↑(⌜t⌝ : ℕ) = (⌜t⌝ : ArithmeticSemiterm ξ m) := by
  simp [gödelNumber'_def, quote_eq_encode]

@[simp] lemma coe_empty_quote {ξ n m} (t : ClosedSemiterm L n) :
    ↑(⌜t⌝ : ℕ) = (⌜t⌝ : ArithmeticSemiterm ξ m) := by
  simp [gödelNumber'_def, empty_quote_eq_encode]

lemma quote_castLE (t : SyntacticSemiterm L n) :
    ∀ {n' : ℕ} (h : n ≤ n'), (⌜(Rew.castLE h t : SyntacticSemiterm L n')⌝ : V) = ⌜t⌝ := by
  induction t with
  | bvar x => intro n' h; simp
  | fvar x => intro n' h; simp
  | func f v ih =>
      intro n' h
      simp only [Rew.func, quote_func, SemitermVec.val]
      congr 2; funext i; exact ih i h

omit [L.Encodable] [L.LORDefinable] in
lemma freeVariables_castLE (t : SyntacticSemiterm L n) :
    ∀ {n' : ℕ} (h : n ≤ n'),
      (Rew.castLE h t : SyntacticSemiterm L n').freeVariables = t.freeVariables := by
  induction t with
  | bvar x => intro n' h; simp
  | fvar x => intro n' h; simp
  | func f v ih =>
      intro n' h
      simp only [Rew.func, freeVariables_func]
      apply Finset.biUnion_congr rfl
      intro i _; exact ih i h

end FFL.FirstOrder.Semiterm

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open Encodable FirstOrder

set_option backward.isDefEq.respectTransparency false in
lemma mem_iff_mem_bitIndices {x s : ℕ} : x ∈ s ↔ x ∈ s.bitIndices := by
  induction s using Nat.binaryRec generalizing x
  case zero => simp
  case bit b s ih =>
    cases b
    · simp only [Nat.bit_false_apply, Nat.bitIndices_two_mul, List.mem_map, Nat.mem_bitIndices]
      cases x with
      | zero => simp
      | succ x => simp [ih]
    · simp only [Nat.bit_true_apply, Nat.bitIndices_two_mul_add_one, List.mem_cons, List.mem_map,
        Nat.mem_bitIndices]
      cases x with
      | zero => simp
      | succ x => simp [ih]

lemma nat_mem_iff {x s : ℕ} : x ∈ s ↔ s / 2 ^ x % 2 = 1 := by
  simp [mem_iff_mem_bitIndices, Nat.testBit_eq_decide_div_mod_eq]

lemma nat_insert_eq (x s : ℕ) :
    (insert x s : ℕ) = if s / 2 ^ x % 2 = 1 then s else s + 2 ^ x := by
  simp [insert_eq, bitInsert, exp_nat_eq_two_pow, nat_mem_iff]

variable {L : Language} [L.Encodable] [L.LORDefinable]

lemma IsSemiterm.sound {n t : ℕ} (ht : IsSemiterm L n t) :
    ∃ T : FirstOrder.SyntacticSemiterm L n, ⌜T⌝ = t := by
  induction t using Nat.strongRec
  case ind t ih =>
    rcases ht.case with (⟨z, hz, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, hf, hv, rfl⟩)
    · exact ⟨#⟨z, hz⟩, by simp⟩
    · exact ⟨&x, by simp [Semiterm.quote_fvar]⟩
    · have : ∀ i : Fin k, ∃ t : FirstOrder.SyntacticSemiterm L n, ⌜t⌝ = v.[i] := fun i ↦
        ih v.[i] (nth_lt_qqFunc_of_lt (by simp [hv.lh])) (hv.nth i.prop)
      choose v' hv' using this
      have : ∃ F, encode F = f :=
        isFunc_quote_quote (V := ℕ) (L := L) (x := f) (k := k) |>.mp (by simp [hf])
      rcases this with ⟨f, rfl⟩
      refine ⟨FirstOrder.Semiterm.func f v', ?_⟩
      suffices SemitermVec.val (fun i ↦ ⌜v' i⌝) = v by simpa [Semiterm.quote_func, quote_func_def]
      apply nth_ext' k (by simp) (by simp [hv.lh])
      intro i hik
      let j : Fin k := ⟨i, hik⟩
      calc
        (SemitermVec.val fun i ↦ ⌜v' i⌝).[i] = (SemitermVec.val fun i ↦ ⌜v' i⌝).[↑j] := rfl
        _                                    = ⌜v' j⌝ := by
          simpa [Semiterm.quote_def] using
            SemitermVec.val_nth_eq (fun i ↦ (⌜v' i⌝ : Bootstrapping.Semiterm ℕ L n)) j
        _                                    = v.[i] := hv' j

end FFL.FirstOrder.Arithmetic.Bootstrapping
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Coding (from Vendor/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Formula/Coding.lean) -/


section
open Encodable FFL FirstOrder Arithmetic Bootstrapping

namespace FFL

class LCWQIsoGödelQuote (α β : ℕ → Type*) [LCWQ α] [LCWQ β] where
  gq : ∀ n, GödelQuote (α n) (β n)
  top {n} : ⌜(⊤ : α n)⌝ = (⊤ : β n)
  bot {n} : ⌜(⊥ : α n)⌝ = (⊥ : β n)
  and {n} (φ ψ : α n) : (⌜φ ⋏ ψ⌝ : β n) = ⌜φ⌝ ⋏ ⌜ψ⌝
  or {n} (φ ψ : α n) : (⌜φ ⋎ ψ⌝ : β n) = ⌜φ⌝ ⋎ ⌜ψ⌝
  imply {n} (φ ψ : α n) : (⌜φ 🡒 ψ⌝ : β n) = ⌜φ⌝ 🡒 ⌜ψ⌝
  neg {n} (φ : α n) : (⌜∼φ⌝ : β n) = ∼⌜φ⌝
  all {n} (φ : α (n + 1)) : (⌜∀¹ φ⌝ : β n) = ∀¹ ⌜φ⌝
  exs {n} (φ : α (n + 1)) : (⌜∃¹ φ⌝ : β n) = ∃¹ ⌜φ⌝

namespace LCWQIsoGödelQuote

attribute [simp] top bot and or imply neg all exs

variable {α β : ℕ → Type*} [LCWQ α] [LCWQ β] [LCWQIsoGödelQuote α β] {n : ℕ}

instance (n : ℕ) : GödelQuote (α n) (β n) := gq n

@[simp] lemma iff (φ ψ : α n) : (⌜φ 🡘 ψ⌝ : β n) = ⌜φ⌝ 🡘 ⌜ψ⌝ := by simp [LogicalConnective.iff]

@[simp] lemma ball (φ : α (n + 1)) (ψ : α (n + 1)) :
    (⌜∀¹[φ] ψ⌝ : β n)  = ∀¹[⌜φ⌝] ⌜ψ⌝ := by simp [FFL.FirstOrder.ball]

@[simp] lemma bexs (φ : α (n + 1)) (ψ : α (n + 1)) :
    (⌜∃¹[φ] ψ⌝ : β n)  = ∃¹[⌜φ⌝] ⌜ψ⌝ := by simp [FFL.FirstOrder.bexs]

end LCWQIsoGödelQuote

end FFL

namespace FFL

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

namespace FirstOrder.Semiformula

variable (V) {n : ℕ}

noncomputable def typedQuote {n} : Semiproposition L n → Bootstrapping.Semiformula V L n
  |  rel R v => Bootstrapping.Semiformula.rel R fun i ↦ ⌜v i⌝
  | nrel R v => Bootstrapping.Semiformula.nrel R fun i ↦ ⌜v i⌝
  |        ⊤ => ⊤
  |        ⊥ => ⊥
  |    φ ⋏ ψ => φ.typedQuote ⋏ ψ.typedQuote
  |    φ ⋎ ψ => φ.typedQuote ⋎ ψ.typedQuote
  |     ∀¹ φ => ∀¹ φ.typedQuote
  |     ∃¹ φ => ∃¹ φ.typedQuote

variable {V}

lemma typedQuote_neg {n} (φ : Semiproposition L n) : (∼φ).typedQuote V = ∼(φ.typedQuote V) := by
  match φ with
  |  rel R v => simp [typedQuote]
  | nrel R v => simp [typedQuote]
  |        ⊤ => simp [typedQuote]
  |        ⊥ => simp [typedQuote]
  |    φ ⋏ ψ => simp [typedQuote, typedQuote_neg φ, typedQuote_neg ψ]
  |    φ ⋎ ψ => simp [typedQuote, typedQuote_neg φ, typedQuote_neg ψ]
  |     ∀¹ φ => simp [typedQuote, typedQuote_neg φ]
  |     ∃¹ φ => simp [typedQuote, typedQuote_neg φ]

noncomputable instance : LCWQIsoGödelQuote (Semiproposition L) (Bootstrapping.Semiformula V L) where
  gq _ := ⟨typedQuote V⟩
  top := rfl
  bot := rfl
  and _ _ := rfl
  or _ _ := rfl
  neg _ := by simpa [typedQuote] using! typedQuote_neg _
  imply _ _ := by
    simpa [Bootstrapping.Semiformula.imp_def, imp_eq, typedQuote] using! typedQuote_neg _
  all _ := rfl
  exs _ := rfl

@[simp] lemma typed_quote_rel {k} (R : L.Rel k) (v : Fin k → SyntacticSemiterm L n) :
    (⌜rel R v⌝ : Bootstrapping.Semiformula V L n) =
      Bootstrapping.Semiformula.rel R fun i ↦ ⌜v i⌝ := rfl

@[simp] lemma typed_quote_nrel {k} (R : L.Rel k) (v : Fin k → SyntacticSemiterm L n) :
    (⌜nrel R v⌝ : Bootstrapping.Semiformula V L n) =
      Bootstrapping.Semiformula.nrel R fun i ↦ ⌜v i⌝ := rfl

@[simp] lemma typed_quote_shift (φ : Semiproposition L n) :
    (⌜Rewriting.shift φ⌝ : Bootstrapping.Semiformula V L n) =
      Bootstrapping.Semiformula.shift ⌜φ⌝ := by
  induction φ using Semiformula.rec'
  case hrel => simp [*]; rfl
  case hnrel => simp [*]; rfl
  case hverum => simp
  case hfalsum => simp
  case hand => simp [*]
  case hor => simp [*]
  case hall φ ih => simp [*]
  case hexs φ ih => simp [*]

@[simp] lemma typed_quote_substs {n m} (w : Fin n → SyntacticSemiterm L m)
    (φ : Semiproposition L n) :
    (⌜φ ⇜ w⌝ : Bootstrapping.Semiformula V L m) =
      Bootstrapping.Semiformula.subst (fun i ↦ ⌜w i⌝) ⌜φ⌝ := by
  induction φ using Semiformula.rec' generalizing m
  case hrel => simp [*]; rfl
  case hnrel => simp [*]; rfl
  case hverum => simp
  case hfalsum => simp
  case hand => simp [*]
  case hor => simp [*]
  case hall φ ih =>
    simp [*, Rew.q_subst, Matrix.comp_vecCons']; rfl
  case hexs φ ih =>
    simp [*, Rew.q_subst, Matrix.comp_vecCons']; rfl

@[simp] lemma free_quote (φ : Semiproposition L 1) :
    (⌜Rewriting.free φ⌝ : Bootstrapping.Formula V L) = Bootstrapping.Semiformula.free ⌜φ⌝ := by
  rw [← LawfulSyntacticRewriting.app_subst_fbar_zero_comp_shift_eq_free, typed_quote_substs,
    typed_quote_shift]
  simp [Bootstrapping.Semiformula.free, Matrix.constant_eq_singleton]

open Bootstrapping.Arithmetic

@[simp] lemma typed_quote_eq (t u : SyntacticSemiterm ℒₒᵣ n) :
    (⌜((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(t), (u)]) : ArithmeticSemiproposition n)⌝ : Bootstrapping.Semiformula V ℒₒᵣ n) =
      (⌜t⌝ ≐ ⌜u⌝) := rfl

@[simp] lemma typed_quote_ne (t u : SyntacticSemiterm ℒₒᵣ n) :
    (⌜((@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(t), (u)])) : ArithmeticSemiproposition n)⌝ : Bootstrapping.Semiformula V ℒₒᵣ n) =
      (⌜t⌝ ≉ ⌜u⌝) := rfl

@[simp] lemma typed_quote_lt (t u : SyntacticSemiterm ℒₒᵣ n) :
    (⌜((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(t), (u)]) : ArithmeticSemiproposition n)⌝ : Bootstrapping.Semiformula V ℒₒᵣ n) =
      (⌜t⌝ <' ⌜u⌝) := rfl

@[simp] lemma typed_quote_nlt (t u : SyntacticSemiterm ℒₒᵣ n) :
    (⌜((@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(t), (u)])) : ArithmeticSemiproposition n)⌝ : Bootstrapping.Semiformula V ℒₒᵣ n) =
      (⌜t⌝ ≮' ⌜u⌝) := rfl

lemma ne_iff_val_ne (φ ψ : Bootstrapping.Semiformula V L n) : φ ≠ ψ ↔ φ.val ≠ ψ.val :=
  Iff.ne Semiformula.ext_iff

lemma typed_quote_inj {n} {φ₁ φ₂ : Semiproposition L n} :
    (⌜φ₁⌝ : Bootstrapping.Semiformula V L n) = ⌜φ₂⌝ → φ₁ = φ₂ :=
  match φ₁, φ₂ with
  | rel R₁ v₁, rel R₂ v₂ => by
    simp only [typed_quote_rel, Bootstrapping.Semiformula.rel, Semiformula.mk.injEq, qqRel_inj,
      Nat.cast_inj, rel.injEq, and_imp]
    rintro rfl
    simp only [quote_rel_inj, heq_eq_eq, true_and]
    rintro rfl
    suffices ((fun i ↦ ⌜v₁ i⌝) = fun i ↦ ⌜v₂ i⌝) → v₁ = v₂ by
      simpa [←SemitermVec.val_inj]
    intro h
    ext i
    exact Semiterm.typed_quote_inj (congr_fun h i)
  | nrel R₁ v₁, nrel R₂ v₂ => by
    simp only [typed_quote_nrel, Bootstrapping.Semiformula.nrel, Semiformula.mk.injEq, qqNRel_inj,
      Nat.cast_inj, nrel.injEq, and_imp]
    rintro rfl
    simp only [quote_rel_inj, heq_eq_eq, true_and]
    rintro rfl
    suffices ((fun i ↦ ⌜v₁ i⌝) = fun i ↦ ⌜v₂ i⌝) → v₁ = v₂ by
      simpa [←SemitermVec.val_inj]
    intro h
    ext i
    exact Semiterm.typed_quote_inj (congr_fun h i)
  |         ⊤,         ⊤ => by simp
  |         ⊥,         ⊥ => by simp
  |   φ₁ ⋏ ψ₁,   φ₂ ⋏ ψ₂ => by
    simp only [LCWQIsoGödelQuote.and, Bootstrapping.Semiformula.and_inj, and_inj, and_imp]
    intro hφ hψ
    refine ⟨typed_quote_inj hφ, typed_quote_inj hψ⟩
  |   φ₁ ⋎ ψ₁,   φ₂ ⋎ ψ₂ => by
    simp only [LCWQIsoGödelQuote.or, Bootstrapping.Semiformula.or_inj, or_inj, and_imp]
    intro hφ hψ
    refine ⟨typed_quote_inj hφ, typed_quote_inj hψ⟩
  |     ∀¹ φ₁,     ∀¹ φ₂ => by
    simp only [LCWQIsoGödelQuote.all, Bootstrapping.Semiformula.all_inj, all_inj]
    exact typed_quote_inj
  |     ∃¹ φ₁,     ∃¹ φ₂ => by
    simp only [LCWQIsoGödelQuote.exs, Bootstrapping.Semiformula.exs_inj, exs_inj]
    exact typed_quote_inj
  | rel _ _, nrel _ _ | rel _ _, ⊤ | rel _ _, ⊥ | rel _ _, _ ⋏ _ | rel _ _, _ ⋎ _
    | rel _ _, ∀¹ _ | rel _ _, ∃¹ _
  | nrel _ _, rel _ _ | nrel _ _, ⊤ | nrel _ _, ⊥ | nrel _ _, _ ⋏ _ | nrel _ _, _ ⋎ _
    | nrel _ _, ∀¹ _ | nrel _ _, ∃¹ _
  | ⊤, rel _ _ | ⊤, nrel _ _ | ⊤, ⊥ | ⊤, _ ⋏ _ | ⊤, _ ⋎ _ | ⊤, ∀¹ _ | ⊤, ∃¹ _
  | ⊥, rel _ _ | ⊥, nrel _ _ | ⊥, ⊤ | ⊥, _ ⋏ _ | ⊥, _ ⋎ _ | ⊥, ∀¹ _ | ⊥, ∃¹ _
  | _ ⋏ _, rel _ _ | _ ⋏ _, nrel _ _ | _ ⋏ _, ⊤ | _ ⋏ _, ⊥ | _ ⋏ _, _ ⋎ _
    | _ ⋏ _, ∀¹ _ | _ ⋏ _, ∃¹ _
  | _ ⋎ _, rel _ _ | _ ⋎ _, nrel _ _ | _ ⋎ _, ⊤ | _ ⋎ _, ⊥ | _ ⋎ _, _ ⋏ _
    | _ ⋎ _, ∀¹ _ | _ ⋎ _, ∃¹ _
  | ∀¹ _, rel _ _ | ∀¹ _, nrel _ _ | ∀¹ _, ⊤ | ∀¹ _, ⊥ | ∀¹ _, _ ⋏ _ | ∀¹ _, _ ⋎ _
    | ∀¹ _, ∃¹ _
  | ∃¹ _, rel _ _ | ∃¹ _, nrel _ _ | ∃¹ _, ⊤ | ∃¹ _, ⊥ | ∃¹ _, _ ⋏ _ | ∃¹ _, _ ⋎ _
    | ∃¹ _, ∀¹ _ => by
    simp [ne_iff_val_ne, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs]

@[simp] lemma typed_quote_inj_iff {φ₁ φ₂ : Semiproposition L n} :
    (⌜φ₁⌝ : Bootstrapping.Semiformula V L n) = ⌜φ₂⌝ ↔ φ₁ = φ₂ :=
  ⟨typed_quote_inj, by rintro rfl; rfl⟩

noncomputable instance : GödelQuote (Semiproposition L n) V where
  quote φ := (⌜φ⌝ : Bootstrapping.Semiformula V L n).val

lemma quote_def (φ : Semiproposition L n) :
    (⌜φ⌝ : V) = (⌜φ⌝ : Bootstrapping.Semiformula V L n).val := rfl

@[simp] lemma quote_isSemiformula (φ : Semiproposition L n) : IsSemiformula L ↑n (⌜φ⌝ : V) := by
  simp [quote_def]

@[simp] lemma quote_isSemiformula₀ (φ : Proposition L) : IsSemiformula L 0 (⌜φ⌝ : V) := by
  simp [quote_def]

@[simp] lemma quote_isSemiformul₁ (φ : Semiproposition L 1) : IsSemiformula L 1 (⌜φ⌝ : V) := by
  simp [quote_def]

@[simp] lemma quote_rel {k} (R : L.Rel k) (v : Fin k → SyntacticSemiterm L n) :
    (⌜rel R v⌝ : V) = ^rel ↑k ⌜R⌝
      (SemitermVec.val fun i ↦ (⌜v i⌝ : Bootstrapping.Semiterm V L n)) := rfl

@[simp] lemma quote_nrel {k} (R : L.Rel k) (v : Fin k → SyntacticSemiterm L n) :
    (⌜nrel R v⌝ : V) = ^nrel ↑k ⌜R⌝
      (SemitermVec.val fun i ↦ (⌜v i⌝ : Bootstrapping.Semiterm V L n)) := rfl

@[simp] lemma quote_verum : (⌜(⊤ : Semiproposition L n)⌝ : V) = ^⊤ := rfl

@[simp] lemma quote_falsum : (⌜(⊥ : Semiproposition L n)⌝ : V) = ^⊥ := rfl

@[simp] lemma quote_and (φ ψ : Semiproposition L n) : (⌜φ ⋏ ψ⌝ : V) = ⌜φ⌝ ^⋏ ⌜ψ⌝ := rfl

@[simp] lemma quote_or (φ ψ : Semiproposition L n) : (⌜φ ⋎ ψ⌝ : V) = ⌜φ⌝ ^⋎ ⌜ψ⌝ := rfl

@[simp] lemma quote_all (φ : Semiproposition L (n + 1)) : (⌜∀¹ φ⌝ : V) = ^∀ ⌜φ⌝ := rfl

@[simp] lemma quote_ex (φ : Semiproposition L (n + 1)) : (⌜∃¹ φ⌝ : V) = ^∃ ⌜φ⌝ := rfl

lemma quote_shift (φ : Semiproposition L n) :
    (⌜Rewriting.shift φ⌝ : V) = Bootstrapping.shift L ⌜φ⌝ := by simp [quote_def]

lemma quote_eq_encode (φ : Semiproposition L n) : (⌜φ⌝ : V) = ↑(encode φ) := by
  suffices (⌜φ⌝ : Bootstrapping.Semiformula V L n).val = ↑(encode φ) from this
  induction φ using rec'
  case hrel => simp [encode_rel, qqRel, coe_pair_eq_pair_coe, Semiterm.quote_eq_encode']; rfl
  case hnrel => simp [encode_nrel, qqNRel, coe_pair_eq_pair_coe, Semiterm.quote_eq_encode']; rfl
  case hverum => simp [encode_verum, qqVerum, coe_pair_eq_pair_coe]
  case hfalsum => simp [encode_falsum, qqFalsum, coe_pair_eq_pair_coe]
  case hand => simp [encode_and, qqAnd, coe_pair_eq_pair_coe,  *]; simp [encode_eq_toNat]
  case hor => simp [encode_or, qqOr, coe_pair_eq_pair_coe,  *]; simp [encode_eq_toNat]
  case hall => simp [encode_all, qqAll, coe_pair_eq_pair_coe, *]; simp [encode_eq_toNat]
  case hexs => simp [encode_ex, qqExs, coe_pair_eq_pair_coe, *]; simp [encode_eq_toNat]

lemma coe_quote_eq_quote (φ : Semiproposition L n) : (↑(⌜φ⌝ : ℕ) : V) = ⌜φ⌝ := by
  simp [quote_eq_encode]

lemma coe_quote_eq_quote' (φ : Semiproposition L n) :
    (↑(⌜φ⌝ : Bootstrapping.Semiformula ℕ L n).val : V) =
      (⌜φ⌝ : Bootstrapping.Semiformula V L n).val :=
  coe_quote_eq_quote φ

lemma quote_eq_encode_nat (φ : Semiproposition L n) : (⌜φ⌝ : ℕ) = encode φ := by
  simpa using quote_eq_encode (V := ℕ) φ

lemma primrec_quote_natCast [L.Primcodable] : Primrec (fun φ : Semiproposition L n ↦ (⌜φ⌝ : ℕ)) :=
  Primrec.encode.of_eq (fun φ ↦ (quote_eq_encode_nat φ).symm)

@[simp] lemma quote_inj_iff {φ₁ φ₂ : Semiproposition L n} :
    (⌜φ₁⌝ : V) = ⌜φ₂⌝ ↔ φ₁ = φ₂ := by simp [quote_eq_encode]

noncomputable instance : LCWQIsoGödelQuote (Semisentence L) (Bootstrapping.Semiformula V L) where
  gq n := ⟨fun σ ↦ (⌜(Rewriting.emb σ : Semiproposition L n)⌝)⟩
  top := by simp
  bot := by simp
  and _ _ := by simp
  or _ _ := by simp
  neg _ := by simp
  imply _ _ := by simp
  all _ := by simp
  exs _ := by simp

@[simp] lemma coe_quote {ξ n m} (φ : Semiproposition L n) :
    ↑(⌜φ⌝ : ℕ) = (⌜φ⌝ : ArithmeticSemiterm ξ m) := by
  simp [gödelNumber'_def, Semiformula.quote_eq_encode]

@[simp] lemma quote_quote_eq_numeral {m} (φ : Semiproposition L n) :
    (⌜(⌜φ⌝ : ArithmeticSemiterm ℕ m)⌝ : Bootstrapping.Semiterm V ℒₒᵣ m) =
      Bootstrapping.Arithmetic.typedNumeral ⌜φ⌝ := by
  simp [←coe_quote, coe_quote_eq_quote]

lemma quote_castLE (φ : Semiproposition L n) :
    ∀ {n' : ℕ} (h : n ≤ n'), (⌜(Rew.castLE h ▹ φ : Semiproposition L n')⌝ : V) = ⌜φ⌝ := by
  induction φ using rec' with
  | hverum => intro n' h; simp
  | hfalsum => intro n' h; simp
  | hrel r v =>
      intro n' h
      simp only [rew_rel, quote_rel, SemitermVec.val]
      congr 2; funext i; exact Semiterm.quote_castLE (v i) h
  | hnrel r v =>
      intro n' h
      simp only [rew_nrel, quote_nrel, SemitermVec.val]
      congr 2; funext i; exact Semiterm.quote_castLE (v i) h
  | hand φ ψ ihp ihq =>
      intro n' h; simp only [LogicalConnective.HomClass.map_and, quote_and, ihp h, ihq h]
  | hor φ ψ ihp ihq =>
      intro n' h; simp only [LogicalConnective.HomClass.map_or, quote_or, ihp h, ihq h]
  | hall φ ih =>
      intro n' h; rw [Rewriting.app_all, quote_all, Rew.q_castLE, ih, quote_all]
  | hexs φ ih =>
      intro n' h; rw [Rewriting.app_exs, quote_ex, Rew.q_castLE, ih, quote_ex]

omit [L.Encodable] [L.LORDefinable] in
lemma freeVariables_castLE (φ : Semiproposition L n) :
    ∀ {n' : ℕ} (h : n ≤ n'),
      (Rew.castLE h ▹ φ : Semiproposition L n').freeVariables = φ.freeVariables := by
  induction φ using rec' with
  | hverum => intro n' h; simp
  | hfalsum => intro n' h; simp
  | hrel r v =>
      intro n' h
      simp only [rew_rel, freeVariables_rel]
      apply Finset.biUnion_congr rfl; intro i _; exact Semiterm.freeVariables_castLE _ h
  | hnrel r v =>
      intro n' h
      simp only [rew_nrel, freeVariables_nrel]
      apply Finset.biUnion_congr rfl; intro i _; exact Semiterm.freeVariables_castLE _ h
  | hand φ ψ ihp ihq =>
      intro n' h; simp only [LogicalConnective.HomClass.map_and, freeVariables_and, ihp h, ihq h]
  | hor φ ψ ihp ihq =>
      intro n' h; simp only [LogicalConnective.HomClass.map_or, freeVariables_or, ihp h, ihq h]
  | hall φ ih =>
      intro n' h; simp only [Rewriting.app_all, freeVariables_all, Rew.q_castLE, ih]
  | hexs φ ih =>
      intro n' h; simp only [Rewriting.app_exs, freeVariables_exs, Rew.q_castLE, ih]

omit [L.Encodable] [L.LORDefinable] in
lemma fvar?_fvSup_pred (φ : Semiproposition L n) (h : 0 < φ.fvSup) : φ.FVar? (φ.fvSup - 1) := by
  by_cases he : φ.freeVariables = ∅
  · simp [fvSup, he] at h
  · obtain ⟨k, hk⟩ := Finset.max_of_nonempty (Finset.nonempty_iff_ne_empty.mpr he)
    rw [show φ.fvSup = k + 1 from by simp [fvSup, hk]]
    simpa using Finset.mem_of_max hk

end Semiformula

namespace Sentence

variable {n : ℕ}

theorem typed_quote_def (σ : Semisentence L n) :
    (⌜σ⌝ : Bootstrapping.Semiformula V L n) =
      ⌜(Rewriting.emb σ : Semiproposition L n)⌝ := rfl

@[simp] lemma typed_quote_eq (t u : ClosedSemiterm ℒₒᵣ n) :
    (⌜((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(t), (u)]) : ArithmeticSemisentence n)⌝ : Bootstrapping.Semiformula V ℒₒᵣ n) =
      (⌜t⌝ ≐ ⌜u⌝) := rfl

@[simp] lemma typed_quote_ne (t u : ClosedSemiterm ℒₒᵣ n) :
    (⌜((@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(t), (u)])) : ArithmeticSemisentence n)⌝ : Bootstrapping.Semiformula V ℒₒᵣ n) =
      (⌜t⌝ ≉ ⌜u⌝) := rfl

@[simp] lemma typed_quote_lt (t u : ClosedSemiterm ℒₒᵣ n) :
    (⌜((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(t), (u)]) : ArithmeticSemisentence n)⌝ : Bootstrapping.Semiformula V ℒₒᵣ n) =
      (⌜t⌝ <' ⌜u⌝) := rfl

@[simp] lemma typed_quote_nlt (t u : ClosedSemiterm ℒₒᵣ n) :
    (⌜((@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(t), (u)])) : ArithmeticSemisentence n)⌝ : Bootstrapping.Semiformula V ℒₒᵣ n) =
      (⌜t⌝ ≮' ⌜u⌝) := rfl

noncomputable instance : GödelQuote (Semisentence L n) V where
  quote σ := ⌜(Rewriting.emb σ : Semiproposition L n)⌝

lemma quote_def (σ : Semisentence L n) :
    (⌜σ⌝ : V) = ⌜(Rewriting.emb σ : Semiproposition L n)⌝ := rfl

theorem quote_eq (σ : Semisentence L n) :
    (⌜σ⌝ : V) = (⌜σ⌝ : Bootstrapping.Semiformula V L n).val := rfl

@[simp] lemma quote_isSemiformula (φ : Semisentence L n) : IsSemiformula L ↑n (⌜φ⌝ : V) := by
  simp [quote_def]

@[simp] lemma quote_isSemiformula₀ (φ : Sentence L) : IsSemiformula L 0 (⌜φ⌝ : V) := by
  simp [quote_def]

@[simp] lemma quote_isSemiformul₁ (φ : Semisentence L 1) : IsSemiformula L 1 (⌜φ⌝ : V) := by
  simp [quote_def]

@[simp] lemma quote_isUFormula (φ : Semisentence L n) : IsUFormula L (⌜φ⌝ : V) :=
  (quote_isSemiformula φ).isUFormula

lemma quote_verum : (⌜(⊤ : Semisentence L n)⌝ : V) = ^⊤ := rfl

lemma quote_falsum : (⌜(⊥ : Semisentence L n)⌝ : V) = ^⊥ := rfl

@[simp] lemma quote_and (φ ψ : Semisentence L n) : (⌜φ ⋏ ψ⌝ : V) = ⌜φ⌝ ^⋏ ⌜ψ⌝ := rfl

@[simp] lemma quote_or (φ ψ : Semisentence L n) : (⌜φ ⋎ ψ⌝ : V) = ⌜φ⌝ ^⋎ ⌜ψ⌝ := rfl

@[simp] lemma quote_all (φ : Semisentence L (n + 1)) : (⌜∀¹ φ⌝ : V) = ^∀ ⌜φ⌝ := by
  simp [quote_def]

@[simp] lemma quote_ex (φ : Semisentence L (n + 1)) : (⌜∃¹ φ⌝ : V) = ^∃ ⌜φ⌝ := by
  simp [quote_def]

section

variable (t u : ClosedSemiterm ℒₒᵣ n)

@[simp] lemma quote_equals :
    (⌜(Semiformula.rel Language.Eq.eq ![t, u] : ArithmeticSemisentence n)⌝ : V) = ⌜t⌝ ^= ⌜u⌝ :=
  rfl

@[simp] lemma quote_notEquals :
    (⌜(Semiformula.nrel Language.Eq.eq ![t, u] : ArithmeticSemisentence n)⌝ : V) = ⌜t⌝ ^≠ ⌜u⌝ :=
  rfl

@[simp] lemma quote_lessThan :
    (⌜(Semiformula.rel Language.LT.lt ![t, u] : ArithmeticSemisentence n)⌝ : V) = ⌜t⌝ ^< ⌜u⌝ :=
  rfl

@[simp] lemma quote_notLessThan :
    (⌜(Semiformula.nrel Language.LT.lt ![t, u] : ArithmeticSemisentence n)⌝ : V) = ⌜t⌝ ^≮ ⌜u⌝ :=
  rfl

end

lemma quote_eq_encode (σ : Semisentence L n) : (⌜σ⌝ : V) = ↑(encode σ) := by
  simp [quote_def, Semiformula.quote_eq_encode]

lemma coe_quote_eq_quote (σ : Semisentence L n) : (↑(⌜σ⌝ : ℕ) : V) = ⌜σ⌝ := by
  simp [quote_eq_encode]

lemma quote_eq_encode_nat (σ : Semisentence L n) : (⌜σ⌝ : ℕ) = encode σ := by
  simpa using quote_eq_encode (V := ℕ) σ

lemma primrec_quote_natCast [L.Primcodable] : Primrec (fun σ : Semisentence L n ↦ (⌜σ⌝ : ℕ)) :=
  Primrec.encode.of_eq (fun σ ↦ (quote_eq_encode_nat σ).symm)

@[simp] lemma val_quote {m ξ} {bv : Fin m → V} {fv : ξ → V} (σ : Semisentence L n) :
    (⌜σ⌝ : ArithmeticSemiterm ξ m).val bv fv = ⌜σ⌝ := by
  simp [gödelNumber'_def, quote_eq_encode, numeral_eq_natCast]

@[simp] lemma coe_quote {ξ m} (σ : Semisentence L n) :
    ↑(⌜σ⌝ : ℕ) = (⌜σ⌝ : ArithmeticSemiterm ξ m) := by
  simp [gödelNumber'_def, quote_eq_encode]

@[simp] lemma quote_quote_eq_numeral {m} (σ : Semisentence L n) :
    (⌜(⌜σ⌝ : ArithmeticSemiterm ℕ m)⌝ : Bootstrapping.Semiterm V ℒₒᵣ m) =
      Bootstrapping.Arithmetic.typedNumeral ⌜σ⌝ := by
  simp [←coe_quote, coe_quote_eq_quote]

@[simp] lemma quote_inj_iff {σ₁ σ₂ : Semisentence L n} :
    (⌜σ₁⌝ : V) = ⌜σ₂⌝ ↔ σ₁ = σ₂ := by
  simp [quote_eq_encode]

@[simp] lemma shift_quote (σ : ArithmeticSentence) : shift ℒₒᵣ (⌜σ⌝ : V) = ⌜σ⌝ := by
  rw [Sentence.quote_def, ← Semiformula.quote_shift];
  simp;

end Sentence

end FirstOrder

namespace FirstOrder.Arithmetic.Bootstrapping

open Encodable FirstOrder

lemma IsSemiformula.sound {n φ : ℕ} (h : IsSemiformula L n φ) :
    ∃ F : FirstOrder.Semiproposition L n, ⌜F⌝ = φ := by
  induction φ using Nat.strongRec generalizing n
  case ind φ ih =>
    rcases IsSemiformula.case_iff.mp h with
      (⟨k, r, v, hr, hv, rfl⟩ | ⟨k, r, v, hr, hv, rfl⟩ | rfl | rfl |
       ⟨φ, ψ, hp, hq, rfl⟩ | ⟨φ, ψ, hp, hq, rfl⟩ | ⟨φ, hp, rfl⟩ | ⟨φ, hp, rfl⟩)
    · have : ∀ i : Fin k, ∃ t : FirstOrder.SyntacticSemiterm L n, ⌜t⌝ = v.[i] :=
          fun i ↦ (hv.nth i.prop).sound
      choose v' hv' using this
      have : ∃ R, encode R = r :=
        isRel_quote_quote (V := ℕ) (L := L) (x := r) (k := k) |>.mp (by simp [hr])
      rcases this with ⟨R, rfl⟩
      refine ⟨FirstOrder.Semiformula.rel R v', ?_⟩
      suffices SemitermVec.val (fun i ↦ ⌜v' i⌝) = v by
        simpa [Semiformula.quote_rel, quote_rel_def]
      apply nth_ext' k (by simp) (by simp [hv.lh])
      intro i hik
      let j : Fin k := ⟨i, hik⟩
      calc
        (SemitermVec.val fun i ↦ ⌜v' i⌝).[i] = (SemitermVec.val fun i ↦ ⌜v' i⌝).[↑j] := rfl
        _                                    = ⌜v' j⌝ := by
          simpa [Semiterm.quote_def] using
            SemitermVec.val_nth_eq (fun i ↦ (⌜v' i⌝ : Bootstrapping.Semiterm ℕ L n)) j
        _                                    = v.[i] := hv' j
    · have : ∀ i : Fin k, ∃ t : FirstOrder.SyntacticSemiterm L n, ⌜t⌝ = v.[i] :=
          fun i ↦ (hv.nth i.prop).sound
      choose v' hv' using this
      have : ∃ R, encode R = r :=
        isRel_quote_quote (V := ℕ) (L := L) (x := r) (k := k) |>.mp (by simp [hr])
      rcases this with ⟨R, rfl⟩
      refine ⟨FirstOrder.Semiformula.nrel R v', ?_⟩
      suffices SemitermVec.val (fun i ↦ ⌜v' i⌝) = v by
        simpa [Semiformula.quote_nrel, quote_rel_def]
      apply nth_ext' k (by simp) (by simp [hv.lh])
      intro i hik
      let j : Fin k := ⟨i, hik⟩
      calc
        (SemitermVec.val fun i ↦ ⌜v' i⌝).[i] = (SemitermVec.val fun i ↦ ⌜v' i⌝).[↑j] := rfl
        _                                    = ⌜v' j⌝ := by
          simpa [Semiterm.quote_def] using
            SemitermVec.val_nth_eq (fun i ↦ (⌜v' i⌝ : Bootstrapping.Semiterm ℕ L n)) j
        _                                    = v.[i] := hv' j
    · exact ⟨⊤, by simp⟩
    · exact ⟨⊥, by simp⟩
    · rcases ih φ (by simp) hp with ⟨φ, rfl⟩
      rcases ih ψ (by simp) hq with ⟨ψ, rfl⟩
      exact ⟨φ ⋏ ψ, by simp⟩
    · rcases ih φ (by simp) hp with ⟨φ, rfl⟩
      rcases ih ψ (by simp) hq with ⟨ψ, rfl⟩
      exact ⟨φ ⋎ ψ, by simp⟩
    · rcases ih φ (by simp) hp with ⟨φ, rfl⟩
      exact ⟨∀¹ φ, by simp⟩
    · rcases ih φ (by simp) hp with ⟨φ, rfl⟩
      exact ⟨∃¹ φ, by simp⟩

lemma quote_allClosure {n : ℕ} (φ : Semiproposition L n) :
    (⌜(∀¹* φ : Semiproposition L 0)⌝ : V) = qqAlls (⌜φ⌝ : V) (n : V) := by
  induction n
  case zero => simp
  case succ n ih =>
    rw [show (∀¹* φ : Semiproposition L 0) = ∀¹* (∀¹ φ) from rfl]
    simpa [Semiformula.quote_all, qqAlls_all] using ih (∀¹ φ)

lemma quote_univCl' (ψ : Semiproposition L 0) :
    (⌜Semiformula.univCl' ψ⌝ : V)
      = qqAlls (⌜(Rew.fixitr 0 ψ.fvSup ▹ ψ : Semiproposition L (0 + ψ.fvSup))⌝ : V)
          ((0 + ψ.fvSup : ℕ) : V) :=
  quote_allClosure _

lemma quote_subst_fvar_fixitr (φ : Semiproposition L 0) :
    (⌜(Rew.fixitr 0 φ.fvSup ▹ φ : Semiproposition L (0 + φ.fvSup))
        ⇜ (fun x : Fin (0 + φ.fvSup) ↦ (&↑x : SyntacticTerm L))⌝ : V) = ⌜φ⌝ := by
  rw [Semiformula.subst_comp_fixitr]

/-! ### Pinning `bv` of the `fixitr`-image -/

-- Only needs `GoedelQuote`/`Rewriting` structure on `L`, not `Encodable`/`LORDefinable`.
omit [L.Encodable] [L.LORDefinable] in
lemma not_fvar?_fixitr (χ : Semiproposition L 0) (x : ℕ) :
    ¬(Rew.fixitr 0 χ.fvSup ▹ χ : Semiproposition L (0 + χ.fvSup)).FVar? x := by
  rw [Rew.eq_bind (Rew.fixitr 0 χ.fvSup)]
  simp only [Function.comp_def, Rew.fixitr_bvar, Rew.fixitr_fvar, Fin.natAdd_mk, zero_add]
  intro hh
  rcases Semiformula.fvar?_rew hh with (⟨z, hz⟩ | ⟨z, hz, hx⟩)
  · simp at hz
  · have : z < χ.fvSup := Semiformula.lt_fvSup_of_fvar? hz
    simp [this] at hx

lemma quote_shift_fixitr (χ : Semiproposition L 0) :
    Bootstrapping.shift (V := ℕ) L
        (⌜(Rew.fixitr 0 χ.fvSup ▹ χ : Semiproposition L (0 + χ.fvSup))⌝ : ℕ)
      = ⌜(Rew.fixitr 0 χ.fvSup ▹ χ : Semiproposition L (0 + χ.fvSup))⌝ := by
  have hshift : Rewriting.shift (Rew.fixitr 0 χ.fvSup ▹ χ : Semiproposition L (0 + χ.fvSup))
      = (Rew.fixitr 0 χ.fvSup ▹ χ : Semiproposition L (0 + χ.fvSup)) :=
    Semiformula.rew_eq_self_of (by simp) (fun x hx ↦ absurd hx (not_fvar?_fixitr χ x))
  rw [← Semiformula.quote_shift (V := ℕ) (Rew.fixitr 0 χ.fvSup ▹ χ), hshift]

lemma bv_quote_fixitr (χ : Semiproposition L 0) :
    bv (V := ℕ) L (⌜(Rew.fixitr 0 χ.fvSup ▹ χ : Semiproposition L (0 + χ.fvSup))⌝ : ℕ)
      = χ.fvSup := by
  have hβ := Semiformula.quote_isSemiformula (V := ℕ)
    (Rew.fixitr 0 χ.fvSup ▹ χ : Semiproposition L (0 + χ.fvSup))
  have hle := hβ.bv_le
  simp only [Nat.zero_add, natCast_nat] at hle
  set j := bv (V := ℕ) L (⌜(Rew.fixitr 0 χ.fvSup ▹ χ : Semiproposition L (0 + χ.fvSup))⌝ : ℕ)
  -- `≤` on a model of arithmetic unfolds to `= ∨ <`.
  obtain h | hlt := (hle : j = χ.fvSup ∨ j < χ.fvSup)
  · exact h
  exfalso
  have hj : j ≤ 0 + χ.fvSup := by omega
  obtain ⟨γ, hγ⟩ := IsSemiformula.sound (hβ.isUFormula.isSemiformula : IsSemiformula L j _)
  have hcast : (Rew.castLE hj ▹ γ : Semiproposition L (0 + χ.fvSup))
      = (Rew.fixitr 0 χ.fvSup ▹ χ : Semiproposition L (0 + χ.fvSup)) :=
    (Semiformula.quote_inj_iff (V := ℕ)).mp <| by rw [Semiformula.quote_castLE, hγ]
  have hγfree : γ.freeVariables = ∅ := by
    rw [← Semiformula.freeVariables_castLE γ hj, hcast]
    exact Finset.eq_empty_of_forall_notMem fun x hx ↦ not_fvar?_fixitr χ x hx
  have hχ : γ ⇜ (fun i : Fin j ↦ (&↑i : SyntacticTerm L)) = χ := by
    have : (Rew.subst fun x : Fin (0 + χ.fvSup) ↦ (&↑x : SyntacticTerm L)).comp (Rew.castLE hj)
        = Rew.subst fun i : Fin j ↦ (&↑i : SyntacticTerm L) := by
      ext x <;> simp [Rew.comp_app]
    conv_rhs => rw [← Semiformula.subst_comp_fixitr χ, ← hcast]
    unfold Rewriting.subst
    rw [← TransitiveRewriting.comp_app, this]
  have hfv : (γ ⇜ fun i : Fin j ↦ (&↑i : SyntacticTerm L)).FVar? (χ.fvSup - 1) := by
    rw [hχ]; exact Semiformula.fvar?_fvSup_pred χ (by omega)
  unfold Rewriting.subst at hfv
  rcases Semiformula.fvar?_rew hfv with (⟨i, hi⟩ | ⟨z, hz, _⟩)
  · have : χ.fvSup - 1 = (i : ℕ) := by
      simpa [Rew.subst_bvar, Semiterm.FVar?, Semiterm.freeVariables_fvar] using hi
    have := i.isLt
    omega
  · simp [Semiformula.FVar?, hγfree] at hz

lemma subst_fvarVec_quote' {m : ℕ} (β : ArithmeticSemiproposition m) :
    Bootstrapping.subst ℒₒᵣ (fvarVec ((m : ℕ) : V)) (⌜β⌝ : V)
      = (⌜(β ⇜ (fun i : Fin m ↦ (&↑i : SyntacticTerm ℒₒᵣ)))⌝ : V) := by
  rw [fvarVec_val_eq]
  change ((⌜β⌝ : Bootstrapping.Semiformula V ℒₒᵣ m).subst _).val
    = (⌜β ⇜ (fun i : Fin m ↦ (&↑i : SyntacticTerm ℒₒᵣ))⌝ : Bootstrapping.Semiformula V ℒₒᵣ 0).val
  simp [FirstOrder.Semiformula.typed_quote_substs, Semiterm.typed_quote_fvar]

end FirstOrder.Arithmetic.Bootstrapping

namespace FirstOrder.Arithmetic

open Bootstrapping

lemma quote_ball {n : ℕ} (t : SyntacticSemiterm ℒₒᵣ n) (φ : ArithmeticSemiproposition (n + 1)) :
    (⌜(∀¹[(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(FFL.FirstOrder.Semiterm.bvar 0), ((Rew.bShift t))])] φ : ArithmeticSemiproposition n)⌝ : ℕ)
      = qqBall (termBShift ℒₒᵣ (⌜t⌝ : ℕ)) (⌜φ⌝ : ℕ) := by
  rw [Semiformula.ball_eq, Semiformula.imp_eq]
  simp only [Semiformula.Operator.lt_def, Semiformula.neg_rel, Semiformula.quote_all,
    Semiformula.quote_or, qqBall, qqAll_inj, qqOr_inj, and_true]
  simp [Semiformula.quote_nrel, Arithmetic.qqNLT, Arithmetic.ltIndex, Semiterm.quote_def,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

lemma quote_ball_sentence {n : ℕ} (t : ClosedSemiterm ℒₒᵣ n)
    (φ : ArithmeticSemisentence (n + 1)) :
    (⌜(∀¹[(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(FFL.FirstOrder.Semiterm.bvar 0), ((Rew.bShift t))])] φ : ArithmeticSemisentence n)⌝ : V)
      = qqBall (termBShift ℒₒᵣ (⌜t⌝ : V)) (⌜φ⌝ : V) := by
  simp [Semiformula.ball_eq, Semiformula.imp_eq, Semiformula.Operator.lt_def, qqBall]

section

variable {a b : ℕ} (h : a = b) {θ : ArithmeticSemisentence a}

lemma quote_cast : (⌜cast (congrArg ArithmeticSemisentence h) θ⌝ : V) = ⌜θ⌝ := by
  subst h; rfl

end

lemma termBShift_quote {n : ℕ} (s : SyntacticSemiterm ℒₒᵣ n) :
    (⌜Rew.bShift s⌝ : ℕ) = termBShift ℒₒᵣ (⌜s⌝ : ℕ) := by
  simp [Semiterm.quote_def, Semiterm.typed_quote_bShift]

end FirstOrder.Arithmetic

end FFL
end

section
/-! unit: Internal.SetLang (from ProofSources/Internal/SetLang.lean) -/
section
/-! # Internal formalism of the language of set theory

Foundation's internal formalism needs a Σ1 description of the symbols of a
language. `ℒₛₑₜ` has no function symbols and two binary relations, equality
(code 0) and membership (code 1). Every internal term is a variable. -/
namespace ZF209.Internal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

lemma set_relation_range {k r : ℕ} :
    r ∈ Set.range (Encodable.encode : (ℒₛₑₜ).Rel k → ℕ) ↔ k = 2 ∧ (r = 0 ∨ r = 1) := by
  constructor
  · rintro ⟨r, rfl⟩
    match k, r with
    | 2, Language.Set.Rel.eq => exact ⟨rfl, Or.inl rfl⟩
    | 2, Language.Set.Rel.mem => exact ⟨rfl, Or.inr rfl⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨Language.Set.Rel.eq, rfl⟩
    · exact ⟨Language.Set.Rel.mem, rfl⟩

instance set_definable : (ℒₛₑₜ).LORDefinable where
  func := .mkSigma ⊥
  rel := .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 2)]) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 1)])))
  func_iff {k c} := by
    simp only [Set.mem_range]
    constructor
    · rintro ⟨f, _⟩
      exact nomatch f
    · simp
  rel_iff {k c} := by simpa using! (set_relation_range (k := k) (r := c))

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

@[simp] lemma set_no_func (k f : V) : ¬(ℒₛₑₜ).IsFunc k f := by
  change ¬(V ⊧/![k, f] (⊥ : ArithmeticSemisentence 2))
  simp

@[simp] lemma set_isRel (k r : V) : (ℒₛₑₜ).IsRel k r ↔ k = 2 ∧ (r = 0 ∨ r = 1) := by
  change (V ⊧/![k, r] (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 2)]) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 1)])))) ↔ _
  simp

/-- Every internal semiterm of `ℒₛₑₜ` is a variable. -/
lemma set_term_cases {n t : V} :
    IsSemiterm ℒₛₑₜ n t ↔ (∃ i < n, t = ^#i) ∨ ∃ i, t = ^&i := by
  rw [IsSemiterm.case_iff]
  simp

end ZF209.Internal
end

section
/-! unit: Internal.Tait.Translate (from ProofSources/Internal/Tait/Translate.lean) -/
section
/-! # Translation of internal set-theoretic formulas into C codes

`tr (pair (env) ((pair (d) ((pair (m) (f)))))) p` translates an internal `ℒₛₑₜ` formula `p` into the pair
`(pair (χ p) (χ (∼p)))` of C codes. Computing both components at once makes `χ (∼p)`
literally the negation of `χ p` (or conversely).

Labels: free variable `&i` is the label `Y (m + i)`; bound variable `#j` is entry
`j` of the label vector `env`; a quantifier at depth `d` binds the label
`X f d` and pushes it onto `env`. The family `f ∈ {0, 1}` keeps the bound labels
of two translations of the same formula apart. Bound labels along a branch are
distinct, and never equal to a free label, so each binder's label is foreign to
everything outside its scope. Label `0` is never used: it occurs in the falsity
code `1`. -/
namespace ZF209.Internal.Tait
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The label of free variable `i`. -/
noncomputable def ylab (i : V) : V := (pair (0) (i)) + 1
/-- Reserved labels: `rlab 0` is bound by the defined equality, `rlab 1` and
`rlab 2` by the membership atom. -/
noncomputable def rlab (k : V) : V := (pair (1) (k)) + 1
/-- The label bound at depth `d` in family `f`. -/
noncomputable def xlab (f d : V) : V := (pair (f + 2) (d)) + 1

/-- The defined equality `∀z (z ∈ a ↔ z ∈ b) ∧ ∀z (a ∈ z ↔ b ∈ z)`, `z = rlab 0`. -/
noncomputable def ceqv (a b : V) : V :=
  cand (all (rlab 0) (ciff (mem (rlab 0) a) (mem (rlab 0) b)))
    (all (rlab 0) (ciff (mem a (rlab 0)) (mem b (rlab 0))))

/-- The atom on labels: `a = b` is `ceqv a b`; `a ∈ b` is
`∃u ∃v (ceqv a u ∧ ceqv b v ∧ u ∈ v)` with `u, v` reserved. -/
noncomputable def atomL (R a b : V) : V :=
  if R = 0 then ceqv a b
  else cex (rlab 1) (cex (rlab 2)
    (cand (cand (ceqv a (rlab 1)) (ceqv b (rlab 2))) (mem (rlab 1) (rlab 2))))

/-- Components of the parameter `(pair (env) ((pair (d) ((pair (m) (f))))))`. -/
noncomputable def penv (x : V) : V := π₁ x
noncomputable def pdep (x : V) : V := π₁ (π₂ x)
noncomputable def poff (x : V) : V := π₁ (π₂ (π₂ x))
noncomputable def pfam (x : V) : V := π₂ (π₂ (π₂ x))

@[simp] lemma penv_mk (e d m f : V) : penv (pair (e) ((pair (d) ((pair (m) (f)))))) = e := by simp [penv]
@[simp] lemma pdep_mk (e d m f : V) : pdep (pair (e) ((pair (d) ((pair (m) (f)))))) = d := by simp [pdep]
@[simp] lemma poff_mk (e d m f : V) : poff (pair (e) ((pair (d) ((pair (m) (f)))))) = m := by simp [poff]
@[simp] lemma pfam_mk (e d m f : V) : pfam (pair (e) ((pair (d) ((pair (m) (f)))))) = f := by simp [pfam]

/-- The label of a variable term. -/
noncomputable def vlab (env m t : V) : V :=
  if π₁ (t - 1) = 0 then env.[π₂ (t - 1)] else ylab (m + π₂ (t - 1))

@[simp] lemma vlab_bvar (env m i : V) : vlab env m ^#i = env.[i] := by
  simp [vlab, qqBvar]

@[simp] lemma vlab_fvar (env m i : V) : vlab env m ^&i = ylab (m + i) := by
  simp [vlab, qqFvar]

/-- The atom for relation `R` (`0` is equality, `1` membership). -/
noncomputable def atom (env m R t₀ t₁ : V) : V := atomL R (vlab env m t₀) (vlab env m t₁)

/-- Pairs for the positive and negative constructors. -/
noncomputable def posPair (A : V) : V := (pair (A) (cneg A))
noncomputable def negPair (A : V) : V := (pair (cneg A) (A))

/-- The parameter under one more binder. -/
noncomputable def step (x : V) : V :=
  (pair (xlab (pfam x) (pdep x) ∷ penv x) ((pair (pdep x + 1) ((pair (poff x) (pfam x))))))

end

/-! ## Σ1 definitions -/

def ylabDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))
def xlabDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.numeral 2)]) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))
def rlabDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))
def penvDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma (pi₁Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))
def pdepDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (pi₁Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))
def poffDef : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (pi₁Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))
def pfamDef : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (pi₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))

def vlabDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 3) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 4), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 4), (FFL.FirstOrder.Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)]))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₁Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)]) (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)])) (ylabDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 5), (FFL.FirstOrder.Semiterm.bvar 0)]) :> (![]))))))))))))

def ceqvDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (rlabDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (iffDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (iffDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (andDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 9) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))))))))))))

def atomLDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)]) (ceqvDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)])) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (rlabDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (rlabDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 2) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (ceqvDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (ceqvDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (andDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (andDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (exDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))))))))))))

def atomDef : 𝚺ᴬ₁.Semisentence 6 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (vlabDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (vlabDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> (![])))))) (atomLDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))

def posPairDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (negDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (pairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))
def negPairDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (negDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (pairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))))))

def stepDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (penvDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pdepDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (poffDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pfamDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (xlabDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (pair₄Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 4), (FFL.FirstOrder.Semiterm.numeral 1)]) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))))))))))))))))))

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance ylab_defined : 𝚺ᴬ₀-Function₁ (ylab : V → V) via ylabDef := .mk fun v => by
  simp only [ylabDef, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  simp [ylab]
  intro h; rw [h]; simp
instance xlab_defined : 𝚺ᴬ₀-Function₂ (xlab : V → V → V) via xlabDef := .mk fun v => by
  simp only [xlabDef, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  simp [xlab]
  intro h; rw [h]; simp
instance rlab_defined : 𝚺ᴬ₀-Function₁ (rlab : V → V) via rlabDef := .mk fun v => by
  simp only [rlabDef, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  simp [rlab]
  intro h; rw [h]; simp
instance penv_defined : 𝚺ᴬ₁-Function₁ (penv : V → V) via penvDef := .mk fun v => by
  simp [penvDef, penv]
instance pdep_defined : 𝚺ᴬ₁-Function₁ (pdep : V → V) via pdepDef := .mk fun v => by
  simp [pdepDef, pdep]
instance poff_defined : 𝚺ᴬ₁-Function₁ (poff : V → V) via poffDef := .mk fun v => by
  simp [poffDef, poff]
instance pfam_defined : 𝚺ᴬ₁-Function₁ (pfam : V → V) via pfamDef := .mk fun v => by
  simp [pfamDef, pfam]

instance vlab_defined : 𝚺ᴬ₁-Function₃ (vlab : V → V → V → V) via vlabDef := .mk fun v => by
  simp only [vlabDef, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  rcases zero_or_succ (v 3) with h | ⟨u, h⟩
  · by_cases ha : π₁ (0 : V) = 0 <;> simp [h, vlab, ha, ylab_defined.iff]
  · have e : ∀ u' : V, (u + 1 = u' + 1 ∨ (u + 1 = 0 ∧ u' = 0)) ↔ u' = u := fun u' => by
      constructor
      · rintro (h' | ⟨h', _⟩)
        · exact (add_right_cancel h').symm
        · simp at h'
      · rintro rfl; exact Or.inl rfl
    by_cases ha : π₁ u = 0 <;> simp [h, vlab, ha, e, ylab_defined.iff]

instance ceqv_defined : 𝚺ᴬ₁-Function₂ (ceqv : V → V → V) via ceqvDef := .mk fun v => by
  simp [ceqvDef, ceqv, rlab_defined.iff, ciff_defined.iff, cand_defined.iff]

instance atomL_defined : 𝚺ᴬ₁-Function₃ (atomL : V → V → V → V) via atomLDef := .mk fun v => by
  by_cases h : v 1 = 0 <;>
    simp [atomLDef, atomL, h, ceqv_defined.iff, rlab_defined.iff, cand_defined.iff, cex_defined.iff]

instance atom_defined : 𝚺ᴬ₁-Function₅ (atom : V → V → V → V → V → V) via atomDef :=
  .mk fun v => by simp [atomDef, atom, vlab_defined.iff, atomL_defined.iff]

instance posPair_defined : 𝚺ᴬ₁-Function₁ (posPair : V → V) via posPairDef := .mk fun v => by
  simp [posPairDef, posPair]

instance negPair_defined : 𝚺ᴬ₁-Function₁ (negPair : V → V) via negPairDef := .mk fun v => by
  simp [negPairDef, negPair]

instance step_defined : 𝚺ᴬ₁-Function₁ (step : V → V) via stepDef := .mk fun v => by
  simp [stepDef, step, penv_defined.iff, pdep_defined.iff, poff_defined.iff, pfam_defined.iff]

end

/-! ## The construction -/

namespace Tr

noncomputable def blueprint : UformulaRec1.Blueprint where
  rel := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (penvDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (poffDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (atomDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))))))) (posPairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))
  nrel := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (penvDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (poffDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (atomDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))))))) (negPairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))
  verum := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (negDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> (![])))) (posPairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))
  falsum := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (negDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> (![])))) (negPairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))
  and := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₁Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₁Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (andDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (posPairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))
  or := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (andDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (negPairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))
  all := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₁Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pdepDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pfamDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (xlabDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (posPairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))))
  exs := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pi₂Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pdepDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pfamDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (xlabDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (negPairDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))))
  allChanges := .mkSigma (stepDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))
  exsChanges := .mkSigma (stepDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def construction : UformulaRec1.Construction V blueprint where
  rel param _ R v := posPair (atom (penv param) (poff param) R v.[0] v.[1])
  nrel param _ R v := negPair (atom (penv param) (poff param) R v.[0] v.[1])
  verum _ := posPair (cneg (1 : V))
  falsum _ := negPair (cneg (1 : V))
  and _ _ _ y₁ y₂ := posPair (cand (π₁ y₁) (π₁ y₂))
  or _ _ _ y₁ y₂ := negPair (cand (π₂ y₁) (π₂ y₂))
  all param _ ys := posPair (all (xlab (pfam param) (pdep param)) (π₁ ys.[0]))
  exs param _ ys := negPair (all (xlab (pfam param) (pdep param)) (π₂ ys.[0]))
  allChanges param _ := step param
  exsChanges param _ := step param
  rel_defined := .mk fun v => by
    simp [blueprint, atom_defined.iff, posPair_defined.iff, penv_defined.iff, poff_defined.iff]
  nrel_defined := .mk fun v => by
    simp [blueprint, atom_defined.iff, negPair_defined.iff, penv_defined.iff, poff_defined.iff]
  verum_defined := .mk fun v => by simp [blueprint, posPair_defined.iff]
  falsum_defined := .mk fun v => by simp [blueprint, negPair_defined.iff]
  and_defined := .mk fun v => by simp [blueprint, posPair_defined.iff]
  or_defined := .mk fun v => by simp [blueprint, negPair_defined.iff]
  all_defined := .mk fun v => by
    simp [blueprint, posPair_defined.iff, pdep_defined.iff, pfam_defined.iff]
  exs_defined := .mk fun v => by
    simp [blueprint, negPair_defined.iff, pdep_defined.iff, pfam_defined.iff]
  allChanges_defined := .mk fun v => by simp [blueprint, step_defined.iff]
  exChanges_defined := .mk fun v => by simp [blueprint, step_defined.iff]

end Tr

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The translation pair `(pair (χ p) (χ (∼p)))`. -/
noncomputable def tr (param p : V) : V := Tr.construction.result ℒₛₑₜ param p

/-- The translation of `p` with bound-label vector `env`, depth `d`, free-label
offset `m` and family `f`. -/
noncomputable def chi (env d m f p : V) : V := π₁ (tr (pair (env) ((pair (d) ((pair (m) (f)))))) p)

end

end ZF209.Internal.Tait
end

section
/-! unit: Internal.Tait.Equations (from ProofSources/Internal/Tait/Equations.lean) -/
section
/-! # Equations of the translation

The recursion equations of `tr`; the negative component is the translation of
the negation; shifting free variables shifts the free-label offset; substituting
variables for bound variables changes only the bound-label vector. All are code
equalities, proved by internal Π1 induction. -/
namespace ZF209.Internal.Tait
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance tr_defined : 𝚺ᴬ₁-Function₂ (tr : V → V → V) via Tr.blueprint.result ℒₛₑₜ :=
  Tr.construction.result_defined (L := ℒₛₑₜ)

instance tr_definable : 𝚺ᴬ₁-Function₂ (tr : V → V → V) := tr_defined.to_definable

instance tr_definable' (Γ m) : Γᴬ_[m + 1]-Function₂ (tr : V → V → V) :=
  tr_definable.of_sigmaOne

instance vlab_definable' (Γ m) : Γᴬ_[m + 1]-Function₃ (vlab : V → V → V → V) :=
  .of_sigmaOne vlab_defined.to_definable

instance step_definable' (Γ m) : Γᴬ_[m + 1]-Function₁ (step : V → V) :=
  .of_sigmaOne step_defined.to_definable

@[simp] lemma step_mk (e d m f : V) : step (pair (e) ((pair (d) ((pair (m) (f)))))) = (pair (xlab f d ∷ e) ((pair (d + 1) ((pair (m) (f)))))) := by
  simp [step]

@[simp] lemma tr_rel {param k R v : V} (hR : (ℒₛₑₜ).IsRel k R) (hv : IsUTermVec ℒₛₑₜ k v) :
    tr param (^rel k R v) = posPair (atom (penv param) (poff param) R v.[0] v.[1]) := by
  simp [tr, hR, hv, Tr.construction]

@[simp] lemma tr_nrel {param k R v : V} (hR : (ℒₛₑₜ).IsRel k R) (hv : IsUTermVec ℒₛₑₜ k v) :
    tr param (^nrel k R v) = negPair (atom (penv param) (poff param) R v.[0] v.[1]) := by
  simp [tr, hR, hv, Tr.construction]

@[simp] lemma tr_verum (param : V) : tr param ^⊤ = posPair (cneg (1 : V)) := by
  simp [tr, Tr.construction]

@[simp] lemma tr_falsum (param : V) : tr param ^⊥ = negPair (cneg (1 : V)) := by
  simp [tr, Tr.construction]

@[simp] lemma tr_and {param p q : V} (hp : IsUFormula ℒₛₑₜ p) (hq : IsUFormula ℒₛₑₜ q) :
    tr param (p ^⋏ q) = posPair (cand (π₁ (tr param p)) (π₁ (tr param q))) := by
  simp [tr, hp, hq, Tr.construction]

@[simp] lemma tr_or {param p q : V} (hp : IsUFormula ℒₛₑₜ p) (hq : IsUFormula ℒₛₑₜ q) :
    tr param (p ^⋎ q) = negPair (cand (π₂ (tr param p)) (π₂ (tr param q))) := by
  simp [tr, hp, hq, Tr.construction]

@[simp] lemma tr_all {param p : V} (hp : IsUFormula ℒₛₑₜ p) :
    tr param (^∀ p) =
      posPair (all (xlab (pfam param) (pdep param)) (π₁ (tr (step param) p))) := by
  simp [tr, hp, Tr.construction]

@[simp] lemma tr_exs {param p : V} (hp : IsUFormula ℒₛₑₜ p) :
    tr param (^∃ p) =
      negPair (all (xlab (pfam param) (pdep param)) (π₂ (tr (step param) p))) := by
  simp [tr, hp, Tr.construction]

/-- The negative component is the translation of the negation. -/
theorem tr_neg {p : V} (hp : IsUFormula ℒₛₑₜ p) : ∀ param : V,
    π₂ (tr param p) = π₁ (tr param (neg ℒₛₑₜ p)) ∧
      π₂ (tr param (neg ℒₛₑₜ p)) = π₁ (tr param p) := by
  revert p
  apply IsUFormula.induction1 𝚷 (P := fun p => ∀ param : V,
    π₂ (tr param p) = π₁ (tr param (neg ℒₛₑₜ p)) ∧
      π₂ (tr param (neg ℒₛₑₜ p)) = π₁ (tr param p))
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro k r v hr hv param; simp [hr, hv, posPair, negPair]
  · intro k r v hr hv param; simp [hr, hv, posPair, negPair]
  · intro param; simp [posPair, negPair]
  · intro param; simp [posPair, negPair]
  · intro p q hp hq ihp ihq param
    simp [hp, hq, hp.neg, hq.neg, posPair, negPair, (ihp param).1, (ihp param).2,
      (ihq param).1, (ihq param).2]
  · intro p q hp hq ihp ihq param
    simp [hp, hq, hp.neg, hq.neg, posPair, negPair, (ihp param).1, (ihp param).2,
      (ihq param).1, (ihq param).2]
  · intro p hp ih param
    simp [hp, hp.neg, posPair, negPair, (ih (step param)).1, (ih (step param)).2]
  · intro p hp ih param
    simp [hp, hp.neg, posPair, negPair, (ih (step param)).1, (ih (step param)).2]

/-! ## Terms -/

lemma set_uterm_cases {t : V} : IsUTerm ℒₛₑₜ t → (∃ i, t = ^#i) ∨ ∃ i, t = ^&i := by
  intro h
  rcases IsUTerm.case h with h | h | ⟨k, f, v, hf, _, _⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hf (by simp)

lemma vlab_termShift {t : V} (ht : IsUTerm ℒₛₑₜ t) (e m : V) :
    vlab e m (termShift ℒₛₑₜ t) = vlab e (m + 1) t := by
  rcases set_uterm_cases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp
  · simp [ylab, add_assoc, add_comm 1 i]

lemma vlab_termBShift {t : V} (ht : IsUTerm ℒₛₑₜ t) (x e m : V) :
    vlab (x ∷ e) m (termBShift ℒₛₑₜ t) = vlab e m t := by
  rcases set_uterm_cases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp

lemma rel_two {k R : V} (hR : (ℒₛₑₜ).IsRel k R) : k = 2 := ((set_isRel k R).mp hR).1

/-! ## Shift -/

/-- Shifting free variables shifts the free-label offset. -/
theorem tr_shift {p : V} (hp : IsUFormula ℒₛₑₜ p) : ∀ e d m f : V,
    tr (pair (e) ((pair (d) ((pair (m) (f)))))) (shift ℒₛₑₜ p) = tr (pair (e) ((pair (d) ((pair (m + 1) (f)))))) p := by
  revert p
  apply IsUFormula.induction1 𝚷 (P := fun p => ∀ e d m f : V,
    tr (pair (e) ((pair (d) ((pair (m) (f)))))) (shift ℒₛₑₜ p) = tr (pair (e) ((pair (d) ((pair (m + 1) (f)))))) p)
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro k r v hr hv e d m f
    have hk := rel_two hr; subst hk
    simp [hr, hv, hv.termShiftVec, atom, nth_termShiftVec hv,
      vlab_termShift (hv.nth (i := 0) (by simp)), vlab_termShift (hv.nth (i := 1) (by simp))]
  · intro k r v hr hv e d m f
    have hk := rel_two hr; subst hk
    simp [hr, hv, hv.termShiftVec, atom, nth_termShiftVec hv,
      vlab_termShift (hv.nth (i := 0) (by simp)), vlab_termShift (hv.nth (i := 1) (by simp))]
  · intro e d m f; simp
  · intro e d m f; simp
  · intro p q hp hq ihp ihq e d m f
    simp [hp, hq, hp.shift, hq.shift, ihp e d m f, ihq e d m f]
  · intro p q hp hq ihp ihq e d m f
    simp [hp, hq, hp.shift, hq.shift, ihp e d m f, ihq e d m f]
  · intro p hp ih e d m f
    simp [hp, hp.shift, ih]
  · intro p hp ih e d m f
    simp [hp, hp.shift, ih]

/-! ## Substitution of variables -/

/-- The bound-label vector `e'` holds the labels of the terms `w`. -/
def LabAgree (n e e' m w : V) : Prop := ∀ i < n, e'.[i] = vlab e m w.[i]

instance labAgree_definable : 𝚫ᴬ₁-Relation₅ (LabAgree : V → V → V → V → V → Prop) := by
  unfold LabAgree; aesop (config := { terminal := true }) (rule_sets := [Definability])

instance labAgree_definable' (Γ m) :
    Γᴬ_[m + 1]-Relation₅ (LabAgree : V → V → V → V → V → Prop) :=
  labAgree_definable.of_deltaOne

/-- Substituting variable terms `w` for the bound variables replaces the
bound-label vector by the labels of `w`. -/
theorem tr_subst {n p : V} (hp : IsSemiformula ℒₛₑₜ n p) : ∀ a w e e' d m f : V,
    IsSemitermVec ℒₛₑₜ n a w → LabAgree n e e' m w →
    tr (pair (e) ((pair (d) ((pair (m) (f)))))) (subst ℒₛₑₜ w p) = tr (pair (e') ((pair (d) ((pair (m) (f)))))) p := by
  revert n p
  apply IsSemiformula.induction1 𝚷 (P := fun n p => ∀ a w e e' d m f : V,
    IsSemitermVec ℒₛₑₜ n a w → LabAgree n e e' m w →
    tr (pair (e) ((pair (d) ((pair (m) (f)))))) (subst ℒₛₑₜ w p) = tr (pair (e') ((pair (d) ((pair (m) (f)))))) p)
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro n k r v hr hv a w e e' d m f hw he
    have hk := rel_two hr; subst hk
    have key : ∀ i < (2 : V), vlab e m (termSubst ℒₛₑₜ w v.[i]) = vlab e' m v.[i] := by
      intro i hi
      rcases set_term_cases.mp (hv.nth hi) with ⟨j, hj, h⟩ | ⟨j, h⟩
      · rw [h, termSubst_bvar, vlab_bvar, he j hj]
      · rw [h]; simp
    rw [substs_rel hr hv.isUTerm, tr_rel hr (hw.termSubstVec hv).isUTerm, tr_rel hr hv.isUTerm]
    simp only [penv_mk, poff_mk, atom, nth_termSubstVec hv.isUTerm (show (0 : V) < 2 by simp),
      nth_termSubstVec hv.isUTerm (show (1 : V) < 2 by simp), key 0 (by simp), key 1 (by simp)]
  · intro n k r v hr hv a w e e' d m f hw he
    have hk := rel_two hr; subst hk
    have key : ∀ i < (2 : V), vlab e m (termSubst ℒₛₑₜ w v.[i]) = vlab e' m v.[i] := by
      intro i hi
      rcases set_term_cases.mp (hv.nth hi) with ⟨j, hj, h⟩ | ⟨j, h⟩
      · rw [h, termSubst_bvar, vlab_bvar, he j hj]
      · rw [h]; simp
    rw [substs_nrel hr hv.isUTerm, tr_nrel hr (hw.termSubstVec hv).isUTerm, tr_nrel hr hv.isUTerm]
    simp only [penv_mk, poff_mk, atom, nth_termSubstVec hv.isUTerm (show (0 : V) < 2 by simp),
      nth_termSubstVec hv.isUTerm (show (1 : V) < 2 by simp), key 0 (by simp), key 1 (by simp)]
  · intro n a w e e' d m f _ _; simp
  · intro n a w e e' d m f _ _; simp
  · intro n p q hp hq ihp ihq a w e e' d m f hw he
    simp [hp.isUFormula, hq.isUFormula, (hp.subst hw).isUFormula,
      (hq.subst hw).isUFormula, ihp a w e e' d m f hw he, ihq a w e e' d m f hw he]
  · intro n p q hp hq ihp ihq a w e e' d m f hw he
    simp [hp.isUFormula, hq.isUFormula, (hp.subst hw).isUFormula,
      (hq.subst hw).isUFormula, ihp a w e e' d m f hw he, ihq a w e e' d m f hw he]
  · intro n p hp ih a w e e' d m f hw he
    have hq := ih (a + 1) (qVec ℒₛₑₜ w) (xlab f d ∷ e) (xlab f d ∷ e') (d + 1) m f hw.qVec
      (by
        intro i hi
        rcases zero_or_succ i with rfl | ⟨j, rfl⟩
        · simp [qVec]
        · have hj : j < n := by simpa using hi
          simp only [qVec, nth_adjoin_succ, hw.lh]
          rw [nth_termBShiftVec hw.isUTerm hj, vlab_termBShift (hw.isUTerm.nth hj), he j hj])
    simp [hp.isUFormula, (hp.subst hw.qVec).isUFormula, hq]
  · intro n p hp ih a w e e' d m f hw he
    have hq := ih (a + 1) (qVec ℒₛₑₜ w) (xlab f d ∷ e) (xlab f d ∷ e') (d + 1) m f hw.qVec
      (by
        intro i hi
        rcases zero_or_succ i with rfl | ⟨j, rfl⟩
        · simp [qVec]
        · have hj : j < n := by simpa using hi
          simp only [qVec, nth_adjoin_succ, hw.lh]
          rw [nth_termBShiftVec hw.isUTerm hj, vlab_termBShift (hw.isUTerm.nth hj), he j hj])
    simp [hp.isUFormula, (hp.subst hw.qVec).isUFormula, hq]

/-- The eigenvariable instance `free p` of a formula with one bound variable. -/
theorem tr_free {p : V} (hp : IsSemiformula ℒₛₑₜ 1 p) (e d m f : V) :
    tr (pair (e) ((pair (d) ((pair (m) (f)))))) (free ℒₛₑₜ p) = tr (pair ((adjoin (ylab m) (0))) ((pair (d) ((pair (m + 1) (f)))))) p := by
  rw [free, substs1, tr_subst hp.shift 0 (adjoin (^&0) (0)) e (adjoin (ylab m) (0)) d m f (by simp)
    (by intro i hi; have : i = 0 := by simpa using hi
        subst this; simp)]
  exact tr_shift hp.isUFormula _ _ _ _

/-- An instance at a free variable. -/
theorem tr_substs1 {p : V} (hp : IsSemiformula ℒₛₑₜ 1 p) (j e d m f : V) :
    tr (pair (e) ((pair (d) ((pair (m) (f)))))) (substs1 ℒₛₑₜ ^&j p) = tr (pair ((adjoin (ylab (m + j)) (0))) ((pair (d) ((pair (m) (f)))))) p := by
  rw [substs1, tr_subst hp 0 (adjoin (^&j) (0)) e (adjoin (ylab (m + j)) (0)) d m f (by simp)
    (by intro i hi; have : i = 0 := by simpa using hi
        subst this; simp)]

end ZF209.Internal.Tait
end

section
/-! unit: Internal.Tait.Kernel (from ProofSources/Internal/Tait/Kernel.lean) -/
section
/-! # The calculus inside a model, and induction on formulas in models of PA

`IntLogic V` is a portable calculus (`CKernel.Generic.EqLogic`) on the codes of
`V` whose provability predicate is defined by a Σ1 formula. The lemmas about
translations are internal inductions whose hypotheses quantify over parameters,
so they are Π2; models of PA have the induction they need. -/
namespace ZF209.Internal.Tait
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open CKernel.Generic

/-- A calculus on the codes of `V` with Σ1 provability. -/
structure IntLogic (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] where
  D : 𝚺ᴬ₁.Semisentence 1
  S : EqLogic V
  codes_eq : S.toCodes = codes
  prov_iff (x : V) : S.Prov x ↔ D.val.Evalb ![x]
  E_eq (a b : V) : S.E a b = ceqv a b
  ok_iff (x : V) : S.ok x ↔ x ≠ rlab 0

namespace IntLogic
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (L : IntLogic V)

/-- Provability. -/
def Pr (x : V) : Prop := L.D.val.Evalb ![x]

instance pr_definable : 𝚺ᴬ₁-Predicate L.Pr := evalb_definable L.D

lemma pr_iff (x : V) : L.Pr x ↔ L.S.Prov x := (L.prov_iff x).symm

@[simp] lemma s_imp (a b : V) : L.S.imp a b = imp a b := by
  rw [show L.S.imp = L.S.toCodes.imp from rfl, L.codes_eq]; rfl
@[simp] lemma s_mem (a b : V) : L.S.mem a b = mem a b := by
  rw [show L.S.mem = L.S.toCodes.mem from rfl, L.codes_eq]; rfl
@[simp] lemma s_eq (a b : V) : L.S.eq a b = eqc a b := by
  rw [show L.S.eq = L.S.toCodes.eq from rfl, L.codes_eq]; rfl
@[simp] lemma s_all (x a : V) : L.S.all x a = all x a := by
  rw [show L.S.all = L.S.toCodes.all from rfl, L.codes_eq]; rfl
@[simp] lemma s_bot : L.S.bot = (1 : V) := by
  rw [show L.S.bot = L.S.toCodes.bot from rfl, L.codes_eq]; rfl
@[simp] lemma s_neg (a : V) : L.S.neg a = cneg a := by simp [Codes.neg, cneg]
@[simp] lemma s_and (a b : V) : L.S.and a b = cand a b := by simp [Codes.and, cand, cneg]
@[simp] lemma s_or (a b : V) : L.S.or a b = cor a b := by simp [Codes.or, cor, cneg]
@[simp] lemma s_ex (x a : V) : L.S.ex x a = cex x a := by simp [Codes.ex, cex, cneg]
@[simp] lemma s_E (a b : V) : L.S.E a b = ceqv a b := L.E_eq a b
@[simp] lemma s_iff (a b : V) : L.S.iff a b = ciff a b := by
  simp [Codes.iff, ciff, Codes.and, cand, cneg]

end IntLogic

/-! ## Induction on formulas in models of PA -/

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem uformula_induction (Γ : SigmaPiDelta) (s : ℕ) {P : V → Prop} (hP : Γᴬ_[s + 1]-Predicate P)
    (hrel : ∀ k r v, L.IsRel k r → IsUTermVec L k v → P (^rel k r v))
    (hnrel : ∀ k r v, L.IsRel k r → IsUTermVec L k v → P (^nrel k r v))
    (hverum : P ^⊤) (hfalsum : P ^⊥)
    (hand : ∀ p q, IsUFormula L p → IsUFormula L q → P p → P q → P (p ^⋏ q))
    (hor : ∀ p q, IsUFormula L p → IsUFormula L q → P p → P q → P (p ^⋎ q))
    (hall : ∀ p, IsUFormula L p → P p → P (^∀ p))
    (hexs : ∀ p, IsUFormula L p → P p → P (^∃ p)) :
    ∀ p, IsUFormula L p → P p := by
  have hQ : Γᴬ_[s + 1].DefinablePred (fun p : V => IsUFormula L p → P p) :=
    .imp (IsUFormula.definable' (L := L) Γ.alt s) hP
  refine InductionOnHierarchy.order_induction_sigma Γ (s + 1) hQ ?_
  intro p ih hp
  rcases hp.case with ⟨k, r, v, hr, hv, rfl⟩ | ⟨k, r, v, hr, hv, rfl⟩ | rfl | rfl |
    ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩
  · exact hrel k r v hr hv
  · exact hnrel k r v hr hv
  · exact hverum
  · exact hfalsum
  · exact hand p₁ p₂ h₁ h₂ (ih p₁ (by simp) h₁) (ih p₂ (by simp) h₂)
  · exact hor p₁ p₂ h₁ h₂ (ih p₁ (by simp) h₁) (ih p₂ (by simp) h₂)
  · exact hall p₁ h₁ (ih p₁ (by simp) h₁)
  · exact hexs p₁ h₁ (ih p₁ (by simp) h₁)

end

end ZF209.Internal.Tait
end

section
/-! unit: Internal.Tait.Vacuity (from ProofSources/Internal/Tait/Vacuity.lean) -/
section
/-! # Vacuity of translations in foreign labels

A label is foreign to the parameters `(pair (env) ((pair (d) ((pair (m) (f))))))` if it is not `0`, not an
entry of `env`, not a label bound at depth `d` or deeper in family `f`, and not
a free-variable label from offset `m` on. Such a label occurs nowhere in the
translation, and the translation is vacuous in it. -/
namespace ZF209.Internal.Tait
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open CKernel.Generic

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance rlab_definable' (Γ m) : Γᴬ_[m + 1]-Function₁ (rlab : V → V) :=
  .of_sigmaOne (.of_zero rlab_defined.to_definable)

instance xlab_definable' (Γ m) : Γᴬ_[m + 1]-Function₂ (xlab : V → V → V) :=
  .of_sigmaOne (.of_zero xlab_defined.to_definable)

instance ylab_definable' (Γ m) : Γᴬ_[m + 1]-Function₁ (ylab : V → V) :=
  .of_sigmaOne (.of_zero ylab_defined.to_definable)

/-- `x` occurs in no translation with parameters `(pair (e) ((pair (d) ((pair (m) (f))))))`. -/
def Foreign (x e d m f : V) : Prop :=
  x ≠ 0 ∧ (∀ i < len e, e.[i] ≠ x) ∧ (∀ d' ≤ x, d ≤ d' → x ≠ xlab f d') ∧
    (∀ j ≤ x, x ≠ ylab (m + j)) ∧ (x ≠ rlab 0 ∧ x ≠ rlab 1 ∧ x ≠ rlab 2)

instance foreign_definable : 𝚫ᴬ₁-Relation₅ (Foreign : V → V → V → V → V → Prop) := by
  unfold Foreign; aesop (config := { terminal := true }) (rule_sets := [Definability])

instance foreign_definable' (Γ m) : Γᴬ_[m + 1]-Relation₅ (Foreign : V → V → V → V → V → Prop) :=
  foreign_definable.of_deltaOne

lemma Foreign.ne_zero {x e d m f : V} (h : Foreign x e d m f) : x ≠ 0 := h.1

lemma Foreign.nth_ne {x e d m f : V} (h : Foreign x e d m f) (i : V) : e.[i] ≠ x := by
  by_cases hi : i < len e
  · exact h.2.1 i hi
  · rw [nth_lt_len (not_lt.mp hi)]; exact fun h0 => h.1 h0.symm

lemma Foreign.ne_xlab {x e d m f : V} (h : Foreign x e d m f) {d' : V} (hd : d ≤ d') :
    x ≠ xlab f d' := by
  by_cases hx : d' ≤ x
  · exact h.2.2.1 d' hx hd
  · intro e'
    have : d' ≤ x := by
      rw [e']; exact le_trans (le_pair_right _ _) (le_add_of_nonneg_right (by simp))
    exact hx this

lemma Foreign.ne_ylab {x e d m f : V} (h : Foreign x e d m f) (j : V) : x ≠ ylab (m + j) := by
  by_cases hx : j ≤ x
  · exact h.2.2.2.1 j hx
  · intro e'
    have : j ≤ x := by
      rw [e']
      exact le_trans (le_add_of_nonneg_left (by simp)) (le_trans (le_pair_right _ _)
        (le_add_of_nonneg_right (by simp)))
    exact hx this

lemma Foreign.step {x e d m f : V} (h : Foreign x e d m f) :
    Foreign x (xlab f d ∷ e) (d + 1) m f := by
  refine ⟨h.1, ?_, ?_, ?_, h.2.2.2.2⟩
  · intro i _
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · simpa using (h.ne_xlab le_rfl).symm
    · simpa using h.nth_ne i
  · intro d' _ hd; exact h.ne_xlab (le_trans (by simp) hd)
  · intro j _; exact h.ne_ylab j

lemma Foreign.res {x e d m f : V} (h : Foreign x e d m f) :
    x ≠ rlab 0 ∧ x ≠ rlab 1 ∧ x ≠ rlab 2 := h.2.2.2.2

lemma Foreign.vlab_ne {x e d m f t : V} (h : Foreign x e d m f) (ht : IsUTerm ℒₛₑₜ t) :
    vlab e m t ≠ x := by
  rcases set_uterm_cases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simpa using h.nth_ne i
  · simpa using (h.ne_ylab i).symm

end

namespace IntLogic
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (L : IntLogic V)

instance pr_definable_two (Γ) : Γᴬ_[2]-Predicate L.Pr :=
  Bounding.HierarchySymbol.Definable.of_lt (pr_definable L) (by simp)

/-- `a` is vacuous in `x`. -/
def Vac (x a : V) : Prop := L.Pr (imp a (all x a))

variable {L}

lemma vac_iff {x a : V} : L.Vac x a ↔ L.S.Prov (L.S.imp a (L.S.all x a)) := by
  simp [Vac, pr_iff]

lemma vac_imp {x a b : V} (ha : L.Vac x a) (hb : L.Vac x b) : L.Vac x (imp a b) := by
  rw [vac_iff] at *
  simpa using L.S.toLogic.implicationVacuity x a b (by simpa using ha) (by simpa using hb)

lemma vac_neg {x a : V} (ha : L.Vac x a) : L.Vac x (cneg a) := by
  rw [vac_iff] at *
  simpa using L.S.toLogic.negationVacuity x a (by simpa using ha)

lemma vac_and {x a b : V} (ha : L.Vac x a) (hb : L.Vac x b) : L.Vac x (cand a b) := by
  rw [vac_iff] at *
  simpa using L.S.toLogic.andVacuity x a b (by simpa using ha) (by simpa using hb)

lemma vac_all {x a : V} (y : V) (ha : L.Vac x a) : L.Vac x (all y a) := by
  rw [vac_iff] at *
  simpa using L.S.toLogic.universalVacuity x y a (by simpa using ha)

lemma vac_mem {x a b : V} (ha : x ≠ a) (hb : x ≠ b) : L.Vac x (mem a b) := by
  rw [vac_iff]; simpa using L.S.memVac a b x ha hb

lemma vac_bot {x : V} (hx : x ≠ 0) : L.Vac x 1 := by
  have hc : cantor (0 : V) 0 = 0 := by
    have h := two_mul_cantor (0 : V) 0
    simpa using h
  have : (1 : V) = mem 0 0 := by simp [mem, hc]
  rw [this]; exact vac_mem hx hx

lemma vac_iff' {x a b : V} (ha : L.Vac x a) (hb : L.Vac x b) : L.Vac x (ciff a b) :=
  vac_and (vac_imp ha hb) (vac_imp hb ha)

lemma vac_cex {x a : V} (y : V) (ha : L.Vac x a) : L.Vac x (cex y a) :=
  vac_neg (vac_all y (vac_neg ha))

lemma vac_ceqv {x a b : V} (hz : x ≠ rlab 0) (ha : x ≠ a) (hb : x ≠ b) : L.Vac x (ceqv a b) :=
  vac_and (vac_all _ (vac_iff' (vac_mem hz ha) (vac_mem hz hb)))
    (vac_all _ (vac_iff' (vac_mem ha hz) (vac_mem hb hz)))

lemma vac_atomL {x R a b : V} (hr : x ≠ rlab 0 ∧ x ≠ rlab 1 ∧ x ≠ rlab 2) (ha : x ≠ a)
    (hb : x ≠ b) : L.Vac x (atomL R a b) := by
  unfold atomL
  split
  · exact vac_ceqv hr.1 ha hb
  · exact vac_cex _ (vac_cex _ (vac_and (vac_and (vac_ceqv hr.1 ha hr.2.1)
      (vac_ceqv hr.1 hb hr.2.2)) (vac_mem hr.2.1 hr.2.2)))

lemma vac_atom {x e m R t₀ t₁ : V} (hr : x ≠ rlab 0 ∧ x ≠ rlab 1 ∧ x ≠ rlab 2)
    (h₀ : vlab e m t₀ ≠ x) (h₁ : vlab e m t₁ ≠ x) : L.Vac x (atom e m R t₀ t₁) :=
  vac_atomL hr (Ne.symm h₀) (Ne.symm h₁)

end IntLogic

/-! ## Vacuity of translations -/

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (L : IntLogic V)
open IntLogic

/-- Both components of a translation are vacuous in a foreign label. -/
theorem tr_vac {p : V} (hp : IsUFormula ℒₛₑₜ p) : ∀ e d m f x : V, Foreign x e d m f →
    L.Vac x (π₁ (tr (pair (e) ((pair (d) ((pair (m) (f)))))) p)) ∧ L.Vac x (π₂ (tr (pair (e) ((pair (d) ((pair (m) (f)))))) p)) := by
  revert p
  apply uformula_induction 𝚷 1 (P := fun p => ∀ e d m f x : V, Foreign x e d m f →
    L.Vac x (π₁ (tr (pair (e) ((pair (d) ((pair (m) (f)))))) p)) ∧ L.Vac x (π₂ (tr (pair (e) ((pair (d) ((pair (m) (f)))))) p)))
  · unfold Vac; aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro k r v hr hv e d m f x hx
    have hk := rel_two hr; subst hk
    have ha : L.Vac x (atom e m r v.[0] v.[1]) :=
      vac_atom hx.res (hx.vlab_ne (hv.nth (by simp))) (hx.vlab_ne (hv.nth (by simp)))
    simp only [tr_rel hr hv, posPair, pi₁_pair, pi₂_pair, penv_mk, poff_mk]
    exact ⟨ha, vac_neg ha⟩
  · intro k r v hr hv e d m f x hx
    have hk := rel_two hr; subst hk
    have ha : L.Vac x (atom e m r v.[0] v.[1]) :=
      vac_atom hx.res (hx.vlab_ne (hv.nth (by simp))) (hx.vlab_ne (hv.nth (by simp)))
    simp only [tr_nrel hr hv, negPair, pi₁_pair, pi₂_pair, penv_mk, poff_mk]
    exact ⟨vac_neg ha, ha⟩
  · intro e d m f x hx
    simp only [tr_verum, posPair, pi₁_pair, pi₂_pair]
    exact ⟨vac_neg (vac_bot hx.ne_zero), vac_neg (vac_neg (vac_bot hx.ne_zero))⟩
  · intro e d m f x hx
    simp only [tr_falsum, negPair, pi₁_pair, pi₂_pair]
    exact ⟨vac_neg (vac_neg (vac_bot hx.ne_zero)), vac_neg (vac_bot hx.ne_zero)⟩
  · intro p q hp hq ihp ihq e d m f x hx
    have hp' := ihp e d m f x hx; have hq' := ihq e d m f x hx
    simp only [tr_and hp hq, posPair, pi₁_pair, pi₂_pair]
    exact ⟨vac_and hp'.1 hq'.1, vac_neg (vac_and hp'.1 hq'.1)⟩
  · intro p q hp hq ihp ihq e d m f x hx
    have hp' := ihp e d m f x hx; have hq' := ihq e d m f x hx
    simp only [tr_or hp hq, negPair, pi₁_pair, pi₂_pair]
    exact ⟨vac_neg (vac_and hp'.2 hq'.2), vac_and hp'.2 hq'.2⟩
  · intro p hp ih e d m f x hx
    have h := ih (xlab f d ∷ e) (d + 1) m f x hx.step
    simp only [tr_all hp, posPair, pi₁_pair, pi₂_pair, step_mk, pfam_mk, pdep_mk]
    exact ⟨vac_all _ h.1, vac_neg (vac_all _ h.1)⟩
  · intro p hp ih e d m f x hx
    have h := ih (xlab f d ∷ e) (d + 1) m f x hx.step
    simp only [tr_exs hp, negPair, pi₁_pair, pi₂_pair, step_mk, pfam_mk, pdep_mk]
    exact ⟨vac_neg (vac_all _ h.2), vac_all _ h.2⟩

end

end ZF209.Internal.Tait
end

section
/-! unit: Internal.Tait.Rename (from ProofSources/Internal/Tait/Rename.lean) -/
section
/-! # Substitution of a label in a translation

If two bound-label vectors agree except that some entries are `a` on one side
and `b` on the other, and neither `a` nor `b` is bound in the translation, then
`a = b` makes the two translations equivalent. With vacuity this gives
specialization and existential introduction at a binder. -/
namespace ZF209.Internal.Tait
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open CKernel.Generic

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `e'` is `e` with some entries `a` replaced by `b`. -/
def EnvSub (a b e e' : V) : Prop :=
  len e = len e' ∧ ∀ i < len e, e.[i] = e'.[i] ∨ (e.[i] = a ∧ e'.[i] = b)

/-- `a` is not bound at depth `d` or deeper in family `f`. -/
def Unbound (a d f : V) : Prop := ∀ d' ≤ a, d ≤ d' → a ≠ xlab f d'

/-- `x` is not a reserved label. -/
def NotRes (x : V) : Prop := x ≠ rlab 0 ∧ x ≠ rlab 1 ∧ x ≠ rlab 2

/-- No entry of `e` is reserved. -/
def EnvNotRes (e : V) : Prop := ∀ i < len e, NotRes e.[i]

instance notRes_definable : 𝚫ᴬ₁-Predicate (NotRes : V → Prop) := by
  unfold NotRes; aesop (config := { terminal := true }) (rule_sets := [Definability])

instance notRes_definable' (Γ m) : Γᴬ_[m + 1]-Predicate (NotRes : V → Prop) :=
  notRes_definable.of_deltaOne

instance envNotRes_definable : 𝚫ᴬ₁-Predicate (EnvNotRes : V → Prop) := by
  unfold EnvNotRes NotRes; aesop (config := { terminal := true }) (rule_sets := [Definability])

instance envNotRes_definable' (Γ m) : Γᴬ_[m + 1]-Predicate (EnvNotRes : V → Prop) :=
  envNotRes_definable.of_deltaOne

@[simp] lemma rlab_inj {k k' : V} : rlab k = rlab k' ↔ k = k' := by simp [rlab]
@[simp] lemma rlab_ne_zero (k : V) : rlab k ≠ 0 := by simp [rlab]

lemma notRes_ylab (j : V) : NotRes (ylab j) := by simp [NotRes, ylab, rlab]
lemma notRes_xlab (f d : V) : NotRes (xlab f d) := by
  have h2 : (1 : V) < f + 2 := lt_of_lt_of_le one_lt_two (le_add_of_nonneg_left (by simp))
  simp [NotRes, xlab, rlab, h2.ne']

lemma EnvNotRes.nth {e : V} (h : EnvNotRes e) (i : V) : NotRes e.[i] := by
  by_cases hi : i < len e
  · exact h i hi
  · rw [nth_lt_len (not_lt.mp hi)]; simp [NotRes, (rlab_ne_zero _).symm]

lemma EnvNotRes.step {e x : V} (h : EnvNotRes e) (hx : NotRes x) : EnvNotRes (x ∷ e) := by
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · simpa using hx
  · simpa using h.nth i

lemma EnvNotRes.vlab {e m t : V} (h : EnvNotRes e) (ht : IsUTerm ℒₛₑₜ t) : NotRes (vlab e m t) := by
  rcases set_uterm_cases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simpa using h.nth i
  · simpa using notRes_ylab (m + i)

instance envSub_definable : 𝚫ᴬ₁-Relation₄ (EnvSub : V → V → V → V → Prop) := by
  unfold EnvSub; aesop (config := { terminal := true }) (rule_sets := [Definability])

instance envSub_definable' (Γ m) : Γᴬ_[m + 1]-Relation₄ (EnvSub : V → V → V → V → Prop) :=
  envSub_definable.of_deltaOne

instance unbound_definable : 𝚫ᴬ₁-Relation₃ (Unbound : V → V → V → Prop) := by
  unfold Unbound; aesop (config := { terminal := true }) (rule_sets := [Definability])

instance unbound_definable' (Γ m) : Γᴬ_[m + 1]-Relation₃ (Unbound : V → V → V → Prop) :=
  unbound_definable.of_deltaOne

lemma Unbound.ne {a d f : V} (h : Unbound a d f) {d' : V} (hd : d ≤ d') : a ≠ xlab f d' := by
  by_cases ha : d' ≤ a
  · exact h d' ha hd
  · intro e'
    have : d' ≤ a := by
      rw [e']; exact le_trans (le_pair_right _ _) (le_add_of_nonneg_right (by simp))
    exact ha this

lemma Unbound.step {a d f : V} (h : Unbound a d f) : Unbound a (d + 1) f :=
  fun d' _ hd => h.ne (le_trans (by simp) hd)

lemma EnvSub.step {a b e e' : V} (h : EnvSub a b e e') (x : V) : EnvSub a b (x ∷ e) (x ∷ e') := by
  refine ⟨by simp [h.1], ?_⟩
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · simp
  · simpa using h.2 i (by simpa using hi)

lemma EnvSub.nth {a b e e' : V} (h : EnvSub a b e e') (i : V) :
    e.[i] = e'.[i] ∨ (e.[i] = a ∧ e'.[i] = b) := by
  by_cases hi : i < len e
  · exact h.2 i hi
  · left
    rw [nth_lt_len (not_lt.mp hi), nth_lt_len (by rw [← h.1]; exact not_lt.mp hi)]

lemma EnvSub.vlab {a b e e' m t : V} (h : EnvSub a b e e') (ht : IsUTerm ℒₛₑₜ t) :
    vlab e m t = vlab e' m t ∨ (vlab e m t = a ∧ vlab e' m t = b) := by
  rcases set_uterm_cases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simpa using h.nth i
  · simp

end

namespace IntLogic
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (L : IntLogic V)

/-- Under `a = b`, `A` and `A'` are equivalent. -/
def SubEq (a b A A' : V) : Prop := L.Pr (imp (ceqv a b) (ciff A A'))

variable {L}
open Logic

lemma sub_iff {a b A A' : V} :
    L.SubEq a b A A' ↔ L.S.toLogic.Ctx [L.S.E a b] (L.S.iff A A') := by
  constructor
  · intro h
    exact .mp Ctx.head (.thm (by simpa [SubEq, pr_iff] using h))
  · intro h
    simpa [SubEq, pr_iff] using h.deduction.empty

lemma sub_refl (a b A : V) : L.SubEq a b A A := sub_iff.mpr (Ctx.iffRefl _)

lemma sub_imp {a b A A' B B' : V} (h₁ : L.SubEq a b A A') (h₂ : L.SubEq a b B B') :
    L.SubEq a b (imp A B) (imp A' B') := by
  rw [sub_iff] at *; simpa using Ctx.impCongr h₁ h₂

lemma sub_neg {a b A A' : V} (h : L.SubEq a b A A') : L.SubEq a b (cneg A) (cneg A') := by
  rw [sub_iff] at *; simpa using Ctx.negCongr h

lemma sub_and {a b A A' B B' : V} (h₁ : L.SubEq a b A A') (h₂ : L.SubEq a b B B') :
    L.SubEq a b (cand A B) (cand A' B') := by
  rw [sub_iff] at *; simpa using Ctx.andCongr h₁ h₂

lemma sub_all {a b A A' : V} (x : V) (hz : x ≠ rlab 0) (ha : x ≠ a) (hb : x ≠ b)
    (h : L.SubEq a b A A') : L.SubEq a b (all x A) (all x A') := by
  rw [sub_iff] at *
  have hv : ∀ h, h ∈ [L.S.E a b] → L.S.Prov (L.S.imp h (L.S.all x h)) := by
    intro h hh
    rw [List.mem_singleton.mp hh]
    simpa using vac_iff.mp (vac_ceqv (L := L) hz ha hb)
  simpa using Ctx.allCongr x hv h

lemma sub_ex {a b A A' : V} (x : V) (hz : x ≠ rlab 0) (ha : x ≠ a) (hb : x ≠ b)
    (h : L.SubEq a b A A') : L.SubEq a b (cex x A) (cex x A') :=
  sub_neg (sub_all x hz ha hb (sub_neg h))

lemma sub_trans {a b A B C : V} (h₁ : L.SubEq a b A B) (h₂ : L.SubEq a b B C) :
    L.SubEq a b A C := by
  rw [sub_iff] at *; exact Ctx.iffTrans h₁ h₂

lemma ok_of_notRes {x : V} (h : x ≠ rlab 0) : L.S.ok x := (L.ok_iff x).mpr h

lemma sub_ceqv_left {a b l l' w : V} (ha : NotRes a) (hb : NotRes b) (hw : w ≠ rlab 0)
    (h : l = l' ∨ (l = a ∧ l' = b)) : L.SubEq a b (ceqv l w) (ceqv l' w) := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · exact sub_refl _ _ _
  · simpa [SubEq, pr_iff] using L.S.eLeftIff (ok_of_notRes ha.1) (ok_of_notRes hb.1) (ok_of_notRes hw)

lemma sub_ceqv_right {a b l r r' : V} (ha : NotRes a) (hb : NotRes b) (hl : l ≠ rlab 0)
    (h : r = r' ∨ (r = a ∧ r' = b)) : L.SubEq a b (ceqv l r) (ceqv l r') := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · exact sub_refl _ _ _
  · simpa [SubEq, pr_iff] using L.S.eRightIff (ok_of_notRes ha.1) (ok_of_notRes hb.1) (ok_of_notRes hl)

lemma sub_atomL {a b l₀ l₀' l₁ l₁' : V} (R : V) (ha : NotRes a) (hb : NotRes b)
    (hl₀ : NotRes l₀') (hl₁ : NotRes l₁) (h₀ : l₀ = l₀' ∨ (l₀ = a ∧ l₀' = b))
    (h₁ : l₁ = l₁' ∨ (l₁ = a ∧ l₁' = b)) :
    L.SubEq a b (atomL R l₀ l₁) (atomL R l₀' l₁') := by
  have r₁ : rlab (1 : V) ≠ rlab 0 := by simp
  have r₂ : rlab (2 : V) ≠ rlab 0 := by simp
  unfold atomL
  split
  · exact sub_trans (sub_ceqv_left ha hb hl₁.1 h₀) (sub_ceqv_right ha hb hl₀.1 h₁)
  · refine sub_ex _ (by simp) (Ne.symm ha.2.1) (Ne.symm hb.2.1)
      (sub_ex _ (by simp) (Ne.symm ha.2.2) (Ne.symm hb.2.2)
        (sub_and (sub_and (sub_ceqv_left ha hb r₁ h₀) (sub_ceqv_left ha hb r₂ h₁)) (sub_refl _ _ _)))

end IntLogic

/-! ## Substitution in translations -/

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (L : IntLogic V)
open IntLogic

theorem tr_sub {p : V} (hp : IsUFormula ℒₛₑₜ p) : ∀ a b e e' d m f : V,
    EnvSub a b e e' → Unbound a d f → Unbound b d f → NotRes a → NotRes b →
    EnvNotRes e → EnvNotRes e' →
    L.SubEq a b (π₁ (tr (pair (e) ((pair (d) ((pair (m) (f)))))) p)) (π₁ (tr (pair (e') ((pair (d) ((pair (m) (f)))))) p)) ∧
      L.SubEq a b (π₂ (tr (pair (e) ((pair (d) ((pair (m) (f)))))) p)) (π₂ (tr (pair (e') ((pair (d) ((pair (m) (f)))))) p)) := by
  revert p
  apply uformula_induction 𝚷 1 (P := fun p => ∀ a b e e' d m f : V,
    EnvSub a b e e' → Unbound a d f → Unbound b d f → NotRes a → NotRes b →
    EnvNotRes e → EnvNotRes e' →
    L.SubEq a b (π₁ (tr (pair (e) ((pair (d) ((pair (m) (f)))))) p)) (π₁ (tr (pair (e') ((pair (d) ((pair (m) (f)))))) p)) ∧
      L.SubEq a b (π₂ (tr (pair (e) ((pair (d) ((pair (m) (f)))))) p)) (π₂ (tr (pair (e') ((pair (d) ((pair (m) (f)))))) p)))
  · unfold SubEq; aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro k r v hr hv a b e e' d m f he _ _ hna hnb hne hne'
    have hk := rel_two hr; subst hk
    have hA : L.SubEq a b (atom e m r v.[0] v.[1]) (atom e' m r v.[0] v.[1]) :=
      sub_atomL r hna hnb (hne'.vlab (hv.nth (by simp))) (hne.vlab (hv.nth (by simp)))
        (he.vlab (hv.nth (by simp))) (he.vlab (hv.nth (by simp)))
    simp only [tr_rel hr hv, posPair, pi₁_pair, pi₂_pair, penv_mk, poff_mk]
    exact ⟨hA, sub_neg hA⟩
  · intro k r v hr hv a b e e' d m f he _ _ hna hnb hne hne'
    have hk := rel_two hr; subst hk
    have hA : L.SubEq a b (atom e m r v.[0] v.[1]) (atom e' m r v.[0] v.[1]) :=
      sub_atomL r hna hnb (hne'.vlab (hv.nth (by simp))) (hne.vlab (hv.nth (by simp)))
        (he.vlab (hv.nth (by simp))) (he.vlab (hv.nth (by simp)))
    simp only [tr_nrel hr hv, negPair, pi₁_pair, pi₂_pair, penv_mk, poff_mk]
    exact ⟨sub_neg hA, hA⟩
  · intro a b e e' d m f _ _ _ _ _ _ _
    simp only [tr_verum]; exact ⟨sub_refl _ _ _, sub_refl _ _ _⟩
  · intro a b e e' d m f _ _ _ _ _ _ _
    simp only [tr_falsum]; exact ⟨sub_refl _ _ _, sub_refl _ _ _⟩
  · intro p q hp hq ihp ihq a b e e' d m f he ha hb hna hnb hne hne'
    have h₁ := ihp a b e e' d m f he ha hb hna hnb hne hne'
    have h₂ := ihq a b e e' d m f he ha hb hna hnb hne hne'
    simp only [tr_and hp hq, posPair, pi₁_pair, pi₂_pair]
    exact ⟨sub_and h₁.1 h₂.1, sub_neg (sub_and h₁.1 h₂.1)⟩
  · intro p q hp hq ihp ihq a b e e' d m f he ha hb hna hnb hne hne'
    have h₁ := ihp a b e e' d m f he ha hb hna hnb hne hne'
    have h₂ := ihq a b e e' d m f he ha hb hna hnb hne hne'
    simp only [tr_or hp hq, negPair, pi₁_pair, pi₂_pair]
    exact ⟨sub_neg (sub_and h₁.2 h₂.2), sub_and h₁.2 h₂.2⟩
  · intro p hp ih a b e e' d m f he ha hb hna hnb hne hne'
    have h := ih a b _ _ (d + 1) m f (he.step (xlab f d)) ha.step hb.step hna hnb
      (hne.step (notRes_xlab f d)) (hne'.step (notRes_xlab f d))
    simp only [tr_all hp, posPair, pi₁_pair, pi₂_pair, step_mk, pfam_mk, pdep_mk]
    have hA := sub_all (xlab f d) (notRes_xlab f d).1 (ha.ne le_rfl).symm (hb.ne le_rfl).symm h.1
    exact ⟨hA, sub_neg hA⟩
  · intro p hp ih a b e e' d m f he ha hb hna hnb hne hne'
    have h := ih a b _ _ (d + 1) m f (he.step (xlab f d)) ha.step hb.step hna hnb
      (hne.step (notRes_xlab f d)) (hne'.step (notRes_xlab f d))
    simp only [tr_exs hp, negPair, pi₁_pair, pi₂_pair, step_mk, pfam_mk, pdep_mk]
    have hA := sub_all (xlab f d) (notRes_xlab f d).1 (ha.ne le_rfl).symm (hb.ne le_rfl).symm h.2
    exact ⟨sub_neg hA, hA⟩

end

end ZF209.Internal.Tait
end

section
/-! unit: Internal.Tait.Binder (from ProofSources/Internal/Tait/Binder.lean) -/
section
/-! # Binders: specialization, existential introduction and alpha-renaming

For a body `q` with bound-label vector `E`, write `A z` for the translation of
`q` with `z` pushed onto `E`. If `x` occurs nowhere in `A y` and neither label is
bound in `q`'s translation, then `∀x A x → A y` and `A y → ∃x A x`; if moreover
`y` occurs nowhere in `A x`, then `∀x A x ↔ ∀y A y`. Iterating the last step
gives `tr_alpha`: translations in the two families, at any depths, are
equivalent. -/
namespace ZF209.Internal.Tait
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open CKernel.Generic

namespace IntLogic
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {L : IntLogic V}
open Logic

lemma sub_mp {a b A A' : V} (h : L.SubEq a b A A') :
    L.S.Prov (L.S.imp (L.S.E a b) (L.S.imp A A')) :=
  (sub_iff.mp h).andLeft.deduction.empty

lemma sub_mpr {a b A A' : V} (h : L.SubEq a b A A') :
    L.S.Prov (L.S.imp (L.S.E a b) (L.S.imp A' A)) :=
  (sub_iff.mp h).andRight.deduction.empty

lemma vac_prov {x a : V} (h : L.Vac x a) : L.S.Prov (L.S.imp a (L.S.all x a)) := vac_iff.mp h

/-- Specialization of `∀x A` at `y`. -/
lemma specialize {x y A A' : V} (hxy : x ≠ y) (hx : x ≠ rlab 0) (hy : y ≠ rlab 0)
    (sub : L.SubEq y x A' A) (vac : L.Vac x A') : L.Pr (imp (all x A) A') := by
  rw [pr_iff]
  simpa using L.S.specialize hxy ((L.ok_iff x).mpr hx) ((L.ok_iff y).mpr hy) (sub_mpr sub)
    (vac_prov vac)

/-- Existential introduction at `y`. -/
lemma exIntro {x y A A' : V} (hxy : x ≠ y) (hx : x ≠ rlab 0) (hy : y ≠ rlab 0)
    (sub : L.SubEq y x A' A) (vac : L.Vac x A') : L.Pr (imp A' (cex x A)) := by
  rw [pr_iff]
  simpa using L.S.exIntro hxy ((L.ok_iff x).mpr hx) ((L.ok_iff y).mpr hy) (sub_mp sub)
    (vac_prov vac)

/-- Renaming the bound label of `∀`. -/
lemma alphaAll {x y A B : V} (hxy : x ≠ y) (hx : x ≠ rlab 0) (hy : y ≠ rlab 0)
    (subxy : L.SubEq y x B A) (subyx : L.SubEq x y A B)
    (vacA : L.Vac y A) (vacB : L.Vac x B) :
    L.Pr (ciff (all x A) (all y B)) := by
  have h₁ : L.S.Prov (L.S.imp (L.S.all x A) B) := by
    simpa [pr_iff] using specialize hxy hx hy subxy vacB
  have h₂ : L.S.Prov (L.S.imp (L.S.all y B) A) := by
    simpa [pr_iff] using specialize hxy.symm hy hx subyx vacA
  have v₁ : L.S.Prov (L.S.imp (L.S.all x A) (L.S.all y (L.S.all x A))) :=
    L.S.toLogic.universalVacuity y x A (vac_prov vacA)
  have v₂ : L.S.Prov (L.S.imp (L.S.all y B) (L.S.all x (L.S.all y B))) :=
    L.S.toLogic.universalVacuity x y B (vac_prov vacB)
  have c₁ : L.S.toLogic.Ctx [L.S.all x A] (L.S.all y B) :=
    .mp (.mp Ctx.head (.thm v₁)) (.mp (.thm (L.S.gen y h₁)) (.thm (L.S.r2 _ _ _)))
  have c₂ : L.S.toLogic.Ctx [L.S.all y B] (L.S.all x A) :=
    .mp (.mp Ctx.head (.thm v₂)) (.mp (.thm (L.S.gen x h₂)) (.thm (L.S.r2 _ _ _)))
  rw [pr_iff]; simpa using (Ctx.iffIntro c₁ c₂).empty

lemma iff_refl' (A : V) : L.Pr (ciff A A) := by
  rw [pr_iff]; simpa using (Ctx.iffRefl (S := L.S.toLogic) (Γ := []) A).empty

lemma iff_trans' {A B C : V} (h₁ : L.Pr (ciff A B)) (h₂ : L.Pr (ciff B C)) : L.Pr (ciff A C) := by
  rw [pr_iff] at *
  have := Ctx.iffTrans (S := L.S.toLogic) (Γ := []) (.thm (by simpa using h₁)) (.thm (by simpa using h₂))
  simpa using this.empty

lemma iff_neg' {A B : V} (h : L.Pr (ciff A B)) : L.Pr (ciff (cneg A) (cneg B)) := by
  rw [pr_iff] at *
  simpa using (Ctx.negCongr (S := L.S.toLogic) (Γ := []) (.thm (by simpa using h))).empty

lemma iff_and' {A A' B B' : V} (h₁ : L.Pr (ciff A A')) (h₂ : L.Pr (ciff B B')) :
    L.Pr (ciff (cand A B) (cand A' B')) := by
  rw [pr_iff] at *
  simpa using (Ctx.andCongr (S := L.S.toLogic) (Γ := []) (.thm (by simpa using h₁))
    (.thm (by simpa using h₂))).empty

lemma iff_all' (x : V) {A B : V} (h : L.Pr (ciff A B)) : L.Pr (ciff (all x A) (all x B)) := by
  rw [pr_iff] at *; simpa using L.S.toLogic.allIff x (by simpa using h)

end IntLogic

/-! ## Labels of the two families -/

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

@[simp] lemma xlab_inj {f f' d d' : V} : xlab f d = xlab f' d' ↔ f = f' ∧ d = d' := by
  simp [xlab]

@[simp] lemma xlab_ne_ylab (f d j : V) : xlab f d ≠ ylab j := by
  simp [xlab, ylab]

@[simp] lemma ylab_ne_xlab (f d j : V) : ylab j ≠ xlab f d := (xlab_ne_ylab f d j).symm

@[simp] lemma xlab_ne_zero (f d : V) : xlab f d ≠ 0 := by simp [xlab]

@[simp] lemma xlab_ne_rlab (f d k : V) : xlab f d ≠ rlab k := by
  have h2 : (1 : V) < f + 2 := lt_of_lt_of_le one_lt_two (le_add_of_nonneg_left (by simp))
  simp [xlab, rlab, h2.ne']

end

end ZF209.Internal.Tait
end


