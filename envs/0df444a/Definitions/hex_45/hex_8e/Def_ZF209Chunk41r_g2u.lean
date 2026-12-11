-- Prove2me | Definitions.hex_45.hex_8e.Def_ZF209Chunk41r_g2u
-- name    : ZF209Chunk41r_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:33:52.036743+00:00
-- url     : https://prove2.me/theorems/458e445b-a005-5457-886b-794708605118
-- title:
--   ZF209Chunk41r_g2u
-- statement:
--   ZF209Chunk41r_g2u is a chunk in the ZF209 exact-theory development, the 41 repair successor importing the published Def_ZF209Chunk39_g2u, Def_ZF209Chunk40_g2u and Def_ZF209AesopInit modules (plus Mathlib/Aesop). It develops the kernel, codes, connectives, model and halting machinery required for the 209-stage construction, with plain-string display functions and percent-priority Aesop rules in place of the guard-rejected forms.

module

public import Definitions.hex_13.hex_73.Def_ZF209Chunk39_g2u
public import Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
public import Definitions.hex_3e.hex_bf.Def_ZF209Chunk40_g2u
public import Mathlib.Tactic.Ring
public import Mathlib.SetTheory.Cardinal.Basic
public import Aesop
public import Aesop.Frontend.Command
public import Mathlib.Computability.Primrec.List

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
/-! unit: CKernel.Nat (from ProofSources/CKernel/Nat.lean) -/
section
/-! # The machine's calculus on standard codes

`natSys` reads the generic calculus on `ℕ` with the machine's own provability
predicate `ExactProvable`. -/
namespace ZF209.CKernel
open C209Soundness

/-- The code constructors on standard codes. -/
def natCodes : Generic.Codes Nat where
  imp := impCode
  mem := memCode
  eq := eqCode
  all := allCode
  bot := 1

/-- The machine's calculus on standard codes. -/
def natSys : Generic.Sys Nat where
  toCodes := natCodes
  Prov := ExactProvable
  le := (· ≤ ·)
  mp := fun ha hab => provable_mp ha hab
  gen := fun x {_} h => provable_gen x h
  h1 := fun d h => (Derivation.h1 d h).provable
  h2 := fun d a h => (Derivation.h2 d a h).provable
  h3 := fun h d a => (Derivation.h3 h d a).provable
  h4 := fun h d a => (Derivation.h4 h d a).provable
  h5 := fun d h => (Derivation.h5 d h).provable
  h6 := fun d a h => (Derivation.h6 d a h).provable
  r8 := fun a b c u hu => (Derivation.r8 a b c u hu).provable
  gate := fun a b c hca hcb => (Derivation.gate a b c hca hcb).provable
  refl := Nat.le_refl
  boundLeft := fun b h => Dominated.le_l b h
  boundRight := fun a h => Dominated.le_r a h

end ZF209.CKernel
end

section
/-! unit: Internal.Codes (from ProofSources/Internal/Codes.lean) -/
section
/-! # The machine's code constructors in models of arithmetic

The machine codes formulas with the Cantor pairing: implication `4⟨a,b⟩`,
membership `4⟨a,b⟩+1`, quantification `4⟨a,x⟩+2` and equality `4⟨a,b⟩+3`.
This file defines the same constructors in every model of `𝗜𝚺₁`, with Σ0
definitions, and shows that in `ℕ` they are the machine's own. -/
namespace ZF209.Internal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def cantorDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 0)]), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.bvar 2)]), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.bvar 2)]), (Semiterm.numeral 1)])]), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 2)])])])

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma succ_product_even (s : V) : ∃ h : V, 2 * h = s * (s + 1) := by
  rcases even_or_odd s with ⟨x, rfl | rfl⟩
  · exact ⟨x * (2 * x + 1), by ring⟩
  · exact ⟨(2 * x + 1) * (x + 1), by ring⟩

lemma cantor_existsUnique (a b : V) : ∃! z : V, 2 * z = (a + b) * (a + b + 1) + 2 * b := by
  obtain ⟨h, hh⟩ := succ_product_even (a + b)
  refine ⟨h + b, ?_, fun y hy => ?_⟩
  · show 2 * (h + b) = _
    rw [mul_add, hh]
  · show y = h + b
    apply mul_left_cancel₀ (by simp : (2 : V) ≠ 0)
    rw [show 2 * y = _ from hy, mul_add (2 : V) h b, hh]

/-- Cantor pairing in a model. -/
noncomputable def cantor (a b : V) : V := Classical.choose! (cantor_existsUnique a b)

lemma two_mul_cantor (a b : V) : 2 * cantor a b = (a + b) * (a + b + 1) + 2 * b :=
  Classical.choose!_spec (cantor_existsUnique a b)

lemma cantor_eq_iff {a b z : V} : z = cantor a b ↔ 2 * z = (a + b) * (a + b + 1) + 2 * b :=
  ⟨fun h => h ▸ two_mul_cantor a b,
    fun h => (cantor_existsUnique a b).unique h (two_mul_cantor a b)⟩

instance cantor_defined : 𝚺ᴬ₀-Function₂ (cantor : V → V → V) via cantorDef :=
  .mk fun v => by simp [cantorDef, cantor_eq_iff]

/-- The machine's code constructors in `V`. -/
noncomputable def imp (a b : V) : V := 4 * cantor a b
noncomputable def mem (a b : V) : V := 4 * cantor a b + 1
noncomputable def all (x a : V) : V := 4 * cantor a x + 2
noncomputable def eqc (a b : V) : V := 4 * cantor a b + 3

end

def impDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (cantorDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 4), (Semiterm.bvar 0)])])))
def memDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (cantorDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 4), (Semiterm.bvar 0)]), (Semiterm.numeral 1)])])))
def allDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (cantorDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 4), (Semiterm.bvar 0)]), (Semiterm.numeral 2)])])))
def eqcDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (cantorDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 4), (Semiterm.bvar 0)]), (Semiterm.numeral 3)])])))

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma le_four_mul (c : V) : c ≤ 4 * c := le_mul_of_one_le_left (by simp) (by simp)

instance imp_defined : 𝚺ᴬ₀-Function₂ (imp : V → V → V) via impDef := .mk fun v => by
  simp [impDef, imp]; intro h; rw [h]; exact le_four_mul _

instance mem_defined : 𝚺ᴬ₀-Function₂ (mem : V → V → V) via memDef := .mk fun v => by
  simp [memDef, mem]; intro h; rw [h]; exact le_trans (le_four_mul _) (by simp)

instance all_defined : 𝚺ᴬ₀-Function₂ (all : V → V → V) via allDef := .mk fun v => by
  simp [allDef, all]; intro h; rw [h]; exact le_trans (le_four_mul _) (by simp)

instance eqc_defined : 𝚺ᴬ₀-Function₂ (eqc : V → V → V) via eqcDef := .mk fun v => by
  simp [eqcDef, eqc]; intro h; rw [h]; exact le_trans (le_four_mul _) (by simp)

/-- The generic code algebra on `V`; falsity is the code `1`. -/
noncomputable def codes : CKernel.Generic.Codes V where
  imp := imp
  mem := mem
  eq := eqc
  all := all
  bot := 1

end

/-! ## Agreement with the machine's codes in `ℕ` -/

lemma cantor_nat (a b : ℕ) : cantor a b = C209Soundness.cantor a b := by
  symm
  apply cantor_eq_iff.mpr
  show 2 * ((a + b) * (a + b + 1) / 2 + b) = (a + b) * (a + b + 1) + 2 * b
  have hm : (a + b) * (a + b + 1) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one (a + b) with h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]
  have := Nat.mod_add_div ((a + b) * (a + b + 1)) 2
  omega

lemma codes_nat : (codes : CKernel.Generic.Codes ℕ) = CKernel.natCodes := by
  have h1 : (imp : ℕ → ℕ → ℕ) = C209Soundness.impCode := by
    funext a b; simp [imp, C209Soundness.impCode, cantor_nat]
  have h2 : (mem : ℕ → ℕ → ℕ) = C209Soundness.memCode := by
    funext a b; simp [mem, C209Soundness.memCode, cantor_nat]
  have h3 : (eqc : ℕ → ℕ → ℕ) = C209Soundness.eqCode := by
    funext a b; simp [eqc, C209Soundness.eqCode, cantor_nat]
  have h4 : (all : ℕ → ℕ → ℕ) = C209Soundness.allCode := by
    funext a b; simp [all, C209Soundness.allCode, cantor_nat]
  simp only [codes, CKernel.natCodes, h1, h2, h3, h4]

end ZF209.Internal
end

section
/-! unit: Internal.Connectives (from ProofSources/Internal/Connectives.lean) -/
section
/-! # Derived connectives on codes in a model of arithmetic -/
namespace ZF209.Internal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Derived connectives in `V`, as in `CKernel.Generic.Codes`. -/
noncomputable def cneg (a : V) : V := imp a 1
noncomputable def cand (a b : V) : V := cneg (imp a (cneg b))
noncomputable def cor (a b : V) : V := imp (cneg a) b
noncomputable def cex (x a : V) : V := cneg (all x (cneg a))
noncomputable def ciff (a b : V) : V := cand (imp a b) (imp b a)
noncomputable def ctop : V := cneg 1

lemma cneg_eq (a : V) : cneg a = (codes : CKernel.Generic.Codes V).neg a := rfl
lemma cand_eq (a b : V) : cand a b = (codes : CKernel.Generic.Codes V).and a b := rfl
lemma cor_eq (a b : V) : cor a b = (codes : CKernel.Generic.Codes V).or a b := rfl
lemma cex_eq (x a : V) : cex x a = (codes : CKernel.Generic.Codes V).ex x a := rfl
lemma ciff_eq (a b : V) : ciff a b = (codes : CKernel.Generic.Codes V).iff a b := rfl

end

def negDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.numeral 1) :> (![])))))
def andDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.numeral 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (impDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> ((Semiterm.numeral 1) :> (![])))))))))
def orDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.numeral 1) :> (![]))))) (impDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))))))
def exDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.numeral 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (impDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> ((Semiterm.numeral 1) :> (![])))))))))
def iffDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> (![]))))) (andDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))))))

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance cneg_defined : 𝚺ᴬ₁-Function₁ (cneg : V → V) via negDef := .mk fun v => by
  simp [negDef, cneg]

instance cand_defined : 𝚺ᴬ₁-Function₂ (cand : V → V → V) via andDef := .mk fun v => by
  simp [andDef, cand, cneg]

instance cor_defined : 𝚺ᴬ₁-Function₂ (cor : V → V → V) via orDef := .mk fun v => by
  simp [orDef, cor, cneg]

instance cex_defined : 𝚺ᴬ₁-Function₂ (cex : V → V → V) via exDef := .mk fun v => by
  simp [exDef, cex, cneg]

instance ciff_defined : 𝚺ᴬ₁-Function₂ (ciff : V → V → V) via iffDef := .mk fun v => by
  simp [iffDef, ciff, cand, cneg]

end

/-! ## Unary numerals -/

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance imp_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (imp : V → V → V) :=
  .of_sigmaOne (.of_zero imp_defined.to_definable)
instance all_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (all : V → V → V) :=
  .of_sigmaOne (.of_zero all_defined.to_definable)
instance eqc_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (eqc : V → V → V) :=
  .of_sigmaOne (.of_zero eqc_defined.to_definable)
instance mem_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (mem : V → V → V) :=
  .of_sigmaOne (.of_zero mem_defined.to_definable)
instance cneg_definable (Γ m) : Γᴬ_[m + 1]-Function₁ (cneg : V → V) :=
  .of_sigmaOne cneg_defined.to_definable
instance cand_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (cand : V → V → V) :=
  .of_sigmaOne cand_defined.to_definable
instance cex_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (cex : V → V → V) :=
  .of_sigmaOne cex_defined.to_definable
instance ciff_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (ciff : V → V → V) :=
  .of_sigmaOne ciff_defined.to_definable
instance cor_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (cor : V → V → V) :=
  .of_sigmaOne cor_defined.to_definable

/-- The predicate defined by a Σ1 formula. -/
instance evalb_definable (D : 𝚺ᴬ₁.Semisentence 1) :
    𝚺ᴬ₁-Predicate (fun y : V => D.val.Evalb ![y]) := by
  have : 𝚺ᴬ₁-Predicate (fun y : V => D.val.Evalb ![y]) via D := .mk fun v => by
    have : v = ![v 0] := by funext i; match i with | 0 => rfl
    rw [this]; simp
  exact this.to_definable

end

end ZF209.Internal
end

section
/-! unit: Internal.Model (from ProofSources/Internal/Model.lean) -/
section
/-! # The machine's calculus in a model of arithmetic

`ProvRules D V` says that the Σ1 formula `D` defines, in `V`, a predicate on codes
closed under the machine's rules. Such a predicate is a `Sys V` whose codes are
`Internal.codes`, so the generic kernel applies to it. When `D` defines the
machine's provability in `ℕ`, every standard theorem of the machine is a
`D`-theorem of `V` (Σ1 upward absoluteness), and code constructors commute with
the embedding of `ℕ`. -/
namespace ZF209.Internal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open CKernel.Generic

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma le_cantor_left (a b : V) : a ≤ cantor a b := by
  have h := two_mul_cantor a b
  have h2 : 2 * a ≤ 2 * cantor a b := by
    rw [h]
    calc 2 * a ≤ 2 * (a + b) := by simp
      _ = (a + b) + (a + b) := two_mul _
      _ ≤ (a + b) * (a + b) + (a + b) := by simp
      _ = (a + b) * (a + b + 1) := by rw [mul_add (a + b) (a + b) 1, mul_one]
      _ ≤ (a + b) * (a + b + 1) + 2 * b := by simp
  exact le_of_mul_le_mul_left h2 (by simp)

lemma le_cantor_right (a b : V) : b ≤ cantor a b := by
  have h := two_mul_cantor a b
  have h2 : 2 * b ≤ 2 * cantor a b := by rw [h]; simp
  exact le_of_mul_le_mul_left h2 (by simp)

lemma left_le_imp (a b : V) : a ≤ imp a b := le_trans (le_cantor_left a b) (le_four_mul _)
lemma right_le_imp (a b : V) : b ≤ imp a b := le_trans (le_cantor_right a b) (le_four_mul _)

end

/-! ## Casting standard codes -/

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

@[simp] lemma cast_imp (a b : ℕ) : ((imp a b : ℕ) : V) = imp (a : V) (b : V) := by
  simpa [Function.comp_def] using
    DefinedFunction.sigmaZero_absolute_func (V := V) (imp_defined (V := ℕ)) imp_defined ![a, b]

@[simp] lemma cast_mem (a b : ℕ) : ((mem a b : ℕ) : V) = mem (a : V) (b : V) := by
  simpa [Function.comp_def] using
    DefinedFunction.sigmaZero_absolute_func (V := V) (mem_defined (V := ℕ)) mem_defined ![a, b]

@[simp] lemma cast_all (a b : ℕ) : ((all a b : ℕ) : V) = all (a : V) (b : V) := by
  simpa [Function.comp_def] using
    DefinedFunction.sigmaZero_absolute_func (V := V) (all_defined (V := ℕ)) all_defined ![a, b]

@[simp] lemma cast_eqc (a b : ℕ) : ((eqc a b : ℕ) : V) = eqc (a : V) (b : V) := by
  simpa [Function.comp_def] using
    DefinedFunction.sigmaZero_absolute_func (V := V) (eqc_defined (V := ℕ)) eqc_defined ![a, b]

@[simp] lemma cast_cneg (a : ℕ) : ((cneg a : ℕ) : V) = cneg (a : V) := by simp [cneg]
@[simp] lemma cast_cand (a b : ℕ) : ((cand a b : ℕ) : V) = cand (a : V) (b : V) := by simp [cand]
@[simp] lemma cast_cor (a b : ℕ) : ((cor a b : ℕ) : V) = cor (a : V) (b : V) := by simp [cor]
@[simp] lemma cast_cex (a b : ℕ) : ((cex a b : ℕ) : V) = cex (a : V) (b : V) := by simp [cex]
@[simp] lemma cast_ciff (a b : ℕ) : ((ciff a b : ℕ) : V) = ciff (a : V) (b : V) := by simp [ciff]

end

/-! ## Provability predicates closed under the rules -/

/-- `D` defines in `V` a predicate closed under the machine's rules. -/
structure ProvRules (D : 𝚺ᴬ₁.Semisentence 1) (V : Type*) [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop where
  mp {a b : V} : D.val.Evalb ![a] → D.val.Evalb ![imp a b] → D.val.Evalb ![b]
  gen (x : V) {a : V} : D.val.Evalb ![a] → D.val.Evalb ![all x a]
  h1 (d h : V) : D.val.Evalb ![(codes : Codes V).head1 d h]
  h2 (d a h : V) : D.val.Evalb ![(codes : Codes V).head2 d a h]
  h3 (h d a : V) : D.val.Evalb ![(codes : Codes V).head3 h d a]
  h4 (h d a : V) : D.val.Evalb ![(codes : Codes V).head4 h d a]
  h5 (d h : V) : D.val.Evalb ![(codes : Codes V).head5 d h]
  h6 (d a h : V) : D.val.Evalb ![(codes : Codes V).head6 d a h]
  r8 (a b c u : V) : u ≤ a → D.val.Evalb ![(codes : Codes V).rho8 a b c u]
  gate (a b c : V) : c ≠ a → c ≠ b → D.val.Evalb ![(codes : Codes V).bundle a b c]

variable {D : 𝚺ᴬ₁.Semisentence 1} {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The generic calculus read in `V`. -/
noncomputable def ProvRules.sys (h : ProvRules D V) : Sys V where
  toCodes := codes
  Prov x := D.val.Evalb ![x]
  le := (· ≤ ·)
  mp := h.mp
  gen := h.gen
  h1 := h.h1
  h2 := h.h2
  h3 := h.h3
  h4 := h.h4
  h5 := h.h5
  h6 := h.h6
  r8 := h.r8
  gate := h.gate
  refl := le_refl
  boundLeft := fun b hu => le_trans hu (left_le_imp _ b)
  boundRight := fun a hu => le_trans hu (right_le_imp a _)

/-- A standard code that `D` accepts in `ℕ` is accepted in `V`. -/
lemma prov_of_nat (n : ℕ) (hn : D.val.Evalb ![n]) : D.val.Evalb (M := V) ![(n : V)] := by
  simpa [Function.comp_def, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using
    sigmaOne_upward_absolute (V := V) D ![n] hn

end ZF209.Internal
end

section
/-! unit: Halting.Rules (from ProofSources/Halting/Rules.lean) -/
section
/-! # The halting chain's trace rule over the machine's codes

The halting chain starts from an internal trace of `modelCRule`, whose code functions
`t299`, `t300`, `t302`, `t322` are `4 · cantor` with tags `0, 1, 3, 2`, i.e. the machine's
`imp`, `mem`, `eqc`, `all`; its axiom templates `t323 … t330` are the heads, `ρ8` and the
gate bundle. So `modelCRule` is the rule `cRule` over `Internal.codes`, which has a Σ1
definition, and "some trace contains `x`" is a Σ1 predicate `D` closed under the machine's
rules (`ProvRules D`). -/
namespace ZF209.Halting
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ZF209.MM0ModelReplay ZFR.ArithmeticRepresentation
open ZF209.Internal (imp mem eqc all codes cantor impDef memDef eqcDef allDef negDef exDef
  cneg cex)

/-! ## The rule over the machine's codes -/

section
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The axiom templates over the machine's codes. -/
def cAxiom (n : M) : Prop := ∃ a d h u : M,
  n = 0 ∨ n = (codes (V := M)).head6 d a h ∨ n = (codes (V := M)).head5 d h ∨ n = (codes (V := M)).head4 h d a ∨
  n = (codes (V := M)).head3 h d a ∨ n = (codes (V := M)).head2 d a h ∨ n = (codes (V := M)).head1 d h ∨
  (u ≤ d ∧ n = (codes (V := M)).rho8 d a h u) ∨ (a ≠ d ∧ a ≠ h ∧ n = (codes (V := M)).bundle h d a)

/-- One trace step: an axiom, modus ponens, or generalization from earlier entries. -/
def cRule (r xs : M) : Prop :=
  cAxiom r ∨ (∃ b, modelMember b xs ∧ modelMember (imp b r) xs) ∨
  (∃ i b, modelMember b xs ∧ r = all i b)

end

/-! ## The code functions -/

section
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma modelCantor_eq (a b : M) : modelCantor a b = cantor a b :=
  (modelCantor_unique a b _ (ZF209.Internal.two_mul_cantor a b)).symm

lemma t30_eq : t30 (M := M) = 1 := by simp [t30, t29, t28]
lemma t31_eq : t31 (M := M) = 2 := by simp [t31, t30, t29, t28]; norm_num
lemma t32_eq : t32 (M := M) = 3 := by simp [t32, t31, t30, t29, t28]; norm_num
lemma t33_eq : t33 (M := M) = 4 := by simp [t33, t32, t31, t30, t29, t28]; norm_num

lemma t299_eq (a b : M) : t299 a b = imp a b := by
  simp only [t299, literalPair_modelCantor, modelCantor_eq, t33_eq, imp, t45]

lemma t300_eq (a b : M) : t300 a b = mem a b := by
  simp only [t300, literalPair_modelCantor, modelCantor_eq, t33_eq, t30_eq, mem, t45, t44]

lemma t302_eq (a b : M) : t302 a b = eqc a b := by
  simp only [t302, literalPair_modelCantor, modelCantor_eq, t33_eq, t32_eq, eqc, t45, t44]

lemma t322_eq (x a : M) : t322 x a = all x a := by
  simp only [t322, literalPair_modelCantor, modelCantor_eq, t33_eq, t31_eq, all, t45, t44]


lemma t323_eq (a d h : M) : t323 a d h = (codes (V := M)).head6 d a h := by
  simp only [t323, t299_eq, t322_eq]; rfl
lemma t324_eq (a d h : M) : t324 a d h = (codes (V := M)).head5 d h := by
  simp only [t324, t299_eq, t322_eq, t302_eq, t30_eq]; rfl
lemma t325_eq (a d h : M) : t325 a d h = (codes (V := M)).head4 h d a := by
  simp only [t325, t299_eq, t300_eq, t302_eq]; rfl
lemma t326_eq (a d h : M) : t326 a d h = (codes (V := M)).head3 h d a := by
  simp only [t326, t299_eq, t300_eq, t302_eq]; rfl
lemma t327_eq (a d h : M) : t327 a d h = (codes (V := M)).head2 d a h := by
  simp only [t327, t299_eq, t322_eq]; rfl
lemma t328_eq (a d h : M) : t328 a d h = (codes (V := M)).head1 d h := by
  simp only [t328, t299_eq, t322_eq, t30_eq]; rfl
lemma t329_eq (a d h u : M) : t329 a d h u = (codes (V := M)).rho8 d a h u := by
  simp only [t329, t299_eq]; rfl
lemma t330_eq (a d h : M) : t330 a d h = (codes (V := M)).bundle h d a := by
  simp only [t330, t299_eq, t300_eq, t302_eq, t322_eq, t30_eq]; rfl

lemma modelCRule_eq : (modelCRule : M → M → Prop) = cRule := by
  funext r xs
  simp only [modelCRule, modelCAxiom, cRule, cAxiom, t299_eq, t322_eq, t323_eq, t324_eq, t325_eq,
    t326_eq, t327_eq, t328_eq, t329_eq, t330_eq]

end

/-! ## Σ1 definitions -/

def head1Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (impDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> (![])))))))))
def head2Def : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 6) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 1) :> (![]))))) (impDef ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![])))))))))))))
def head3Def : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (eqcDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 5) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 5) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (impDef ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 0) :> (![])))))))))))))
def head4Def : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (eqcDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 3) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 6) :> ((Semiterm.bvar 5) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (impDef ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 0) :> (![])))))))))))))
def head5Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (eqcDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) (exDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![])))))))
def head6Def : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 5) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 7) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (impDef ⇜ ((Semiterm.bvar 5) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 0) :> (![])))))))))))))))
def gateBodyDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 2) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.numeral 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 7) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.numeral 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 7) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 10) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 9) :> ((Semiterm.bvar 10) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 10) :> ((Semiterm.bvar 12) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 12) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 5) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 15) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.numeral 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 16) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 18) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.numeral 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 17) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 22) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 21) :> ((Semiterm.bvar 19) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.numeral 1) :> (![]))))) (impDef ⇜ ((Semiterm.bvar 21) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> (![])))))))))))))))))))))))))))))))))))))))))))))))
def bundleDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (eqcDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 6) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 8) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (gateBodyDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 10) :> ((Semiterm.bvar 9) :> ((Semiterm.bvar 8) :> (![])))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (allDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 11) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 7) :> ((Semiterm.bvar 1) :> (![]))))) (impDef ⇜ ((Semiterm.bvar 10) :> ((Semiterm.bvar 0) :> ((Semiterm.numeral 1) :> (![])))))))))))))))))))))))))
def cAxiomDef : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  (∃¹ (∃¹ (∃¹ (∃¹ (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 0)]) (@HVee.hVee _ _ _ Vee.instHVee (head6Def ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![])))))) (@HVee.hVee _ _ _ Vee.instHVee (head5Def ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (head4Def ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![])))))) (@HVee.hVee _ _ _ Vee.instHVee (head3Def ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![])))))) (@HVee.hVee _ _ _ Vee.instHVee (head2Def ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![])))))) (@HVee.hVee _ _ _ Vee.instHVee (head1Def ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 0), (Semiterm.bvar 2)]) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 4) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 4) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 7) :> ((Semiterm.bvar 5) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (impDef ⇜ ((Semiterm.bvar 9) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 0) :> (![])))))))))))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.bvar 2)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.bvar 1)])) (bundleDef ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))))))))))))))))))
def cRuleDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  (@HVee.hVee _ _ _ Vee.instHVee (cAxiomDef ⇜ ((Semiterm.bvar 0) :> (![]))) (@HVee.hVee _ _ _ Vee.instHVee (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memberFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![]))))) (memberFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))))))) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memberFormula ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))) (allDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))))))
/-- Some `cRule`-trace contains `x`. -/
def D : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((traceFormula cRuleDef) ⇜ ((Semiterm.bvar 0) :> (![]))) (memberFormula ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))

section
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]


lemma head1Def_iff (y d h : M) : head1Def.val.Evalb ![y, d, h] ↔ y = (codes (V := M)).head1 d h := by
  simp [head1Def, CKernel.Generic.Codes.head1, CKernel.Generic.Codes.ex,
    CKernel.Generic.Codes.neg, codes, cex, cneg]
lemma head2Def_iff (y d a h : M) : head2Def.val.Evalb ![y, d, a, h] ↔ y = (codes (V := M)).head2 d a h := by
  simp [head2Def, CKernel.Generic.Codes.head2, codes]
lemma head3Def_iff (y h d a : M) : head3Def.val.Evalb ![y, h, d, a] ↔ y = (codes (V := M)).head3 h d a := by
  simp [head3Def, CKernel.Generic.Codes.head3, codes]
lemma head4Def_iff (y h d a : M) : head4Def.val.Evalb ![y, h, d, a] ↔ y = (codes (V := M)).head4 h d a := by
  simp [head4Def, CKernel.Generic.Codes.head4, codes]
lemma head5Def_iff (y d h : M) : head5Def.val.Evalb ![y, d, h] ↔ y = (codes (V := M)).head5 d h := by
  simp [head5Def, CKernel.Generic.Codes.head5, CKernel.Generic.Codes.ex,
    CKernel.Generic.Codes.neg, codes, cex, cneg]
lemma head6Def_iff (y d a h : M) : head6Def.val.Evalb ![y, d, a, h] ↔ y = (codes (V := M)).head6 d a h := by
  simp [head6Def, CKernel.Generic.Codes.head6, codes]
lemma gateBodyDef_iff (y a d h : M) :
    gateBodyDef.val.Evalb ![y, a, d, h] ↔ y = (codes (V := M)).gateBody a d h := by
  simp [gateBodyDef, CKernel.Generic.Codes.gateBody, codes]
lemma bundleDef_iff (y a b c : M) : bundleDef.val.Evalb ![y, a, b, c] ↔ y = (codes (V := M)).bundle a b c := by
  simp [bundleDef, gateBodyDef_iff, CKernel.Generic.Codes.bundle, CKernel.Generic.Codes.neg,
    CKernel.Generic.Codes.eqVac, CKernel.Generic.Codes.memVac, CKernel.Generic.Codes.qGate, codes]

lemma cAxiomDef_defined : 𝚺ᴬ₁.DefinedPred (cAxiom (M := M)) cAxiomDef := .mk (by
  intro v
  simp [cAxiomDef, cAxiom, head1Def_iff, head2Def_iff, head3Def_iff, head4Def_iff, head5Def_iff,
    head6Def_iff, bundleDef_iff, CKernel.Generic.Codes.rho8, codes])

lemma cRuleDef_defined : 𝚺ᴬ₁.DefinedRel (cRule (M := M)) cRuleDef := .mk (by
  intro v
  simp [cRuleDef, cRule, Semiformula.eval_rew, Function.comp_def, Matrix.comp_vecCons',
    cAxiomDef_defined.iff, memberFormula_defined.iff])

lemma cTrace_defined : 𝚺ᴬ₁.DefinedPred (modelTrace (cRule (M := M))) (traceFormula cRuleDef) :=
  traceFormula_defined cRuleDef cRule cRuleDef_defined

end

section
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma D_iff (x : M) : D.val.Evalb ![x] ↔ ∃ p, modelTrace modelCRule p ∧ modelMember x p := by
  rw [modelCRule_eq]
  simp [D, Semiformula.eval_rew, Function.comp_def, Matrix.comp_vecCons', cTrace_defined.iff,
    memberFormula_defined.iff]

end

end ZF209.Halting
end

section
/-! unit: Halting.Delta (from ProofSources/Halting/Delta.lean) -/
section
/-! # The trace check is Δ1

The rule `cRule` has unbounded witnesses, but each is below the entry it explains: the
parameters of an axiom template are below the template (codes dominate their arguments),
the minor premise of modus ponens is a trace entry (entries are below the list), and the
body and label of a generalization are below it. With these bounds the rule, and the trace
condition built from total Σ1 functions, have Σ1 and Π1 definitions that agree in every
model of `𝗜𝚺₁`. -/
namespace ZF209.Halting
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ZFR.ArithmeticRepresentation
open ZF209.Internal (imp mem eqc all codes cantor impDef memDef eqcDef allDef negDef exDef
  cneg cex le_cantor_left le_cantor_right le_four_mul)

section
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Codes dominate their arguments -/

lemma le_imp_l {x a : M} (b : M) (h : x ≤ a) : x ≤ imp a b :=
  le_trans h (ZF209.Internal.left_le_imp a b)
lemma le_imp_r {x b : M} (a : M) (h : x ≤ b) : x ≤ imp a b :=
  le_trans h (ZF209.Internal.right_le_imp a b)
lemma le_tag (c t : M) : c ≤ 4 * c + t := le_trans (le_four_mul c) (by simp)
lemma le_all_l {y x : M} (a : M) (h : y ≤ x) : y ≤ all x a :=
  le_trans h (le_trans (le_cantor_right a x) (le_tag _ 2))
lemma le_all_r {y a : M} (x : M) (h : y ≤ a) : y ≤ all x a :=
  le_trans h (le_trans (le_cantor_left a x) (le_tag _ 2))
lemma le_mem_l {y a : M} (b : M) (h : y ≤ a) : y ≤ mem a b :=
  le_trans h (le_trans (le_cantor_left a b) (le_tag _ 1))
lemma le_mem_r {y b : M} (a : M) (h : y ≤ b) : y ≤ mem a b :=
  le_trans h (le_trans (le_cantor_right a b) (le_tag _ 1))
lemma le_eqc_l {y a : M} (b : M) (h : y ≤ a) : y ≤ eqc a b :=
  le_trans h (le_trans (le_cantor_left a b) (le_tag _ 3))
lemma le_eqc_r {y b : M} (a : M) (h : y ≤ b) : y ≤ eqc a b :=
  le_trans h (le_trans (le_cantor_right a b) (le_tag _ 3))

local instance memberCode_definable_delta : 𝚺ᴬ₁-Function₂ (modelMemberCode (M := M)) := memberCodeGraph_defined.to_definable

/-- Trace entries are below the trace. -/
lemma member_lt {b : M} : ∀ xs : M, modelMember b xs → b < xs := by
  have h : ∀ xs : M, modelMemberCode b xs = 1 → b < xs := by
    apply ISigma1.sigma1_order_induction
    · aesop (config := { terminal := true }) (rule_sets := [Definability])
    · intro n ih hn
      by_cases hz : n = 0
      · subst n; simp [modelMemberCode_zero] at hn
      have hp := pos_iff_ne_zero.mpr hz
      have he : n = modelListCons (modelListHead n) (modelListTail n) :=
        (modelList_reconstruct n hp).symm
      change modelMember b n at hn
      rw [he, modelMember_cons] at hn
      rcases hn with hb | hb
      · rw [← hb]; exact modelListHead_lt n hp
      · exact lt_trans (ih _ (modelListTail_lt n hp) hb) (modelListTail_lt n hp)
  exact h

/-! ## The bounded rule -/


/-- The axiom templates with parameters below the template. -/
lemma cAxiom_iff_bounded (n : M) : cAxiom n ↔ ∃ a ≤ n, ∃ d ≤ n, ∃ h ≤ n, ∃ u ≤ n,
    n = 0 ∨ n = (codes (V := M)).head6 d a h ∨ n = (codes (V := M)).head5 d h ∨
    n = (codes (V := M)).head4 h d a ∨ n = (codes (V := M)).head3 h d a ∨
    n = (codes (V := M)).head2 d a h ∨ n = (codes (V := M)).head1 d h ∨
    (u ≤ d ∧ n = (codes (V := M)).rho8 d a h u) ∨
    (a ≠ d ∧ a ≠ h ∧ n = (codes (V := M)).bundle h d a) := by
  constructor
  · rintro ⟨a, d, h, u, H⟩
    simp only [CKernel.Generic.Codes.head1, CKernel.Generic.Codes.head2,
      CKernel.Generic.Codes.head3, CKernel.Generic.Codes.head4, CKernel.Generic.Codes.head5,
      CKernel.Generic.Codes.head6, CKernel.Generic.Codes.rho8, CKernel.Generic.Codes.bundle,
      CKernel.Generic.Codes.ex, CKernel.Generic.Codes.neg, CKernel.Generic.Codes.eqVac,
      CKernel.Generic.Codes.memVac, CKernel.Generic.Codes.qGate, codes] at H ⊢
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hu, rfl⟩ | ⟨hd, hh, rfl⟩
    · exact ⟨0, le_rfl, 0, le_rfl, 0, le_rfl, 0, le_rfl, Or.inl rfl⟩
    · exact ⟨a, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], d, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], h, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], 0, zero_le, Or.inr (Or.inl rfl)⟩
    · exact ⟨0, zero_le, d, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], h, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], 0, zero_le, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨a, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], d, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], h, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], 0, zero_le, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨a, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], d, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], h, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], 0, zero_le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · exact ⟨a, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], d, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], h, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], 0, zero_le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
    · exact ⟨0, zero_le, d, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], h, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], 0, zero_le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
    · exact ⟨a, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], d, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], h, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], u, le_trans hu (by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl]), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, rfl⟩)))))))⟩
    · exact ⟨a, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], d, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], h, by solve_by_elim (maxDepth := 16) [le_imp_l, le_imp_r, le_all_l, le_all_r, le_mem_l, le_mem_r, le_eqc_l, le_eqc_r, le_refl], 0, zero_le, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hd, hh, rfl⟩))))))))⟩
  · rintro ⟨a, -, d, -, h, -, u, -, H⟩
    exact ⟨a, d, h, u, H⟩

lemma cRule_iff_bounded (r xs : M) : cRule r xs ↔ cAxiom r ∨
    (∃ b < xs, modelMember b xs ∧ modelMember (imp b r) xs) ∨
    (∃ i ≤ r, ∃ b ≤ r, modelMember b xs ∧ r = all i b) := by
  unfold cRule
  constructor
  · rintro (h | ⟨b, hb, hi⟩ | ⟨i, b, hb, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨b, member_lt _ hb, hb, hi⟩)
    · exact Or.inr (Or.inr ⟨i, le_all_l _ le_rfl, b, le_all_r _ le_rfl, hb, rfl⟩)
  · rintro (h | ⟨b, -, hb, hi⟩ | ⟨i, -, b, -, hb, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨b, hb, hi⟩)
    · exact Or.inr (Or.inr ⟨i, b, hb, h⟩)

end

/-! ## Δ1 definitions -/

def memberΔ : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (memberCodeGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 1)]))))
  (.mkPi (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (memberCodeGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 1)]))))

def cAxiomΔ : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 1) (Semiformula.bexsLTSucc (Semiterm.bvar 2) (Semiformula.bexsLTSucc (Semiterm.bvar 3) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 0)]) (@HVee.hVee _ _ _ Vee.instHVee (head6Def ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![])))))) (@HVee.hVee _ _ _ Vee.instHVee (head5Def ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (head4Def ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![])))))) (@HVee.hVee _ _ _ Vee.instHVee (head3Def ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![])))))) (@HVee.hVee _ _ _ Vee.instHVee (head2Def ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![])))))) (@HVee.hVee _ _ _ Vee.instHVee (head1Def ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 0), (Semiterm.bvar 2)]) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 4) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 4) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 7) :> ((Semiterm.bvar 5) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (impDef ⇜ ((Semiterm.bvar 9) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 0) :> (![])))))))))))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.bvar 2)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.bvar 1)])) (bundleDef ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![])))))))))))))))))))))
  (.mkPi (Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 1) (Semiformula.bexsLTSucc (Semiterm.bvar 2) (Semiformula.bexsLTSucc (Semiterm.bvar 3) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 4), (Semiterm.numeral 0)]) (@HVee.hVee _ _ _ Vee.instHVee (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (head6Def ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 2) :> (![])))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 5), (Semiterm.bvar 0)]))) (@HVee.hVee _ _ _ Vee.instHVee (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (head5Def ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 5), (Semiterm.bvar 0)]))) (@HVee.hVee _ _ _ Vee.instHVee (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (head4Def ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> (![])))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 5), (Semiterm.bvar 0)]))) (@HVee.hVee _ _ _ Vee.instHVee (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (head3Def ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> (![])))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 5), (Semiterm.bvar 0)]))) (@HVee.hVee _ _ _ Vee.instHVee (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (head2Def ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> ((Semiterm.bvar 2) :> (![])))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 5), (Semiterm.bvar 0)]))) (@HVee.hVee _ _ _ Vee.instHVee (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (head1Def ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 5), (Semiterm.bvar 0)]))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 0), (Semiterm.bvar 2)]) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 4) :> (![]))))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 5) :> ((Semiterm.bvar 4) :> (![]))))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 7) :> ((Semiterm.bvar 5) :> (![]))))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (impDef ⇜ ((Semiterm.bvar 9) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 0) :> (![])))))))))))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.bvar 2)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 3), (Semiterm.bvar 1)])) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (bundleDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> (![])))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 5), (Semiterm.bvar 0)]))))))))))))))))))

def cRuleΔ : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma (@HVee.hVee _ _ _ Vee.instHVee (cAxiomΔ.sigma ⇜ ((Semiterm.bvar 0) :> (![]))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (memberΔ.sigma ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![]))))) (memberΔ.sigma ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))))))) (Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (memberΔ.sigma ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))) (allDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))))))))
  (.mkPi (@HVee.hVee _ _ _ Vee.instHVee (cAxiomΔ.pi ⇜ ((Semiterm.bvar 0) :> (![]))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (memberΔ.pi ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (impDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![]))))) (memberΔ.pi ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))))))) (Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (memberΔ.pi ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))) (allDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))))))))

/-- `n` is a `cRule`-trace. -/
def cTraceΔ : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge (tailIterationGraph ⇜ ((Semiterm.numeral 0) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 0) :> (![]))))) (Semiformula.ballLT (Semiterm.bvar 0) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (tailIterationGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)]) (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (listHeadGraph ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (listTailGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (cRuleΔ.sigma ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))))))))))
  (.mkPi (@HWedge.hWedge _ _ _ Wedge.instHWedge (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (tailIterationGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 1) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)]))) (Semiformula.ballLT (Semiterm.bvar 0) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (tailIterationGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)]) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (listHeadGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (listTailGraph ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (cRuleΔ.pi ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))))))))))

section
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance memberΔ_defined : 𝚫ᴬ₁-Relation (modelMember (M := M)) via memberΔ := .mk <| by
  constructor
  · intro v; simp [memberΔ, Bounding.HierarchySymbol.Semiformula.val_sigma,
      memberCodeGraph_defined.iff]
  · intro v; simp [memberΔ, Bounding.HierarchySymbol.Semiformula.val_sigma,
      memberCodeGraph_defined.iff, modelMember]

instance cAxiomΔ_defined : 𝚫ᴬ₁-Predicate (cAxiom (M := M)) via cAxiomΔ := .mk <| by
  constructor
  · intro v; simp [cAxiomΔ, Bounding.HierarchySymbol.Semiformula.val_sigma, head1Def_iff,
      head2Def_iff, head3Def_iff, head4Def_iff, head5Def_iff, head6Def_iff, bundleDef_iff]
  · intro v; simp [cAxiomΔ, Bounding.HierarchySymbol.Semiformula.val_sigma, head1Def_iff,
      head2Def_iff, head3Def_iff, head4Def_iff, head5Def_iff, head6Def_iff, bundleDef_iff,
      cAxiom_iff_bounded, CKernel.Generic.Codes.rho8, codes]

instance cRuleΔ_defined : 𝚫ᴬ₁-Relation (cRule (M := M)) via cRuleΔ := .mk <| by
  constructor
  · intro v; simp [cRuleΔ, Bounding.HierarchySymbol.Semiformula.val_sigma]
  · intro v; simp [cRuleΔ, Bounding.HierarchySymbol.Semiformula.val_sigma, cRule_iff_bounded]

instance cTraceΔ_defined : 𝚫ᴬ₁-Predicate (modelTrace (cRule (M := M))) via cTraceΔ := .mk <| by
  constructor
  · intro v; simp [cTraceΔ, Bounding.HierarchySymbol.Semiformula.val_sigma,
      tailIterationGraph_defined.iff, ruleHead_defined.iff, ruleTail_defined.iff, eq_comm]
  · intro v; simp [cTraceΔ, Bounding.HierarchySymbol.Semiformula.val_sigma, modelTrace,
      tailIterationGraph_defined.iff, ruleHead_defined.iff, ruleTail_defined.iff, eq_comm]

end

end ZF209.Halting
end

section
/-! unit: Foundation.FirstOrder.SetTheory.Basic.Misc (from Vendor/Foundation/FirstOrder/SetTheory/Basic/Misc.lean) -/


section
/-! # Preperations for set theory

- *NOTE*:
  To avoid the duplicate definitions of `Tarski.Structure ℒₛₑₜ` for models,
  we basically use `SetStructure`, and generated `standardStructure` instead of
  `Tarski.Structure ℒₛₑₜ` itself.
  If you wish to use a type with `Tarski.Structure ℒₛₑₜ`, use `QuotNormalize`.
-/

namespace FFL.FirstOrder

universe w

namespace Language

namespace Set

abbrev Func : ℕ → Type := fun _ ↦ Empty

inductive Rel : ℕ → Type
  | eq : Rel 2
  | mem : Rel 2

end Set

/-- Language of set theory -/
@[reducible]
def set : Language where
  Func := Set.Func
  Rel := Set.Rel

notation "ℒₛₑₜ" => set

namespace Set

instance (k) : DecidableEq (Set.Func k) := inferInstance

instance (k) : DecidableEq (Set.Rel k) := fun a b => by
  rcases a <;> rcases b <;>
  simp only [reduceCtorEq] <;> try {exact instDecidableTrue} <;> try {exact instDecidableFalse}

instance (k) : Encodable (Set.Func k) := inferInstance

instance (k) : Encodable (Set.Rel k) where
  encode := fun x =>
    match x with
    | Rel.eq => 0
    | Rel.mem => 1
  decode := fun e =>
    match k, e with
    | 2, 0 => some Rel.eq
    | 2, 1 => some Rel.mem
    | _, _ => none
  encodek := fun x => by rcases x <;> simp

instance : (ℒₛₑₜ).DecidableEq := ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

instance : (ℒₛₑₜ).Encodable := ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

instance : (ℒₛₑₜ).Eq := ⟨Rel.eq⟩

instance : (ℒₛₑₜ).Mem := ⟨Rel.mem⟩

lemma rel_eq_eq_or_mem {k : ℕ} (R : (ℒₛₑₜ).Rel k) :
    k = 2 ∧ (R ≍ (Eq.eq : (ℒₛₑₜ).Rel 2) ∨ R ≍ (Mem.mem : (ℒₛₑₜ).Rel 2)) :=
  match R with
  | Rel.eq => ⟨rfl, Or.inl <| by rfl⟩
  | Rel.mem => ⟨by rfl, Or.inr <| by rfl⟩

end Set

end Language

abbrev SetTheory := Theory ℒₛₑₜ

abbrev SetTheorySemiterm (ξ : Type*) (n : ℕ) := Semiterm ℒₛₑₜ ξ n

abbrev SetTheoryTerm (ξ : Type*) := Term ℒₛₑₜ ξ

abbrev SetTheorySemiformula (ξ : Type*) (n : ℕ) := Semiformula ℒₛₑₜ ξ n

abbrev SetTheoryFormula (ξ : Type*) := Formula ℒₛₑₜ ξ

abbrev SetTheorySemisentence (n : ℕ) := Semisentence ℒₛₑₜ n

abbrev SetTheorySentence := Sentence ℒₛₑₜ

abbrev SetTheorySemiproposition (n : ℕ) := Semiproposition ℒₛₑₜ n

abbrev SetTheoryProposition := Proposition ℒₛₑₜ

variable {ξ : Type*} {n : ℕ} [ToString ξ]

def Semiterm.toStringSet : SetTheorySemiterm ξ n → String
  | #x => "x_{" ++ toString (n - 1 - (x : ℕ)) ++ "}"
  | &x => "a_{" ++ toString x ++ "}"

instance : Repr (SetTheorySemiterm ξ n) := ⟨fun t _ ↦ t.toStringSet⟩

instance : ToString (SetTheorySemiterm ξ n) := ⟨fun t ↦ t.toStringSet⟩

def Semiformula.toStringSet : ∀ {n}, SetTheorySemiformula ξ n → String
  | _,                               ⊤ => "⊤"
  | _,                               ⊥ => "⊥"
  | _,            .rel Language.Eq.eq v => (v 0).toStringSet ++ " = " ++ (v 1).toStringSet
  | _,          .rel Language.Mem.mem v => (v 0).toStringSet ++ " ∈ " ++ (v 1).toStringSet
  | _,           .nrel Language.Eq.eq v => (v 0).toStringSet ++ " ≠ " ++ (v 1).toStringSet
  | _,         .nrel Language.Mem.mem v => (v 0).toStringSet ++ " ∉ " ++ (v 1).toStringSet
  | _,                           φ ⋏ ψ => "[" ++ φ.toStringSet ++ "] ∧ [" ++ ψ.toStringSet ++ "]"
  | _,                           φ ⋎ ψ => "[" ++ φ.toStringSet ++ "] ∨ [" ++ ψ.toStringSet ++ "]"
  | n, ∀¹ (rel Language.Mem.mem v 🡒 φ) =>
    "(∀ x" ++ toString n ++ " ∈ " ++ (v 1).toStringSet ++ ") [" ++ φ.toStringSet ++ "]"
  | n, ∃¹ (rel Language.Mem.mem v ⋏ φ) =>
    "(∃ x" ++ toString n ++ " ∈ " ++ (v 1).toStringSet ++ ") [" ++ φ.toStringSet ++ "]"
  | n,                            ∀¹ φ => "(∀ x" ++ toString n ++ ") [" ++ φ.toStringSet ++ "]"
  | n,                            ∃¹ φ => "(∃ x" ++ toString n ++ ") [" ++ φ.toStringSet ++ "]"

instance : Repr (SetTheorySemiformula ξ n) := ⟨fun φ _ ↦ φ.toStringSet⟩

instance : ToString (SetTheorySemiformula ξ n) := ⟨fun φ ↦ φ.toStringSet⟩

abbrev _root_.FFL.SetStructure (V : Type*) := Membership V V

class Tarski.Structure.Set (M : Type w) [SetStructure M] [Tarski.Structure ℒₛₑₜ M] extends
    Tarski.Structure.Eq ℒₛₑₜ M, Tarski.Structure.Mem ℒₛₑₜ M

attribute [instance] Tarski.Structure.Set.mk

namespace SetTheory

/- ### Auxiliary formulas -/

def isSubsetOf : SetTheorySemisentence 2 := (Semiformula.ballMem (Semiterm.bvar 0) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 2)]))

def isEmpty : SetTheorySemisentence 1 := (∀¹ (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 1)])))

def isNonempty : SetTheorySemisentence 1 := (∃¹ (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 1)]))

def isSucc : SetTheorySemisentence 2 := (∀¹ ((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) 🡘 (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 2)]))))

/- ### Results on semantic entailment -/

private lemma consequence_of_aux (T : SetTheory) [𝗘𝗤 _ ⪯ T] (φ : SetTheorySentence)
    (H : ∀ (M : Type w)
           [SetStructure M]
           [Tarski.Structure ℒₛₑₜ M]
           [Tarski.Structure.Set M]
           [Nonempty M]
           [M↓[ℒₛₑₜ] ⊧* T],
           M↓[ℒₛₑₜ] ⊧ φ) :
    T ⊨ φ :=
  Theory.consequence_iff_consequence.{_, w}.mp <| consequence_iff_eq.mpr fun M _ _ _ hT =>
  letI : (Tarski.Structure.Model ℒₛₑₜ M)↓[ℒₛₑₜ] ⊧* T :=
    Tarski.Structure.ElementaryEquiv.modelsTheory.mp hT
  Tarski.Structure.ElementaryEquiv.models.mpr (H (Tarski.Structure.Model ℒₛₑₜ M))
section semantics

variable (M : Type*) [SetStructure M]

instance (priority := 100) standardStructure : Tarski.Structure ℒₛₑₜ M where
  func := fun _ f ↦ Empty.elim f
  rel := fun _ r ↦
    match r with
    | Language.Set.Rel.eq => fun v ↦ v 0 = v 1
    | Language.Set.Rel.mem => fun v ↦ v 0 ∈ v 1

instance : Tarski.Structure.Eq ℒₛₑₜ M := ⟨fun _ _ ↦ iff_of_eq rfl⟩

instance : Tarski.Structure.Mem ℒₛₑₜ M := ⟨fun _ _ ↦ iff_of_eq rfl⟩

lemma standardStructure_unique' (s : Tarski.Structure ℒₛₑₜ M)
    (hEq : Tarski.Structure.Eq ℒₛₑₜ M) (hMem : Tarski.Structure.Mem ℒₛₑₜ M) :
    s = standardStructure M := Tarski.Structure.ext
  (funext₃ fun k f ↦ Empty.elim f)
  (funext₃ fun k r _ =>
    match k, r with
    | _, Language.Eq.eq => by simp
    | _, Language.Mem.mem => by simp)

lemma standardStructure_unique (s : Tarski.Structure ℒₛₑₜ M) [hEq : Tarski.Structure.Eq ℒₛₑₜ M]
    [hMem : Tarski.Structure.Mem ℒₛₑₜ M] : s = standardStructure M :=
  standardStructure_unique' M s hEq hMem


/- ### Normalization -/

/-- Normalize model without =-isomorphic. -/
structure QuotNormalize (M : Type*) [Tarski.Structure ℒₛₑₜ M] [Nonempty M]
    [M↓[ℒₛₑₜ] ⊧* (𝗘𝗤 _ : SetTheory)] : Type _ where
  toQuot : Tarski.Structure.Model ℒₛₑₜ (Tarski.Structure.Eq.QuotEq ℒₛₑₜ M)

namespace QuotNormalize

variable {M : Type*} [s : Tarski.Structure ℒₛₑₜ M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* (𝗘𝗤 _ : SetTheory)]

def equiv : QuotNormalize M ≃ Tarski.Structure.Model ℒₛₑₜ (Tarski.Structure.Eq.QuotEq ℒₛₑₜ M) where
  toFun x := x.toQuot
  invFun x := ⟨x⟩

def equiv' : QuotNormalize M ≃ Tarski.Structure.Eq.QuotEq ℒₛₑₜ M :=
  equiv.trans (Tarski.Structure.Model.equiv ℒₛₑₜ (Tarski.Structure.Eq.QuotEq ℒₛₑₜ M)).symm

instance : Nonempty (QuotNormalize M) :=
  have : Nonempty (Tarski.Structure.Model ℒₛₑₜ (Tarski.Structure.Eq.QuotEq ℒₛₑₜ M)) := inferInstance
  ⟨equiv.symm this.some⟩

instance : SetStructure (QuotNormalize M) where
  mem y x := equiv x ∈ equiv y

lemma mem_def (x y : QuotNormalize M) : x ∈ y ↔ equiv x ∈ equiv y := by rfl

open Tarski.Structure

instance elementary_equiv : QuotNormalize M ≡ₑ[ℒₛₑₜ] M :=
  have h₁ : QuotNormalize M ≡ₑ[ℒₛₑₜ]
      Tarski.Structure.Model ℒₛₑₜ (Tarski.Structure.Eq.QuotEq ℒₛₑₜ M) := by
    apply ElementaryEquiv.of_equiv equiv
    · intro k R v₁ v₂ h
      rcases Language.Set.rel_eq_eq_or_mem R with ⟨rfl, (rfl | rfl)⟩
      · simp only [eq_lang, Fin.isValue]
        rw [←(equiv (M := M)).apply_eq_iff_eq]
        simp only [h]
      · simp [mem_def, h]
    · intro _ f
      exact IsEmpty.elim' inferInstance f
  have h₂ : Tarski.Structure.Model ℒₛₑₜ (Tarski.Structure.Eq.QuotEq ℒₛₑₜ M) ≡ₑ[ℒₛₑₜ] M :=
    Tarski.Structure.ElementaryEquiv.trans
      (Tarski.Structure.Model.elementaryEquiv ℒₛₑₜ (Tarski.Structure.Eq.QuotEq ℒₛₑₜ M)).symm
      (Tarski.Structure.Eq.QuotEq.elementaryEquiv ℒₛₑₜ M)
  h₁.trans h₂

open Cardinal

variable (M)

lemma card_le : #(QuotNormalize M) ≤ #M := calc
  #(QuotNormalize M) = #(Tarski.Structure.Eq.QuotEq ℒₛₑₜ M) := by
    simpa using Cardinal.mk_congr_lift equiv'
  _  ≤ #M := Cardinal.mk_quotient_le

lemma countable_of_countable [c : Countable M] : Countable (QuotNormalize M) :=
  have : #M ≤ ℵ₀ := mk_le_aleph0_iff.mpr c
  mk_le_aleph0_iff.mp <| le_trans (card_le M) this

end QuotNormalize

end semantics

lemma consequence_of_models (T : SetTheory) [𝗘𝗤 _ ⪯ T] (φ : SetTheorySentence)
    (H : ∀ (M : Type*) [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* T], M↓[ℒₛₑₜ] ⊧ φ) :
    T ⊨ φ := consequence_of_aux T φ fun M _ s _ _ ↦ by
  rcases standardStructure_unique M s
  exact H M

lemma complete (T : SetTheory) [𝗘𝗤 _ ⪯ T] (φ : SetTheorySentence)
    (H : ∀ (M : Type*) [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* T], M↓[ℒₛₑₜ] ⊧ φ) :
    T ⊢ φ := Theory.Proof.complete <| consequence_of_models _ _ H

end SetTheory

namespace SetTheory

end FFL.FirstOrder.SetTheory
end
end

section
/-! unit: Foundation.Vorspiel.Tactic.Primrec.Init (from Vendor/Foundation/Vorspiel/Tactic/Primrec/Init.lean) -/


-- Aesop rule sets must be declared in a module of their own.

end

section
/-! unit: Foundation.Vorspiel.Tactic.Primrec (from Vendor/Foundation/Vorspiel/Tactic/Primrec.lean) -/


/-!
# The `aesop (config := primrecConfig) (rule_sets := [Primrec])` tactic

Proves `Primrec f` by reading the shape of `f` off the goal, via Aesop. The rules are in
`Foundation/Vorspiel/Computability/Primrec.lean`; `@[aesop 10 (rule_sets := [Primrec]) safe apply (transparency := reducible)]` adds more.
-/

section

open Lean.Parser.Tactic (config)

-- The default simp set is too costly on goals built from arithmetical formalism trees.
def primrecConfig : Aesop.Options where
  terminal := true
  maxRuleApplicationDepth := 100
  maxRuleApplications := 4000
  useDefaultSimpSet := false
  useSimpAll := false




end
end

section
/-! unit: Foundation.Vorspiel.Computability.Primrec (from Vendor/Foundation/Vorspiel/Computability/Primrec.lean) -/


/-!
# The rules of the `aesop (config := primrecConfig) (rule_sets := [Primrec])` tactic

Pointwise forms `Primrec fun a ↦ F (f a) (g a)` of Mathlib's combinators: the head `F` is what
lets Aesop key a rule.
-/

section

variable {α β γ δ σ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]
  [Primcodable σ]

namespace Primrec

/-! ## The leaves -/

variable (α) in
lemma id' : Primrec fun a : α ↦ a := Primrec.id

/-! ## Products -/

lemma fst' {f : α → β × γ} (hf : Primrec f) : Primrec fun a ↦ (f a).1 := fst.comp hf

lemma snd' {f : α → β × γ} (hf : Primrec f) : Primrec fun a ↦ (f a).2 := snd.comp hf

/-! ## Arithmetic -/

section nat

variable {f g : α → ℕ}

lemma succ' (hf : Primrec f) : Primrec fun a ↦ (f a).succ := succ.comp hf

lemma nat_add' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ f a + g a :=
  nat_add.comp hf hg

lemma nat_sub' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ f a - g a :=
  nat_sub.comp hf hg

lemma nat_mul' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ f a * g a :=
  nat_mul.comp hf hg

lemma nat_div' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ f a / g a :=
  nat_div.comp hf hg

lemma nat_mod' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ f a % g a :=
  nat_mod.comp hf hg

lemma nat_max' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ max (f a) (g a) :=
  nat_max.comp hf hg

lemma nat_min' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ min (f a) (g a) :=
  nat_min.comp hf hg

lemma nat_pair' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ (f a).pair (g a) :=
  Primrec₂.natPair.comp hf hg

lemma unpair' (hf : Primrec f) : Primrec fun a ↦ (f a).unpair := unpair.comp hf

lemma nat_pow' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp hf hg

lemma nat_le' (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a ↦ f a ≤ g a :=
  PrimrecRel.comp nat_le hf hg

lemma nat_lt' (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a ↦ f a < g a :=
  PrimrecRel.comp nat_lt hf hg

end nat

/-! ## Lists and vectors -/

section list

variable {f : α → β} {l m : α → List β}

lemma list_cons' (hf : Primrec f) (hl : Primrec l) : Primrec fun a ↦ f a :: l a :=
  list_cons.comp hf hl

lemma list_append' (hl : Primrec l) (hm : Primrec m) : Primrec fun a ↦ l a ++ m a :=
  list_append.comp hl hm

lemma list_length' (hl : Primrec l) : Primrec fun a ↦ (l a).length := list_length.comp hl

lemma list_getD' (d : β) {n : α → ℕ} (hl : Primrec l) (hn : Primrec n) :
    Primrec fun a ↦ (l a).getD (n a) d :=
  (list_getD d).comp hl hn

lemma list_getElem?' {n : α → ℕ} (hl : Primrec l) (hn : Primrec n) :
    Primrec fun a ↦ (l a)[n a]? :=
  list_getElem?.comp hl hn

lemma vector_cons' {n : ℕ} {v : α → List.Vector β n} (hf : Primrec f) (hv : Primrec v) :
    Primrec fun a ↦ f a ::ᵥ v a :=
  vector_cons.comp hf hv

lemma vector_toList' {n : ℕ} {v : α → List.Vector β n} (hv : Primrec v) :
    Primrec fun a ↦ (v a).toList :=
  vector_toList.comp hv

-- `vector_get'` is taken upstream.
lemma vector_get'' {n : ℕ} {v : α → List.Vector β n} {i : α → Fin n} (hv : Primrec v)
    (hi : Primrec i) : Primrec fun a ↦ (v a).get (i a) :=
  vector_get.comp hv hi

end list

/-! ## Equality -/

lemma eq' {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a ↦ f a = g a :=
  PrimrecRel.comp Primrec.eq hf hg

/-! ## Encodings -/

section encodable

open Encodable

variable {f : α → β} {n : α → ℕ}

lemma encode' (hf : Primrec f) : Primrec fun a ↦ encode (f a) := Primrec.encode.comp hf

lemma decode' (hn : Primrec n) : Primrec fun a ↦ (decode (n a) : Option β) :=
  Primrec.decode.comp hn

lemma decode₂' (hn : Primrec n) : Primrec fun a ↦ decode₂ β (n a) := Primrec.decode₂.comp hn

lemma encdec' (hn : Primrec n) : Primrec fun a ↦ encode (decode (n a) : Option β) :=
  encdec.comp hn

lemma option_some' (hf : Primrec f) : Primrec fun a ↦ some (f a) := option_some.comp hf

lemma option_isSome' {o : α → Option β} (ho : Primrec o) : Primrec fun a ↦ (o a).isSome :=
  option_isSome.comp ho

lemma option_getD' {o : α → Option β} (ho : Primrec o) (hf : Primrec f) :
    Primrec fun a ↦ (o a).getD (f a) :=
  option_getD.comp ho hf

end encodable

end Primrec

/-! ## Predicates -/

namespace PrimrecPred

variable {p q : α → Prop}

lemma imp (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred fun a ↦ p a → q a :=
  (hp.not.or hq).of_eq fun _ ↦ by simp [imp_iff_not_or]

lemma iff (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred fun a ↦ (p a ↔ q a) :=
  ((hp.imp hq).and (hq.imp hp)).of_eq fun _ ↦ by simp [iff_iff_implies_and_implies]

lemma const (p : Prop) : PrimrecPred fun _ : α ↦ p := by
  classical
  exact Primrec.primrecPred (Primrec.const (decide p))

end PrimrecPred

/-! ## Bounded quantifiers

Mathlib's `PrimrecRel.exists_lt` and `forall_lt` fix the parameter at `ℕ`.
-/

section quantifier

variable {R : ℕ → β → Prop}

lemma PrimrecRel.exists_lt' (h : PrimrecRel R) : PrimrecRel fun n y ↦ ∃ x < n, R x y :=
  (PrimrecRel.exists_mem_list h |>.comp (Primrec.list_range.comp .fst) .snd).of_eq (by simp)

lemma PrimrecRel.forall_lt' (h : PrimrecRel R) : PrimrecRel fun n y ↦ ∀ x < n, R x y :=
  (PrimrecRel.forall_mem_list h |>.comp (Primrec.list_range.comp .fst) .snd).of_eq (by simp)

end quantifier

section pointwiseQuantifier

variable {n : α → ℕ} {R : α → ℕ → Prop}

lemma PrimrecPred.exists_lt' (hn : Primrec n) (hR : PrimrecRel R) :
    PrimrecPred fun a ↦ ∃ x < n a, R a x := by
  have h : PrimrecRel fun (m : ℕ) (a : α) ↦ ∃ x < m, R a x := PrimrecRel.exists_lt' hR.swap;
  exact PrimrecRel.comp h hn Primrec.id

lemma PrimrecPred.forall_lt' (hn : Primrec n) (hR : PrimrecRel R) :
    PrimrecPred fun a ↦ ∀ x < n a, R a x := by
  have h : PrimrecRel fun (m : ℕ) (a : α) ↦ ∀ x < m, R a x := PrimrecRel.forall_lt' hR.swap;
  exact PrimrecRel.comp h hn Primrec.id

end pointwiseQuantifier

lemma PrimrecRel.mk {r : α → β → Prop} (h : PrimrecPred fun p : α × β ↦ r p.1 p.2) :
    PrimrecRel r := h

/-! ## The rule set

Rules match at `reducible` transparency: at default, a failed match unfolds `Nat.unpair` and
`Nat.sqrt`, which costs minutes.
-/

attribute [aesop (rule_sets := [Primrec]) norm] Function.comp_def

-- Point-free forms too: `Primrec fun l ↦ l.length` is eta-reduced before indexing.
attribute [aesop 1 (rule_sets := [Primrec]) safe apply (transparency := reducible)]
  Primrec.id' Primrec.id Primrec.const Primrec₂.const
  Primrec.fst Primrec.snd Primrec.succ Primrec.pred Primrec.unpair
  Primrec.list_length Primrec.list_range Primrec.list_reverse Primrec.vector_toList
  Primrec.vector_ofFn'
  Primrec.encode Primrec.decode Primrec.decode₂ Primrec.encdec Primrec.option_some
  Primrec.option_isSome

attribute [aesop 2 (rule_sets := [Primrec]) safe apply (transparency := reducible)]
  Primrec.fst' Primrec.snd'
  Primrec.succ' Primrec.nat_add' Primrec.nat_sub' Primrec.nat_mul' Primrec.nat_div'
  Primrec.nat_mod' Primrec.nat_max' Primrec.nat_min' Primrec.nat_pair' Primrec.unpair'
  Primrec.nat_pow'
  Primrec.nat_le' Primrec.nat_lt'
  Primrec.list_cons' Primrec.list_append' Primrec.list_length' Primrec.list_getD'
  Primrec.list_getElem?' Primrec.eq' Primrec.vector_cons' Primrec.vector_toList'
  Primrec.vector_get'' Primrec.vector_ofFn
  Primrec.encode' Primrec.decode' Primrec.decode₂' Primrec.encdec' Primrec.option_some'
  Primrec.option_isSome' Primrec.option_getD'

attribute [aesop 3 (rule_sets := [Primrec]) safe apply (transparency := reducible)]
  PrimrecPred.not PrimrecPred.and PrimrecPred.or PrimrecPred.imp PrimrecPred.iff
  Primrec.ite Primrec.cond Primrec.nat_rec' Primrec.nat_casesOn Primrec.nat_iterate
  Primrec.option_casesOn Primrec.option_map Primrec.option_bind Primrec.list_map
  Primrec.list_foldl Primrec.list_foldr Primrec.list_rec

attribute [aesop 10 (rule_sets := [Primrec]) safe apply (transparency := reducible)]
  PrimrecPred.exists_lt' PrimrecPred.forall_lt' PrimrecPred.const

-- After `@[aesop 10 (rule_sets := [Primrec]) safe apply (transparency := reducible)]` (penalty 10): uncurrying a goal such a lemma closes makes the search loop.
attribute [aesop 20 (rule_sets := [Primrec]) safe apply (transparency := reducible)]
  Primrec₂.mk PrimrecRel.mk

-- Not safe: by structure eta it matches projections too, and loops.
attribute [aesop 50% (rule_sets := [Primrec]) apply (transparency := reducible)]
  Primrec.pair

attribute [aesop 20% (rule_sets := [Primrec]) apply (transparency := reducible)]
  Primrec.comp Primrec₂.comp PrimrecPred.comp PrimrecRel.comp

section examples

variable {k : ℕ} {F : α → ℕ → ℕ} {f g : List ℕ → ℕ → ℕ}

example : Primrec fun p : α × ℕ × ℕ ↦ p.2.1 := by aesop (config := primrecConfig) (rule_sets := [Primrec])

example : Primrec fun p : ℕ × ℕ ↦ max p.1 (p.2 + 1) := by aesop (config := primrecConfig) (rule_sets := [Primrec])

example : PrimrecRel fun (b : ℕ) (l : List ℕ) ↦ b < l.length := by aesop (config := primrecConfig) (rule_sets := [Primrec])

example : Primrec₂ fun a b : ℕ ↦ if a = 1 then b else a := by aesop (config := primrecConfig) (rule_sets := [Primrec])

example : Primrec fun m : ℕ ↦
    Nat.pair (Nat.unpair (Nat.unpair ((Nat.unpair m).1 - 1)).2).2
      (Nat.unpair (Nat.unpair ((Nat.unpair m).2 - 1)).2).2 := by aesop (config := primrecConfig) (rule_sets := [Primrec])

example {u v : ℕ → ℕ} (hu : Primrec u) (hv : Primrec v) : Primrec fun a ↦ (u a, v a) := by aesop (config := primrecConfig) (rule_sets := [Primrec])

example (hF : Primrec₂ F) : Primrec₂ fun (a : α) (q : ℕ × ℕ) ↦ max (F a q.1) q.2 := by aesop (config := primrecConfig) (rule_sets := [Primrec])

example (hf : Primrec₂ f) : Primrec₂ fun (l : List ℕ) (b : ℕ) ↦ f (b :: l) (b + 1) := by aesop (config := primrecConfig) (rule_sets := [Primrec])

example (hf : Primrec₂ f) (hg : Primrec₂ g) :
    Primrec₂ fun (l : List ℕ) (b : ℕ) ↦
      max (max (f l b) (g l (max b (f l b)))) (max (g l b) (f l (max b (g l b)))) := by aesop (config := primrecConfig) (rule_sets := [Primrec])

example (hg : Primrec₂ g) : Primrec fun w : List.Vector ℕ k ↦ g w.toList 0 := by aesop (config := primrecConfig) (rule_sets := [Primrec])

example : Primrec fun p : ℕ × ℕ ↦ (p.1 ::ᵥ p.2 ::ᵥ List.Vector.nil : List.Vector ℕ 2) := by
  aesop (config := primrecConfig) (rule_sets := [Primrec])

example : Primrec fun w : List.Vector ℕ 2 ↦ w.get 0 + w.get 1 := by aesop (config := primrecConfig) (rule_sets := [Primrec])

example {p : ℕ → ℕ → Prop} (hp : PrimrecRel p) :
    PrimrecPred fun a : ℕ ↦ ∀ x < a + 1, ∃ y < x, p x y := by aesop (config := primrecConfig) (rule_sets := [Primrec])

end examples

end
end


