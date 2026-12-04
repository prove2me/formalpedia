-- Prove2me | Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:08:48.617543+00:00
-- url     : https://prove2.me/theorems/117e91fc-9fe3-55ef-8bee-44b4fbb06a2e
-- title:
--   Long Weyl Functional
-- statement:
--   Definitions and structural lemmas for Long Weyl Functional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/LongWeylFunctional.lean

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
namespace PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
def mLc (a : Matrix (Fin n) (Fin n) ℂ) : M2 n := Matrix.fromBlocks a 0 0 (aᴴ)⁻¹
def nbLc (c : Matrix (Fin n) (Fin n) ℂ) : M2 n := Matrix.fromBlocks 1 0 c 1
def lFT (C s : ℂ) (g : (Fin m → Fin n → ℂ) → ℂ) : (Fin m → Fin n → ℂ) → ℂ :=
  fun u => C * ∫ v : Fin m → Fin n → ℂ,
    Complex.exp (2 * Real.pi * Complex.I * ((s * Matrix.trace ((Matrix.of u)ᴴ * Matrix.of v)).re : ℂ)) * g v
def chp (k : ℂ) (x : Matrix (Fin n) (Fin n) ℂ) (g : (Fin m → Fin n → ℂ) → ℂ) : (Fin m → Fin n → ℂ) → ℂ :=
  fun u => Complex.exp (2 * Real.pi * Complex.I * k * Matrix.trace (x * ((Matrix.of u)ᴴ * Matrix.of u))) * g u
abbrev LOp (m n : ℕ) : Type := GR n → ((Fin m → Fin n → ℂ) → ℂ) → (Fin m → Fin n → ℂ) → ℂ
def gZ (sg : ℤˣ) (Z : Matrix (Fin n) (Fin n) ℂ) (u : Fin m → Fin n → ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((sg : ℤ) : ℂ) * Matrix.trace (Z * ((Matrix.of u)ᴴ * Matrix.of u)))
def IsPG (sg : ℤˣ) (d : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) (f : (Fin m → Fin n → ℂ) → ℂ) : Prop :=
  ∃ Q : PX m n, Q.totalDegree ≤ d ∧ f = fun u => evX Q u * gZ sg Z u
def pOf (sg : ℤˣ) (m : ℕ) : ℕ := if sg = 1 then m else 0
def qOf (sg : ℤˣ) (m : ℕ) : ℕ := if sg = 1 then 0 else m
structure LocHyp (sg : ℤˣ) (L : LOp m n) : Prop where
  sw : ∀ y f, IsSw f → IsSw (L y f)
  one : ∀ f, IsSw f → L 1 f = f
  mul : ∀ y y' f, IsSw f → L (y * y') f = L y (L y' f)
  lin : ∀ y (a : ℂ) f g, IsSw f → IsSw g → L y (a • f + g) = a • L y f + L y g
  nU : ∀ (y : GR n) (b : Matrix (Fin n) (Fin n) ℂ), bᴴ = b → mR y = nU b → ∀ f, IsSw f →
    L y f = fun u => Complex.exp (2 * Real.pi * Complex.I * ((sg : ℤ) : ℂ) *
      Matrix.trace (b * ((Matrix.of u)ᴴ * Matrix.of u))) * f u
  mM : ∃ k : ℤ, ∀ (y : GR n) (a : Matrix (Fin n) (Fin n) ℂ), IsUnit a.det → mR y = mLc a → ∀ f, IsSw f →
    L y f = fun u => (a.det / (‖a.det‖ : ℂ)) ^ k * (‖a.det‖ : ℂ) ^ m * f (Matrix.of u * a)
  nbar : ∃ (C s κ η : ℂ), s ≠ 0 ∧ κ ≠ 0 ∧ ‖s‖ = 2 ∧ η = -1 ∧
    (∀ f : (Fin m → Fin n → ℂ) → ℂ, IsSw f → lFT C s (lFT C s (lFT C s (lFT C s f))) = κ • f) ∧
    ∀ (y : GR n) (c : Matrix (Fin n) (Fin n) ℂ), cᴴ = c → mR y = nbLc c → ∀ f, IsSw f →
      L y f = κ⁻¹ • lFT C s (lFT C s (lFT C s (chp ((sg : ℤ) : ℂ) (η • c) (lFT C s f))))
  longWeylFunctional : ∃ C : ℂ, C ≠ 0 ∧ ∀ y : GR n, mR y = JJ n → ∀ f, IsSw f → L y f 0 = C * ∫ v, f v
  cont : ∀ (P : PX m n) u, Continuous fun y => L y (fP P) u
end PositivityTheory.SiegelWeilFormula.KLI
end


