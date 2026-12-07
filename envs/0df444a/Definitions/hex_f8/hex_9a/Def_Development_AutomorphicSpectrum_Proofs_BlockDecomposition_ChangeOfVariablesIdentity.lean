-- Prove2me | Definitions.hex_f8.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChangeOfVariablesIdentity
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChangeOfVariablesIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:27.058229+00:00
-- url     : https://prove2.me/theorems/f89aba1c-f760-556a-b9a6-92a3f6a61794
-- title:
--   Change Of Variables Identity
-- statement:
--   Definitions and structural lemmas for Change Of Variables Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChangeOfVariablesIdentity.lean

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
namespace GlobalTheory.CompanionTheory.CoVD
abbrev E : Type := Fin 2 → ℝ
def mk (a b : E) : M22 := fun i => ![a i, b i]
def hOf (κ : M22) (v t : ℝ) : M22 := Matrix.of.symm (Matrix.of κ * !![0, v; 1, t])
def xOf (v t : ℝ) : E := ![-t / v, 1 / v]
def covMap (w : M22 × ℝ × E) : ℝ × (M22 × E) :=
  (w.2.2 0 - w.2.1, hOf w.1 w.2.1 (w.2.2 1), xOf w.2.1 (w.2.2 1))
end GlobalTheory.CompanionTheory.CoVD
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
namespace GlobalTheory.CompanionTheory.CoVD
def swapL : M22 →ₗ[ℝ] M22 where
  toFun h := fun i j => h j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def invV (q : M22 × E) : E := (Matrix.of q.1)⁻¹.mulVec q.2
def GI (f : M22 × E → ENNReal) (a b y : E) : ENNReal :=
  ENNReal.ofReal |(Matrix.of (mk a b)).det|⁻¹ * f (mk a b, invV (mk a b, y))
def RI (f : M22 × E → ENNReal) (κ : M22) (p : E) : ENNReal :=
  ENNReal.ofReal |p 0|⁻¹ * f (hOf κ (p 0) (p 1), xOf (p 0) (p 1))
def HI (f : ℝ × (M22 × E) → ENNReal) (κ : M22) (v t u : ℝ) : ENNReal :=
  ENNReal.ofReal |v|⁻¹ * f (u, hOf κ v t, xOf v t)
end GlobalTheory.CompanionTheory.CoVD


