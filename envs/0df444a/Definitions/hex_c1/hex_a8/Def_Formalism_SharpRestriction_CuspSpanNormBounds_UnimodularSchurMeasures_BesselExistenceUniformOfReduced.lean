-- Prove2me | Definitions.hex_c1.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfReduced
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfReduced
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:00:10.105121+00:00
-- url     : https://prove2.me/theorems/c1a8e67c-00d9-4460-9a38-27412f28c918
-- title:
--   Bessel Existence Uniform Of Reduced
-- statement:
--   Definitions and structural lemmas for Bessel Existence Uniform Of Reduced, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/BesselExistenceUniformOfReduced.lean

import Definitions.hex_49.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentIntegrableOfCoeff
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Definitions.hex_2d.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SmoothVectorsTranslateUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
namespace BData
variable (X : BData)
def LowProj : Prop :=
  ∀ P : Mat X.k X.r, IsCayleyU X.k X.r (eps48 X.k X.r) P →
    IsDS (eps48 X.k X.r) (lam48 X.k X.r X.v X.b) (fun g => X.σ (P⁻¹ * g * P)) →
    ∃ E : X.H →L[ℂ] X.H,
      IsOrthProjOnto E (lowKSub (eps48 X.k X.r) (lam48 X.k X.r X.v X.b) (fun g => X.σ (P⁻¹ * g * P)))
def Repro (B : X.H → X.Vp) : Prop :=
  ∀ x ∈ X.G, Integrable (fun g => X.e (Matrix.of g) • X.W' B (x * Matrix.of g)) X.μG ∧
    rconv X.μG X.e (X.W' B) x = X.W' B x
def Exchange (B : X.H → X.Vp) : Prop :=
  ∀ χ, X.IsCut B χ →
    ∫ x, ⟪X.W' B (Matrix.of x), X.Wf B χ (Matrix.of x)⟫_ℂ ∂X.ν =
      ∫ x, ⟪rconv X.μG X.e (X.W' B) (Matrix.of x), X.Φ B χ (Matrix.of x)⟫_ℂ ∂X.ν
variable {X}
end BData
def StepsB2' : Prop :=
  ∀ X : BData, X.Hyp → X.LowSmooth ∧ X.SmoothCyc ∧ X.LowProj ∧
    ∀ B : X.H → X.Vp, X.IsFun B → X.CutStep B ∧ X.ProjectionSquareIntegrable B ∧ X.Repro B ∧ X.Exchange B
def StepsB2'' : Prop :=
  ∀ X : BData, X.Hyp → X.LowSmooth ∧ X.SmoothCyc ∧
    ∀ B : X.H → X.Vp, X.IsFun B → X.CutStep B ∧ X.ProjectionSquareIntegrable B ∧ X.Repro B ∧ X.Exchange B
end Formalism.MainNotions.LeviCoordinates
end


