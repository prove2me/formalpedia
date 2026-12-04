-- Prove2me | Definitions.hex_65.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymplecticBasesMatched
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymplecticBasesMatched
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T13:59:40.140261+00:00
-- url     : https://prove2.me/theorems/65910df8-788f-5f23-8c67-62067567d393
-- title:
--   Symplectic Bases Matched
-- statement:
--   Definitions and structural lemmas for Symplectic Bases Matched, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymplecticBasesMatched.lean

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_35.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CastFrMemDom
import Definitions.hex_39.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
namespace GlobalTheory.OneMapRef
section SlopeTestRemainingChoices
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g g' : ℕ} {X' X : Data E r}
noncomputable def renum (q : Fin g' ≃ Fin g) : (Fin g → ℂ) ≃L[ℂ] (Fin g' → ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ q).toContinuousLinearEquiv
end SlopeTestRemainingChoices
end GlobalTheory.OneMapRef


