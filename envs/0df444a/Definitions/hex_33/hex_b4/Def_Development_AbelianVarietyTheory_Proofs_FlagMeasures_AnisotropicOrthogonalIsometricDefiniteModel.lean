-- Prove2me | Definitions.hex_33.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicOrthogonalIsometricDefiniteModel
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicOrthogonalIsometricDefiniteModel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:47:28.005383+00:00
-- url     : https://prove2.me/theorems/33b4bd13-e3a0-5681-8d56-f9523af4164e
-- title:
--   Anisotropic Orthogonal Isometric Definite Model
-- statement:
--   Definitions and structural lemmas for Anisotropic Orthogonal Isometric Definite Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnisotropicOrthogonalIsometricDefiniteModel.lean

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowsOrb.ModelIso
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end GlobalTheory.RowsOrb.ModelIso
namespace GlobalTheory.RowsOrb.ModelIso
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def corr (W : Submodule D.host.E (VS D).V) : W →ₗ[D.host.E] (VS D).V :=
  ∑ a, LinearMap.smulRight (((VS D).hT (X.fY a)).comp W.subtype) (X.eX a)
end GlobalTheory.RowsOrb.ModelIso


