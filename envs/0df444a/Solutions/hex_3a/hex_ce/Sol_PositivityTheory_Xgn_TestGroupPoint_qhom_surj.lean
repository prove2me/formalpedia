-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.qhom_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:09:36.402465+00:00
-- url     : https://prove2.me/submissions/df08a011-533c-4ba2-8d35-b173348bbeca

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_81.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExtTensor
import Definitions.hex_25.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcTors
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_1b.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegular
import Definitions.hex_6a.hex_20.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValAtSpecMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.Num.FamEx
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution {E : Type} [Field E] [NumberField E] (N n : ℕ) : Function.Surjective (qhom (E := E) N n) := by
  intro y
  refine ⟨Multiplicative.ofAdd (fun i => Classical.choose (Ideal.Quotient.mk_surjective (Multiplicative.toAdd y i))), ?_⟩
  apply Multiplicative.toAdd.injective
  funext i
  exact Classical.choose_spec (Ideal.Quotient.mk_surjective (Multiplicative.toAdd y i))
end PositivityTheory.Xgn.TestGroupPoint
