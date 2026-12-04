-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Fib1.exists_PZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:18:36.900803+00:00
-- url     : https://prove2.me/submissions/6e65fe6d-561e-4f8c-b626-d23a8ccd6d39

import Definitions.hex_08.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_Zpart
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzLocallyConstantSupport
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_bc.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LocallyCompactAEf
import Definitions.hex_5f.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ContinuousLinearMat
import Theorems.hex_77.hex_6d.Thm_PositivityTheory_RgUd_TP_Nil_Fib1_eZ_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil MeasureTheory Filter Topology
open scoped Pointwise ENNReal NNReal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib1
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
variable (Z : Subalgebra k (Matrix (Fin n) (Fin n) k))
namespace PositivityTheory.RgUd.TP.Nil.Fib1
theorem _root_.solution : ∃ P : Matrix (Fin n) (Fin n) k →ₗ[k] (Fin (Module.finrank k Z) → k), P ∘ₗ eZ Z = LinearMap.id :=
  (eZ Z).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (eZ_injective Z))
end PositivityTheory.RgUd.TP.Nil.Fib1
