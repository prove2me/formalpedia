-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ConePolar_proof_ca8fbd45d619
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:01:28.896229+00:00
-- url     : https://prove2.me/submissions/3b6f1c89-6885-4b01-823a-f1da5fd4fc71

import Mathlib
import Definitions.hex_42.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StConePolar
import Definitions.hex_af.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceDim
import Definitions.hex_bb.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StConeChartGram
import Definitions.hex_62.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLinearNoetherNormalization
import Definitions.hex_86.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChartGramMA
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_db.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConePolar
import Theorems.hex_c8.hex_97.Thm_P2M_GroundTheory_Heights__Heights_maDens_log_dualNorm_sheet_6715060231bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets Filter Topology
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace ConePolar
theorem _root_.solution (h₁ : SliceDim.Statement) (h₂ : LinearNoetherNormalization.Statement)
    (h₃ : ConeChartGram.Statement) : ConePolar.Statement := by
  intro e
  refine ⟨1, fun n h J ℓ g hJ hdim hℓ hg hgc => ?_⟩
  have hex : ∃ A : Matrix (Fin e) (Fin n) ℂ, IsFiniteProjection (J ⊔ Ideal.span {linForm ℓ - 1}) A :=
    h₂ n e _ (h₁ n e J ℓ hJ hdim hℓ)
  rw [one_mul, varInt, dif_pos hex, h₃ n e h J ℓ g hex.choose hJ hdim hℓ hg hgc hex.choose_spec,
    chartInt]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [chartDens, sheetSum]
  refine finsum_congr fun x => finsum_congr fun hx => ?_
  split_ifs with hs
  · rw [maDens_log_dualNorm_sheet h J ℓ _ y x _ hx hs.choose_spec]
  · rfl
end ConePolar
end GroundTheory.Heights₂.Heights
