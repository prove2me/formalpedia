-- Prove2me | solution 1 for GlobalTheory.TwoSidedDet.det_mulV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:07:39.981783+00:00
-- url     : https://prove2.me/submissions/25a8090c-b809-4576-b6be-484c61374c22

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_19.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVSubRight
import Definitions.hex_04.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetRationalMatrixTwoSidedMulEqProdEmbeddings
import Theorems.hex_3c.hex_fc.Thm_GlobalTheory_TwoSidedDet_det_sandwich

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.TwoSidedDet
namespace GlobalTheory.TwoSidedDet
theorem _root_.solution (D : D7) (N N' : ℕ) (M' : Matrix (Fin N') (Fin N') D.host.E)
    (M : Matrix (Fin N) (Fin N) D.host.E) :
    LinearMap.det (mulV D M' M) = ∏ τ, embT D τ M'.det ^ N * embT D τ M.det ^ N' := by
  have h : mulV D M' M = LinearMap.pi (fun τ : D.what₂.Tau =>
      (sandwich (M'.map (embT D τ)) (M.map (embT D τ))) ∘ₗ LinearMap.proj τ) := by
    refine LinearMap.ext fun z => ?_
    rfl
  rw [h, LinearMap.det_pi]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [det_sandwich, RingHom.map_det, RingHom.map_det]
  rfl
end GlobalTheory.TwoSidedDet
