-- Prove2me | Definitions.hex_0b.hex_cf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_HilbertSquareIntegrableOfSignature
-- name    : CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_HilbertSquareIntegrableOfSignature
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T16:43:34.942896+00:00
-- url     : https://prove2.me/theorems/0bcfe24e-94ad-5485-9343-20c50161106d
-- title:
--   Hilbert Square Integrable Of Signature
-- statement:
--   Definitions and structural lemmas for Hilbert Square Integrable Of Signature, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/HilbertSpaceModels/HilbertSquareIntegrableOfSignature.lean

import Definitions.hex_d6.hex_bc.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_StepSqInt
import Definitions.hex_55.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamMemLpOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
namespace CompanionTheory.RgDs.Hilb
open ReciprocityTheory.ChartRestriction.DS
section SquareIntegrability
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
end SquareIntegrability
end CompanionTheory.RgDs.Hilb


