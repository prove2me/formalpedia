-- Prove2me | solution 1 for GlobalTheory.Published.ThetaRationalInvariance.exists_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:49:27.463535+00:00
-- url     : https://prove2.me/submissions/535216d9-9763-4fd3-b291-769737064d7c

import Mathlib
import Definitions.hex_db.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertPrimeOrderParitySignRadicalIntegralForm
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeilOfVacuum
import Definitions.hex_7a.hex_43.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ThetaRationalInvarianceHolds
import Theorems.hex_f7.hex_ae.Thm_GlobalTheory_FinWeil_exists_weil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped BigOperators
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
namespace ThetaRationalInvariance
theorem _root_.solution (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (hc : Crv D cc δ) (N N' : ℕ)
    (hN : Even N) (hN' : Even N') (e0 : VC D N N' → ℂ) (he : e0 ∈ Th D (tor0 D cc δ) (stdL D N) (stdL D N'))
    (h0 : e0 ≠ 0) (χ : HeckeU D N) (χ' : HeckeU D N') :
    ∃ W : WeilO D cc δ N N' e0, W.chV = χ ∧ W.chV' = χ' := by
  obtain ⟨W, h1, h2, -⟩ := GlobalTheory.FinWeil.exists_weil D cc δ hc N N' hN hN' e0 he h0 χ χ'
  exact ⟨W, h1, h2⟩
end ThetaRationalInvariance
end GlobalTheory.Published
