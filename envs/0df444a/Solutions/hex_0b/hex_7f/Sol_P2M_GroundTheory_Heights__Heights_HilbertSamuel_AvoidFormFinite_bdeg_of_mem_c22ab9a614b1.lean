-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AvoidFormFinite_bdeg_of_mem_c22ab9a614b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:28:50.783992+00:00
-- url     : https://prove2.me/submissions/39b05244-ddd7-433c-a378-caaecf096272

import Mathlib
import Definitions.hex_60.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAvoidFormFinite
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
import Definitions.hex_ce.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAvoidFormFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
theorem _root_.solution {s : MRingOver ℂ ι} {a : K → ℕ} (hs : IsMultiHomog s a) {m : (Σ k, ι k) →₀ ℕ}
    (hm : m ∈ s.support) : bdeg m = a := by
  funext k
  exact hs m hm k
end GroundTheory.Heights₂.Heights.HilbertSamuel.AvoidFormFinite
