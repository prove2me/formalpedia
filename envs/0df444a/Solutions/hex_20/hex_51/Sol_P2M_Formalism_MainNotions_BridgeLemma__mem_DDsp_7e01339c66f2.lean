-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__mem_DDsp_7e01339c66f2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:39:56.472515+00:00
-- url     : https://prove2.me/submissions/ec6c4e5e-d82f-42a6-b307-4ac7d37aee43

import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₄
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
namespace Formalism.MainNotions.BridgeLemma₄
theorem _root_.solution {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Mx k r → (H →L[ℂ] H)) (w0 : H) {g : Mx k r} (hg : g ∈ UH (Hpk k r)) : σ g w0 ∈ DDsp σ w0 :=
  Submodule.subset_span ⟨g, hg, rfl⟩
end Formalism.MainNotions.BridgeLemma₄
