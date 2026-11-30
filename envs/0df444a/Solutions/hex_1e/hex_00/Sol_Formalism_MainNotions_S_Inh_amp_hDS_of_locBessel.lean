-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_hDS_of_locBessel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:40:22.771519+00:00
-- url     : https://prove2.me/submissions/07180b0b-5ee5-4a73-a282-e8a3089bd997

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution {k r : ℕ} (L : LocBessel k r) :
    amp_HDS k r L.ε L.lam ∧ amp_HType k r L.z L.u ∧ amp_HType k r L.z' L.u' ∧ amp_HHaarW k r L.z ∧ amp_HHaarW k r L.z' := by
  exact ⟨⟨L.Hs, L.hsN, L.hsI, L.hsC, L.σ, L.hσ⟩, ⟨L.Wp, L.wpN, L.wpI, L.wpF, L.π, L.hπ⟩,
    ⟨L.Wq, L.wqN, L.wqI, L.wqF, L.π', L.hπ'⟩, ⟨L.μW, L.hμW⟩, ⟨L.μW', L.hμW'⟩⟩
end Formalism.MainNotions.S.Inh
