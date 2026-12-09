-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.eeN_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T00:01:28.608684+00:00
-- url     : https://prove2.me/submissions/f221c34a-7545-487c-83ce-894f2203f41f

import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Theorems.hex_73.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_condition_from_integral_form
import Theorems.hex_db.hex_bb.Thm_Formalism_MainNotions_G_Joints_polIsoDecompB_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
variable (D : Formalism.BasicNotions.D7) {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
  [NeZero J] [NeZero r] (K : ℕ) [NeZero K] [CharZero (KK O)] (Dt : SignedChainData p O r J)
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution (i : NIdx Dt) :
    (∀ mu, IsIsoProj (normE p K Dt i) mu (eeN D K Dt i mu)) ∧
      ∀ G : MvPolynomial (TL J Dt.nL r × Fin K) (KK O), ∃ T : Finset (Fin K → ℤ),
        G = ∑ mu ∈ T, eeN D K Dt i mu G ∧ ∀ mu, eeN D K Dt i mu G ∈ isoSub (normE p K Dt i) mu :=
  Classical.choose_spec (Formalism.MainNotions.G.Joints.polIsoDecompB_of D (Formalism.MainNotions.G.GLWeightTheory.weight_condition_from_integral_form D) (KK O) (TL J Dt.nL r)
    Dt.trueLet K (NSet Dt.nL i.1 i.2.val))
end Formalism.MainNotions.TestSideWords
