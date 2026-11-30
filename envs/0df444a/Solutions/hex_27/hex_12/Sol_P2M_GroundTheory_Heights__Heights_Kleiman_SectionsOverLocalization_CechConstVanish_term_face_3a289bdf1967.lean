-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_term_face_3a289bdf1967
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:39:59.804385+00:00
-- url     : https://prove2.me/submissions/4a98e179-c30c-45dd-97b0-a7402156b35d

import Mathlib
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_98.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechConstVanish

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell faceSign)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {V : Type} [AddCommGroup V]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
theorem _root_.solution {n : ℕ} (f : Cell K ι n → V) (I : ∀ k, Finset (ι k)) (k : K) (i : ι k) (T : Cell K ι n)
    (hT : Function.update I k ((I k).erase i) = T.1)
    [Decidable ((∀ l, (Function.update I k ((I k).erase i) l).Nonempty) ∧
        ∑ l, ((Function.update I k ((I k).erase i) l).card - 1) = n)] :
    (if h : (∀ l, (Function.update I k ((I k).erase i) l).Nonempty) ∧
        ∑ l, ((Function.update I k ((I k).erase i) l).card - 1) = n then
      faceSign I k i • f ⟨Function.update I k ((I k).erase i), h⟩ else 0) = faceSign I k i • f T := by
  have h : (∀ l, (Function.update I k ((I k).erase i) l).Nonempty) ∧
      ∑ l, ((Function.update I k ((I k).erase i) l).card - 1) = n := by rw [hT]; exact T.2
  rw [dif_pos h]
  have e : (⟨Function.update I k ((I k).erase i), h⟩ : Cell K ι n) = T := Subtype.ext hT
  rw [e]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
