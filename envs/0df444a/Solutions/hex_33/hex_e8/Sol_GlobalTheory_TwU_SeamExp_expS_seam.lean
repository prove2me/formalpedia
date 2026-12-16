-- Prove2me | solution 1 for GlobalTheory.TwU.SeamExp.expS_seam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:02:23.462852+00:00
-- url     : https://prove2.me/submissions/fadb85e3-df2f-4c67-959e-b412dbca013f

import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_9e.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeSetExponentTransportFieldIsomorphism
import Theorems.hex_61.hex_37.Thm_GlobalTheory_TwU_SeamExp_conjP_seamP
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.SeamExp
namespace GlobalTheory.TwU.SeamExp
theorem _root_.solution : ∀ {D : D7} {X : Fields} (s : Seam D X), s.Ok → ∀ (SS : Finset (HeightOneSpectrum (𝓞 X.E))) (P : HeightOneSpectrum (𝓞 X.E)), expS (SS.map (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv s.iE)).toEmbedding) (seamP s P) = expS SS P := by
  intro D X s hs SS P
  have hm : ∀ Q, seamP s Q ∈ SS.map (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv s.iE)).toEmbedding ↔ Q ∈ SS :=
    fun Q => Finset.mem_map' _
  have h1 := hm P
  have h2 := hm (conjPrime₂ P)
  rw [← conjP_seamP s hs] at h2
  unfold expS
  by_cases hP : P ∈ SS
  · rw [if_pos (h1.2 hP), if_pos hP]
  · rw [if_neg (fun h => hP (h1.1 h)), if_neg hP]
    by_cases hQ : conjPrime₂ P ∈ SS
    · rw [if_pos (h2.2 hQ), if_pos hQ]
    · rw [if_neg (fun h => hQ (h2.1 h)), if_neg hQ]
end GlobalTheory.TwU.SeamExp
