-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_same_tensorSub_a8190cdbb22f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:20:24.81929+00:00
-- url     : https://prove2.me/submissions/7af8bdf6-68cc-4cc5-892d-31f5510a5dd3

import Mathlib
import Definitions.hex_fc.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_NefExtendIsoSt
import Definitions.hex_35.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExtendTwist
import Definitions.hex_72.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PNefExtendIso
import Theorems.hex_1b.hex_19.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_same_twist_f773046ff6ff
import Theorems.hex_e2.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_same_twistSys_4216fcdfde9f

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
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.NefExtendIso
variable {S : Type} [CommRing S] {F : Type} [Field F] [Algebra S F] {Ω : Type} [Field Ω] [Algebra S Ω]
  [Algebra F Ω] [IsScalarTower S F Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.NefExtendIso
theorem _root_.solution (hφ : Function.Bijective (algebraMap S F)) {n : ℕ}
    {L : Fin n → Kleiman.SubSystem S x Ω} {L' : Fin n → Kleiman.SubSystem F x Ω}
    (hL : ∀ i, Same (L i) (L' i)) (T : Finset (Fin n)) :
    Same (Kleiman.tensorSub L T) (Kleiman.tensorSub L' T) := by
  have key : ∀ (l : List (Fin n)) (A : Kleiman.SubSystem S x Ω) (B : Kleiman.SubSystem F x Ω),
      Same A B → Same (l.foldl (fun G i => G.twist (L i)) A) (l.foldl (fun G i => G.twist (L' i)) B) := by
    intro l
    induction l with
    | nil => intro A B h; exact h
    | cons i l ih => intro A B h; exact ih _ _ (same_twist hφ h (hL i))
  exact key _ _ _ (same_twistSys hφ 0)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.NefExtendIso
