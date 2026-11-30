-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_top_d9526fc5f6df
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:40:43.989824+00:00
-- url     : https://prove2.me/submissions/8ce23e41-0766-4cb0-a2a7-976a58f3e920

import Mathlib
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
import Definitions.hex_39.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremS
import Theorems.hex_0d.hex_91.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finite_of_subsingleton_a74f356a332d
import Theorems.hex_3c.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechTop_full_a79b334ef4b9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
theorem _root_.solution (n : ℕ) (hn : ∑ k, (Fintype.card (ι k) - 1) < n) : FinVanAt S K ι n := by
  intro N _ _ _ _ 𝓝 _ _
  have h := fun c => KHCechTop.full S K ι N 𝓝 c n hn
  exact ⟨fun c => finite_of_subsingleton _ (h c), fun _ => ⟨0, fun c _ => h c⟩⟩
end GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
