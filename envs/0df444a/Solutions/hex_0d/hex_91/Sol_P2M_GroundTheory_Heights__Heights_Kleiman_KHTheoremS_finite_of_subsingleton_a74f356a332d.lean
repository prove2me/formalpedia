-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finite_of_subsingleton_a74f356a332d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:29:38.611203+00:00
-- url     : https://prove2.me/submissions/e95621be-63b3-442c-beee-0d7e95947b22

import Mathlib
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
import Definitions.hex_39.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremS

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
theorem _root_.solution (X : Type) [AddCommGroup X] [Module S X] (h : Subsingleton X) :
    Module.Finite S X :=
  Module.finite_def.2 (by rw [Subsingleton.elim (⊤ : Submodule S X) ⊥]; exact Submodule.fg_bot)
end GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
