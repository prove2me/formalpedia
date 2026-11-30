-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreChart_eta_fad50a9f266b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:27:06.883321+00:00
-- url     : https://prove2.me/submissions/8e00f710-4ca2-4fb9-9ca6-92029516f5fa

import Mathlib
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (joinVec joinChart oneBlock pullDeg locIn modelPts)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)
omit [Fintype K]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (C : ∀ k, Sum.elim (fun _ : Unit => ∀ k, ι k) ι k) :
    ∃ d c, C = segreChart (ι := ι) d c :=
  ⟨C (Sum.inl ()), fun k => C (Sum.inr k), by
    funext k
    rcases k with ⟨⟩ | k <;> rfl⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
