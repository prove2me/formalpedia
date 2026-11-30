-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_dominates_of_locGen_7c9dfc9b4a69
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:07:16.322897+00:00
-- url     : https://prove2.me/submissions/d54648f2-f1ce-463a-8572-6fc52b2475ef

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Theorems.hex_30.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_locIn_6a2007de8134
import Theorems.hex_57.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_dominated_d1af5dd018ee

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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' : ℕ}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {x : Fin (N + 1) → Ω} {x' : Fin (N' + 1) → Ω} (h : LocGen S x x') :
    IndefiniteRowSideFullHecke.Kleiman2.Dominates S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) := by
  rintro _ ⟨c, hc, p, hp, rfl⟩
  have := hp
  obtain ⟨i, hi, hdiv⟩ := h c (hc ()) p hp
  have hAZ : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ : Unit => i) ≤
      fracSub (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') c) p :=
    Algebra.adjoin_le (by rintro _ ⟨⟨⟨⟩, a⟩, rfl⟩; exact mem_locIn.mp (hdiv a))
  obtain ⟨q, hq, hle, hloc⟩ := exists_dominated _ _ p hAZ
  exact ⟨_, ⟨fun _ => i, fun _ => hi, q, hq, rfl⟩, hle, hloc⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
