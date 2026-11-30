-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isDomination_iff_dominates_c852671d699a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:29:16.895226+00:00
-- url     : https://prove2.me/submissions/eeef3afd-f949-4cc2-ac86-a427d98ddfc3

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Theorems.hex_f9.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locGen_of_isDomination_98a5f305f879
import Theorems.hex_b6.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isDomination_of_locGen_426cb69a9b5d
import Theorems.hex_57.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locGen_of_dominates_577e9bf21e11
import Theorems.hex_02.hex_01.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_dominates_of_locGen_7c9dfc9b4a69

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
theorem _root_.solution (x : Fin (N + 1) → Ω) (x' : Fin (N' + 1) → Ω) :
    Kleiman.IsDomination S x x' ↔
      IndefiniteRowSideFullHecke.Kleiman2.Dominates S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) :=
  ⟨fun h => dominates_of_locGen (locGen_of_isDomination h),
    fun h => isDomination_of_locGen (locGen_of_dominates h)⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
