-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_chart_locIn_eq_83fad3f540aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:17:57.177839+00:00
-- url     : https://prove2.me/submissions/7fec4e5f-487f-4f5f-8696-825826c5acac

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
import Theorems.hex_14.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_adjoin_d9f5ea381584
import Theorems.hex_38.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_chart_localization_eq_865537f07b2b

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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (Q : Kleiman.LineBundle S x) {r : ℕ} {h : Fin (r + 1) → Ω}
    (hva : Kleiman.IsVeryAmpleBy Q.toSubSystem h) {l : Fin (r + 1)} (hl : h l ≠ 0)
    (q : Ideal (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock h) (fun _ => l))) (hq : q.IsPrime) :
    ∃ i, x i ≠ 0 ∧ ∃ p : Ideal (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => i)), p.IsPrime ∧
      IndefiniteRowSideFullHecke.Kleiman2.locIn _ p = IndefiniteRowSideFullHecke.Kleiman2.locIn _ q := by
  have hB : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock h) (fun _ => l) = Kleiman.ampleBase (S := S) h l := by
    rw [chartRingOver_oneBlock_eq_adjoin]
    rfl
  exact exists_chart_localization_eq Q hva hl _ hB q
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
