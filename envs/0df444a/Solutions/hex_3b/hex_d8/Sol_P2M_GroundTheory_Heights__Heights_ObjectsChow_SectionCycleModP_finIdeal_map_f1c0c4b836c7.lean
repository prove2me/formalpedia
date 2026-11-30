-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_finIdeal_map_f1c0c4b836c7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:59:14.106751+00:00
-- url     : https://prove2.me/submissions/7cb1f569-832d-4a15-8942-40e2eaceb8f4

import Mathlib
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_23.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSectionCycleModP
import Theorems.hex_8f.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_VerticalPartMultiplicity_finIdeal_eq_map_4a676a9bfd34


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime)
variable {n : ℕ} {F : Type} [Field F]
namespace GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
theorem _root_.solution (J : Ideal (MRing (PBlk n))) :
    (IndefiniteRowSideFullHecke.ArithBezout.finIdeal J).map (MvPolynomial.map (Int.castRingHom F)) = J.map (red n F) := by
  rw [VerticalPartMultiplicity.finIdeal_eq_map, Ideal.map_map]
  rfl
end GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
