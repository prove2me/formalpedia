-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.Z_comp1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:08:58.836161+00:00
-- url     : https://prove2.me/submissions/696e5f3d-80a6-4725-ad28-aadb9734e8dd

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Theorems.hex_b9.hex_46.Thm_PositivityTheory_HtPt_Ca_cechDeRhamTotalCocyclesOne
import Theorems.hex_52.hex_66.Thm_PositivityTheory_HtPt_Ca_Z_evP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution {n : ℕ} {φ : Pt R 1 d} (hφ : Z φ) {a : Pt R n d} (ha : Z a) : Z (comp1 φ a) :=
  Z_evP (cechDeRhamTotalCocyclesOne ha) hφ
end PositivityTheory.HtPt.Ca
