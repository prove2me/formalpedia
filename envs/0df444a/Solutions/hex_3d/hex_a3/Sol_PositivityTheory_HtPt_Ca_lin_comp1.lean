-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.lin_comp1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:32:32.954956+00:00
-- url     : https://prove2.me/submissions/d6a257b9-6c2c-448f-af01-1103efb1f771

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Theorems.hex_b9.hex_46.Thm_PositivityTheory_HtPt_Ca_cechDeRhamTotalCocyclesOne
import Theorems.hex_ed.hex_ba.Thm_PositivityTheory_HtPt_Ca_cc_d_ev
import Theorems.hex_7a.hex_03.Thm_PositivityTheory_HtPt_Ca_lin_one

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
theorem _root_.solution (φ : Pt R 1 d) {ψ : Pt R 1 d} (hψ : Z ψ) : lin (comp1 φ ψ) 1 = lin φ 1 * lin ψ 1 := by
  ext i j
  rw [lin_one, Matrix.mul_apply]
  show constantCoeff (pderiv R ((0 : Fin 1), j) (ev ![ψ] (φ i))) = _
  rw [cc_d_ev (cechDeRhamTotalCocyclesOne hψ), Fintype.sum_prod_type, Fin.sum_univ_one]
  simp [lin_one]
end PositivityTheory.HtPt.Ca
