-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.bilinear_part_ax3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:24:26.030191+00:00
-- url     : https://prove2.me/submissions/5d19ce7c-72ca-458a-9bb0-72c0de6ddae6

import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
import Theorems.hex_8d.hex_c2.Thm_PositivityTheory_HtPt_Ca_coeff_ax3_vanish
import Theorems.hex_03.hex_b0.Thm_PositivityTheory_HtPt_Ca_exists_third
import Theorems.hex_c9.hex_7f.Thm_PositivityTheory_HtPt_Ca_bil_dd
import Theorems.hex_fe.hex_b6.Thm_PositivityTheory_HtPt_Ca_cc_dd_ev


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
theorem _root_.solution {f : PS R 3 d} (hf : Ax3 f) {a : Fin 3 → Pt R 2 d} (ha : ZZ a) : bil (ev a f) 1 1 = 0 := by
  have h1 : ∀ p : Fin 3 × Fin d, constantCoeff ((pderiv R p) f) = 0 := by
    intro p
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add]
    obtain ⟨k, hk, -⟩ := exists_third p.1 p.1
    rw [coeff_ax3_vanish hf _ (by simp) k ?_, zero_mul]
    intro b
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hk rfl
  have h2 : ∀ p q : Fin 3 × Fin d, constantCoeff ((pderiv R q) ((pderiv R p) f)) = 0 := by
    intro p q
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add, coeff_pderiv]
    obtain ⟨k, hk1, hk2⟩ := exists_third p.1 q.1
    rw [coeff_ax3_vanish hf _ (by simp) k ?_, zero_mul, zero_mul]
    intro b
    have e1 : (Finsupp.single q 1 : Fin 3 × Fin d →₀ ℕ) (k, b) = 0 := by
      rw [Finsupp.single_apply, if_neg]
      rintro rfl
      exact hk2 rfl
    have e2 : (Finsupp.single p 1 : Fin 3 × Fin d →₀ ℕ) (k, b) = 0 := by
      rw [Finsupp.single_apply, if_neg]
      rintro rfl
      exact hk1 rfl
    rw [Finsupp.add_apply, e1, e2]
  ext i j
  rw [bil_dd, cc_dd_ev ha _ _ f h1]
  simp [h2]
end PositivityTheory.HtPt.Ca
