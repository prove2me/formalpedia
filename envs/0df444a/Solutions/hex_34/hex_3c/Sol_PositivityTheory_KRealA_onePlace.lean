-- Prove2me | solution 1 for PositivityTheory.KRealA.onePlace
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:43:38.934932+00:00
-- url     : https://prove2.me/submissions/7d1c5445-7b8e-4f89-860b-4981e11328c3

import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialLiftModule
import Definitions.hex_60.hex_c6.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLM
import Definitions.hex_ed.hex_99.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_Tensor
import Definitions.hex_fc.hex_1b.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_KRealAsmOne
import Theorems.hex_90.hex_f0.Thm_PositivityTheory_KRealA_onePlaceD
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockQuot ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real
open PositivityTheory PositivityTheory.KRealA
theorem solution (a a' p q : ℕ) (κ : ℤ) (he : Even (a + a')) (hκ : ((a + a' : ℕ) : ℤ) < κ) (hκe : Even κ)
    (hE : 2 * (p + q) + 1 < (a - a') / 2) (hA : 2 * (p + q) + 1 < a') :
    ∃ (N : GKMod (a + a' - (p + q)) (p + q)) (π : Pol (a - p) p (a + a' - (p + q)) (p + q) →ₗ[ℂ] N.V)
      (π' : Pol q (a' - q) (a + a' - (p + q)) (p + q) →ₗ[ℂ] N.V),
      IsLift ((κ : ℚ) / 2) 0 N π ∧ IsLift (-((κ : ℚ) / 2)) ((κ : ℚ) / 2) N π' ∧ Formalism.MainNotions.SchurIrreducible.IrrGK N ∧ ScalarEnd N := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ κ by omega)
  obtain ⟨m, hm⟩ := he
  obtain ⟨n, hn⟩ := hκe
  have hD : RealData.Hyp ⟨a, a', p, q, k⟩ := by
    constructor <;> dsimp only <;> omega
  rw [Int.cast_natCast]
  exact onePlaceD ⟨a, a', p, q, k⟩ hD
