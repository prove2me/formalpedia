-- Prove2me | solution 1 for RobustTechReg.corollary1_limit_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:56:39.733305+00:00
-- url     : https://prove2.me/submissions/dd391b53-e072-4a2d-8863-ea66143bc5a9

import Theorems.hex_e6.hex_4d.Thm_RobustTechReg_corollary1_finite_v2
import Theorems.hex_eb.hex_f9.Thm_RobustTechReg_corollary1_limit_infinite_v2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ) :
    ∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤ := by
  by_cases hfin : L.carrier.Finite
  · exact (corollary1_finite_v2 S ℓbar hℓbar huniq hfin hp0 hp1 φ hφ hninf).1
  · exact corollary1_limit_infinite_v2 S ℓbar hℓbar huniq hfin hp0 hp1 φ hφ hninf
