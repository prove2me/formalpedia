-- Prove2me | solution 1 for PI.VolStabW.sAf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:39:36.15841+00:00
-- url     : https://prove2.me/submissions/3d69f5d0-8b68-480a-a45d-ff2c662b99a8

import Mathlib
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_b2.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_FiniteNeighbourhoodSecond
import Definitions.hex_4e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensSA
import Theorems.hex_f3.hex_1a.Thm_PIW_AdelClassFin_DictRing_af_approx
import Theorems.hex_24.hex_cd.Thm_PIW_AdelClassFin_DictRing_af_denom
import Theorems.hex_14.hex_a3.Thm_PI_InvTopW_finite_neighbourhood_second


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open PI PI.VolStabW
namespace PI.VolStabW
theorem _root_.solution : SAf := by
  intro F _ _ U hU x
  obtain ⟨m, hm, hmx⟩ := PIW.AdelClassFin.DictRing.af_denom x
  obtain ⟨N, hN1, hNU⟩ := PI.InvTopW.finite_neighbourhood_second F U (hU.mem_nhds U.zero_mem)
  obtain ⟨β, y, hy, hxy⟩ := PIW.AdelClassFin.DictRing.af_approx _ hmx (m * N)
    (Nat.mul_pos hm (by omega))
  refine ⟨(β : F) / (m : F), ?_⟩
  have hmF : (m : F) ≠ 0 := by exact_mod_cast hm.ne'
  have hu : IsUnit (algebraMap F (FiniteAdeleRing (𝓞 F) F) (m : F)) :=
    (IsUnit.mk0 _ hmF).map _
  have key : x - algebraMap F (FiniteAdeleRing (𝓞 F) F) ((β : F) / (m : F)) =
      (N : FiniteAdeleRing (𝓞 F) F) * y := by
    apply hu.mul_left_cancel
    have e1 : algebraMap F (FiniteAdeleRing (𝓞 F) F) (m : F) = (m : FiniteAdeleRing (𝓞 F) F) :=
      map_natCast _ m
    have e2 : algebraMap F (FiniteAdeleRing (𝓞 F) F) (m : F) *
        algebraMap F (FiniteAdeleRing (𝓞 F) F) ((β : F) / (m : F)) =
        algebraMap (𝓞 F) (FiniteAdeleRing (𝓞 F) F) β := by
      rw [← map_mul, mul_div_cancel₀ _ hmF, IsScalarTower.algebraMap_apply (𝓞 F) F]
    rw [mul_sub, e2, e1]
    rw [hxy]
    push_cast
    ring
  rw [key]
  exact hNU y hy
end PI.VolStabW
