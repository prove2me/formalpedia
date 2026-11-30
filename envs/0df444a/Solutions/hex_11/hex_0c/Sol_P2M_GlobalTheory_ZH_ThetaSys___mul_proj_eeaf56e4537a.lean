-- Prove2me | solution 1 for P2M_GlobalTheory_ZH_ThetaSys___mul_proj_eeaf56e4537a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:20:30.591377+00:00
-- url     : https://prove2.me/submissions/0d8e6c1d-d382-44b1-9989-22afb13722a1

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_62.hex_ef.Thm_P2M_GlobalTheory_ZH_ThetaSys___add_of_eStd_c1d232a6e092
import Theorems.hex_2f.hex_3e.Thm_GlobalTheory_ZH_ThetaSys_proj_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
open GlobalTheory.ZH.ThetaSys
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
variable {S}
variable (S)
variable {S}
namespace GlobalTheory.ZH.ThetaSys
theorem _root_.solution {T : AddSubgroup S.Gam} (hT : T ≤ S.perp T) (c : T →+ ZMod S.N) (t : T) :
    S.ρ t * S.proj T c = S.psi (c t) • S.proj T c := by
  have := Fintype.ofFinite T
  rw [proj_eq_sum, mul_smul_comm, smul_comm (S.psi (c t)), Finset.mul_sum, Finset.smul_sum (r := S.psi (c t))]
  congr 1
  refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun s => ?_
  rw [mul_smul_comm, S.ρ_add_of_eStd (hT t.2 s s.2), smul_smul, ← AddChar.map_add_eq_mul, Equiv.coe_addLeft,
    map_add c]
  congr 2
  ring
end GlobalTheory.ZH.ThetaSys
