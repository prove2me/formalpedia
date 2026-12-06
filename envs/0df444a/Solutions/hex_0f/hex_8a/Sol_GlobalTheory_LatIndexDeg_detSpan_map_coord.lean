-- Prove2me | solution 1 for GlobalTheory.LatIndexDeg.detSpan_map_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:56:59.211594+00:00
-- url     : https://prove2.me/submissions/e5129ec2-5741-4766-9b99-59be0010e160

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_e4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetIdealSelfDualLatticeAndInterStandard
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_42.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGramOneZero
import Definitions.hex_00.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDegreeEqSublatticeDegreeAddLogIndex
import Theorems.hex_51.hex_9e.Thm_GlobalTheory_LatIndexDeg_coordMap_apply
import Theorems.hex_5b.hex_cc.Thm_GlobalTheory_LatIndexDeg_lineMap_apply
import Theorems.hex_5c.hex_70.Thm_GlobalTheory_BetaEx_mem_detSet
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_2a.hex_e9.Thm_P2M_GlobalTheory_FlatCM_Model__Multi_comb_6659b62b40a5
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatIndexDeg
open NumberField IsDedekindDomain ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.FlatCM
open scoped nonZeroDivisors
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {m : ℕ}
namespace GlobalTheory.LatIndexDeg
theorem _root_.solution (v : Fin m → V) (M' : Submodule (𝓞 K) (Fin m → K)) :
    detSpan K m (M'.map (coordMap K v)) =
      (GlobalTheory.BetaEx.detSpan M').map (lineMap K (exteriorPower.ιMulti K m v)) := by
  unfold detSpan GlobalTheory.BetaEx.detSpan
  rw [Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    choose x hx hxy using fun i => Submodule.mem_map.1 (hy i)
    refine ⟨(Matrix.of x).det, (GlobalTheory.BetaEx.mem_detSet M' _).2 ⟨Matrix.of x, hx, rfl⟩, ?_⟩
    have e : y = fun i => ∑ j, (Matrix.of x) i j • v j := funext fun i => by
      rw [← hxy i, coordMap_apply]; rfl
    rw [lineMap_apply, e, GlobalTheory.FlatCM.Model.ιMulti_comb]
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (GlobalTheory.BetaEx.mem_detSet M' d).1 hd
    refine ⟨fun i => coordMap K v (x i), fun i => Submodule.mem_map_of_mem (hx i), ?_⟩
    have e : (fun i => coordMap K v (x i)) = fun i => ∑ j, x i j • v j := funext fun i => by
      rw [coordMap_apply]
    rw [lineMap_apply, e, GlobalTheory.FlatCM.Model.ιMulti_comb]
end GlobalTheory.LatIndexDeg
