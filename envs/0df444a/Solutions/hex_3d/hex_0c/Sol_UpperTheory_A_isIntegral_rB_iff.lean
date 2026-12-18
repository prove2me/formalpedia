-- Prove2me | solution 1 for UpperTheory.A.isIntegral_rB_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T01:57:33.371687+00:00
-- url     : https://prove2.me/submissions/b2b28ccd-02c4-4f50-9a33-7cc20269b8cc

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_32.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteEtaleFunctionFieldIntegralClosureDifferentStatement
import Definitions.hex_2e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothSectionsInFunctionField
import Definitions.hex_50.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsSeparatedOfProj
import Definitions.hex_2f.hex_12.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsIntegralRBIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR GlobalTheory.PD KaehlerDifferential GlobalTheory.W1
set_option autoImplicit false
open UpperTheory UpperTheory.A
variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K] [Algebra k L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower k F K] [IsScalarTower k F L] [IsScalarTower k K L]
  [IsScalarTower F K L] {d : ℕ} (x : Fin (d + 1) → F) (I : Finset (Fin (d + 1)))
namespace UpperTheory.A
theorem _root_.solution (y : L) :
    IsIntegral (rA k x I) y ↔ IsIntegral (rB k K x I) y := by
  let j : rA k x I →+* rB k K x I :=
    { toFun := fun a => ⟨algebraMap F K a, (integralClosure (rA k x I) K).algebraMap_mem a⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  letI : Algebra (rA k x I) (rB k K x I) := j.toAlgebra
  haveI : IsScalarTower (rA k x I) (rB k K x I) L := .of_algebraMap_eq fun a => by
    change algebraMap F L a = algebraMap K L (algebraMap F K a)
    exact IsScalarTower.algebraMap_apply F K L _
  haveI : Algebra.IsIntegral (rA k x I) (rB k K x I) := ⟨fun b => by
    have hb : IsIntegral (rA k x I) (b : K) := b.2
    haveI : IsScalarTower (rA k x I) (rB k K x I) K := .of_algebraMap_eq fun a => rfl
    exact (isIntegral_algebraMap_iff (A := rB k K x I) (B := K) Subtype.val_injective).1 hb⟩
  exact ⟨fun h => h.tower_top, fun h => isIntegral_trans y h⟩
end UpperTheory.A
