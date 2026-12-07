-- Prove2me | solution 1 for GlobalTheory.TanJac.snd_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:25:07.509525+00:00
-- url     : https://prove2.me/submissions/0b54bbc9-a941-49b2-8256-78e862e9db01

import Definitions.hex_20.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKSIffKsRel
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_51.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvRFrMapOfIsReduced
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualNumberEq
import Definitions.hex_7e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDerivativesDivJacobianIndependent
import Theorems.hex_de.hex_be.Thm_GlobalTheory_TanJac_derivation_eq_zero
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_86.hex_e2.Thm_GlobalTheory_HolChart_derivation_eq_zero
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.TangentOrigin
open GlobalTheory.FlagMod GlobalTheory.TopForm
open GlobalTheory.FlagTan (dimFlag psiSet TIx HIx VIx IsTanFrame IsDef IsVert KSIso kap)
open GlobalTheory.AllWt (exOf)
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TanJac
namespace GlobalTheory.TanJac
theorem _root_.solution {F K : Type} [Field F] [NumberField F] [Field K] (χ : F →+* DualNumber K)
    (a : F) : (χ a).snd = 0 := by
  letI : Module F K := ((TrivSqZeroExt.fstHom K K K).toRingHom.comp χ).toModule
  let δ : Derivation ℤ F K := Derivation.mk'
    { toFun := fun x => (χ x).snd
      map_add' := fun x y => by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun n x => by
        rw [map_zsmul, TrivSqZeroExt.snd_smul]
        rfl }
    (fun x y => by
      change (χ (x * y)).snd = (χ x).fst * (χ y).snd + (χ y).fst * (χ x).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, mul_comm (χ x).snd])
  exact derivation_eq_zero δ a
end GlobalTheory.TanJac
