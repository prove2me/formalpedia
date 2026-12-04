-- Prove2me | Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:03:33.166931+00:00
-- url     : https://prove2.me/theorems/81c7d8f0-2d2e-5d76-8377-c0278c388e5d
-- title:
--   Integral Eq Vol Mul Sum
-- statement:
--   Definitions and structural lemmas for Integral Eq Vol Mul Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralEqVolMulSum.lean

import Mathlib
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GamOrdNeZero
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_bb.hex_21.Thm_GlobalTheory_FunObj_finG_injective
import Theorems.hex_95.hex_01.Thm_GlobalTheory_FunObj_gfcToGf_surjective
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ClassRegroup
end GlobalTheory.ClassRegroup
namespace GlobalTheory.ClassRegroup
open GlobalTheory.FunObj
variable {D : D7}
theorem gfcToGf_injective (V : HSp D) : Function.Injective (gfcToGf V) := by
  intro a b e
  apply finG_injective V
  have h : finHom V a.1 = finHom V b.1 := congrArg Subtype.val e
  show Formalism.UG.bc (Lev.swapAE D) (finHom V a.1) = Formalism.UG.bc (Lev.swapAE D) (finHom V b.1)
  rw [h]
noncomputable def finEquiv (V : HSp D) : GfC V ≃* Bridge.Gf V :=
  MulEquiv.ofBijective (gfcToGf V) ⟨gfcToGf_injective V, gfcToGf_surjective V⟩
noncomputable def finPt (V : HSp D) : GA D V →* GfC V := (finEquiv V).symm.toMonoidHom.comp (finHom V).rangeRestrict
end GlobalTheory.ClassRegroup
namespace GlobalTheory.ClassRegroup
open GlobalTheory.FunObj
variable {D : D7}
end GlobalTheory.ClassRegroup
namespace GlobalTheory.ClassRegroup
end GlobalTheory.ClassRegroup
namespace GlobalTheory.ClassRegroup
open GlobalTheory.FunObj
variable {D : D7}
def IsInvAt {ι : Type} [DecidableEq ι] (V : ι → HSp D) (K : ∀ v, Subgroup (GL (Fin (V v).rank) (Lev.EAf D)))
    (f : (∀ v, GfC (V v)) → ℂ) : Prop :=
  ∀ v (x : ∀ v, GfC (V v)), (∀ γ ∈ ratFin (V v), ∀ z, f (Function.update x v (γ * z)) = f (Function.update x v z)) ∧
    ∀ k ∈ (K v).comap (finG (V v)), ∀ z, f (Function.update x v (z * k)) = f (Function.update x v z)
example {ι : Type} [DecidableEq ι] (V : ι → HSp D) (K : ∀ v, Subgroup (GL (Fin (V v).rank) (Lev.EAf D))) :
    IsInvAt V K fun _ => 1 := fun _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
end GlobalTheory.ClassRegroup
namespace GlobalTheory.ClassRegroup
variable {D : D7}
end GlobalTheory.ClassRegroup


