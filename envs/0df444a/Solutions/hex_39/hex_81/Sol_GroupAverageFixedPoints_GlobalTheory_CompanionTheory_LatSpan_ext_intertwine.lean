-- Prove2me | solution 1 for GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan.ext_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:56:39.511319+00:00
-- url     : https://prove2.me/submissions/f41632c6-210e-41b9-a1e3-102c151fa238

import Mathlib
import Definitions.hex_66.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTB
import Definitions.hex_c9.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealPins
import Definitions.hex_b9.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealRec
import Definitions.hex_d3.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NMjT
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_ab.hex_d9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SemilinearExtensionBases
import Definitions.hex_fe.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FractionalBaseInclusion
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisTensor
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FractionFieldEmbeddingCompat
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_6a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsFurther
import Definitions.hex_f1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeFamilyAdoptionSecond
import Theorems.hex_f9.hex_53.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_tmul_smul_frac
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroupAverageFixedPoints
noncomputable section
open scoped TensorProduct
open Module NumberField
open GroupAverageFixedPoints.GlobalTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan
open GlobalTheory.IndefiniteRowSideFullHecke.SemilinearExtensionBases
variable {Ks LL WL : Type} [Field Ks] [Field LL] [Algebra Ks LL]
  [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL]
  {WK : Submodule Ks WL}
  {O K K'' : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K] [Algebra Ks K]
  [Field K''] [Algebra O K''] [Algebra K K''] [IsScalarTower O K K'']
  {Fm : Type} [AddCommGroup Fm] [Module K Fm] [Module O Fm] [IsScalarTower O K Fm]
namespace GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan
theorem _root_.solution (hF : IsForm LL WK) {emb : LL →+* K''} (eF : Fm ≃ₗ[K] K ⊗[Ks] WK)
    (e : WL →ₛₗ[emb] K'' ⊗[O] Fm) (he : IsExt O emb eF e)
    (rK : Module.End Ks WK) (rL : Module.End LL WL) (hr : ∀ f : WK, rL (f : WL) = (rK f : WK))
    (cL : LL) (cK : K) (hc : emb cL = algebraMap K K'' cK) (aF : Module.End K Fm)
    (ha : ∀ y, eF (aF y) = cK • LinearMap.baseChange K rK (eF y)) (x : WL) :
    e (cL • rL x) = ext O K'' aF (e x) := by
  obtain ⟨n, b, hbK, -, -, -, hsp⟩ := hF
  have hx : x ∈ Submodule.span LL (Set.range b) := hsp ▸ Submodule.mem_top
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun LL).1 hx
  let f : Fin n → WK := fun k => ⟨b k, hbK k⟩
  have e1 := he (Fin n) a f
  have e2 := he (Fin n) (fun k => cL * a k) (fun k => rK (f k))
  have e3 : cL • rL (∑ k, a k • b k) = ∑ k, (cL * a k) • ((rK (f k) : WK) : WL) := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, ← hr (f k), mul_smul]
  have e4 : ∑ k, a k • b k = ∑ k, a k • ((f k : WK) : WL) := rfl
  rw [e3, e2, e4, e1, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ext_tmul]
  have e5 : aF (eF.symm ((1 : K) ⊗ₜ[Ks] f k)) = cK • eF.symm ((1 : K) ⊗ₜ[Ks] rK (f k)) := by
    apply eF.injective
    rw [ha, LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply, LinearMap.baseChange_tmul]
  rw [e5, tmul_smul_frac, map_mul, hc]
end GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan
