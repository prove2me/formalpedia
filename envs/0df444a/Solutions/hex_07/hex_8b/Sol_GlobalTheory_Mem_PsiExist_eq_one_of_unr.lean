-- Prove2me | solution 1 for GlobalTheory.Mem.PsiExist.eq_one_of_unr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:03:01.838748+00:00
-- url     : https://prove2.me/submissions/eefd45ea-8768-4865-982c-9502176d828a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_1f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousInfIdele
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHeckeCharTrivOnRealSubfieldInfinityType
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitsCOfModEqOne
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_8f.hex_50.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsPrimitiveRootTorsionOrder
import Definitions.hex_8d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsResidueCharPow
import Theorems.hex_41.hex_9d.Thm_GlobalTheory_Mem_PsiExist_tendsto_prod_local
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ba.hex_c4.Thm_GlobalTheory_InfTypeLocal_continuous_infIdele
import Theorems.hex_1b.hex_17.Thm_GlobalTheory_InfTypeLocal_denseRange_atInf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PsiExist
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.Mem.PsiExist
theorem _root_.solution (χ : HChar L) (hi : ∀ k, χ.inf k = 1) (hu : ∀ v, χ.UnrAt v) {a : Ideles L} (ha : a ∈ unitIdl L) :
    χ.1 a = 1 := by
  have key : (fun u : ∀ w : InfinitePlace L, (w.Completion)ˣ => χ.1 (∏ w, infIdele L w (u w))) = fun _ => 1 := by
    refine (GlobalTheory.InfTypeLocal.denseRange_atInf L).equalizer ?_ continuous_const ?_
    · exact χ.2.1.comp (continuous_finsetProd _ fun w _ =>
        (GlobalTheory.InfTypeLocal.continuous_infIdele L w).comp (continuous_apply w))
    · funext k
      have h1 : χ.1 (infDiag k) = 1 := hi k
      unfold infDiag at h1
      rw [MonoidHom.finsetProd_apply] at h1
      exact h1
  have h1 := (χ.2.1.tendsto _).comp (tendsto_prod_local a)
  have h2 : ∀ T : Finset (HeightOneSpectrum (𝓞 L)),
      χ.1 ((∏ w, infIdele L w (cInf w a)) * ∏ v ∈ T, localIdele L v (cFin v a)) = 1 := fun T => by
    have h3 : χ.1 (∏ w, infIdele L w (cInf w a)) = 1 := congrFun key fun w => cInf w a
    have h4 : ∀ v, χ.1 (localIdele L v (cFin v a)) = 1 := fun v => hu v (cFin v a) (ha v)
    rw [map_mul, h3, one_mul, map_prod]
    exact Finset.prod_eq_one fun v _ => h4 v
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun T => (h2 T).symm)
end GlobalTheory.Mem.PsiExist
