-- Prove2me | solution 1 for GlobalTheory.LFun.ResEta.val_mul_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:45:22.155276+00:00
-- url     : https://prove2.me/submissions/86de7173-c43d-4248-8c52-ca28a219bb21

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_e4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousSymmFinite
import Definitions.hex_e1.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLocalNonnormOfNonsquareAdicCompletion
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Theorems.hex_e0.hex_83.Thm_GlobalTheory_LFun_isSplit_iff
import Theorems.hex_be.hex_3b.Thm_GlobalTheory_LFun_exists_conj_basis
import Theorems.hex_01.hex_76.Thm_GlobalTheory_LFun_isUnram_of_isSplit
import Theorems.hex_1d.hex_77.Thm_GlobalTheory_LFun_ResEta_prod_val
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_41.hex_9e.Thm_GlobalTheory_LFun_mem_aboveF
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_61.hex_8b.Thm_GlobalTheory_Mem_Chr_existsUnique_conjPl
import Theorems.hex_ad.hex_2f.Thm_GlobalTheory_Mem_Chr_under_eq_iff_conjPl
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
open Formalism.L2.Host (HChar IsUnitAt IsUnifAt atFin unif unif_spec aboveF upF)
open Neutral.B1 (finiteSingle localIdele)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.QuadSymbol (normGroup)
open GlobalTheory.IdeleNormChar (normSign signToCircle finComp infComp)
variable {v : HeightOneSpectrum (𝓞 F)} {w w' : HeightOneSpectrum (𝓞 E)} {η : (AF F)ˣ →* Circle}
variable {μ : (AF F ⊗[F] E)ˣ →* Circle} {k : ℕ}
namespace GlobalTheory.LFun
namespace ResEta
theorem _root_.solution (h2 : Module.finrank F E = 2) (h : ResEta F E μ k) (hne : w ≠ w')
    (hw : w.under (𝓞 F) = v) (hw' : w'.under (𝓞 F) = v) (hu : UnrAt μ w) (hu' : UnrAt μ w') :
    val μ w * val μ w' = 1 := by
  classical
  have hv : IsSplit (E := E) v := isSplit_iff.2 ⟨w, w', hne, hw, hw'⟩
  obtain ⟨σ, -, -, hσ, -⟩ := exists_conj_basis h2
  have hc := ((GlobalTheory.Mem.Chr.under_eq_iff_conjPl σ h2 hσ w w').1 (hw'.trans hw.symm)).resolve_left hne.symm
  have key : ∀ u : HeightOneSpectrum (𝓞 E), u.under (𝓞 F) = v → u = w ∨ u = w' := fun u hu =>
    ((GlobalTheory.Mem.Chr.under_eq_iff_conjPl σ h2 hσ w u).1 (hu.trans hw.symm)).imp_right fun h1 =>
      (GlobalTheory.Mem.Chr.existsUnique_conjPl _ w).unique h1 hc
  have e : aboveF (L := E) F v = {w, w'} := by
    ext u
    rw [mem_aboveF, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨key u, by rintro (rfl | rfl) <;> assumption⟩
  have := h.prod_val h2 (isUnram_of_isSplit h2 hv) fun u hu => by
    rcases key u hu with rfl | rfl <;> assumption
  rwa [e, Finset.prod_pair hne, etaU, if_pos hv, one_pow] at this
end ResEta
end GlobalTheory.LFun
