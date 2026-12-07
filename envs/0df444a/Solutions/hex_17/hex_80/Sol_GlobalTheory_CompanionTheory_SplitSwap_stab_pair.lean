-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitSwap.stab_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:15:27.500631+00:00
-- url     : https://prove2.me/submissions/08166719-3cab-47ca-b551-870b5025a42b

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_94.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralEqSumSmallerLevelStatement
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PLocPrjGOfNotMem
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_76.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSupportFacts
import Definitions.hex_1e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeIntegralFiniteSumStatement
import Definitions.hex_ea.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosetsStatement
import Definitions.hex_45.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactPartDiagonalMapStatement
import Definitions.hex_13.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactConjugacyTransversalStatement
import Definitions.hex_a8.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeConvolutionSupportStatement
import Definitions.hex_74.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexNeZeroOfOpenLeStatement
import Definitions.hex_86.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistedCentralizerDiagonalStatement
import Definitions.hex_bd.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedOrbitalSwapConvolution
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitSwap
open scoped Pointwise
variable {H : Type} [Group H]
local notation "dg" => (MonoidHom.prod (MonoidHom.id H) (MonoidHom.id H))
local notation "sw" => (MulEquiv.toMonoidHom (MulEquiv.prodComm : H × H ≃* H × H))
namespace GlobalTheory.CompanionTheory.SplitSwap
theorem _root_.solution (Z C K L : Subgroup H)
    (hK : ∀ x : H, Z ⊓ K.map (MulAut.conj x).toMonoidHom ≤ C)
    (hL : ∀ x : H, (Z ⊓ L.map (MulAut.conj x).toMonoidHom).relIndex C ≠ 0) (x : H × H) :
    Z.map dg ⊓ (K.prod K).map (MulAut.conj x).toMonoidHom ≤ C.map dg ∧
      (Z.map dg ⊓ (L.prod L).map (MulAut.conj x).toMonoidHom).relIndex (C.map dg) ≠ 0 := by
  have hinj : Function.Injective dg := fun a b h => congrArg Prod.fst h
  constructor
  · rintro _ ⟨⟨t, ht, rfl⟩, ⟨⟨k₁, k₂⟩, ⟨hk₁, -⟩, he⟩⟩
    refine ⟨t, hK x.1 ⟨ht, k₁, hk₁, congrArg Prod.fst he⟩, rfl⟩
  · have h0 := Subgroup.relIndex_inf_ne_zero (hL x.1) (hL x.2)
    rw [← Subgroup.relIndex_map_map_of_injective _ _ hinj] at h0
    refine ne_zero_of_dvd_ne_zero h0 (Subgroup.relIndex_dvd_of_le_left _ ?_)
    rintro _ ⟨t, ⟨⟨ht, l₁, hl₁, e₁⟩, ⟨-, l₂, hl₂, e₂⟩⟩, rfl⟩
    refine ⟨⟨t, ht, rfl⟩, (l₁, l₂), ⟨hl₁, hl₂⟩, Prod.ext e₁ e₂⟩
end GlobalTheory.CompanionTheory.SplitSwap
