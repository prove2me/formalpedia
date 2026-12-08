-- Prove2me | solution 1 for GlobalTheory.MixedVec.hasOpB_of_isSymp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:39:19.218929+00:00
-- url     : https://prove2.me/submissions/29c2baf6-7618-4db6-9711-8540dd70ffcd

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordsGoodModel
import Definitions.hex_7b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylElementOperatorBijectiveStatement
import Definitions.hex_d8.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDarbouxCoordinatesCompare
import Definitions.hex_ee.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGroupGeneratedByElementary
import Definitions.hex_75.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterAlmostUnramified
import Definitions.hex_82.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneDarbouxCoordinatesExist
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_f2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorProductSchwartzAdelic
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_6a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzThetaDistributionSumNeZero
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_ac.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzConjMem
import Definitions.hex_f8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneCompatible
import Theorems.hex_43.hex_52.Thm_GlobalTheory_PsiStdCond_psi_std_conductor
import Theorems.hex_34.hex_99.Thm_GlobalTheory_SympChangeBij_hasOpB_levi
import Theorems.hex_21.hex_65.Thm_GlobalTheory_SympChangeBij_hasOpB_of_mem_closure
import Theorems.hex_64.hex_04.Thm_GlobalTheory_SympChangeBij_hasOpB_unipM
import Theorems.hex_b8.hex_7b.Thm_GlobalTheory_SympChangeGen_mem_closure_gens
import Theorems.hex_8d.hex_88.Thm_GlobalTheory_T_weyl_element_operator_bijective
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixedVec
open GlobalTheory.SympChange GlobalTheory.SympChangeBij GlobalTheory.DblEval GlobalTheory.ThK.Adapt GlobalTheory.ThK.PlaneEv
variable {F : Type} [Field F] [NumberField F] {κ κ₀ κ₁ : Type} [Fintype κ] [Fintype κ₁]
namespace GlobalTheory.MixedVec
theorem _root_.solution [DecidableEq κ] (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) (G : Matrix (κ ⊕ κ) (κ ⊕ κ) F)
    (hG : IsSymp G) : HasOpB ψ G := by
  obtain ⟨hunr, hnt⟩ := GlobalTheory.PsiStdCond.psi_std_conductor F ψ hψ
  refine hasOpB_of_mem_closure ?_ G (GlobalTheory.SympChangeGen.mem_closure_gens F _ G hG)
  rintro G ((⟨A, hA, rfl⟩ | ⟨S, hS, rfl⟩) | hG)
  · exact hasOpB_levi F ψ hψ hunr hnt _ A hA
  · exact hasOpB_unipM F ψ hψ hunr hnt _ S hS
  · rw [Set.mem_singleton_iff.mp hG]; exact GlobalTheory.T.weyl_element_operator_bijective F ψ hψ hunr hnt _
end GlobalTheory.MixedVec
