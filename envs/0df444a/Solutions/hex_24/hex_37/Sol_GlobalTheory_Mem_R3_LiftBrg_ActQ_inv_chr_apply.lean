-- Prove2me | solution 1 for GlobalTheory.Mem.R3.LiftBrg.ActQ.inv_chr_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:14:32.31155+00:00
-- url     : https://prove2.me/submissions/375fc0d7-48b3-4edd-9c5c-e6f2f40785db

import Mathlib
import Definitions.hex_4a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemParLevOfQ
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_b1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReductionConjFrameEqCastReductionAtLevelPrimeStatement
import Definitions.hex_24.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterInvMulDiagEmbeddingEqCharDetStatement
import Definitions.hex_86.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperParahoricCharacterInvEqInvDetBlockStatement
import Definitions.hex_2d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnCharacterComplexEqLevelCharacterStatement
import Definitions.hex_6a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistResidueCharacterComplexEqLevelCharacterStatement
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagLiftTranslationMemTypeLevelCharacter
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ff.hex_33.Thm_GlobalTheory_CharVal_MaxV_inv
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LiftBrg GlobalTheory.Mem.R3.LiftBrg.ActQ
namespace GlobalTheory.Mem.R3.LiftBrg.ActQ
theorem _root_.solution {E K : Type} [Field E] [NumberField E] [Field K] {n : ℕ} {SG : Finset (HeightOneSpectrum (𝓞 E))}
    (Λ : Formalism.L2.Col.LevFam E K n SG) (x : Formalism.L2.Col.GLG E n SG) (h : ∀ w, x w ∈ (Λ w).H) :
    Λ.inv.chr ⟨x, mem_inv_grp Λ x h⟩ = ∏ w, ((Λ w).lam ⟨x w, h w⟩)⁻¹ := by
  exact Formalism.L2.Col.piChar_apply (fun w => (Λ.inv w).H) (fun w => (Λ.inv w).lam) ⟨x, mem_inv_grp Λ x h⟩
end GlobalTheory.Mem.R3.LiftBrg.ActQ
