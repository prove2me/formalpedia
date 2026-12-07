-- Prove2me | solution 1 for GlobalTheory.ParRayMax.rayField_isRay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:42:24.308683+00:00
-- url     : https://prove2.me/submissions/5f91b7d4-b1a2-4af1-b582-1cfa0080c783

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_df.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOfFinOrderFbar
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
import Definitions.hex_39.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldSplitsInOfIsRayPrimeStatement
import Definitions.hex_ef.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSpanEqOneModOfSplitsInRayClassFieldStatement
import Definitions.hex_63.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulGaloisConjEqPrimeImagQuadraticStatement
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitsCompletelyOverIntermediateOfSplitsOverRatStatement
import Definitions.hex_32.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldHostConductorIsRayClassField
import Theorems.hex_f1.hex_70.Thm_GlobalTheory_ParRayMax_exists_embedded
import Theorems.hex_c9.hex_bf.Thm_GlobalTheory_ParRayMax_le_of_rayAdm
import Theorems.hex_d5.hex_08.Thm_Formalism_L2_NT_le_rayField
import Theorems.hex_ea.hex_7c.Thm_GlobalTheory_Mem_RaySplit_comm_of_ray
import Theorems.hex_6f.hex_07.Thm_GlobalTheory_Mem_RaySplit_isGalois_of_ray
import Theorems.hex_11.hex_32.Thm_GlobalTheory_Mem_RaySplit_unr_of_ray
import Theorems.hex_52.hex_c5.Thm_GlobalTheory_ParRay_nfOf
import Theorems.hex_09.hex_76.Thm_GlobalTheory_T_rayClassField_splitsIn_of_isRayPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.ParRayMax
namespace GlobalTheory.ParRayMax
theorem _root_.solution : GlobalTheory.Published.RayClassFieldSt → ∀ (D : D7) (jE : D.host.E →+* Qb),
    ∃ (h : KQbar D jE ≤ MrayC D jE) (hf : FiniteDimensional ℚ (MrayC D jE)),
      letI := GlobalTheory.ParRay.algK D jE h
      haveI := GlobalTheory.ParRay.nfOf hf
      IsGalois D.host.K (MrayC D jE) ∧ (∀ σ τ : MrayC D jE ≃ₐ[D.host.K] MrayC D jE, σ * τ = τ * σ) ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr (MrayC D jE) → p ∣ D.host.QS * D.host.q * D.host.d) ∧
      ∀ p, IsRayPrime (KQbar D jE) (D.host.QS * D.host.q * D.host.d) p → SplitsIn (MrayC D jE) p := by
  intro hray D jE
  obtain ⟨M, h, hf, hM⟩ := exists_embedded hray D jE
  have hsplit := GlobalTheory.T.rayClassField_splitsIn_of_isRayPrime D jE M h hf hM
  have heq : MrayC D jE = M :=
    le_antisymm (iSup₂_le fun L hL => le_of_rayAdm D jE M h hf hM L hL) (le_rayField ⟨h, hf, hsplit⟩)
  generalize MrayC D jE = X at heq ⊢
  subst heq
  refine ⟨h, hf, ?_⟩
  letI := GlobalTheory.ParRay.algK D jE h
  haveI := GlobalTheory.ParRay.nfOf hf
  exact ⟨GlobalTheory.Mem.RaySplit.isGalois_of_ray hM, GlobalTheory.Mem.RaySplit.comm_of_ray hM, GlobalTheory.Mem.RaySplit.unr_of_ray hM, hsplit⟩
end GlobalTheory.ParRayMax
