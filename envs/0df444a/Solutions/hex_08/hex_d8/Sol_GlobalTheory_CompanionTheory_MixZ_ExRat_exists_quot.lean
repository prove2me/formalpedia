-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.ExRat.exists_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:35.608231+00:00
-- url     : https://prove2.me/submissions/0d2192e9-65c0-4990-8986-d341ef23083e

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_18.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedFormNonzeroOnGenericPoint
import Definitions.hex_44.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepMetricSmooth
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_0b.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianO1PullbackFubiniStudyMetric
import Definitions.hex_4f.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithModel
import Definitions.hex_c0.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleRationalExists
import Theorems.hex_49.hex_2f.Thm_GlobalTheory_CompanionTheory_MixZ_ExRat_dehomog_surjective
import Theorems.hex_1f.hex_94.Thm_GlobalTheory_CompanionTheory_MPDict_SmoothRep_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_cb.hex_99.Thm_GlobalTheory_cohOn_app_surjective
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog HermLine)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn)
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.ExRat
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
variable {X : Scheme.{0}} [IsIntegral X] (i : X ⟶ MP ℤ m n)
variable [IsClosedImmersion i]
namespace GlobalTheory.CompanionTheory.MixZ.ExRat
theorem _root_.solution (c : ∀ k, Bk n k) (hc : genericPoint X ∈ i ⁻¹ᵁ mchart c) (e : X.functionField) :
    ∃ F G : Pol n, fnAt i c hc G ≠ 0 ∧ e * fnAt i c hc G = fnAt i c hc F := by
  have hA : IsAffineOpen (i ⁻¹ᵁ mchart c) := (SmoothRep.gen m n c).1.preimage i
  haveI : Nonempty (i ⁻¹ᵁ mchart c : X.Opens) := ⟨⟨_, hc⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X _ hA
  obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, i ⁻¹ᵁ mchart c)) e
  obtain ⟨a', rfl⟩ := i.app_surjective _ (SmoothRep.gen m n c).1 a
  obtain ⟨d', rfl⟩ := i.app_surjective _ (SmoothRep.gen m n c).1 d
  obtain ⟨F, rfl⟩ := dehomog_surjective c a'
  obtain ⟨G, rfl⟩ := dehomog_surjective c d'
  have hd0 : algebraMap Γ(X, i ⁻¹ᵁ mchart c) X.functionField ((i.app _).hom (dehomog c G)) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  refine ⟨F, G, hd0, ?_⟩
  exact div_mul_cancel₀ _ hd0
end GlobalTheory.CompanionTheory.MixZ.ExRat
