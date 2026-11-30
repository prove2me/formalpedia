-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagSlope.common_denominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:21:18.939681+00:00
-- url     : https://prove2.me/submissions/72e956be-623e-4e15-a96b-830977da20c5

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_e9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IntegralFlagEmbeddingCriterion
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagSlope
open Matrix InnerProductSpace
namespace GlobalTheory.CompanionTheory.Ar.FlagSlope
theorem _root_.solution {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {m : ℕ} (c : Fin m → K)
    (hc : ∀ j, v.valuation K (c j) ≤ 1) :
    ∃ s : 𝓞 K, v.valuation K (s : K) = 1 ∧ ∃ y : Fin m → 𝓞 K, ∀ j, (y j : K) = (s : K) * c j := by
  classical
  choose n d hnd using fun j =>
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v (c j) (hc j)
  refine ⟨∏ j, (d j : 𝓞 K), ?_, fun j => n j * ∏ l ∈ Finset.univ.erase j, (d l : 𝓞 K), ?_⟩
  · have hmem : (∏ j, (d j : 𝓞 K)) ∈ v.asIdeal.primeCompl :=
      Submonoid.prod_mem _ (fun j _ => (d j).2)
    have := (v.intValuation_eq_one_iff_mem_primeCompl _).mpr hmem
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := K)] at this
    exact this
  · intro j
    have hj := hnd j
    have hsplit : (∏ l, (d l : 𝓞 K)) = (d j : 𝓞 K) * ∏ l ∈ Finset.univ.erase j, (d l : 𝓞 K) :=
      (Finset.mul_prod_erase Finset.univ (fun l => (d l : 𝓞 K)) (Finset.mem_univ j)).symm
    rw [hsplit]
    simp only [map_mul]
    push_cast
    rw [← hj]
    ring
end GlobalTheory.CompanionTheory.Ar.FlagSlope
