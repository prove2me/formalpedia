-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Lines.ext_span_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:00:37.348136+00:00
-- url     : https://prove2.me/submissions/f22439ca-9e48-4efd-a17c-ecc80bc7f2f2

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_ef.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PLineDegreeBundle
import Definitions.hex_1a.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_BaseChangeIndex
import Definitions.hex_9f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMat
import Definitions.hex_7b.hex_31.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtensionStatement
import Definitions.hex_88.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealLineLatticeIndexStatement
import Definitions.hex_1f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMatrixPosDefConjugateStatement
import Definitions.hex_0d.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LinearIndependentCoordinatesDenominatorStatement
import Definitions.hex_82.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_HermitianLatticeDegreeEqBundleDegreeStatement
import Definitions.hex_71.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SpanBaseChangeCoordinatesStatement
import Definitions.hex_e0.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ShortVectorOfSubmodule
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Lines
noncomputable section
open scoped ComplexOrder nonZeroDivisors
open Matrix
namespace GlobalTheory.CompanionTheory.Ar.Lines
theorem _root_.solution {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'] {n : ℕ}
    (M : Submodule (𝓞 K) (Fin n → K)) (hM : M.FG) :
    (Submodule.span (𝓞 K') ((extVec (K' := K') : (Fin n → K) → (Fin n → K')) '' M)).FG := by
  classical
  obtain ⟨S, hS⟩ := hM
  refine ⟨S.image (extVec (K' := K')), le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ hx
    simp only [Finset.coe_image] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Submodule.subset_span ⟨w, hS ▸ Submodule.subset_span hw, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe] at hw
    rw [← hS] at hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (by simpa using ⟨x, hx, rfl⟩)
    | zero =>
      have : extVec (K' := K') (0 : Fin n → K) = 0 := by funext j; simp [extVec]
      rw [this]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      have : extVec (K' := K') (x + y) = extVec x + extVec y := by funext j; simp [extVec]
      rw [SetLike.mem_coe] at *
      rw [this]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have : extVec (K' := K') (a • x) = (algebraMap (𝓞 K) (𝓞 K') a) • extVec x := by
        funext j
        simp only [extVec, Pi.smul_apply, Algebra.smul_def, map_mul]
        rfl
      rw [SetLike.mem_coe] at *
      rw [this]; exact Submodule.smul_mem _ _ hx
end GlobalTheory.CompanionTheory.Ar.Lines
