-- Prove2me | solution 1 for GlobalTheory.TorusSlope.gram_comb_rect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:38:16.712146+00:00
-- url     : https://prove2.me/submissions/9e5d472b-3025-4a02-b22e-320549eb090d

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_d0.hex_46.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_DegStA
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeKernelAddImageStatement
import Definitions.hex_fa.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRankAdditiveExactStatement
import Definitions.hex_96.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeStdSublatticeNonposStatement
import Definitions.hex_2a.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeHalfRankLogOfGramBound
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_2b.hex_42.Thm_GlobalTheory_StdLatDeg_coord_apply
import Theorems.hex_d3.hex_08.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HermFam_ds_form_smul_left
import Theorems.hex_97.hex_59.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HermFam_ds_form_sum_left
import Theorems.hex_65.hex_f6.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HermFam_ds_form_sum_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.StdLatDeg.coord_apply



set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory GlobalTheory.TorusSlope
open scoped Matrix
namespace GlobalTheory.TorusSlope
theorem _root_.solution {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (h : HermFam K V) (σ : K →+* ℂ) {r n : ℕ} (e : Fin r → V) (c : Matrix (Fin r) (Fin n) K) :
    h.gram σ (fun j => ∑ i, c i j • e i) = (c.map σ)ᴴ * h.gram σ e * c.map σ := by
  ext a b
  simp only [HermFam.gram, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, h.ds_form_sum_left, h.ds_form_sum_right, h.ds_form_smul_left, h.smul_right,
    Finset.sum_mul, Complex.star_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end GlobalTheory.TorusSlope
