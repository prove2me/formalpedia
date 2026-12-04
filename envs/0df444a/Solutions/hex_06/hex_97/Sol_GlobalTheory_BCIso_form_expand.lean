-- Prove2me | solution 1 for GlobalTheory.BCIso.form_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:00:53.558939+00:00
-- url     : https://prove2.me/submissions/6052f792-fc6b-432a-9eaa-c505d1bcc327

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequalityStatement
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_59.hex_09.Def_ReciprocityTheory_GeometryOfNumbers_MatrixArithmetic_WeakMatSt
import Definitions.hex_ec.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeIsometricEmbedding
import Theorems.hex_c4.hex_2b.Thm_GlobalTheory_BCIso_form_sum_right
import Theorems.hex_e0.hex_49.Thm_GlobalTheory_BCIso_form_sum_left
import Theorems.hex_3e.hex_51.Thm_GlobalTheory_BCIso_form_smul_left
import Theorems.hex_c0.hex_d4.Thm_GlobalTheory_CM_LieMetric_form_sum_right
import Theorems.hex_43.hex_0b.Thm_GlobalTheory_LatExt_form_sum_right
import Theorems.hex_52.hex_e1.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HermFam_form_smul_left
import Theorems.hex_28.hex_0b.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HermFam_form_sum_left
import Theorems.hex_c0.hex_59.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HermFam_form_sum_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory GlobalTheory.BCIso
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] (h : HermFam K V)
namespace GlobalTheory.BCIso
theorem _root_.solution (σ : K →+* ℂ) {ι κ : Type*} (s : Finset ι) (t : Finset κ) (c : ι → K) (u : ι → V)
    (d : κ → K) (w : κ → V) :
    h.form σ (∑ i ∈ s, c i • u i) (∑ j ∈ t, d j • w j) =
      ∑ i ∈ s, ∑ j ∈ t, starRingEnd ℂ (σ (c i)) * σ (d j) * h.form σ (u i) (w j) := by
  rw [form_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [form_smul_left, form_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.smul_right]; ring
end GlobalTheory.BCIso
