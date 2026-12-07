-- Prove2me | solution 1 for GlobalTheory.BcUnique.Deform.isInduced_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:31:21.266454+00:00
-- url     : https://prove2.me/submissions/de9f65de-22ce-4311-b286-319cd63e2bb8

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_a4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormLeOpNormBlockDiagonal
import Definitions.hex_34.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeformationToSplit
import Theorems.hex_f0.hex_38.Thm_GlobalTheory_BcUnique_Deform_quotGram_dGram
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot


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
open Set Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open ReciprocityTheory.AnForm.M (crd0 crd1 projectiveLineChartAtZero projectiveLineChartAtInfinity)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.BcUnique GlobalTheory.BcUnique.Deform
variable {M : Type} [TopologicalSpace M] {n r s : ℕ} {A : HolAtlas M n}
namespace GlobalTheory.BcUnique.Deform
theorem _root_.solution {T : HermSeq A r s} (h : IsInduced T) : IsInduced (family T) := fun a y hy => by
  obtain ⟨p₁, p₂⟩ := h a.1 y.1 hy.1
  refine ⟨p₁, ?_⟩
  change _ • T.quot a.1 y.1 = quotGram (dGram _ _ _ (T.quot a.1 y.1))
  rw [p₂, quotGram_dGram]
end GlobalTheory.BcUnique.Deform
