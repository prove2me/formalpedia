-- Prove2me | solution 1 for Formalism.L2.Col.per_jMC_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:41:43.83556+00:00
-- url     : https://prove2.me/submissions/2fd0d8d3-ce49-4f15-b457-ed6133a450cd

import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_b3.hex_4e.Def_Formalism_LocalToGlobal_Columns_RecordInst
import Definitions.hex_ca.hex_6d.Def_Formalism_LocalToGlobal_Columns_TiedPer
import Theorems.hex_19.hex_a3.Thm_Formalism_L2_Col_GSD_Dua_jOf_onto
import Theorems.hex_62.hex_a2.Thm_Formalism_L2_Col_ptEv_gram_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) {SG' : Finset (HeightOneSpectrum (𝓞 X.E))}
  (ΛM : LevFam X.E X.K (R.N R.m - 1) SG')
variable (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (hM : (rowGSD W ΛM).Ok)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (F : (ptGSD W ΛM).Cl → (ptEv W ΛM σ₀ hσ).Y → ℂ) (hF : F ∈ (ptEv W ΛM σ₀ hσ).Fi) :
    ∃ z, jMCL W ΛM σ₀ hσ hM z = F :=
  (perDua W ΛM).jOf_onto (ptEv W ΛM σ₀ hσ) (ptOk W ΛM hX) (ptEv_gram_unit W ΛM σ₀ hσ) ((rowGSD W ΛM).hB hM) F hF
end Formalism.L2.Col
