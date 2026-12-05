-- Prove2me | solution 1 for GlobalTheory.SemiTwist.cocR_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:40:22.800438+00:00
-- url     : https://prove2.me/submissions/4d82da9d-a040-4bff-9928-2f99128792ab

import Mathlib
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_00.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThCLeftStab
import Definitions.hex_5c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CocRZeroLeft
import Theorems.hex_b5.hex_06.Thm_GlobalTheory_SemiTwist_hv_embH_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.SemiTwist
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ι : Type} [Fintype ι] {a b : ℕ}
  (emb : ι → E →+* ℂ) (δ : ℂ) (d : ℕ) (sc : ℝ)
theorem solution (hconj : ∀ τ x, emb τ (star x) = starRingEnd ℂ (emb τ x)) (r : E) (x y : Formalism.L2.Col.HomE E a b) :
    cocR (ι := ι) emb δ d sc (r • x) y = cocR emb δ d sc x (star r • y) := by
  simp only [cocR, Formalism.L2.Th1.H.altE, hv_embH_smul emb δ sc hconj]
