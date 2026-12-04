-- Prove2me | solution 1 for GlobalTheory.HatNF.SpanMul.one_letter_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:36:26.581488+00:00
-- url     : https://prove2.me/submissions/5d284113-c83a-42a7-8006-0f6bdeb73977

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_4e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLetterMulBoundedFactorMemNormalFormSpanStatement
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactorsStatement
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormProductSpanLeftMulClosed
import Theorems.hex_9b.hex_89.Thm_GlobalTheory_HatNF_SpanMul_map_mem
import Theorems.hex_a0.hex_a4.Thm_GlobalTheory_HatNF_SpanMul_bdd_mul
import Theorems.hex_b6.hex_7c.Thm_GlobalTheory_HatNF_SpanMul_di_pow_mul
import Theorems.hex_56.hex_2f.Thm_GlobalTheory_HatNF_SpanMul_gi_pow_mul
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.SpanMul
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
namespace GlobalTheory.HatNF.SpanMul
theorem _root_.solution (d : Q.NFData P A) (hD : ∀ b ∈ bmon d, Commute b d.L.Di)
    (hG : ∀ b ∈ bmon d, Commute b (TL.gI d.L)) (hDG : Commute d.L.Di (TL.gI d.L)) (T T' : Set A)
    (i₀ j₀ n i j : ℕ) (u : A) (hu : ∀ X ∈ T', X * u ∈ nfSpan d T i₀ j₀ n) :
    ∀ x ∈ nfSpan d T' i j 1, x * u ∈ nfSpan d T (i₀ + i) (j₀ + j) n := by
  refine map_mem d T' i j 1 (LinearMap.mulRight ℂ u) _ ?_
  intro b hb H hl hT
  obtain ⟨X, rfl⟩ := List.length_eq_one_iff.1 hl
  have := bdd_mul d T _ _ n hb _ (di_pow_mul d hD T _ _ n i _
    (gi_pow_mul d hG hDG T _ _ n j _ (hu X (hT X (by simp)))))
  simpa only [LinearMap.mulRight_apply, mul_assoc, List.prod_cons, List.prod_nil, mul_one] using this
end GlobalTheory.HatNF.SpanMul
