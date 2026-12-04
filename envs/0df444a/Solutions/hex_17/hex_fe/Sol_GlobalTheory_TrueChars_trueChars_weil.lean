-- Prove2me | solution 1 for GlobalTheory.TrueChars.trueChars_weil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:28.234712+00:00
-- url     : https://prove2.me/submissions/ec5eeec4-4b4d-4ca8-bc6d-96157a2f6159

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValues
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
import Theorems.hex_16.hex_c8.Thm_GlobalTheory_TrueChars_psiK_spec
import Theorems.hex_9d.hex_0c.Thm_GlobalTheory_TrueChars_local_additive_char_apply
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open Formalism.L2.Host (HChar atFin IsUnitAt)
noncomputable section
open GlobalTheory GlobalTheory.TrueChars
variable {X : Fields} {Pr : Primes X}
variable (hPr : Pr.Ok) {m : ℕ} (σ₀ : X.K →+* ℂ)
  (hr : ∀ (i : Fin 2) (z : ℂ), z ^ (Pr.g i * (Pr.g i - 1)) = 1 → ∃ y, σ₀ y = z)
  (om : ∀ i : Fin 2, (ZMod (Pr.g i))ˣ →* ℂˣ) (mu : Fin m → HChar X.E) (eta : HChar X.E) (xi0 : X.E)
namespace GlobalTheory.TrueChars
theorem _root_.solution : (trueChars hPr σ₀ hr om mu eta xi0).WeilTied σ₀ xi0 := by
  intro w c b h
  have hi := idx_mem w
  rw [local_additive_char_apply hPr σ₀ hr om mu eta xi0 w hi, h, map_intCast, psiK_spec]
  unfold qOf
  rw [hPr.vG_norm _ w.1 hi]
end GlobalTheory.TrueChars
