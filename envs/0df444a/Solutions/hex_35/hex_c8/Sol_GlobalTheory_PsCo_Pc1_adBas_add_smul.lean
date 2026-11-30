-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc1.adBas_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:32:01.328385+00:00
-- url     : https://prove2.me/submissions/a291b586-7a4a-48c5-9e23-70dd192443b0

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_c5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugationDerivCutoffPolynomialMemUnitarySpan
import Theorems.hex_c7.hex_68.Thm_GlobalTheory_PsCo_Pc1_dZ_add_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc1
namespace GlobalTheory.PsCo.Pc1
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (A B : Mat n) (c : ℂ) (H : ℝ → ℝ)
    (P : GlobalTheory.PsCo.Pc1.Poly n) :
    adBas ε (A + c • B) H P = adBas ε A H P + c • adBas ε B H P := by
  funext g
  have hC : ev g (C c) = c := by simp [ev]
  simp only [adBas, bas, dZ_add_smul, Derivation.add_apply, Derivation.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, map_add, map_mul, hC]
  ring
end GlobalTheory.PsCo.Pc1
