-- Prove2me | Definitions.hex_80.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorIndicatorMemHecke
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorIndicatorMemHecke
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T17:06:59.786169+00:00
-- url     : https://prove2.me/theorems/805ff1b7-5bb5-5545-a4b9-116065f577c0
-- title:
--   Unitary Divisor Indicator Mem Hecke
-- statement:
--   Definitions and structural lemmas for Unitary Divisor Indicator Mem Hecke, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryDivisorIndicatorMemHecke.lean

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_01.hex_9c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FSatakeA
import Definitions.hex_9d.hex_27.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FiniteCosetsInDoset
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep
namespace GlobalTheory.DivIndU
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
noncomputable def diagGL {n : ℕ} (x : Fin n → L) (hx : ∀ i, x i ≠ 0) : GL (Fin n) L :=
  ⟨Matrix.diagonal x, Matrix.diagonal fun i => (x i)⁻¹,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hx i),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hx i)⟩
end GlobalTheory.DivIndU


