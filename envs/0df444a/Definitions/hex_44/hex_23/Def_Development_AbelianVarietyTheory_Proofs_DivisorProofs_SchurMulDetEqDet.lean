-- Prove2me | Definitions.hex_44.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurMulDetEqDet
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurMulDetEqDet
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:30:57.343266+00:00
-- url     : https://prove2.me/theorems/44238a3b-c29e-583a-abbd-7d9a52c9a993
-- title:
--   Schur Mul Det Eq Det
-- statement:
--   Definitions and structural lemmas for Schur Mul Det Eq Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchurMulDetEqDet.lean

import Mathlib
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_9f.hex_7b.Def_Formalism_ArtinHasse_ArtinHasseProofs_SymmSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace GlobalTheory.JSW.Bialt
def ec (n : ℕ) (i : Fin n) (r : ℕ) : MvPolynomial (Fin n) ℤ :=
  PowerSeries.coeff r (∏ k ∈ univ.erase i,
    (1 - PowerSeries.C (MvPolynomial.X k : MvPolynomial (Fin n) ℤ) * PowerSeries.X))
end GlobalTheory.JSW.Bialt
namespace GlobalTheory.JSW
end GlobalTheory.JSW


