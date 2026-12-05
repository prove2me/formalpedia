-- Prove2me | Definitions.hex_23.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialProductCoeffsCentral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialProductCoeffsCentral
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T22:48:59.103704+00:00
-- url     : https://prove2.me/theorems/237618c9-386d-59ca-9adb-e97cd68d095d
-- title:
--   Polynomial Product Coeffs Central
-- statement:
--   Definitions and structural lemmas for Polynomial Product Coeffs Central, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialProductCoeffsCentral.lean

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_d5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMemSubmoduleOfComplexPolyValuesMem
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
noncomputable section
namespace GlobalTheory.IntModFac
open Polynomial
def sumPoly {S : Type} [Semiring S] (n : ℕ) (f : ℕ → S) : S[X] :=
  ∑ k ∈ Finset.range (n + 1), C (f k) * X ^ k
end GlobalTheory.IntModFac
namespace GlobalTheory
open Polynomial GlobalTheory.IntModFac
end GlobalTheory


