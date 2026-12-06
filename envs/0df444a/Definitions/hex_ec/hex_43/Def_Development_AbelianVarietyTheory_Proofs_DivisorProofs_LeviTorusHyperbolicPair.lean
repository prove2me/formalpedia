-- Prove2me | Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusHyperbolicPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusHyperbolicPair
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T22:59:49.882995+00:00
-- url     : https://prove2.me/theorems/ec431e34-00b3-5b4c-9fdc-4d77b49338c0
-- title:
--   Levi Torus Hyperbolic Pair
-- statement:
--   Definitions and structural lemmas for Levi Torus Hyperbolic Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviTorusHyperbolicPair.lean

import Mathlib
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPair
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Matrix
noncomputable section
namespace GlobalTheory.HyperbolicDecomp
open GlobalTheory.LeviTorusExists
section Gen
variable {R : Type} [CommRing R] {d : ℕ}
end Gen
def colsMat {R : Type} {d d₁ : ℕ} (x y : Fin d → R) (ι : Matrix (Fin d) (Fin d₁) R) :
    Matrix (Fin d) (Fin d₁ ⊕ Fin 2) R :=
  Matrix.of fun i a => Sum.elim (fun k => ι i k) (fun l => ![x i, y i] l) a
end GlobalTheory.HyperbolicDecomp


