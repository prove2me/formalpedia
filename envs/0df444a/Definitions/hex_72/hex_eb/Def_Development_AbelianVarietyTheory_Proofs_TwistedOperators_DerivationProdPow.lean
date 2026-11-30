-- Prove2me | Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T08:29:03.258175+00:00
-- url     : https://prove2.me/theorems/72eb9233-bcce-4901-b90c-7b4886c31d6e
-- title:
--   Derivation Prod Pow
-- statement:
--   Definitions and structural lemmas for Derivation Prod Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivationProdPow.lean

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
namespace GlobalTheory.JointHarm.Minor
variable {σ : Type} {p r : ℕ}
def rowDer (z : Fin p × Fin r → σ) (a b : Fin p) :
    Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) :=
  ∑ k, (X (z (a, k)) : MvPolynomial σ ℂ) • pderiv (z (b, k))
def lead (z : Fin p × Fin r → σ) {n : ℕ} (hp : n ≤ p) (hr : n ≤ r) : MvPolynomial σ ℂ :=
  (Matrix.of fun a b : Fin n =>
    (X (z (Fin.castLE hp a, Fin.castLE hr b)) : MvPolynomial σ ℂ)).det
end GlobalTheory.JointHarm.Minor


