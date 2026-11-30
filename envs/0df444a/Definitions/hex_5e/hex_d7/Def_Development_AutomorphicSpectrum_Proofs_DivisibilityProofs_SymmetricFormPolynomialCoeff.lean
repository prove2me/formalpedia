-- Prove2me | Definitions.hex_5e.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SymmetricFormPolynomialCoeff
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SymmetricFormPolynomialCoeff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:55:42.233131+00:00
-- url     : https://prove2.me/theorems/5ed794a1-e3f4-551a-8663-83eec8732815
-- title:
--   Symmetric Form Polynomial Coeff
-- statement:
--   Definitions and structural lemmas for Symmetric Form Polynomial Coeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SymmetricFormPolynomialCoeff.lean

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym
open MvPolynomial Finset
variable {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
def letterCount (w : Fin n → σ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p => (univ.filter fun r => w r = p).card
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.CoeffSym


