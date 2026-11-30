-- Prove2me | Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
-- name    : Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T18:18:43.292967+00:00
-- url     : https://prove2.me/theorems/3b370ca2-a5bc-46b4-a9f1-31d27e3b32cc
-- title:
--   Lemma CSharp Odd G
-- statement:
--   Definitions and structural lemmas for Lemma CSharp Odd G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpOddG.lean

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
namespace Formalism.CL
namespace CSOddG
section Digits
variable {p : ℕ} [hp : Fact p.Prime]
def S (p n : ℕ) : ℕ := (Nat.digits p n).sum
end Digits
section Poly
variable {p : ℕ} [hp : Fact p.Prime]
def U (p : ℕ) [Fact p.Prime] (g : ℕ) : Polynomial ℚ_[p] :=
  Polynomial.C ((p : ℚ_[p])⁻¹) * phiIter p g
end Poly
section Norms
variable {p : ℕ} [hp : Fact p.Prime]
end Norms
section Main
variable {p : ℕ} [hp : Fact p.Prime]
def W (p : ℕ) [Fact p.Prime] (g : ℕ) : Prop :=
  ∀ y n : ℕ, n ≤ y →
    ‖(U p g ^ y).coeff (p ^ g * n)‖ ≤ (p : ℝ) ^ ((n : ℤ) - padicValNat p (y.choose n))
def K (p : ℕ) [Fact p.Prime] (g : ℕ) : Prop :=
  ∀ r n : ℕ, r < n →
    ‖((U p g - 1) ^ n).coeff (p ^ g * r)‖ ≤ (p : ℝ) ^ ((r : ℤ) - 1) * ‖((n.choose r : ℕ) : ℚ_[p])‖
end Main
end CSOddG
end Formalism.CL


