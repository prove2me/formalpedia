-- Prove2me | Definitions.hex_76.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousCollapseQ
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousCollapseQ
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:12:16.129426+00:00
-- url     : https://prove2.me/theorems/76aa8e81-05dc-5f05-86a8-832616188ca6
-- title:
--   Is Homogeneous Collapse Q
-- statement:
--   Definitions and structural lemmas for Is Homogeneous Collapse Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousCollapseQ.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.LatticeTransfer
namespace GlobalTheory.ConsNumber
variable (D : D7) (N : ℕ)
def colVar : Vm D.what₂.Tau N → MvPolynomial (Rt D.what₂.Tau N) ℚ
  | Sum.inl (_, x) => X x
  | Sum.inr (_, k) => C ((Nat.factorial k : ℚ)⁻¹) * ∑ τ : D.what₂.Tau, ∑ i : Fin N, (X (τ, i) ^ k + (-X (τ, i)) ^ k)
def collapseQ : MvPolynomial (Vm D.what₂.Tau N) ℚ →ₐ[ℚ] MvPolynomial (Rt D.what₂.Tau N) ℚ := aeval (colVar D N)
end GlobalTheory.ConsNumber
end


