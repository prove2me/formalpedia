-- Prove2me | Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffFrob
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffFrob
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:11:06.089706+00:00
-- url     : https://prove2.me/theorems/dcc9cbcf-62ab-56f2-a3e0-584ade9a91cc
-- title:
--   Constant Coeff Frob
-- statement:
--   Definitions and structural lemmas for Constant Coeff Frob, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffFrob.lean

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
namespace GlobalTheory.QLog.Window
section Integral
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {σ : Type}
end Integral
section Frob
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] (p : ℕ) [hp : Fact p.Prime]
  {σ : Type} [Finite σ] (s : Q →+* Q)
end Frob
section Cob
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {d : ℕ}
  {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B}
end Cob
end GlobalTheory.QLog.Window


