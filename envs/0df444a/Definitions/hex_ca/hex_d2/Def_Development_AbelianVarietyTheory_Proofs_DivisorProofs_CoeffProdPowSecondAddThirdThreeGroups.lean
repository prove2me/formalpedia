-- Prove2me | Definitions.hex_ca.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowSecondAddThirdThreeGroups
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowSecondAddThirdThreeGroups
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:45:13.069574+00:00
-- url     : https://prove2.me/theorems/cad26fa3-fdde-5275-a1e6-596fe9150c2c
-- title:
--   Coeff Prod Pow Second Add Third Three Groups
-- statement:
--   Definitions and structural lemmas for Coeff Prod Pow Second Add Third Three Groups, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowSecondAddThirdThreeGroups.lean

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
namespace GlobalTheory.BinomRight
end GlobalTheory.BinomRight
namespace GlobalTheory.BinomRight
variable {R : Type} [CommRing R] {d : ℕ}
def expo (α : Fin d ⊕ Fin d →₀ ℕ) (J : Fin d → ℕ) : Fin d ⊕ (Fin d ⊕ Fin d) →₀ ℕ :=
  (∑ i, Finsupp.single (Sum.inl i) (α (Sum.inl i))) +
    ∑ i, (Finsupp.single (Sum.inr (Sum.inl i)) (J i) +
      Finsupp.single (Sum.inr (Sum.inr i)) (α (Sum.inr i) - J i))
end GlobalTheory.BinomRight
namespace GlobalTheory.BinomRight
variable {R : Type} [CommRing R] {d : ℕ}
end GlobalTheory.BinomRight
namespace GlobalTheory.BinomRight
end GlobalTheory.BinomRight


