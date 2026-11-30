-- Prove2me | Definitions.hex_19.hex_46.Def_Development_EtaleCohomology_DivisorCycles_TorusPtPf
-- name    : Development_EtaleCohomology_DivisorCycles_TorusPtPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:46:08.430195+00:00
-- url     : https://prove2.me/theorems/19465704-7396-5796-940d-c98903f47e53
-- title:
--   Torus Pt Pf
-- statement:
--   Definitions and structural lemmas for Torus Pt Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TorusPtPf.lean

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
namespace LateralTheory.DivDb.TorusPtPf
open LateralTheory.DivDb
variable {C : Type} [Field C] [CharZero C]
noncomputable def E (a : C) : PowerSeries C := PowerSeries.rescale a (PowerSeries.exp C)
noncomputable def F {N n : ℕ} (p : Fin n → Mat C N) (f : MP C N) : MvPolynomial (Fin n) C :=
  MvPolynomial.bind₁ (fun ab : Fin N × Fin N => ∑ j, MvPolynomial.C (p j ab.1 ab.2) * MvPolynomial.X j) f
noncomputable def bin {n : ℕ} (q : Finset (Fin n) × Finset (Fin n) × C) : MvPolynomial (Fin n) C :=
  (∏ i ∈ q.1, MvPolynomial.X i) ^ q.2.1.card - MvPolynomial.C q.2.2 * (∏ i ∈ q.2.1, MvPolynomial.X i) ^ q.1.card
end LateralTheory.DivDb.TorusPtPf


