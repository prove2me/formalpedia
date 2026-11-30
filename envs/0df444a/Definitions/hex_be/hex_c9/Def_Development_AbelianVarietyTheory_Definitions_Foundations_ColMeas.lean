-- Prove2me | Definitions.hex_be.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ColMeas
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_ColMeas
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:56:19.050469+00:00
-- url     : https://prove2.me/theorems/bec9d2c9-7027-5b51-8fd6-218df724452f
-- title:
--   Col Meas
-- statement:
--   Definitions and structural lemmas for Col Meas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ColMeas.lean

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
namespace GlobalTheory.Col
variable {R : Type} [CommRing R]
def pmeas (p r : ℕ) (g : PowerSeries R) (x : ℕ) : R :=
  ∑ m ∈ Finset.range (r + 1), Algebra.trace R (lev R p m) (ev R p m ((1 + X) ^ (p ^ r - x % p ^ r) * g))
def intU (p r : ℕ) [NeZero p] (η : (ZMod (p ^ r))ˣ → R) (g : PowerSeries R) : R :=
  ∑ b : (ZMod (p ^ r))ˣ, η b * pmeas p r g (b : ZMod (p ^ r)).val
def colMeas (p : ℕ) [hp : Fact p.Prime] (a : Rˣ) (g : PowerSeries R) : PowerSeries R :=
  g - PowerSeries.C (↑a⁻¹ : R) * phi (R := R) p hp.out.pos g
def chSum (p m : ℕ) [NeZero p] (ch : (ZMod (p ^ m))ˣ →* Rˣ) (g : PowerSeries R) : lev R p m :=
  ∑ b : (ZMod (p ^ m))ˣ, ev R p m (PowerSeries.C (ch b : R) * sb (b : ZMod (p ^ m)).val g)
def gauss (p m : ℕ) [NeZero p] (ch : (ZMod (p ^ m))ˣ →* Rˣ) : lev R p m :=
  ∑ b : (ZMod (p ^ m))ˣ, ev R p m (PowerSeries.C (ch b : R) * (1 + X) ^ (b : ZMod (p ^ m)).val)
end GlobalTheory.Col


