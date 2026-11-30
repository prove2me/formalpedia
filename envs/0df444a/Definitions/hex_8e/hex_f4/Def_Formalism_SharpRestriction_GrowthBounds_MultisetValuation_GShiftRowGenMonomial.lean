-- Prove2me | Definitions.hex_8e.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GShiftRowGenMonomial
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GShiftRowGenMonomial
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:26:49.598875+00:00
-- url     : https://prove2.me/theorems/8ef46e95-9122-5fd8-b226-ad43f27cfa0b
-- title:
--   GShift Row Gen Monomial
-- statement:
--   Definitions and structural lemmas for GShift Row Gen Monomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GShiftRowGenMonomial.lean

import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
section Grade
variable {r : ℕ} (ht : Fin r → ℤ)
def htW (n : ℕ) : Fin r × Fin n → ℤ := fun v => ht v.1
def GShift {R : Type*} [CommRing R] {n : ℕ} (P : Polynomial (MvPolynomial (Fin r × Fin n) R)) (μ δ : ℤ) : Prop :=
  ∀ k : ℕ, IsWeightedHomogeneous (htW ht n) (P.coeff k) (μ + k * δ)
variable {ht}
end Grade
section Diag
def piR {k n : ℕ} (r : ℕ) (d : Fin k × Fin n →₀ ℕ) : ℕ := ∑ a : Fin k with a.val < r, rowDeg d a
end Diag
section Pos
end Pos
end Formalism.MainNotions.FormalGroupSystem.Pf


