-- Prove2me | Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
-- name    : Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:58:48.934173+00:00
-- url     : https://prove2.me/theorems/336aaa48-7de9-581e-88cd-f9739fc8670e
-- title:
--   ABInjective
-- statement:
--   Definitions and structural lemmas for ABInjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/ABInjective.lean

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
namespace BaseC
variable {l : ℕ} [Fact l.Prime]
abbrev u (l : ℕ) [Fact l.Prime] : B l := qB l ((l : ℚ_[l])⁻¹)
theorem u_mul : u l * (l : B l) = 1 := by
  rw [u, ← map_natCast (qB l) l, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero), map_one]
theorem pow_u (y : B l) (n : ℕ) : y * (l : B l) ^ n * u l ^ n = y := by
  rw [mul_assoc, ← mul_pow, mul_comm (l : B l), u_mul, one_pow, mul_one]
def rep (l : ℕ) [Fact l.Prime] : Subring (B l) where
  carrier := {x | ∃ (a : AInf ℂ_[l] l) (k : ℕ), x = aB l a * u l ^ k}
  mul_mem' := by
    rintro _ _ ⟨a, k, rfl⟩ ⟨b, j, rfl⟩
    exact ⟨a * b, k + j, by rw [map_mul, pow_add]; ring⟩
  one_mem' := ⟨1, 0, by rw [map_one, pow_zero, mul_one]⟩
  add_mem' := by
    rintro _ _ ⟨a, k, rfl⟩ ⟨b, j, rfl⟩
    refine ⟨a * (l : AInf ℂ_[l] l) ^ j + b * (l : AInf ℂ_[l] l) ^ k, k + j, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast]
    calc aB l a * u l ^ k + aB l b * u l ^ j =
        aB l a * (l : B l) ^ j * u l ^ j * u l ^ k + aB l b * (l : B l) ^ k * u l ^ k * u l ^ j := by
          rw [pow_u, pow_u]
      _ = _ := by ring
  zero_mem' := ⟨0, 0, by rw [map_zero, zero_mul]⟩
  neg_mem' := by
    rintro _ ⟨a, k, rfl⟩
    exact ⟨-a, k, by rw [map_neg, neg_mul]⟩
end BaseC
end period_ring_base


