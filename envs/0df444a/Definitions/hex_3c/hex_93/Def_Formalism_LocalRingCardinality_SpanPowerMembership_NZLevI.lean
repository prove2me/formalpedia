-- Prove2me | Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T21:25:44.183227+00:00
-- url     : https://prove2.me/theorems/3c93968f-e2b7-539c-86a8-bc8d639789d9
-- title:
--   NZLev I
-- statement:
--   Definitions and structural lemmas for NZLev I, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevI.lean

import Definitions.hex_7c.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevH
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0)
theorem isUnit_two_W (v : Fin P.nV) : IsUnit (2 : P.W v) := by
  have hirr := (P.setting v).p_unif
  by_contra h
  have hmax : (2 : P.W v) ∈ IsLocalRing.maximalIdeal (P.W v) := (IsLocalRing.mem_maximalIdeal _).mpr h
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hirr, Ideal.mem_span_singleton] at hmax
  obtain ⟨y, hy⟩ := hmax
  have hodd : Odd p := (P.setting v).prime.odd_of_ne_two (by have := (P.setting v).five_le; omega)
  obtain ⟨k, hk⟩ := hodd
  have h1 : (1 : P.W v) = (p : P.W v) * (1 - y * k) := by
    have h0 : ((p : ℕ) : P.W v) = ((2 * k + 1 : ℕ) : P.W v) := congrArg _ hk
    have : ((p : ℕ) : P.W v) = 2 * k + 1 := by rw [h0]; push_cast; ring
    calc (1 : P.W v) = (p : P.W v) - 2 * k := by rw [this]; ring
      _ = _ := by rw [hy]; ring
  exact hirr.not_isUnit (IsUnit.of_mul_eq_one _ h1.symm)
def dT (v0 : Fin P.nV) (a0 : Fin (P.m + 1)) (v : Fin P.nV) : Fin (P.m + 1) → P.Qq v :=
  fun a => if v = v0 ∧ a = a0 then 2 else 1
theorem two_ne (v : Fin P.nV) : (2 : P.Qq v) ≠ 0 := by
  haveI := (P.setting v).frac_alt
  have := (isUnit_two_W P v).map (algebraMap (P.W v) (P.Qq v))
  rw [map_ofNat] at this
  exact this.ne_zero
theorem dT_ne (v0 a0 v) (a : Fin (P.m + 1)) : dT P v0 a0 v a ≠ 0 := by
  unfold dT; split_ifs
  · exact two_ne P v
  · exact one_ne_zero
def torM (v0 : Fin P.nV) (a0 : Fin (P.m + 1)) (v : Fin P.nV) : GL (Fin (P.m + 1)) (P.Qq v) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal (dT P v0 a0 v))
    (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun a _ => dT_ne P v0 a0 v a)
end Formalism.BasicNotions.Examples₂.NZ


