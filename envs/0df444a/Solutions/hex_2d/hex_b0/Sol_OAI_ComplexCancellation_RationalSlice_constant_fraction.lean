-- Prove2me | solution 1 for OAI.ComplexCancellation.RationalSlice.constant_fraction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T21:05:44.802985+00:00
-- url     : https://prove2.me/submissions/4c8c2035-a621-4e75-89b6-acd0c8b87c51

-- Generated from openai/math@1581d4c lean/OAI/Algebra/AffineCancellation/RationalSlice.lean:L62-L77
-- (upload_full_project.md Phase 4): solution for node OAI.ComplexCancellation.RationalSlice.constant_fraction. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_f5.hex_4a.Def_ComplexCancellation
import Definitions.hex_43.hex_17.Def_OAI_Algebra_AffineCancellation_CylinderShift
import Definitions.hex_ec.hex_06.Def_OAI_Algebra_AffineCancellation_CylinderMaps
import Definitions.hex_5d.hex_12.Def_OAI_Algebra_AffineCancellation_Cylinder
import Definitions.hex_85.hex_9c.Def_OAI_Algebra_AffineCancellation_Dimension
import Definitions.hex_c5.hex_65.Def_OAI_Algebra_AffineCancellation_FactorDerivation
import Definitions.hex_74.hex_20.Def_OAI_Algebra_AffineCancellation_Orbit
import Definitions.hex_89.hex_b1.Def_OAI_Algebra_AffineCancellation_Order
import Definitions.hex_1e.hex_f6.Def_OAI_Algebra_AffineCancellation_LaurentDerivation
import Definitions.hex_5d.hex_ab.Def_OAI_Algebra_AffineCancellation_Clearing
import Definitions.hex_d5.hex_a8.Def_OAI_Algebra_AffineCancellation_GradedLND
import Definitions.hex_cc.hex_dd.Def_OAI_Algebra_AffineCancellation_QuotientGrading
import Definitions.hex_d8.hex_18.Def_OAI_Algebra_AffineCancellation_QuotientDerivation
import Definitions.hex_fa.hex_9a.Def_OAI_Algebra_AffineCancellation_Determinant
import Definitions.hex_78.hex_38.Def_OAI_Algebra_AffineCancellation_DeterminantRigidity
import Definitions.hex_f9.hex_bf.Def_OAI_Algebra_AffineCancellation_Quadric
import Definitions.hex_27.hex_75.Def_OAI_Algebra_AffineCancellation_Degeneration
import Definitions.hex_a8.hex_35.Def_OAI_Algebra_AffineCancellation_Rees
import Definitions.hex_d1.hex_70.Def_OAI_Algebra_AffineCancellation_ReesReduction
import Definitions.hex_99.hex_24.Def_OAI_Algebra_AffineCancellation_ReesDerivation
import Definitions.hex_44.hex_05.Def_OAI_Algebra_AffineCancellation_DegenerationGrading
import Definitions.hex_d2.hex_00.Def_OAI_Algebra_AffineCancellation_ReesGrading
import Definitions.hex_a7.hex_64.Def_OAI_Algebra_AffineCancellation_PositiveInvariant
import Definitions.hex_60.hex_4a.Def_OAI_Algebra_AffineCancellation_RelativeClearing
import Definitions.hex_45.hex_80.Def_OAI_Algebra_AffineCancellation_FractionDerivation
import Definitions.hex_d9.hex_f7.Def_OAI_Algebra_AffineCancellation_DifferentialSlice
import Definitions.hex_43.hex_1b.Def_OAI_Algebra_AffineCancellation_RationalSlice

-- ---- from OAI.Algebra.AffineCancellation.RationalSlice ----
namespace OAI

noncomputable section

namespace ComplexCancellation.RationalSlice
open DifferentialSlice FractionDerivation
variable {k R K : Type*} [Field k] [CharZero k] [CommRing R] [IsDomain R]
  [Algebra k R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  [Algebra k K] [IsScalarTower k R K]

omit [IsDomain R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  [Algebra k K] [IsScalarTower k R K] [CharZero k] in
lemma last_nonzero (D : Derivation k R R) {r : R} (hr : r ≠ 0)
    (h : ∃ m : ℕ, (D : R → R)^[m] r = 0) :
    ∃ n : ℕ, (D : R → R)^[n] r ≠ 0 ∧ D ((D : R → R)^[n] r) = 0 := by
  obtain ⟨m, hm⟩ := h
  induction m generalizing r with
  | zero => exact (hr hm).elim
  | succ m ih =>
    by_cases hdr : D r = 0
    · exact ⟨0, hr, hdr⟩
    · rw [Function.iterate_succ_apply] at hm
      obtain ⟨n, hn, hdn⟩ := ih hdr hm
      exact ⟨n+1, by simpa only [Function.iterate_succ_apply] using hn,
        by simpa only [Function.iterate_succ_apply] using hdn⟩

omit [CharZero k] [CharZero K] in
lemma iterate_constant_mul (D : Derivation k K K) {c : K} (hc : D c = 0) (r : K) (n : ℕ) :
    (D : K → K)^[n] (c * r) = c * (D : K → K)^[n] r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, hc,
      smul_zero, add_zero, smul_eq_mul, Function.iterate_succ_apply']

omit [CharZero k] [CharZero K] in
lemma constant_fraction (D : Derivation k R R) (hD : LND.LocallyNilpotent D)
    {c : K} (hc : extend D c = 0) :
    ∃ a b : R, D a = 0 ∧ D b = 0 ∧ b ≠ 0 ∧ algebraMap R K a / algebraMap R K b = c := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective R c
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨n, hn, hdn⟩ := last_nonzero D hb0 (hD b)
  have hbK : algebraMap R K b ≠ 0 := by simpa using (IsFractionRing.injective R K).ne hb0
  have hz : c * algebraMap R K b = algebraMap R K a := by rw [← hab]; exact div_mul_cancel₀ _ hbK
  have he := congrArg (fun z : K => (extend D : K → K)^[n] z) hz
  rw [iterate_constant_mul _ hc, iterate_algebraMap, iterate_algebraMap] at he
  refine ⟨(D : R → R)^[n] a, (D : R → R)^[n] b, ?_, hdn, hn, ?_⟩
  · apply IsFractionRing.injective R K
    rw [map_zero, ← extend_algebraMap, ← he, Derivation.leibniz, hc,
      extend_algebraMap, hdn, map_zero, smul_zero, smul_zero, add_zero]
  · rw [← he, mul_div_cancel_right₀ _ (by simpa using (IsFractionRing.injective R K).ne hn)]

end ComplexCancellation.RationalSlice

end

end OAI

-- ---- platform node ----
open OAI OAI.ComplexCancellation OAI.ComplexCancellation.RationalSlice
open DifferentialSlice FractionDerivation


theorem solution : type_of% @_root_.OAI.ComplexCancellation.RationalSlice.constant_fraction := @_root_.OAI.ComplexCancellation.RationalSlice.constant_fraction
