-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.res_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:37:36.685157+00:00
-- url     : https://prove2.me/submissions/e5a67e61-b244-40d0-8d9b-1b6b9b643119

import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GroundTheory GroundTheory.PAdicHodge GroundTheory.PAdicHodge.DMTeich TeichLift Finset Matrix

section
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ} {F : T.TeichFrob} (U : FixedUnif F)

theorem aux_red_pi : T.red T.π = 0 := by
  have : T.π ∈ RingHom.ker T.red := by rw [T.ker_red]; exact Ideal.mem_span_singleton_self _
  exact this

theorem aux_red0 : T.red U.ϖ0 = 0 := by
  unfold FixedUnif.ϖ0
  rw [map_mul, aux_red_pi, zero_mul]

theorem aux_red_unit (u : Γˣ) : T.red (u : Γ) ≠ 0 := (u.isUnit.map T.red).ne_zero

theorem aux_nat {k l : ℕ} (u v : Γˣ) (h : U.ϖ0 ^ k * (u : Γ) = U.ϖ0 ^ l * (v : Γ)) (hkl : k < l) : False := by
  have e : l = k + (l - k) := by omega
  rw [e, pow_add, mul_assoc] at h
  have h' := (mul_cancel_left_mem_nonZeroDivisors (pow_mem U.ϖ0_mem_nonZeroDivisors k)).mp h
  have := congrArg T.red h'
  rw [map_mul, map_pow, aux_red0, zero_pow (by omega), zero_mul] at this
  exact aux_red_unit u this

theorem aux_zlt {n m : ℤ} (u v : Γˣ)
    (h : U.ϖ ^ n * algebraMap Γ T.B u = U.ϖ ^ m * algebraMap Γ T.B v) (hnm : n < m) : False := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, m = n + d := ⟨(m - n).toNat, by omega⟩
  rw [hd, zpow_add₀ U.ϖ_ne_zero, mul_assoc, zpow_natCast] at h
  have h' := mul_left_cancel₀ (zpow_ne_zero n U.ϖ_ne_zero) h
  rw [← FixedUnif.algebraMap_ϖ0, ← map_pow, ← map_mul] at h'
  have h'' := T.algebraMap_injective h'
  exact aux_nat U (k := 0) (l := d) u v (by simpa using h'') (by omega)

theorem aux_uniq {n m : ℤ} (u v : Γˣ)
    (h : U.ϖ ^ n * algebraMap Γ T.B u = U.ϖ ^ m * algebraMap Γ T.B v) : n = m := by
  rcases lt_trichotomy n m with hl | he | hl
  · exact (aux_zlt U u v h hl).elim
  · exact he
  · exact (aux_zlt U v u h.symm hl).elim

theorem aux_alg_ne (u : Γˣ) : algebraMap Γ T.B u ≠ 0 := by
  have := nontrivial_Γ T
  intro h
  exact u.ne_zero (T.algebraMap_injective (by rw [map_zero]; exact h))

theorem aux_form_ne (n : ℤ) (u : Γˣ) : U.ϖ ^ n * algebraMap Γ T.B u ≠ 0 :=
  mul_ne_zero (zpow_ne_zero n U.ϖ_ne_zero) (aux_alg_ne u)

theorem aux_ord_eq {a : T.B} (n : ℤ) (u : Γˣ) (h : a = U.ϖ ^ n * algebraMap Γ T.B u) : ord U a = n := by
  have ha : a ≠ 0 := by rw [h]; exact aux_form_ne U n u
  unfold ord
  rw [dif_neg ha]
  obtain ⟨v, hv⟩ := Classical.choose_spec (exists_unit_form U a ha)
  exact aux_uniq U v u (hv.symm.trans h)

theorem aux_spec (a : T.B) (ha : a ≠ 0) : ∃ u : Γˣ, a = U.ϖ ^ ord U a * algebraMap Γ T.B u := by
  obtain ⟨n, u, h⟩ := exists_unit_form U a ha
  exact ⟨u, by rw [aux_ord_eq U n u h]; exact h⟩

theorem aux_ord_zero : ord U (0 : T.B) = 0 := by unfold ord; rw [dif_pos rfl]

theorem aux_isInt_ord (a : T.B) : IsInt U (ord U a) a := by
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, map_zero, mul_zero]⟩
  · obtain ⟨u, h⟩ := aux_spec U a ha
    exact ⟨u, h⟩

theorem aux_isInt_iff {a : T.B} (ha : a ≠ 0) {n : ℤ} : IsInt U n a ↔ n ≤ ord U a := by
  constructor
  · rintro ⟨w, hw⟩
    have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero, mul_zero] at hw; exact ha hw
    obtain ⟨k, u, hu⟩ := exists_eq_pow_mul_unit U hw0
    have : a = U.ϖ ^ (n + k) * algebraMap Γ T.B u := by
      rw [hw, hu, map_mul, map_pow, FixedUnif.algebraMap_ϖ0, zpow_add₀ U.ϖ_ne_zero, zpow_natCast, mul_assoc]
    rw [aux_ord_eq U _ u this]; omega
  · intro h
    obtain ⟨u, hu⟩ := aux_spec U a ha
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ord U a = n + d := ⟨(ord U a - n).toNat, by omega⟩
    refine ⟨U.ϖ0 ^ d * u, ?_⟩
    rw [map_mul, map_pow, FixedUnif.algebraMap_ϖ0, ← zpow_natCast, ← mul_assoc, ← zpow_add₀ U.ϖ_ne_zero, ← hd]
    exact hu

theorem aux_toB_pi : F.toB U.ϖ = U.ϖ := by
  rw [← FixedUnif.algebraMap_ϖ0, F.toB_algebraMap]
  congr 1
  exact U.φ_fix

theorem aux_frob {n : ℤ} {a : T.B} (ha : IsInt U n a) : IsInt U n (F.toB a) := by
  obtain ⟨w, hw⟩ := ha
  refine ⟨F.φ w, ?_⟩
  have hz : F.toB (U.ϖ ^ n) = U.ϖ ^ n := by
    have := map_zpow₀ (F.toB.toRingHom : T.B →+* T.B) U.ϖ n
    exact this.trans (by rw [show F.toB.toRingHom U.ϖ = U.ϖ from aux_toB_pi U])
  rw [hw, map_mul, hz, F.toB_algebraMap]
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
theorem _root_.solution {a : T.B} (ha : IsInt U 0 a) (ha0 : a ≠ 0) :
    res U a ≠ 0 ↔ ord U a = 0  := by
  obtain ⟨w, hw⟩ := ha
  have hw' : a = algebraMap Γ T.B w := by rw [hw, zpow_zero, one_mul]
  have h0 : IsInt U 0 a := ⟨w, hw⟩
  have hres : res U a = T.red w := by
    unfold res
    rw [dif_pos h0]
    congr 1
    have key : ∀ c : Γ, a = U.ϖ ^ (0:ℤ) * algebraMap Γ T.B c → c = w := by
      intro c hc
      rw [zpow_zero, one_mul] at hc
      exact T.algebraMap_injective (hc.symm.trans hw')
    exact key _ (Classical.choose_spec h0)
  rw [hres]
  constructor
  · intro h
    have hu := isUnit_of_red_ne_zero T h
    exact aux_ord_eq U 0 hu.unit (by rw [zpow_zero, one_mul, IsUnit.unit_spec]; exact hw')
  · intro h
    obtain ⟨u, hu⟩ := aux_spec U a ha0
    rw [h, zpow_zero, one_mul] at hu
    have : w = u := T.algebraMap_injective (hw'.symm.trans hu)
    rw [this]; exact aux_red_unit u

