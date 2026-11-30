-- Prove2me | solution 1 for GlobalTheory.SubringSeries.frob_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:08:18.497865+00:00
-- url     : https://prove2.me/submissions/10c1cbd6-3fb0-4e3d-8afe-27eb35e051a5

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
import Theorems.hex_3f.hex_7b.Thm_GlobalTheory_SubringSeries_frob_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
variable {A : Subring K}
variable {p : ℕ} {hp : p ≠ 0} {σ : K →+* K}
namespace GlobalTheory.SubringSeries
theorem _root_.solution [Fact p.Prime] (hu : ¬ IsUnit (p : A)) (hσ : ∀ x ∈ A, ∃ y ∈ A, σ x = x ^ p + p * y)
    {P : MvPowerSeries κ K} (hP : P ∈ intS A κ) :
    ∃ y ∈ intS A κ, frob p hp σ κ P = P ^ p + p * y := by
  have hσA : ∀ x ∈ A, σ x ∈ A := fun x hx => by
    obtain ⟨y, hy, h⟩ := hσ x hx
    exact h ▸ A.add_mem (A.pow_mem hx _) (A.mul_mem (natCast_mem A p) hy)
  let I : Ideal A := Ideal.span {(p : A)}
  haveI : CharP (A ⧸ I) p := CharP.quotient A p (by simpa [mem_nonunits_iff] using hu)
  haveI : ExpChar (A ⧸ I) p := ExpChar.prime Fact.out
  let s : A →+* A := σ.restrict A A hσA
  let P0 : MvPowerSeries κ A := fun n => ⟨coeff n P, hP n⟩
  have hP0 : map A.subtype P0 = P := by ext n; rfl
  have hs : (Ideal.Quotient.mk I).comp s = (frobenius (A ⧸ I) p).comp (Ideal.Quotient.mk I) := by
    ext x
    obtain ⟨y, hy, h⟩ := hσ x x.2
    simp only [RingHom.comp_apply, frobenius_def]
    rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨⟨y, hy⟩, Subtype.ext (by simp [s, h])⟩
  have key : map (Ideal.Quotient.mk I) (expand p hp (map s P0) - P0 ^ p) = 0 := by
    rw [map_sub, map_pow, map_expand, ← map_frobenius_expand p hp, map_expand, sub_eq_zero]
    congr 1
    ext n
    simpa using RingHom.congr_fun hs (coeff n P0)
  have hd : ∀ n, ∃ z : A, coeff n (expand p hp (map s P0) - P0 ^ p) = p * z := fun n => by
    have := congrArg (coeff n) key
    rw [coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at this
    exact this
  choose z hz using hd
  obtain ⟨Z, hZ⟩ : ∃ Z : MvPowerSeries κ K, ∀ n, coeff n Z = z n := ⟨fun n => (z n : K), fun _ => rfl⟩
  refine ⟨Z, fun n => hZ n ▸ (z n).2, ?_⟩
  have e : frob p hp σ κ P - P ^ p = map A.subtype (expand p hp (map s P0) - P0 ^ p) := by
    rw [map_sub, map_pow, map_expand, hP0, frob_apply, ← hP0]
    rfl
  rw [← sub_eq_iff_eq_add', e]
  ext n
  rw [coeff_map, hz, ← map_natCast (C : K →+* MvPowerSeries κ K), coeff_C_mul, hZ]
  simp
end GlobalTheory.SubringSeries
