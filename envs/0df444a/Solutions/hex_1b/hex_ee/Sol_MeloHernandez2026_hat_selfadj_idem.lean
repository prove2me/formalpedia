-- Prove2me | solution 1 for MeloHernandez2026.hat_selfadj_idem
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:36:12.826461+00:00
-- url     : https://prove2.me/submissions/7cffec87-a6e9-4216-aa5c-c25dfca9ba75

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

open MonoidAlgebra MeloHernandez2026

theorem solution {R G : Type*} [CommRing R] [Group G] [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (u : R) (hu : u * (Nat.card H : R) = 1) :
    hat H u * hat H u = hat H u ∧ gStar (hat H u) = hat H u := by
  classical
  set S := Finset.univ.filter (fun g : G => g ∈ H) with hSdef
  have hcard : Nat.card H = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmem : ∀ g, g ∈ S ↔ g ∈ H := by intro g; simp [hSdef]
  constructor
  · unfold hat
    rw [← hSdef, Finset.sum_mul_sum]
    simp only [single_mul_single]
    have hin : ∀ h ∈ S, ∑ k ∈ S, single (h * k) (u * u) = ∑ m ∈ S, single m (u * u) := by
      intro h hh
      refine Finset.sum_nbij' (h * ·) (h⁻¹ * ·) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [hmem] at *; exact H.mul_mem hh hk
      · intro k hk; simp only [hmem] at *; exact H.mul_mem (H.inv_mem hh) hk
      · intro k _; simp
      · intro k _; simp
      · intro k _; rfl
    rw [Finset.sum_congr rfl hin, Finset.sum_const, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_single, nsmul_eq_mul, ← hcard]
    congr 1
    linear_combination u * hu
  · ext g
    have hst : ∀ y : MonoidAlgebra R G, (gStar y).coeff g = y.coeff g⁻¹ := by
      intro y; simp [gStar, Finsupp.equivMapDomain_apply]
    rw [hst]
    unfold hat
    simp only [coeff_sum, coeff_single, Finsupp.finset_sum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [inv_mem_iff]
