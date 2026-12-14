-- Prove2me | solution 1 for CharPSComp.lemma_3_units
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:01:46.604141+00:00
-- url     : https://prove2.me/submissions/01de5802-a888-4408-84ae-1d04b58c6653

import Mathlib
import Definitions.hex_57.hex_66.Def_CharPSComp_tableWords

open Polynomial

open CharPSComp

theorem solution {R : Type*} [CommRing R] [Nontrivial R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (r : ℕ) (h : (ZMod p)[X]) (ρ : AdjoinRoot h) (hT : IsTransformPair p (p ^ r) h ρ)
    (i j : ℕ) (hij : i < j) (hj : j < Lmax p (p ^ r)) :
    IsUnit (embedF R h (ρ ^ j - ρ ^ i)) := by
  obtain ⟨hmon, hirr, hdeg, hord⟩ := hT
  have : Fact (Irreducible h) := ⟨hirr⟩
  let φ : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
  let Ψ : AdjoinRoot h →+* AdjoinRoot (liftH R h) :=
    AdjoinRoot.lift ((AdjoinRoot.of (liftH R h)).comp φ) (AdjoinRoot.root (liftH R h)) (by
      rw [← Polynomial.eval₂_map]; exact AdjoinRoot.eval₂_root (liftH R h))
  have hΨmk : ∀ q : (ZMod p)[X], Ψ (AdjoinRoot.mk h q) =
      AdjoinRoot.mk (liftH R h) (q.map φ) := by
    intro q
    simp only [Ψ, AdjoinRoot.lift_mk]
    rw [← Polynomial.eval₂_map, ← AdjoinRoot.aeval_eq, Polynomial.aeval_def]
    rfl
  have hrep : ∀ x : AdjoinRoot h, AdjoinRoot.mk h (rep h x) = x := by
    intro x
    unfold rep
    set q := (AdjoinRoot.mk_surjective x).choose with hq
    have hq' : AdjoinRoot.mk h q = x := (AdjoinRoot.mk_surjective x).choose_spec
    rw [← hq']
    rw [AdjoinRoot.mk_eq_mk]
    refine ⟨-(q /ₘ h), ?_⟩
    have := Polynomial.modByMonic_add_div q h
    linear_combination this
  have hΨ : ∀ x, embedF R h x = Ψ x := by
    intro x
    conv_rhs => rw [← hrep x]
    rw [hΨmk]
    rfl
  rw [hΨ]
  apply IsUnit.map
  apply Ne.isUnit
  intro h0
  rw [sub_eq_zero] at h0
  have hjo : j < orderOf ρ := lt_of_lt_of_le hj hord
  have := pow_injOn_Iio_orderOf (x := ρ) (show j ∈ Set.Iio (orderOf ρ) from hjo)
    (show i ∈ Set.Iio (orderOf ρ) from by simp only [Set.mem_Iio]; omega) h0
  omega
