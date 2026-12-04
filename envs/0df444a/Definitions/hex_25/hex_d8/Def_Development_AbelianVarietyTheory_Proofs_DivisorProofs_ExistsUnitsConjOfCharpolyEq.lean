-- Prove2me | Definitions.hex_25.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitsConjOfCharpolyEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitsConjOfCharpolyEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:45:29.842886+00:00
-- url     : https://prove2.me/theorems/25d86761-890b-5403-8ff0-e4911d3f8f5d
-- title:
--   Exists Units Conj Of Charpoly Eq
-- statement:
--   Definitions and structural lemmas for Exists Units Conj Of Charpoly Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitsConjOfCharpolyEq.lean

import Mathlib
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b8.hex_a9.Thm_GlobalTheory_ClassParam_exists_cyclic_field
import Theorems.hex_c6.hex_11.Thm_GlobalTheory_ClassParam_krylov_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_ae.hex_2b.Thm_GlobalTheory_Orb_mul_krylov_eq
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
namespace GlobalTheory.SemilocalConj
open GlobalTheory.ClassParam (krylov krylov_map exists_cyclic_field)
theorem exists_isUnit_det_krylov {A : Type} [CommRing A] [Finite (MaximalSpectrum A)] {r : ℕ}
    (g : Matrix (Fin r) (Fin r) A) (hs : g.charpoly.Separable) :
    ∃ v, IsUnit (krylov g v).det := by
  classical
  have hloc : ∀ m : MaximalSpectrum A, ∃ v : Fin r → A ⧸ m.asIdeal,
      (krylov (g.map (Ideal.Quotient.mk m.asIdeal)) v).det ≠ 0 := by
    intro m
    have := m.isMaximal
    letI := Ideal.Quotient.field m.asIdeal
    exact exists_cyclic_field _ (by rw [Matrix.charpoly_map]; exact hs.map)
  choose w hw using hloc
  have hsurj : ∀ i : Fin r, ∃ a : A, ∀ m : MaximalSpectrum A,
      Ideal.Quotient.mk m.asIdeal a = w m i := by
    intro i
    obtain ⟨a, ha⟩ := Ideal.pi_quotient_surjective (I := fun m : MaximalSpectrum A => m.asIdeal)
      (fun m m' h => MaximalSpectrum.isCoprime_of_ne h) (fun m => w m i)
    exact ⟨a, ha⟩
  choose v hv using hsurj
  refine ⟨v, ?_⟩
  by_contra hn
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hn
  apply hw ⟨m, hm⟩
  have : w ⟨m, hm⟩ = Ideal.Quotient.mk m ∘ v := funext fun i => (hv i ⟨m, hm⟩).symm
  rw [this, ← krylov_map]
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det] at hmem
  exact hmem
theorem exists_units_conj_of_charpoly_eq (A : Type) [CommRing A] [Finite (MaximalSpectrum A)] (n : ℕ)
    (M₀ M : Matrix (Fin n) (Fin n) A) (hs : M₀.charpoly.Separable) (hχ : M.charpoly = M₀.charpoly) :
    ∃ P : (Matrix (Fin n) (Fin n) A)ˣ, (P : Matrix (Fin n) (Fin n) A) * M₀ = M * P := by
  have hs' : M.charpoly.Separable := hχ ▸ hs
  obtain ⟨w, hw⟩ := exists_isUnit_det_krylov M₀ hs
  obtain ⟨v, hv⟩ := exists_isUnit_det_krylov M hs'
  obtain ⟨a, ha⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hw
  obtain ⟨b, hb⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hv
  have h1 := GlobalTheory.Orb.mul_krylov_eq M₀ w
  have h2 := GlobalTheory.Orb.mul_krylov_eq M v
  rw [← ha] at h1
  rw [← hb, hχ] at h2
  have h3 : ((a⁻¹ : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) * M₀ =
      GlobalTheory.Orb.companionMat n M₀.charpoly * ((a⁻¹ : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) := by
    calc ((a⁻¹ : (Matrix (Fin n) (Fin n) A)ˣ) : Matrix (Fin n) (Fin n) A) * M₀
        = (↑a⁻¹ * M₀ * ↑a) * ↑a⁻¹ := by rw [mul_assoc _ (a : Matrix (Fin n) (Fin n) A), Units.mul_inv, mul_one]
      _ = ↑a⁻¹ * (↑a * GlobalTheory.Orb.companionMat n M₀.charpoly) * ↑a⁻¹ := by rw [mul_assoc (↑a⁻¹) M₀, h1]
      _ = GlobalTheory.Orb.companionMat n M₀.charpoly * ↑a⁻¹ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨b * a⁻¹, ?_⟩
  rw [Units.val_mul, ← mul_assoc, h2, mul_assoc, h3, mul_assoc]
example : ∀ (A : Type) [CommRing A] [Finite (MaximalSpectrum A)] (n : ℕ) (M₀ M : Matrix (Fin n) (Fin n) A),
    M₀.charpoly.Separable → M.charpoly = M₀.charpoly →
      ∃ P : (Matrix (Fin n) (Fin n) A)ˣ, (P : Matrix (Fin n) (Fin n) A) * M₀ = M * P :=
  exists_units_conj_of_charpoly_eq
end GlobalTheory.SemilocalConj


