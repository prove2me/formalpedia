-- Prove2me | solution 1 for KStar.Cstarloc.exists_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:37.930735+00:00
-- url     : https://prove2.me/submissions/936142bf-6222-45b2-b5d9-df6886f18994

import Definitions.hex_ed.hex_17.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_StarRingOfInvolution
import Definitions.hex_2a.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_UnitVector
import Theorems.hex_44.hex_7d.Thm_KStar_Cstarloc_restr_apply
import Theorems.hex_b6.hex_4f.Thm_KStar_Cstarloc_unitForm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] KStar.Cstarloc.restr_apply
attribute [local simp] KStar.Cstarloc.unitForm_apply


section
namespace KStar.Cstarloc
variable {R : Type*} [CommRing R] [StarRing R] {M : Type*} [AddCommGroup M] [Module R M]
private theorem norm_one_of_unit (hR : UnramDatum R) (h : Sesq R M) (hh : IsHerm h) (z : M)
    (hz : IsUnit (h z z)) : ∃ x, h x x = 1 := by
  obtain ⟨a, ha⟩ := hR.norm_onto (h z z) hz (hh z z).symm
  have hau : IsUnit a := isUnit_of_mul_isUnit_left (ha ▸ hz)
  obtain ⟨u, rfl⟩ := hau
  refine ⟨(↑u⁻¹ : R) • z, ?_⟩
  simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply, ← ha]
  have h1 : (↑u⁻¹ : R) * ↑u = 1 := Units.inv_mul u
  have h2 : star (↑u⁻¹ : R) * star (↑u : R) = 1 := by rw [← star_mul', Units.inv_mul, star_one]
  linear_combination (star (↑u⁻¹ : R) * star (↑u : R)) * h1 + h2
end KStar.Cstarloc
end

set_option autoImplicit false
open KStar KStar.Cstarloc
variable {R : Type*} [CommRing R] [StarRing R] {M : Type*} [AddCommGroup M] [Module R M]
namespace KStar.Cstarloc
theorem _root_.solution [IsLocalRing R] (hR : UnramDatum R) [Module.Free R M] [Nontrivial M]
    (h : Sesq R M) (hh : IsHerm h) (hu : IsUnimod h) : ∃ x, h x x = 1 := by
  obtain ⟨e, he⟩ := hR.trace_one
  let b := Module.Free.chooseBasis R M
  have : Nonempty (Module.Free.ChooseBasisIndex R M) := b.index_nonempty
  obtain ⟨i⟩ := this
  obtain ⟨y, hy⟩ := hu.2 (b.coord i)
  have hxy : h (b i) y = 1 := by
    have := LinearMap.congr_fun hy (b i)
    simpa using this
  have hyx : h y (b i) = 1 := by rw [hh (b i) y, hxy, star_one]
  by_cases hx : IsUnit (h (b i) (b i))
  · exact norm_one_of_unit hR h hh _ hx
  by_cases hyy : IsUnit (h y y)
  · exact norm_one_of_unit hR h hh _ hyy
  refine norm_one_of_unit hR h hh (b i + e • y) ?_
  have key : h (b i + e • y) (b i + e • y) = 1 + (h (b i) (b i) + e * star e * h y y) := by
    simp only [map_add, map_smul, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      starRingEnd_apply, hxy, hyx]
    linear_combination he
  have hw : ¬ IsUnit (e * star e * h y y) := fun hw => hyy (isUnit_of_mul_isUnit_right hw)
  have hs : ¬ IsUnit (h (b i) (b i) + e * star e * h y y) :=
    IsLocalRing.nonunits_add (mem_nonunits_iff.mpr hx) (mem_nonunits_iff.mpr hw)
  rw [key]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one
      (show (1 + (h (b i) (b i) + e * star e * h y y)) + -(h (b i) (b i) + e * star e * h y y) = 1 by ring)
    with h' | h'
  · exact h'
  · exact absurd (by simpa using h'.neg) hs
end KStar.Cstarloc
