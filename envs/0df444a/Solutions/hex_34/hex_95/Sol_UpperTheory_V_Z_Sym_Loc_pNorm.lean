-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.pNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:25:46.019596+00:00
-- url     : https://prove2.me/submissions/53cdaf90-7176-4e88-951f-4e854ef21718

import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Definitions.hex_41.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FixPMul
import Theorems.hex_04.hex_90.Thm_UpperTheory_V_Z_Sym_Loc_quo_mul_star
import Theorems.hex_c4.hex_cc.Thm_UpperTheory_V_Z_Sym_Loc_wTrans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
private theorem fixP_mul {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K} (y : (Etau K τ)ˣ) (x : K) (S : Set (Etau K τ))
    (h : IsFixP O τ (QuadraticAlgebra.norm (y : Etau K τ) * x) S) : IsFixP O τ x (((y : Etau K τ) * ·) '' S) := by
  obtain ⟨hfg, hdual, hstab⟩ := h
  have hmem : ∀ z, z ∈ ((y : Etau K τ) * ·) '' S ↔ (↑y⁻¹ : Etau K τ) * z ∈ S := by
    intro z
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro hz
      exact ⟨_, hz, by simp⟩
  have hy : (y : Etau K τ)
      = algebraMap K _ (QuadraticAlgebra.norm (y : Etau K τ)) * star (↑y⁻¹ : Etau K τ) := by
    rw [algebraMap_norm_eq_mul_star, mul_assoc, ← star_mul, Units.inv_mul, star_one, mul_one]
  have key : ∀ a z : Etau K τ, x * ((y : Etau K τ) * a * star z).im
      = QuadraticAlgebra.norm (y : Etau K τ) * x * (a * star ((↑y⁻¹ : Etau K τ) * z)).im := by
    intro a z
    have e : (y : Etau K τ) * a * star z
        = algebraMap K _ (QuadraticAlgebra.norm (y : Etau K τ)) * (a * star ((↑y⁻¹ : Etau K τ) * z)) := by
      conv_lhs => rw [hy]
      rw [star_mul]
      ring
    rw [e]
    simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := hfg
    classical
    refine ⟨s.image ((y : Etau K τ) * ·), ?_⟩
    rw [Finset.coe_image]
    change ⇑(LinearMap.mulLeft O (y : Etau K τ)) '' _
      = ↑(Submodule.span O (⇑(LinearMap.mulLeft O (y : Etau K τ)) '' _))
    rw [← Submodule.map_coe, Submodule.map_span]
  · intro z
    rw [hmem, hdual]
    constructor
    · rintro H _ ⟨a, ha, rfl⟩
      have := H a ha
      rw [key]
      exact this
    · intro H a ha
      have := H (↑y * a) ⟨a, ha, rfl⟩
      rw [key] at this
      exact this
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨ω * a, hstab a ha, mul_left_comm _ _ _⟩
private theorem fixP_iff {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K} (y : (Etau K τ)ˣ) (x : K) (S : Set (Etau K τ)) :
    IsFixP O τ x (((y : Etau K τ) * ·) '' S) ↔ IsFixP O τ (QuadraticAlgebra.norm (y : Etau K τ) * x) S := by
  refine ⟨fun h => ?_, fixP_mul y x S⟩
  have := fixP_mul y⁻¹ (QuadraticAlgebra.norm (y : Etau K τ) * x) (((y : Etau K τ) * ·) '' S) (by rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul])
  simpa [← Set.image_comp, Function.comp_def] using this
end

set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution : UpperTheory.V.Z.Sym.Loc.PNorm := by
  intro O K _ _ _ _ _ Δ τ hL t ht x
  obtain ⟨y, rfl⟩ := ht
  show pcount O τ (QuadraticAlgebra.norm (y : Etau K τ) * x) = pcount O τ x
  unfold pcount
  letI := quoAct (K := K) τ
  have inv : ∀ (z : (Etau K τ)ˣ) (r : K) (S : Set (Etau K τ)),
      IsFixP O τ r ((quo z * ·) '' S) ↔ IsFixP O τ r S := by
    intro z r S
    have hq : QuadraticAlgebra.norm (quo z) = 1 := by
      rw [quo, map_mul, QuadraticAlgebra.norm_star, ← map_mul, Units.mul_inv, map_one]
    let u : (Etau K τ)ˣ := ⟨quo z, star (quo z), quo_mul_star z, by rw [mul_comm]; exact quo_mul_star z⟩
    have := fixP_iff (O := O) u r S
    rwa [show QuadraticAlgebra.norm (u : Etau K τ) = 1 from hq, one_mul] at this
  refine wTrans _ _ _ (Cint O τ) _ _ (fun S S' => S' = ((y : Etau K τ) * ·) '' S) ?_ ?_ ?_ ?_ ?_ ?_
  · intro z S
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd ((inv z _ S).mp h1) h2
    · exact absurd ((inv z _ S).mpr h3) h1
    · rfl
  · intro z S
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd ((inv z _ S).mp h1) h2
    · exact absurd ((inv z _ S).mpr h3) h1
    · rfl
  · intro z S S' h
    subst h
    show (quo z * ·) '' (((y : Etau K τ) * ·) '' S) = ((y : Etau K τ) * ·) '' ((quo z * ·) '' S)
    rw [Set.image_image, Set.image_image]
    congr 1
    funext a
    ring
  · intro S S' h
    subst h
    have e := fixP_iff (O := O) y x S
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (e.mpr h1) h2
    · exact absurd (e.mp h3) h1
    · rfl
  · intro S _
    exact ⟨_, rfl, fun _ h => h⟩
  · intro S' _
    refine ⟨((↑y⁻¹ : Etau K τ) * ·) '' S', ?_, fun S h => ?_⟩
    · show S' = ((y : Etau K τ) * ·) '' (((↑y⁻¹ : Etau K τ) * ·) '' S')
      rw [Set.image_image]
      simp
    · subst h
      rw [Set.image_image]
      simp
end UpperTheory.V.Z.Sym.Loc
