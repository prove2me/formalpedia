-- Prove2me | solution 1 for GlobalTheory.GroupLikeDerivation.dvd_mul_of_groupLike
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:05:15.016452+00:00
-- url     : https://prove2.me/submissions/6a431d89-63c4-494d-b7d8-39f0a03ca630

import Mathlib
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_IsOpenPart
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfDivisibleCharactersStatement
import Definitions.hex_83.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSmulLeOneOfPrimitiveBoundedPowersStatement
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
import Theorems.hex_a8.hex_8e.Thm_GlobalTheory_GroupLikeDerivation_le_supNorm
import Theorems.hex_f5.hex_70.Thm_GlobalTheory_GroupLikeDerivation_supNorm_le
import Theorems.hex_b8.hex_55.Thm_GlobalTheory_GroupLikeDerivation_supNorm_nonneg
import Theorems.hex_b2.hex_73.Thm_GlobalTheory_GroupLikeDerivation_supNorm_smul
import Theorems.hex_c4.hex_94.Thm_GlobalTheory_GroupLikeDerivation_supNorm_add_le
import Theorems.hex_d4.hex_38.Thm_GlobalTheory_GroupLikeDerivation_supNorm_mul_le
import Theorems.hex_c3.hex_1e.Thm_GlobalTheory_GroupLikeDerivation_supNorm_le_of_tmul
import Theorems.hex_d0.hex_12.Thm_GlobalTheory_GroupLikeDerivation_supNorm_eq_mul
import Theorems.hex_48.hex_f2.Thm_GlobalTheory_GroupLikeDerivation_exists_supNorm_pow_le
import Theorems.hex_b8.hex_f0.Thm_GlobalTheory_GroupLikeDerivation_inlHom_mul_inrHom
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_GroupLikeDerivation_exists_isGroupLikeElem
import Theorems.hex_66.hex_a9.Thm_GlobalTheory_GroupLikeDerivation_dvd_iff_norm
import Theorems.hex_bd.hex_4e.Thm_GlobalTheory_T_isIntegral_of_divisible_characters
import Theorems.hex_e8.hex_d8.Thm_GlobalTheory_T_norm_smul_le_one_of_primitive_bounded_powers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.DIV.Cons (intO)
open TensorProduct Coalgebra WithConv
open GlobalTheory GlobalTheory.GroupLikeDerivation
namespace GlobalTheory.GroupLikeDerivation
theorem _root_.solution (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
    [IsAlgClosed C] [CharZero C] (p : ℕ) [Fact p.Prime] (hp : ‖(p : C)‖ = (p : ℝ)⁻¹)
    (A : Type) [CommRing A] [Bialgebra ↥(intO C) A] [Coalgebra.IsCocomm ↥(intO C) A]
    [Module.Finite ↥(intO C) A] [Module.Free ↥(intO C) A] (q : ↥(intO C)) (hq : q ≠ 0)
    (D : A →ₗ[↥(intO C)] ↥(intO C))
    (hD : ∀ a b : A, q ∣ D (a * b) - Coalgebra.counit (R := ↥(intO C)) a * D b -
      Coalgebra.counit (R := ↥(intO C)) b * D a)
    (hu : ∀ u : A, IsGroupLikeElem ↥(intO C) u → q ∣ D u)
    (c : ↥(intO C)) (hc : ‖(c : C)‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))) (a : A) :
    q ∣ c * D a := by
  set y : WithConv (A →ₗ[↥(intO C)] C) := (q : C)⁻¹ • extendHom ↥(intO C) C A (toConv D) with hy
  have hya : ∀ a, y.ofConv a = (q : C)⁻¹ * (D a : C) := fun _ => rfl
  have hint : IsIntegral ↥(intO C) y :=
    GlobalTheory.T.isIntegral_of_divisible_characters C (CartierDual ↥(intO C) A) _ (extendHom ↥(intO C) C A) (toConv D) q hq
      fun χ => by
        obtain ⟨u, h1, h2⟩ := exists_isGroupLikeElem χ
        rw [← h2]
        exact hu u h1
  have key := GlobalTheory.T.norm_smul_le_one_of_primitive_bounded_powers C p hp _ _ supNorm supNorm (mulHom ↥(intO C) C A)
    (inlHom ↥(intO C) C A) (inrHom ↥(intO C) C A) supNorm_smul supNorm_smul supNorm_nonneg
    supNorm_nonneg supNorm_add_le supNorm_mul_le
    (fun f => supNorm_le fun t => le_supNorm f _)
    (fun f g => supNorm_eq_mul f g _ fun a b => by rw [inlHom_mul_inrHom, extProd_tmul])
    y (exists_supNorm_pow_le hint)
    (supNorm_le_of_tmul zero_le_one fun a b => by
      have h := (dvd_iff_norm hq _).1 (hD a b)
      convert h using 2
      change y.ofConv (a * b) - (extProd y 1).ofConv (a ⊗ₜ b) - (extProd 1 y).ofConv (a ⊗ₜ b) = _
      rw [extProd_tmul, extProd_tmul, hya, hya, hya, LinearMap.convOne_apply,
        LinearMap.convOne_apply]
      change _ - _ * ((counit (R := ↥(intO C)) b : ↥(intO C)) : C) -
        ((counit (R := ↥(intO C)) a : ↥(intO C)) : C) * _ = _
      push_cast
      ring)
    c hc
  rw [dvd_iff_norm hq]
  have h : (q : C)⁻¹ * ((c * D a : ↥(intO C)) : C) = ((c : C) • y).ofConv a := by
    change _ = (c : C) * y.ofConv a
    rw [hya]
    push_cast
    ring
  rw [h]
  exact (le_supNorm _ a).trans key
end GlobalTheory.GroupLikeDerivation
