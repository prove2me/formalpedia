-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.OE.ortho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:34:30.261229+00:00
-- url     : https://prove2.me/submissions/ef401b19-14a8-4d2e-819f-94ea344fd534

import Definitions.hex_d2.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_NormEx
import Definitions.hex_18.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Descent
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Definitions.hex_39.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_BilinearSmul_BSmulRight
import Theorems.hex_4c.hex_aa.Thm_UpperTheory_V_Z_Sym_Loc_OE_int_star
import Theorems.hex_51.hex_95.Thm_UpperTheory_V_Z_Sym_Loc_OE_B_star
import Theorems.hex_27.hex_ad.Thm_UpperTheory_V_Z_Sym_Loc_OE_B_smul_right
import Theorems.hex_41.hex_bd.Thm_UpperTheory_V_Z_Sym_Loc_OE_step
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace UpperTheory.V.Z.Sym.Loc.OE
open IsLocalRing QuadraticAlgebra Matrix UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ : K}
private theorem eventually_abs_le_half_add_of_doubling_bounds (x : Fin 3 → Lsq K Δ) : B x 0 = 0 := by
  simp [B]
private theorem v_sub_one_add_le_v_pow_l_sub_one (L : IsLoc O Δ) (M : Submodule O (Fin 3 → Lsq K Δ))
    (hd : ∀ y, y ∈ M ↔ ∀ x ∈ M, IsInt O (B x y)) {c : Lsq K Δ} (hc : IsInt O c)
    {y : Fin 3 → Lsq K Δ} (hy : y ∈ M) : c • y ∈ M :=
  (hd _).2 fun x hx => by
    rw [B_smul_right]
    exact IsIntegral.mul (int_star L hc) ((hd y).1 hy x hx)
end UpperTheory.V.Z.Sym.Loc.OE
end

set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.OE
open IsLocalRing QuadraticAlgebra Matrix UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ : K}
namespace UpperTheory.V.Z.Sym.Loc.OE
theorem _root_.solution (L : IsLoc O Δ) (M : Submodule O (Fin 3 → Lsq K Δ)) (hfg : M.FG) (hd : ∀ y, y ∈ M ↔ ∀ x ∈ M, IsInt O (B x y)) :
    ∃ g : U3 Δ, ∀ x, x ∈ M ↔ ∀ i, IsInt O ((((g⁻¹ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) *ᵥ x) i) := by
  classical
  obtain ⟨e1, h1M, h11, -, -⟩ := step L M hfg hd M.zero_mem M.zero_mem (Or.inl rfl) (Or.inl rfl) (eventually_abs_le_half_add_of_doubling_bounds 0)
  obtain ⟨e2, h2M, h22, h21, -⟩ := step L M hfg hd h1M M.zero_mem (Or.inr h11) (Or.inl rfl) (eventually_abs_le_half_add_of_doubling_bounds e1)
  have h12 : B e1 e2 = 0 := by rw [← B_star, h21, star_zero]
  obtain ⟨e3, h3M, h33, h31, h32⟩ := step L M hfg hd h1M h2M (Or.inr h11) (Or.inr h22) h12
  have h13 : B e1 e3 = 0 := by rw [← B_star, h31, star_zero]
  have h23 : B e2 e3 = 0 := by rw [← B_star, h32, star_zero]
  let E : Fin 3 → (Fin 3 → Lsq K Δ) := ![e1, e2, e3]
  have hEM : ∀ j, E j ∈ M := by
    intro j
    fin_cases j
    · exact h1M
    · exact h2M
    · exact h3M
  have hEB : ∀ j k, B (E k) (E j) = if j = k then 1 else 0 := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp [E, h11, h22, h33, h12, h13, h23, h21, h31, h32]
  let G : Matrix (Fin 3) (Fin 3) (Lsq K Δ) := Matrix.of fun i j => E j i
  have hGG : star G * G = 1 := by
    refine Matrix.ext fun j k => ?_
    rw [Matrix.one_apply, ← hEB j k]
    simp only [Matrix.mul_apply, Matrix.star_apply, G, Matrix.of_apply, B]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hmem : G ∈ unitaryGroup (Fin 3) (Lsq K Δ) := Matrix.mem_unitaryGroup_iff'.2 hGG
  let g : U3 Δ := ⟨G, hmem⟩
  refine ⟨g, fun x => ?_⟩
  have hinv : ((g⁻¹ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) = star G := by
    rfl
  have hcoord : ∀ i, (((g⁻¹ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) *ᵥ x) i = B x (E i) := by
    intro i
    rw [hinv]
    simp only [Matrix.mulVec, dotProduct, Matrix.star_apply, G, Matrix.of_apply, B]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  simp only [hcoord]
  constructor
  · intro hx i
    exact (hd (E i)).1 (hEM i) x hx
  · intro hx
    have hGG' : G * star G = 1 := mul_eq_one_comm.1 hGG
    have hx' : x = ∑ j, B x (E j) • E j := by
      have h0 : x = G *ᵥ (star G *ᵥ x) := by rw [Matrix.mulVec_mulVec, hGG', Matrix.one_mulVec]
      conv_lhs => rw [h0]
      funext k
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, G, Matrix.of_apply,
        Matrix.star_apply, B]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
      congr 1
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [hx']
    exact M.sum_mem fun j _ => v_sub_one_add_le_v_pow_l_sub_one L M hd (hx j) (hEM j)
end UpperTheory.V.Z.Sym.Loc.OE
