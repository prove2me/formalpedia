-- Prove2me | solution 1 for GlobalTheory.NormDl.isDl_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:12:43.908123+00:00
-- url     : https://prove2.me/submissions/a987fbfa-e99d-4d39-9761-1944926ba378

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowHeckeNorm
import Theorems.hex_47.hex_01.Thm_GlobalTheory_NormDl_eOm_of_den
import Theorems.hex_56.hex_2c.Thm_GlobalTheory_NormDl_coeff_tr
import Theorems.hex_ae.hex_da.Thm_GlobalTheory_NormDl_prim_subHom
import Theorems.hex_32.hex_76.Thm_GlobalTheory_NormDl_prim_prod
import Theorems.hex_24.hex_a6.Thm_GlobalTheory_NormDl_dv_norm
import Theorems.hex_5c.hex_48.Thm_GlobalTheory_NormDl_modularTowerExp_slAction_T_pow
import Theorems.hex_d1.hex_84.Thm_GlobalTheory_NormDl_exp_sl_m
import Theorems.hex_49.hex_b4.Thm_GlobalTheory_NormDl_exists_inv_pres
import Theorems.hex_2b.hex_3d.Thm_GlobalTheory_CyclotomicQExpansion_Api_hq_eq_uq_of_isAlgClosed
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_ThAdd_dv_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue GlobalTheory.ThAdd
open scoped MatrixGroups
open GlobalTheory GlobalTheory.NormDl
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ)
namespace GlobalTheory.NormDl
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (A : ValuationSubring Ω) (l : ℕ) [Fact l.Prime] (n : ℕ) (f : X.K) (φ : HahnSeries ℚ Ω),
  X.sl (ofSL ModularGroup.T) f = f → (∀ r : ℚ, φ.coeff r ≠ 0 → r.den = 1) → IsDl X A l n 1 f φ →
  IsDl X A l n 1 (∏ j ∈ Finset.range l, X.sl (toGQ !![1, (j : ℤ); 0, (l : ℤ)]) f) (hq ε l φ) := by
  intro Ω _ _ _ ε X A l hl n f φ hf hφ h
  haveI : NeZero l := ⟨hl.out.ne_zero⟩
  obtain ⟨a, b, κ, hκ, e, pa, pb, ta, tb, c⟩ := exists_inv_pres ε X A l n f φ hf h
  have tx : ∀ x : X.K, X.sl (ofSL ModularGroup.T) x = x → subHom ε 1 1 (X.exp x) = X.exp x := fun x hx => by
    have := modularTowerExp_slAction_T_pow ε X 1 x
    rw [pow_one, hx, Nat.cast_one] at this
    exact this.symm
  have tφ : subHom ε 1 1 φ = φ := by
    ext r
    rw [coeff_tr, mul_one]
    by_cases h0 : φ.coeff r = 0
    · simp [h0]
    · rw [eOm_of_den ε (hφ r h0), one_mul]
  have hx : ∀ x : X.K, X.exp (∏ j ∈ Finset.range l, X.sl (toGQ !![1, (j : ℤ); 0, (l : ℤ)]) x) =
      ∏ j ∈ Finset.range l, subHom ε (j : ℕ) l (X.exp x) := fun x => by
    rw [map_prod]; exact Finset.prod_congr rfl fun j _ => exp_sl_m ε X j l x
  refine ⟨fun r => ?_, ∏ j ∈ Finset.range l, X.sl (toGQ !![1, (j : ℤ); 0, (l : ℤ)]) a,
    ∏ j ∈ Finset.range l, X.sl (toGQ !![1, (j : ℤ); 0, (l : ℤ)]) b, κ ^ l, pow_ne_zero _ hκ, ?_, ?_, ?_, ?_⟩
  · rw [Api.hq_eq_uq_of_isAlgClosed (NeZero.pos l) (fun r hr => by simpa using hφ r hr), Api.coeff_uq (NeZero.pos l)]
    split_ifs
    · exact h.1 _
    · exact zero_mem A
  · rw [← Finset.prod_mul_distrib]
    simp only [← map_mul, e]
    simp only [map_mul, AlgEquiv.commutes]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, map_pow]
  · rw [hx]; exact prim_prod _ fun j => prim_subHom ε _ l pa
  · rw [hx]; exact prim_prod _ fun j => prim_subHom ε _ l pb
  · rw [dv_iff, hx, hx]
    exact dv_norm ε l pa pb tφ (tx a ta) (tx b tb) c
end GlobalTheory.NormDl
