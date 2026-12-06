-- Prove2me | solution 1 for GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan.span_image_good
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:37:47.283993+00:00
-- url     : https://prove2.me/submissions/6ec8af42-4a17-4bcb-b55d-577a77ed8cc5

import Mathlib
import Definitions.hex_66.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTB
import Definitions.hex_c9.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealPins
import Definitions.hex_b9.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealRec
import Definitions.hex_d3.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NMjT
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_ab.hex_d9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SemilinearExtensionBases
import Definitions.hex_fe.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FractionalBaseInclusion
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisTensor
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FractionFieldEmbeddingCompat
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_6a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsFurther
import Definitions.hex_f1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeFamilyAdoptionSecond
import Theorems.hex_3a.hex_2b.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_ext_mul
import Theorems.hex_2c.hex_f1.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_ext_one
import Theorems.hex_76.hex_08.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_ext_smul
import Theorems.hex_c6.hex_22.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_ext_sum
import Theorems.hex_b6.hex_2e.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_mem_range_iff_image
import Theorems.hex_a4.hex_46.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_mem_range_iff_type
import Theorems.hex_eb.hex_1b.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_range_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroupAverageFixedPoints
noncomputable section
open scoped TensorProduct
open Module
noncomputable section
open scoped TensorProduct
open Module NumberField
open GroupAverageFixedPoints.GlobalTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan
variable {LL O K K'' Fm WL Γ : Type} [Field LL] [CharZero LL] [AddCommGroup WL] [Module LL WL]
  [CommRing O] [Field K] [Algebra O K] [IsFractionRing O K]
  [Field K''] [Algebra O K''] [Algebra K K''] [IsScalarTower O K K'']
  [AddCommGroup Fm] [Module K Fm] [Module O Fm] [IsScalarTower O K Fm] [Group Γ] [Fintype Γ]
theorem solution (σ : LL →+* K'') (f : WL →ₛₗ[σ] K'' ⊗[O] Fm) (hinj : Function.Injective f)
    (hspan : Submodule.span K'' (Set.range f) = ⊤)
    (aF : Γ →* Module.End K Fm) (aL : Γ → Module.End LL WL)
    (hc : ∀ g x, f (aL g x) = ext O K'' (aF g) (f x))
    (P : Subgroup Γ) [Fintype P] (tL : P →* LLˣ) (tF : P →* Kˣ)
    (ht : ∀ u, σ ((tL u : LLˣ) : LL) = algebraMap K K'' ((tF u : Kˣ) : K))
    (cL : Γ → LL) (cF : Γ → K) (hcf : ∀ g, σ (cL g) = algebraMap K K'' (cF g))
    (hE : grp aF cF * grp aF cF = grp aF cF) (hcom : ∀ u : P, aF (u : Γ) * grp aF cF = grp aF cF * aF (u : Γ))
    (V : Submodule K Fm)
    (hV : ∀ x, x ∈ V ↔ ∃ y, (∀ u : P, aF (u : Γ) y = ((tF u : Kˣ) : K) • y) ∧ grp aF cF y = x)
    (Wg : Submodule LL WL)
    (hW : ∀ x, x ∈ Wg ↔ (∀ u : P, aL (u : Γ) x = ((tL u : LLˣ) : LL) • x) ∧
      x ∈ LinearMap.range (∑ g, cL g • aL g)) :
    Submodule.span K'' (f '' (Wg : Set WL)) = (V.restrictScalars O).baseChange K'' := by
  have extmul : ∀ (A B : Module.End K Fm) (z : K'' ⊗[O] Fm),
      ext O K'' (A * B) z = ext O K'' A (ext O K'' B z) := fun A B z => by rw [ext_mul]; rfl
  let aLh : Γ →* Module.End LL WL :=
    { toFun := aL
      map_one' := by
        ext x
        apply hinj
        rw [hc, map_one, ext_one]; rfl
      map_mul' := fun g h => by
        ext x
        apply hinj
        rw [hc, map_mul, extmul, Module.End.mul_apply, hc, hc] }
  have hcL : (Fintype.card P : LL) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hcK : (Fintype.card P : K) ≠ 0 := fun h => hcL (σ.injective (by
    rw [map_natCast, map_zero]
    have := congrArg (algebraMap K K'') h
    rwa [map_natCast, map_zero] at this))
  have hfE : ∀ x, f (grp aLh cL x) = ext O K'' (grp aF cF) (f x) := fun x => by
    simp only [grp, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smulₛₗ, ext_sum, ext_smul]
    exact Finset.sum_congr rfl fun g _ => by rw [hcf]; congr 1; exact hc g x
  have hfA : ∀ x, f (avg aLh P tL x) = ext O K'' (avg aF P tF) (f x) := fun x => by
    simp only [avg, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smulₛₗ, ext_sum, ext_smul]
    rw [map_inv₀, map_inv₀, map_natCast, map_natCast]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have e1 : σ ((((tL u)⁻¹ : LLˣ)) : LL) = algebraMap K K'' ((((tF u)⁻¹ : Kˣ)) : K) := by
      rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, ht]
    rw [e1]; congr 1; exact hc u x
  have hEL : grp aLh cL * grp aLh cL = grp aLh cL := by
    ext x
    apply hinj
    rw [Module.End.mul_apply, hfE, hfE, ← extmul, hE]
  have hcomL : ∀ u : P, aLh (u : Γ) * grp aLh cL = grp aLh cL * aLh (u : Γ) := fun u => by
    ext x
    apply hinj
    rw [Module.End.mul_apply, Module.End.mul_apply, hfE]
    change f (aL u _) = _
    rw [hc, hfE, ← extmul, hcom, extmul]
    change _ = ext O K'' (grp aF cF) (f (aL u x))
    rw [hc]
  have hWr : (Wg : Set WL) = LinearMap.range (grp aLh cL * avg aLh P tL) := by
    ext x
    rw [SetLike.mem_coe, hW, SetLike.mem_coe, mem_range_iff_type aLh P tL _ hcL hEL hcomL]
    rfl
  have hVr : V = LinearMap.range (grp aF cF * avg aF P tF) := by
    ext x
    rw [hV, mem_range_iff_image aF P tF _ hcK]
  have hr : LinearMap.range (ext O K'' (grp aF cF * avg aF P tF)) =
      Submodule.map (ext O K'' (grp aF cF * avg aF P tF)) (Submodule.span K'' (Set.range f)) := by
    rw [hspan, LinearMap.range_eq_map]
  rw [hWr, hVr, ← range_ext, hr, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨f y, ⟨y, rfl⟩, ?_⟩
    rw [Module.End.mul_apply, hfE, hfA, extmul]
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨_, ⟨y, rfl⟩, ?_⟩
    rw [Module.End.mul_apply, hfE, hfA, extmul]
