-- Prove2me | solution 1 for GlobalTheory.T.unipotent_central_coordinate_determined
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:02:59.022709+00:00
-- url     : https://prove2.me/submissions/fbdf3108-65bf-4320-8c97-016a440e0ae4

import Mathlib
import Definitions.hex_0f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCentralCoordinateDetermined
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_2a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCentralCoordinateDeterminedStatement
import Theorems.hex_e4.hex_c3.Thm_GlobalTheory_ThK_UnipDom_CoSkew_cA_inclR
import Theorems.hex_e9.hex_49.Thm_GlobalTheory_ThK_UnipDom_CoSkew_conj_conj
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_ThK_UnipDom_CoSkew_det_ne_zero
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_add_left
import Theorems.hex_3b.hex_dc.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_add_right
import Theorems.hex_91.hex_ed.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_incV
import Theorems.hex_ae.hex_3a.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_mat
import Theorems.hex_60.hex_84.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_skew
import Theorems.hex_36.hex_2c.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_smul_left
import Theorems.hex_60.hex_e0.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_smul_right
import Theorems.hex_26.hex_2b.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_sub_left
import Theorems.hex_38.hex_91.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_sub_right
import Theorems.hex_14.hex_cb.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_sum_left
import Theorems.hex_b4.hex_73.Thm_GlobalTheory_ThK_UnipDom_CoSkew_incV_add
import Theorems.hex_91.hex_50.Thm_GlobalTheory_ThK_UnipDom_CoSkew_incV_mulVec
import Theorems.hex_09.hex_f3.Thm_GlobalTheory_ThK_UnipDom_CoSkew_incV_smul
import Theorems.hex_3d.hex_5c.Thm_GlobalTheory_ThK_UnipDom_CoSkew_spans
import Theorems.hex_56.hex_b0.Thm_GlobalTheory_ThK_UnipDom_CoSkew_vecMul_incM
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
namespace GlobalTheory.ThK.UnipDom.CoSkew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem mem_gen {σ : E →ₐ[F] E} {d d₁ : ℕ} {W : Spc F E d} {H' : Plane E d d₁} {u : UA σ W.J}
    (hu : u ∈ unip σ W H') : mat u *ᵥ incV F H'.x = incV F H'.x ∧
      ∀ z, ∃ a : AE F E, mat u *ᵥ (incM F H'.ι *ᵥ z) = incM F H'.ι *ᵥ z + a • incV F H'.x := by
  let S : Subgroup (UA σ W.J) :=
    { carrier := {u | mat u *ᵥ incV F H'.x = incV F H'.x ∧
        ∀ z, ∃ a : AE F E, mat u *ᵥ (incM F H'.ι *ᵥ z) = incM F H'.ι *ᵥ z + a • incV F H'.x}
      one_mem' := ⟨by simp [mat], fun z => ⟨0, by simp [mat]⟩⟩
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        have hm : mat (a * b) = mat a * mat b := rfl
        refine ⟨by rw [hm, ← Matrix.mulVec_mulVec, hb, ha], fun z => ?_⟩
        obtain ⟨p, hp⟩ := hb' z
        obtain ⟨q, hq⟩ := ha' z
        refine ⟨q + p, ?_⟩
        rw [hm, ← Matrix.mulVec_mulVec, hp, Matrix.mulVec_add, Matrix.mulVec_smul, hq, ha, add_smul]
        abel
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        have hi : mat a⁻¹ * mat a = 1 := by simp [mat]
        have hx : mat a⁻¹ *ᵥ incV F H'.x = incV F H'.x := by
          conv_lhs => rw [← ha]
          rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
        refine ⟨hx, fun z => ?_⟩
        obtain ⟨p, hp⟩ := ha' z
        refine ⟨-p, ?_⟩
        have hz : incM F H'.ι *ᵥ z = mat a *ᵥ (incM F H'.ι *ᵥ z) - p • incV F H'.x := by rw [hp]; abel
        conv_lhs => rw [hz]
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec, Matrix.mulVec_smul, hx, neg_smul,
          sub_eq_add_neg] }
  exact (Subgroup.closure_le S).mpr (fun _ h => h) hu
end GlobalTheory.ThK.UnipDom.CoSkew
end
end
section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
namespace GlobalTheory.ThK.UnipDom.CoSkew
theorem coC_sub_conj_eq : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (r s i₀ i₁ : ℕ), IsCMExt F E σ →
    W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∃ g : (Fin d₁ → AE F E) → AE F E, Continuous g ∧
      ∀ u ∈ unip σ W H', coC σ W.J H' u - cA σ (coC σ W.J H' u) = g (coA σ W.J H' u) := by
  intro F E _ _ _ _ _ σ B d d₁ W W₁ H' r s i₀ i₁ hcm hsk had
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  have hσ := conj_conj hcm
  have hJ : ∀ i j, σ (W.J i j) = -W.J j i := fun i j => hsk.skew j i
  have hdet := det_ne_zero hsk
  choose zc sc tc hzc using fun i : Fin d => spans hsk had (Pi.single i 1)
  let Pv : (Fin d₁ → AE F E) → Fin d → AE F E := fun a i =>
    ∑ j, inclR (F := F) (AF F) (σ (zc i j)) * cA σ (a j)
  let Wv : (Fin d₁ → AE F E) → Fin d → AE F E := fun a => Pv a ᵥ* incM F W.J⁻¹
  refine ⟨fun a => -fA σ W.J (Wv a) (Wv a), ?_, ?_⟩
  · have hc : Continuous (cA σ : AE F E → AE F E) := IsModuleTopology.continuous_of_linearMap (cA σ).toLinearMap
    simp only [fA, Wv, Pv, dotProduct, Matrix.mulVec, Matrix.vecMul]
    fun_prop
  · intro u hu
    obtain ⟨hx, hι⟩ := mem_gen hu
    set X := incV F H'.x with hX
    set Y := incV F H'.y with hY
    set U := mat u with hU
    set α := coA σ W.J H' u with hα
    set c := coC σ W.J H' u with hc
    have hcdef : fA σ W.J (U *ᵥ Y) Y = c := rfl
    have hxx : fA σ W.J X X = 0 := by rw [fA_incV, had.xx, map_zero]
    have hyy : fA σ W.J Y Y = 0 := by rw [fA_incV, had.yy, map_zero]
    have hxy : fA σ W.J X Y = 1 := by rw [fA_incV, had.xy, map_one]
    have hyx : fA σ W.J Y X = -1 := by
      have := fA_skew σ W.J hσ hJ X Y
      rw [hxy, map_one] at this
      linear_combination this
    have hιy : ∀ z, fA σ W.J (incV F (H'.ι *ᵥ z)) Y = 0 := fun z => by rw [fA_incV, (had.orth z).2, map_zero]
    have hιx : ∀ z, fA σ W.J (incV F (H'.ι *ᵥ z)) X = 0 := fun z => by rw [fA_incV, (had.orth z).1, map_zero]
    have hyι : ∀ z, fA σ W.J Y (incV F (H'.ι *ᵥ z)) = 0 := fun z => by
      have := fA_skew σ W.J hσ hJ (incV F (H'.ι *ᵥ z)) Y
      rw [hιy, map_zero] at this
      linear_combination this
    have hxι : ∀ z, fA σ W.J X (incV F (H'.ι *ᵥ z)) = 0 := fun z => by
      have := fA_skew σ W.J hσ hJ (incV F (H'.ι *ᵥ z)) X
      rw [hιx, map_zero] at this
      linear_combination this
    have hUyx : fA σ W.J (U *ᵥ Y) X = -1 := by
      have := fA_mat σ W.J u Y X
      rw [← hU, hx] at this
      rw [this, hyx]
    have hxUy : fA σ W.J X (U *ᵥ Y) = 1 := by
      have := fA_mat σ W.J u X Y
      rw [← hU, hx] at this
      rw [this, hxy]
    have hUyUy : fA σ W.J (U *ᵥ Y) (U *ᵥ Y) = 0 := by rw [hU, fA_mat, hyy]
    have hyUy : fA σ W.J Y (U *ᵥ Y) = -cA σ c := by
      rw [← hcdef, fA_skew σ W.J hσ hJ, neg_neg]

    have hβ : ∀ z : Fin d₁ → E, U *ᵥ incV F (H'.ι *ᵥ z) =
        incV F (H'.ι *ᵥ z) + (∑ j, inclR (F := F) (AF F) (z j) * α j) • X := by
      intro z
      obtain ⟨a, ha⟩ := hι (incV F z)
      rw [← incV_mulVec] at ha
      rw [ha]
      congr 2
      have h1 : fA σ W.J (U *ᵥ incV F (H'.ι *ᵥ z)) Y = a := by
        rw [ha, fA_add_left, fA_smul_left, hιy, hxy]; ring
      have h2 : incV F z = ∑ j, inclR (F := F) (AF F) (z j) • Pi.single j (1 : AE F E) := by
        funext k; simp [incV, Finset.sum_apply, Pi.single_apply]
      rw [← h1, incV_mulVec, h2, Matrix.mulVec_sum, Matrix.mulVec_sum, fA_sum_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, fA_smul_left]
      rfl
    set w := U *ᵥ Y - Y - c • X with hw
    have hwX : fA σ W.J w X = 0 := by
      rw [hw, fA_sub_left, fA_sub_left, fA_smul_left, hUyx, hyx, hxx]; ring
    have hwY : fA σ W.J w Y = 0 := by
      rw [hw, fA_sub_left, fA_sub_left, fA_smul_left, hcdef, hyy, hxy]; ring
    have hwι : ∀ z : Fin d₁ → E, fA σ W.J w (incV F (H'.ι *ᵥ z)) = cA σ (∑ j, inclR (F := F) (AF F) (z j) * α j) := by
      intro z
      set β := ∑ j, inclR (F := F) (AF F) (z j) * α j
      have hpre : incV F (H'.ι *ᵥ z) = U *ᵥ (incV F (H'.ι *ᵥ z) - β • X) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hβ, hx]; abel
      have hUι : fA σ W.J (U *ᵥ Y) (incV F (H'.ι *ᵥ z)) = cA σ β := by
        rw [hpre, hU, fA_mat, fA_sub_right, fA_smul_right, hyι, hyx]; ring
      rw [hw, fA_sub_left, fA_sub_left, fA_smul_left, hUι, hyι, hxι]; ring
    have hww : c - cA σ c = -fA σ W.J w w := by
      rw [hw]
      simp only [fA_sub_left, fA_sub_right, fA_smul_left, fA_smul_right]
      rw [hUyUy, hcdef, hUyx, hyUy, hyy, hyx, hxUy, hxy, hxx]
      ring
    have hpair : w = Wv α := by
      have hinv : incM F W.J * incM F W.J⁻¹ = 1 := by
        unfold incM
        rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
        exact Matrix.map_one _ (map_zero _) (map_one _)
      have hv : w ᵥ* incM F W.J = Pv α := by
        funext i
        rw [vecMul_incM, hzc i, incV_add, incV_add, incV_smul, incV_smul, fA_add_right, fA_add_right,
          fA_smul_right, fA_smul_right, hwX, hwY, hwι]
        simp only [Pv, map_sum, map_mul, cA_inclR]
        ring
      calc w = w ᵥ* (incM F W.J * incM F W.J⁻¹) := by rw [hinv, Matrix.vecMul_one]
        _ = Wv α := by rw [← Matrix.vecMul_vecMul, hv]
    rw [hww, hpair]
end GlobalTheory.ThK.UnipDom.CoSkew
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (r s i₀ i₁ : ℕ), IsCMExt F E σ → W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∃ g : (Fin d₁ → AE F E) → AE F E, Continuous g ∧ ∀ u ∈ unip σ W H', coC σ W.J H' u - cA σ (coC σ W.J H' u) = g (coA σ W.J H' u) := by
  first | exact @GlobalTheory.ThK.UnipDom.CoSkew.coC_sub_conj_eq | exact GlobalTheory.ThK.UnipDom.CoSkew.coC_sub_conj_eq | (intros; apply GlobalTheory.ThK.UnipDom.CoSkew.coC_sub_conj_eq <;> assumption)
