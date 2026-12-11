-- Prove2me | Definitions.hex_45.hex_0a.Def_EulerChunk3641_015dbu
-- name    : EulerChunk3641_015dbu
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:57:40.433918+00:00
-- url     : https://prove2.me/theorems/450a223a-bbe2-5be9-9c2d-e2413f9e5c7c
-- title:
--   EulerChunk3641_015dbu
-- statement:
--   EulerChunk3641_015dbu is a chunk in the Euler development, following the published Def_EulerChunk3641_015dau chunk. It continues the predecessor argument.

import Definitions.hex_d4.hex_60.Def_EulerChunk3641_015dau
section EulerChunkUnit

/-! Same-radius word bounds on the actual raw-field witnesses used by the packet recursion. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set Finset ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerCylinderSobolev EulerLpCylinderTranslation
  EulerCylinderPathProduct EulerCylinderConstantMap EulerLpCylinderRectangular
  EulerParameterWordGevrey EulerGevrey EulerPacketProfileRecursion
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] {raw raw' : VectorField}

def WordBound (G : Field P T raw) (q : ℕ) (R A : ℝ) (d : ℕ) : Prop :=
  ∀ n, block standardDirection q (fun a : LiftTangent => pathTranslate P a G.path) n 0 ≤
    A*majorant R d n

variable {G : Field P T raw} {H : Field P T raw'} {q d e : ℕ} {R A B : ℝ}

theorem WordBound.transfer (h : G.WordBound q R A d) (H : Field P T raw) : H.WordBound q R A d := by
  unfold WordBound at *
  rw [← G.path_eq_of_same_raw H]
  exact h

theorem WordBound.congr (h : G.WordBound q R A d)
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw' (t,(x,θ)) = raw (t,(x,θ))) :
    (G.congr he).WordBound q R A d := h

theorem WordBound.mono_amplitude (h : G.WordBound q R A d) (hR : 0 ≤ R) (hAB : A ≤ B) :
    G.WordBound q R B d := fun n => (h n).trans
  (mul_le_mul_of_nonneg_right hAB (majorant_nonneg R hR d n))

theorem WordBound.mono_shift (h : G.WordBound q R A d) (hR : 1 ≤ R) (hA : 0 ≤ A) (hde : d ≤ e) :
    G.WordBound q R A e := fun n => (h n).trans
  (mul_le_mul_of_nonneg_left (majorant_mono_shift R hR d e n hde) hA)

theorem wordBound_zero (P T : ℝ) [Fact (0 < P)] (q : ℕ) (R : ℝ) (d : ℕ) :
    (Field.zero P T).WordBound q R 0 d := by
  intro n
  change block standardDirection q (fun a : LiftTangent => pathTranslate P a (0 : C(Icc (0 : ℝ) T,LiftL2 P))) n 0 ≤ _
  simp only [map_zero,block_zero_function,zero_mul,le_refl]

theorem WordBound.add (hG : G.WordBound q R A d) (hH : H.WordBound q R B d) :
    (G.add H).WordBound q R (A+B) d := by
  intro n
  change block standardDirection q (fun a : LiftTangent => pathTranslate P a (G.path+H.path)) n 0 ≤ _
  simp only [map_add]
  exact (block_add_le standardDirection q _ _ G.orbit H.orbit n 0).trans
    ((add_le_add (hG n) (hH n)).trans_eq (by ring))

theorem WordBound.sub (hG : G.WordBound q R A d) (hH : H.WordBound q R B d) :
    (G.sub H).WordBound q R (A+B) d := by
  intro n
  change block standardDirection q (fun a : LiftTangent => pathTranslate P a (G.path+ -H.path)) n 0 ≤ _
  simp only [map_add,map_neg]
  have h := block_sub_le standardDirection q
    (fun a : LiftTangent => pathTranslate P a G.path)
    (fun a : LiftTangent => pathTranslate P a H.path) G.orbit H.orbit n 0
  have hb := h.trans ((add_le_add (hG n) (hH n)).trans_eq
    (show A*majorant R d n+B*majorant R d n=(A+B)*majorant R d n by ring))
  have he : ((fun a : LiftTangent => pathTranslate P a G.path) -
      (fun a : LiftTangent => pathTranslate P a H.path)) =
      fun a : LiftTangent => pathTranslate P a G.path + -pathTranslate P a H.path := by
    funext a
    exact sub_eq_add_neg _ _
  rw [he] at hb
  exact hb

theorem WordBound.smul (hG : G.WordBound q R A d) (c : ℝ) :
    (G.smul c).WordBound q R (|c| * A) d := by
  intro n
  change block standardDirection q (fun a : LiftTangent => pathTranslate P a (c • G.path)) n 0 ≤ _
  simp only [map_smul]
  exact (block_smul_le standardDirection q c _ G.orbit n 0).trans
    ((mul_le_mul_of_nonneg_left (hG n) (abs_nonneg c)).trans_eq (by ring))

theorem WordBound.neg (hG : G.WordBound q R A d) : (G.neg).WordBound q R A d := by
  intro n
  have h := block_smul_le standardDirection q (-1) _ G.orbit n 0
  simp only [neg_one_smul,abs_neg,abs_one,one_mul] at h
  change block standardDirection q (fun a : LiftTangent => pathTranslate P a (-G.path)) n 0 ≤ _
  simpa only [map_neg] using h.trans (hG n)

theorem WordBound.derivative (hG : G.WordBound q R A d) (i : Fin 4) :
    (G.derivative i).WordBound q R A (d+1) :=
  derivativePath_majorant P G.path G.orbit i q R A d hG

theorem WordBound.map (hG : G.WordBound q R A d) (L : Space →L[ℝ] Space) :
    (G.map L).WordBound q R (‖L‖*A) d := by
  intro n
  exact (pathMap_block_bound P standardDirection q L G.path G.orbit n 0).trans
    ((mul_le_mul_of_nonneg_left (hG n) (norm_nonneg L)).trans_eq (by ring))

theorem wordBound_finsetSum {ι : Type*} (s : Finset ι) (f : ι → VectorField)
    (G : ∀ i, Field P T (f i)) (A : ι → ℝ)
    (h : ∀ i ∈ s, (G i).WordBound q R (A i) d) :
    (Field.finsetSum s f G).WordBound q R (∑ i ∈ s,A i) d := by
  intro n
  have he : (fun a : LiftTangent => pathTranslate P a (Field.finsetSum s f G).path) =
      ∑ i ∈ s, (fun a : LiftTangent => pathTranslate P a (G i).path) := by
    funext a
    change pathTranslate P a (∑ i ∈ s,(G i).path) = _
    simp only [map_sum,Finset.sum_apply]
  rw [he]
  exact (block_finset_sum_le standardDirection q s _ (fun i _ => (G i).orbit) n 0).trans
    ((sum_le_sum (fun i hi => h i hi n)).trans_eq (Finset.sum_mul s A (majorant R d n)).symm)

theorem WordBound.scalarProduct (hG : G.WordBound 6 R A d) (hH : H.WordBound 6 R B e)
    (L : Space →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (G.scalarProduct H L hL).WordBound 6 R (3*productBlockConstant P*A*B) (d+e) :=
  scalarProductPath_majorant P L hL G.path H.path G.orbit H.orbit R A B hR hA hB d e 0 hG hH

theorem WordBound.bilinear (hG : G.WordBound 6 R A d) (hH : H.WordBound 6 R B e)
    (L : Space →L[ℝ] Space →L[ℝ] Space) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (G.bilinear H L).WordBound 6 R (9*productBlockConstant P*‖L‖*A*B) (d+e) :=
  bilinearProductPath_majorant P L G.path H.path G.orbit H.orbit R A B hR hA hB d e 0 hG hH

theorem WordBound.spatialTransport (hG : G.WordBound 6 R A d) (hH : H.WordBound 6 R B e)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (G.spatialTransport H).WordBound 6 R (9*productBlockConstant P*A*B) (d+e+1) :=
  advectionPath_majorant P G.path H.path G.orbit H.orbit R A B hR hA hB d e 0 hG hH

theorem WordBound.multiply (hG : G.WordBound q R A d)
    {coef : EulerPacketPointJets.Domain → Space →L[ℝ] Space} (K : MatrixCoefficient T coef)
    (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hR : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hK : ∀ n a, ‖iteratedFDeriv ℝ n (EulerMeanCoefficients.translateCoefficientPath K.path) a‖ ≤
      C*majorant Rc 0 n) :
    (K.multiply G).WordBound q R (3*sobolevCoefficientAmplitude (Fin 4) q Rc C*A) d :=
  product_orbit_block_bound P K.path K.orbit standardDirection
    (fun i => by cases i using Fin.cases <;> simp [Prod.norm_def]) q
    G.path G.orbit Rc C R A hRc hC hA hR hK d hG

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual time-profile multiplication of raw cylinder witnesses and their same-radius bounds. -/

noncomputable section

namespace EulerContinuousTimeWeight

open ContinuousLinearMap

theorem weight_norm_of_pointwise {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : C(K,ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ t, |g t| ≤ C) : ‖weight (E := E) g‖ ≤ C := by
  apply opNorm_le_bound _ hC
  intro p
  apply (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg p))).mpr
  intro t
  rw [weight_apply,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (hg t) (p.norm_coe_le_norm t) (norm_nonneg _) hC

end EulerContinuousTimeWeight

namespace EulerPacketCylinderField.Field

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerCylinderSobolev EulerLpCylinderTranslation
  EulerLpCylinderRectangular EulerContinuousTimeWeight EulerCylinderPotential
  EulerParameterWordGevrey EulerGevrey EulerPacketProfileRecursion
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)

def weighted (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T,ℝ)) :
    Field P T (fun z => g (projIcc 0 T hT z.1) • raw z) :=
  ofLifted (weight g G.path) (weighted_orbit P g G.path G.orbit)
    (fun t x => g t • pointField P G.path G.orbit t x)
    (fun t => (EulerMetricTransport.smoothField_continuous P _
      (pointField_smooth P G.path G.orbit t)).const_smul (g t))
    (fun t => by
      filter_upwards [Lp.coeFn_smul (g t) (G.path t),pointField_ae P G.path G.orbit t] with x hs hp
      exact hs.trans (congrArg (g t • ·) hp))
    (fun t x θ => by rw [projIcc_of_mem hT t.property,G.raw_eq])

def normalized (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t) :
    Field P T (fun z => (g (projIcc 0 T hT z.1))⁻¹ • raw z) :=
  G.weighted hT (reciprocal g hg)

@[simp] theorem weighted_path (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T,ℝ)) :
    (G.weighted hT g).path = weight g G.path := rfl

@[simp] theorem normalized_path (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t) :
    (G.normalized hT g hg).path = normalize g hg G.path := rfl

theorem derivative_weighted_path (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T,ℝ)) (i : Fin 4) :
    ((G.weighted hT g).derivative i).path = ((G.derivative i).weighted hT g).path :=
  derivativePath_weight P g G.path G.orbit i

theorem derivative_normalized_path (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T,ℝ))
    (hg : ∀ t, 0 < g t) (i : Fin 4) :
    ((G.normalized hT g hg).derivative i).path = ((G.derivative i).normalized hT g hg).path :=
  G.derivative_weighted_path hT (reciprocal g hg) i

variable {G}

theorem WordBound.weighted {q d : ℕ} {R A : ℝ} (hG : G.WordBound q R A d)
    (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T,ℝ)) (C : ℝ) (hC : 0 ≤ C) (hg : ∀ t, |g t| ≤ C) :
    (G.weighted hT g).WordBound q R (C*A) d := by
  intro n
  have he : (fun a : LiftTangent => pathTranslate P a (G.weighted hT g).path) =
      weight g ∘ (fun a : LiftTangent => pathTranslate P a G.path) :=
    funext (fun a => translate_weight P g a G.path)
  rw [he]
  have h := block_comp_clm_le standardDirection q (weight g)
    (fun a : LiftTangent => pathTranslate P a G.path) G.orbit n 0
  have hn := h.trans (mul_le_mul_of_nonneg_right (weight_norm_of_pointwise g C hC hg)
    (block_nonneg standardDirection q (fun a : LiftTangent => pathTranslate P a G.path) n 0))
  exact hn.trans ((mul_le_mul_of_nonneg_left (hG n) hC).trans_eq (by ring))

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! Products of actual normalized fields use only the pointwise ratio of their time profiles. -/

noncomputable section

namespace EulerPacketCylinderField

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderPathProduct EulerPacketProfileRecursion
open scoped ContDiff

def productProfileRatio {K : Type*} [TopologicalSpace K]
    (g h b : C(K,ℝ)) (hb : ∀ t, 0 < b t) : C(K,ℝ) :=
  ⟨fun t => g t*h t/b t,(g.continuous.mul h.continuous).div b.continuous (fun t => (hb t).ne')⟩

@[simp] theorem productProfileRatio_apply {K : Type*} [TopologicalSpace K]
    (g h b : C(K,ℝ)) (hb : ∀ t, 0 < b t) (t : K) :
    productProfileRatio g h b hb t = g t*h t/b t := rfl

theorem productProfileRatio_abs_le {K : Type*} [TopologicalSpace K]
    (g h b : C(K,ℝ)) (hg : ∀ t, 0 ≤ g t) (hh : ∀ t, 0 ≤ h t)
    (hb : ∀ t, 0 < b t) (C : ℝ) (hC : ∀ t, g t*h t ≤ C*b t) (t : K) :
    |productProfileRatio g h b hb t| ≤ C := by
  rw [productProfileRatio_apply,abs_of_nonneg (div_nonneg (mul_nonneg (hg t) (hh t)) (hb t).le)]
  exact (div_le_iff₀ (hb t)).mpr (hC t)

namespace Field

variable {P T : ℝ} [Fact (0 < P)] {raw raw' : VectorField}
  (G : Field P T raw) (H : Field P T raw') (hT : 0 ≤ T)
  (g h b : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t) (hh : ∀ t, 0 < h t) (hb : ∀ t, 0 < b t)

theorem normalized_bilinear_path (L : Space →L[ℝ] Space →L[ℝ] Space) :
    ((G.bilinear H L).normalized hT b hb).path =
      (((G.normalized hT g hg).bilinear (H.normalized hT h hh) L).weighted hT
        (productProfileRatio g h b hb)).path := by
  apply path_eq_of_raw_eq
  intro t x θ
  change productProfileRatio g h b hb (projIcc 0 T hT t) •
    L ((g (projIcc 0 T hT t))⁻¹ • raw (t,(x,θ))) ((h (projIcc 0 T hT t))⁻¹ • raw' (t,(x,θ))) =
      (b (projIcc 0 T hT t))⁻¹ • L (raw (t,(x,θ))) (raw' (t,(x,θ)))
  rw [projIcc_of_mem hT t.property]
  simp only [productProfileRatio_apply,map_smul,smul_apply,smul_smul]
  congr 1
  field_simp [(hg t).ne',(hh t).ne',(hb t).ne']

theorem normalized_scalarProduct_path (L : Space →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    ((G.scalarProduct H L hL).normalized hT b hb).path =
      (((G.normalized hT g hg).scalarProduct (H.normalized hT h hh) L hL).weighted hT
        (productProfileRatio g h b hb)).path := by
  apply path_eq_of_raw_eq
  intro t x θ
  change productProfileRatio g h b hb (projIcc 0 T hT t) •
    (L ((g (projIcc 0 T hT t))⁻¹ • raw (t,(x,θ))) • ((h (projIcc 0 T hT t))⁻¹ • raw' (t,(x,θ)))) =
      (b (projIcc 0 T hT t))⁻¹ • (L (raw (t,(x,θ))) • raw' (t,(x,θ)))
  rw [projIcc_of_mem hT t.property]
  simp only [productProfileRatio_apply,map_smul,smul_eq_mul,smul_smul]
  congr 1
  field_simp [(hg t).ne',(hh t).ne',(hb t).ne']

theorem normalized_spatialTransport_path :
    ((G.spatialTransport H).normalized hT b hb).path =
      (((G.normalized hT g hg).spatialTransport (H.normalized hT h hh)).weighted hT
        (productProfileRatio g h b hb)).path := by
  apply path_eq_of_raw_eq
  intro t x θ
  have hd : fderiv ℝ
      (fun y : LiftTangent => (h (projIcc 0 T hT t))⁻¹ • raw' (t,y)) (x,θ) =
        (h t)⁻¹ • fderiv ℝ (fun y : LiftTangent => raw' (t,y)) (x,θ) := by
    rw [projIcc_of_mem hT t.property]
    exact (((H.raw_smooth t).differentiable (by simp) (x,θ)).hasFDerivAt.const_smul (h t)⁻¹).fderiv
  change productProfileRatio g h b hb (projIcc 0 T hT t) •
    fderiv ℝ (fun y : LiftTangent => (h (projIcc 0 T hT t))⁻¹ • raw' (t,y)) (x,θ)
      ((g (projIcc 0 T hT t))⁻¹ • raw (t,(x,θ)),0) =
        (b (projIcc 0 T hT t))⁻¹ • fderiv ℝ (fun y : LiftTangent => raw' (t,y)) (x,θ) (raw (t,(x,θ)),0)
  rw [hd,projIcc_of_mem hT t.property]
  have ha : ((g t)⁻¹ • raw (t,(x,θ)),(0 : ℝ)) = (g t)⁻¹ • (raw (t,(x,θ)),(0 : ℝ)) := by simp
  rw [ha]
  simp only [productProfileRatio_apply,smul_apply,map_smul,smul_smul]
  congr 1
  field_simp [(hg t).ne',(hh t).ne',(hb t).ne']

variable {G H g h b hg hh hb}

theorem WordBound.normalized_bilinear {R A B : ℝ} {d e : ℕ}
    (hG : (G.normalized hT g hg).WordBound 6 R A d)
    (hH : (H.normalized hT h hh).WordBound 6 R B e)
    (L : Space →L[ℝ] Space →L[ℝ] Space) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (C : ℝ) (hC : 0 ≤ C) (hprofile : ∀ t, |productProfileRatio g h b hb t| ≤ C) :
    ((G.bilinear H L).normalized hT b hb).WordBound 6 R
      (C*(9*productBlockConstant P*‖L‖*A*B)) (d+e) := by
  have hbound := (hG.bilinear hH L hR hA hB).weighted hT (productProfileRatio g h b hb) C hC hprofile
  unfold WordBound at *
  rw [G.normalized_bilinear_path H hT g h b hg hh hb L]
  exact hbound

theorem WordBound.normalized_scalarProduct {R A B : ℝ} {d e : ℕ}
    (hG : (G.normalized hT g hg).WordBound 6 R A d)
    (hH : (H.normalized hT h hh).WordBound 6 R B e)
    (L : Space →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (C : ℝ) (hC : 0 ≤ C) (hprofile : ∀ t, |productProfileRatio g h b hb t| ≤ C) :
    ((G.scalarProduct H L hL).normalized hT b hb).WordBound 6 R
      (C*(3*productBlockConstant P*A*B)) (d+e) := by
  have hbound := (hG.scalarProduct hH L hL hR hA hB).weighted hT (productProfileRatio g h b hb) C hC hprofile
  unfold WordBound at *
  rw [G.normalized_scalarProduct_path H hT g h b hg hh hb L hL]
  exact hbound

theorem WordBound.normalized_spatialTransport {R A B : ℝ} {d e : ℕ}
    (hG : (G.normalized hT g hg).WordBound 6 R A d)
    (hH : (H.normalized hT h hh).WordBound 6 R B e)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (C : ℝ) (hC : 0 ≤ C) (hprofile : ∀ t, |productProfileRatio g h b hb t| ≤ C) :
    ((G.spatialTransport H).normalized hT b hb).WordBound 6 R
      (C*(9*productBlockConstant P*A*B)) (d+e+1) := by
  have hbound := (hG.spatialTransport hH hR hA hB).weighted hT (productProfileRatio g h b hb) C hC hprofile
  unfold WordBound at *
  rw [G.normalized_spatialTransport_path H hT g h b hg hh hb]
  exact hbound

end Field
end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact time-profile bookkeeping for the high, mean, and previous-corrector terms. -/

namespace EulerPacketTimeProfile

def meanScale (H : ℝ) (p : ℕ) : ℝ := H^(2*p-2)
def highScale (γ H : ℝ) (p : ℕ) : ℝ := γ*meanScale H p

theorem meanScale_pos (H : ℝ) (hH : 0 < H) (p : ℕ) : 0 < meanScale H p := pow_pos hH _
theorem highScale_pos (γ H : ℝ) (hγ : 0 < γ) (hH : 0 < H) (p : ℕ) :
    0 < highScale γ H p := mul_pos hγ (meanScale_pos H hH p)

theorem meanScale_mono (H : ℝ) (hH : 1 ≤ H) {i j : ℕ} (hij : i ≤ j) :
    meanScale H i ≤ meanScale H j :=
  pow_le_pow_right₀ hH (by omega : 2*i-2 ≤ 2*j-2)

theorem highScale_mono (γ H : ℝ) (hγ : 0 ≤ γ) (hH : 1 ≤ H) {i j : ℕ} (hij : i ≤ j) :
    highScale γ H i ≤ highScale γ H j :=
  mul_le_mul_of_nonneg_left (meanScale_mono H hH hij) hγ

theorem meanScale_slow_identity (H : ℝ) (i j p : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) :
    meanScale H i*meanScale H j*H^2 = meanScale H p := by
  simp only [meanScale,← pow_add]
  congr 1
  omega

theorem slow_mean_mean (H : ℝ) (hH : 1 ≤ H) (i j p : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) :
    meanScale H i*meanScale H j ≤ meanScale H p := by
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  have hs : (1 : ℝ) ≤ H^2 := by nlinarith
  calc
    _ ≤ (meanScale H i*meanScale H j)*H^2 :=
      le_mul_of_one_le_right (mul_nonneg (pow_nonneg hH0 _) (pow_nonneg hH0 _)) hs
    _ = _ := meanScale_slow_identity H i j p hi hj hp

theorem slow_high_high_mean (γ H : ℝ) (hγ : 0 ≤ γ) (hγH : γ ≤ H) (hH : 1 ≤ H)
    (i j p : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) :
    highScale γ H i*highScale γ H j ≤ meanScale H p := by
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  calc
    _ = γ^2*(meanScale H i*meanScale H j) := by unfold highScale; ring
    _ ≤ H^2*(meanScale H i*meanScale H j) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ hγH 2)
        (mul_nonneg (pow_nonneg hH0 _) (pow_nonneg hH0 _))
    _ = meanScale H i*meanScale H j*H^2 := by ring
    _ = _ := meanScale_slow_identity H i j p hi hj hp

theorem slow_high_high_high (γ H : ℝ) (hγ : 0 ≤ γ) (hγH : γ ≤ H) (hH : 1 ≤ H)
    (i j p : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) :
    highScale γ H i*highScale γ H j ≤ highScale γ H p := by
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  have hh : H ≤ H^2 := by nlinarith
  have hγ2 : γ^2 ≤ γ*H^2 := by nlinarith [mul_nonneg hγ (sub_nonneg.mpr (hγH.trans hh))]
  calc
    _ = γ^2*(meanScale H i*meanScale H j) := by unfold highScale; ring
    _ ≤ (γ*H^2)*(meanScale H i*meanScale H j) :=
      mul_le_mul_of_nonneg_right hγ2 (mul_nonneg (pow_nonneg hH0 _) (pow_nonneg hH0 _))
    _ = γ*(meanScale H i*meanScale H j*H^2) := by ring
    _ = _ := congrArg (γ * ·) (meanScale_slow_identity H i j p hi hj hp)

theorem slow_mean_high_high (γ H : ℝ) (hγ : 0 ≤ γ) (hH : 1 ≤ H)
    (i j p : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) :
    meanScale H i*highScale γ H j ≤ highScale γ H p := by
  have h := mul_le_mul_of_nonneg_left (slow_mean_mean H hH i j p hi hj hp) hγ
  simpa only [highScale,mul_left_comm] using h

theorem slow_mean_high_mean (γ H : ℝ) (hγ : 0 ≤ γ) (hγH : γ ≤ H) (hH : 1 ≤ H)
    (i j p : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) :
    meanScale H i*highScale γ H j ≤ meanScale H p := by
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  have hh : γ ≤ H^2 := by nlinarith
  calc
    _ = γ*(meanScale H i*meanScale H j) := by unfold highScale; ring
    _ ≤ H^2*(meanScale H i*meanScale H j) :=
      mul_le_mul_of_nonneg_right hh (mul_nonneg (pow_nonneg hH0 _) (pow_nonneg hH0 _))
    _ = meanScale H i*meanScale H j*H^2 := by ring
    _ = _ := meanScale_slow_identity H i j p hi hj hp

theorem fast_mean_high (γ H : ℝ) (i j p : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p+1) :
    meanScale H i*highScale γ H j = highScale γ H p := by
  unfold highScale meanScale
  rw [mul_left_comm,← pow_add]
  congr 1
  congr 1
  omega

theorem fast_corrector_high_mean (γ H : ℝ) (hγ : 0 ≤ γ) (hγH : γ ≤ H) (hH : 1 ≤ H)
    (i j p : ℕ) (hi : 2 ≤ i) (hj : 1 ≤ j) (hp : i+j=p+1) :
    highScale γ H (i-1)*highScale γ H j ≤ meanScale H p :=
  slow_high_high_mean γ H hγ hγH hH (i-1) j p (by omega) hj (by omega)

theorem fast_corrector_high_high (γ H : ℝ) (hγ : 0 ≤ γ) (hγH : γ ≤ H) (hH : 1 ≤ H)
    (i j p : ℕ) (hi : 2 ≤ i) (hj : 1 ≤ j) (hp : i+j=p+1) :
    highScale γ H (i-1)*highScale γ H j ≤ highScale γ H p :=
  slow_high_high_high γ H hγ hγH hH (i-1) j p (by omega) hj (by omega)

theorem fast_corrector_corrector_mean (γ H : ℝ) (hγ : 0 ≤ γ) (hγH : γ ≤ H) (hH : 1 ≤ H)
    (i j p : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j) (hp : i+j=p+1) :
    highScale γ H (i-1)*highScale γ H (j-1) ≤ meanScale H p :=
  (slow_high_high_mean γ H hγ hγH hH (i-1) (j-1) (p-1) (by omega) (by omega) (by omega)).trans
    (meanScale_mono H hH (Nat.sub_le p 1))

theorem fast_corrector_corrector_high (γ H : ℝ) (hγ : 0 ≤ γ) (hγH : γ ≤ H) (hH : 1 ≤ H)
    (i j p : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j) (hp : i+j=p+1) :
    highScale γ H (i-1)*highScale γ H (j-1) ≤ highScale γ H p :=
  (slow_high_high_high γ H hγ hγH hH (i-1) (j-1) (p-1) (by omega) (by omega) (by omega)).trans
    (highScale_mono γ H hγ hH (Nat.sub_le p 1))

theorem previous_linear_mean (γ H : ℝ) (hγ : 0 ≤ γ) (hγH : γ ≤ H) (hH : 1 ≤ H)
    (p : ℕ) (hp : 2 ≤ p) : highScale γ H (p-1) ≤ meanScale H p := by
  have h := slow_mean_high_mean γ H hγ hγH hH 1 (p-1) p (by omega) (by omega) (by omega)
  simpa only [meanScale,show 2*1-2=0 by omega,pow_zero,one_mul] using h

end EulerPacketTimeProfile
end EulerChunkUnit

section EulerChunkUnit

/-! Linear operations and spatial derivatives of actual profile-normalized packet fields. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set Finset ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerCylinderSobolev EulerLpCylinderTranslation
  EulerCylinderAngleAverage EulerContinuousTimeWeight EulerCylinderPotential
  EulerParameterWordGevrey EulerGevrey EulerPacketProfileRecursion
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] {raw raw' : VectorField}
  {G : Field P T raw} {H : Field P T raw'}

theorem WordBound.of_path_eq {q d : ℕ} {R A : ℝ} (hG : G.WordBound q R A d)
    (H : Field P T raw') (he : H.path = G.path) : H.WordBound q R A d := by
  unfold WordBound at *
  rw [he]
  exact hG

variable (G H) (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)

theorem normalized_add_path : ((G.add H).normalized hT g hg).path =
    ((G.normalized hT g hg).add (H.normalized hT g hg)).path :=
  (normalize g hg).map_add G.path H.path

theorem normalized_sub_path : ((G.sub H).normalized hT g hg).path =
    ((G.normalized hT g hg).sub (H.normalized hT g hg)).path := by
  change normalize g hg (G.path + -H.path) = normalize g hg G.path + -normalize g hg H.path
  rw [map_add,map_neg]

theorem normalized_neg_path : (G.neg.normalized hT g hg).path = (G.normalized hT g hg).neg.path :=
  (normalize g hg).map_neg G.path

theorem normalized_multiply_path
    {coef : EulerPacketPointJets.Domain → Space →L[ℝ] Space} (K : MatrixCoefficient T coef) :
    ((K.multiply G).normalized hT g hg).path = (K.multiply (G.normalized hT g hg)).path :=
  (fullMultiplier_weight P (reciprocal g hg) G.path K.path).symm

theorem normalized_finsetSum_path {ι : Type*} (s : Finset ι) (f : ι → VectorField)
    (W : ∀ i, Field P T (f i)) :
    ((Field.finsetSum s f W).normalized hT g hg).path =
      (Field.finsetSum s (fun i z => (g (projIcc 0 T hT z.1))⁻¹ • f i z)
        (fun i => (W i).normalized hT g hg)).path :=
  map_sum (normalize g hg) (fun i => (W i).path) s

variable {G H g hg}

theorem WordBound.normalized_add {q d : ℕ} {R A B : ℝ}
    (hG : (G.normalized hT g hg).WordBound q R A d)
    (hH : (H.normalized hT g hg).WordBound q R B d) :
    ((G.add H).normalized hT g hg).WordBound q R (A+B) d :=
  (hG.add hH).of_path_eq _ (G.normalized_add_path H hT g hg)

theorem WordBound.normalized_sub {q d : ℕ} {R A B : ℝ}
    (hG : (G.normalized hT g hg).WordBound q R A d)
    (hH : (H.normalized hT g hg).WordBound q R B d) :
    ((G.sub H).normalized hT g hg).WordBound q R (A+B) d :=
  (hG.sub hH).of_path_eq _ (G.normalized_sub_path H hT g hg)

theorem WordBound.normalized_neg {q d : ℕ} {R A : ℝ}
    (hG : (G.normalized hT g hg).WordBound q R A d) :
    (G.neg.normalized hT g hg).WordBound q R A d :=
  hG.neg.of_path_eq _ (G.normalized_neg_path hT g hg)

theorem WordBound.normalized_derivative {q d : ℕ} {R A : ℝ}
    (hG : (G.normalized hT g hg).WordBound q R A d) (i : Fin 4) :
    ((G.derivative i).normalized hT g hg).WordBound q R A (d+1) :=
  (hG.derivative i).of_path_eq _ (G.derivative_normalized_path hT g hg i).symm

theorem WordBound.normalized_multiply {q d : ℕ} {R A : ℝ}
    (hG : (G.normalized hT g hg).WordBound q R A d)
    {coef : EulerPacketPointJets.Domain → Space →L[ℝ] Space} (K : MatrixCoefficient T coef)
    (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hR : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hK : ∀ n a, ‖iteratedFDeriv ℝ n (EulerMeanCoefficients.translateCoefficientPath K.path) a‖ ≤
      C*majorant Rc 0 n) :
    ((K.multiply G).normalized hT g hg).WordBound q R
      (3*sobolevCoefficientAmplitude (Fin 4) q Rc C*A) d :=
  (hG.multiply K Rc C hRc hC hA hR hK).of_path_eq _ (G.normalized_multiply_path hT g hg K)

theorem wordBound_normalized_finsetSum {ι : Type*} (s : Finset ι) (f : ι → VectorField)
    (W : ∀ i, Field P T (f i)) (q : ℕ) (R : ℝ) (d : ℕ) (A : ι → ℝ)
    (hW : ∀ i ∈ s, ((W i).normalized hT g hg).WordBound q R (A i) d) :
    ((Field.finsetSum s f W).normalized hT g hg).WordBound q R (∑ i ∈ s,A i) d :=
  (wordBound_finsetSum s _ (fun i => (W i).normalized hT g hg) A hW).of_path_eq _
    (normalized_finsetSum_path hT g hg s f W)

theorem WordBound.angleMean {q d : ℕ} {R A : ℝ} (hG : G.WordBound q R A d) :
    G.angleMean.WordBound q R A d := by
  intro n
  have he : (fun a : LiftTangent => pathTranslate P a G.angleMean.path) =
      (pathAverage P) ∘ (fun a : LiftTangent => pathTranslate P a G.path) :=
    funext (fun a => (pathAverage_translation P a G.path).symm)
  rw [he]
  have h := block_comp_clm_le standardDirection q (pathAverage P)
    (fun a : LiftTangent => pathTranslate P a G.path) G.orbit n 0
  have hb := h.trans (mul_le_mul_of_nonneg_right (pathAverage_norm P)
    (block_nonneg standardDirection q (fun a : LiftTangent => pathTranslate P a G.path) n 0))
  simpa only [one_mul] using hb.trans (by simpa only [one_mul] using hG n)

variable (G g hg)

theorem normalized_angleMean_path : (G.angleMean.normalized hT g hg).path =
    (G.normalized hT g hg).angleMean.path := by
  apply ContinuousMap.ext
  intro t
  exact ((average P).map_smul ((g t)⁻¹) (G.path t)).symm

variable {G g hg}

theorem WordBound.normalized_angleMean {q d : ℕ} {R A : ℝ}
    (hG : (G.normalized hT g hg).WordBound q R A d) :
    (G.angleMean.normalized hT g hg).WordBound q R A d :=
  hG.angleMean.of_path_eq _ (G.normalized_angleMean_path hT g hg)

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! Uniform shift room for the recursive packet estimates in the manuscript. -/


namespace EulerPacketShiftArithmetic

def highShift (p : ℕ) : ℕ := 100*p-80
def meanShift (p : ℕ) : ℕ := 100*p-140
def highForceShift (p : ℕ) : ℕ := highShift p-10
def meanForceShift (p : ℕ) : ℕ := meanShift p-10

theorem primary_shift : highShift 1=20 := rfl

theorem slow_high_high_room (i j p : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) :
    highShift i+highShift j+2+8 ≤ meanForceShift p := by
  dsimp only [highShift, meanShift, meanForceShift]
  omega

theorem slow_mean_high_room (i j p : ℕ) (hi : 2 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) :
    meanShift i+highShift j+2+8 ≤ meanForceShift p := by
  dsimp only [highShift, meanShift, meanForceShift]
  omega

theorem slow_mean_mean_room (i j p : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j) (hp : i+j=p) :
    meanShift i+meanShift j+2+8 ≤ meanForceShift p := by
  dsimp only [meanShift, meanForceShift]
  omega

theorem fast_mean_high_room (i j p : ℕ) (hi : 2 ≤ i) (hj : 1 ≤ j) (hp : i+j=p+1) :
    meanShift i+highShift j+2+8 ≤ highForceShift p := by
  dsimp only [highShift, meanShift, highForceShift]
  omega

theorem fast_corrector_high_room (i j p : ℕ) (hi : 2 ≤ i) (hj : 1 ≤ j) (hp : i+j=p+1) :
    highShift (i-1)+highShift j+2+8 ≤ meanForceShift p := by
  dsimp only [highShift, meanShift, meanForceShift]
  omega

theorem fast_corrector_corrector_room (i j p : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hp : i+j=p+1) :
    highShift (i-1)+highShift (j-1)+2+8 ≤ meanForceShift p := by
  dsimp only [highShift, meanShift, meanForceShift]
  omega

theorem previous_linear_room (p : ℕ) (hp : 2 ≤ p) :
    highShift (p-1)+2+8 ≤ meanForceShift p := by
  dsimp only [highShift, meanShift, meanForceShift]
  omega

theorem mean_force_le_high_force (p : ℕ) : meanForceShift p ≤ highForceShift p := by
  dsimp only [highShift, meanShift, meanForceShift, highForceShift]
  omega

theorem force_shift_dominates_grade (p : ℕ) (hp : 2 ≤ p) :
    25*p ≤ meanForceShift p ∧ 25*p ≤ highForceShift p := by
  dsimp only [highShift, meanShift, meanForceShift, highForceShift]
  omega

end EulerPacketShiftArithmetic
end EulerChunkUnit


