-- Prove2me | Definitions.hex_a2.hex_7b.Def_EulerChunk3641_015cbu
-- name    : EulerChunk3641_015cbu
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:43:31.896213+00:00
-- url     : https://prove2.me/theorems/a27b87f1-1c7b-5d2e-830b-9ff4033a61cc
-- title:
--   EulerChunk3641_015cbu
-- statement:
--   EulerChunk3641_015cbu is a chunk in the Euler development, successor of the published EulerChunk3641_015cau chunk. It gives the actual scalar pressure gradient result using one external word and keeping the same radius.

import Definitions.hex_b2.hex_97.Def_EulerChunk3641_015cau
section EulerChunkUnit

/-! The actual scalar pressure gradient uses one external word and keeps the same radius. -/

noncomputable section

namespace EulerPacketCylinderField

open Set Finset EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerCylinderConstantMap EulerCylinderScalarPrimitive EulerCylinderSmoothOrbit
  EulerCylinderSobolev EulerParameterWordGevrey EulerGevrey EulerPacketProfileRecursion
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]

section Path

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (p : C(K,CylinderL2 P ℝ))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))

def scalarGradientPath : C(K,LiftL2 P) := ∑ i : Fin 3,
  pathMap P (gradientComponent i) (derivativePath P (pathMap P scalarEmbed p) i.succ)

include hp in
theorem scalarGradientPath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (scalarGradientPath p)) := by
  simp only [scalarGradientPath,map_sum]
  exact ContDiff.sum (fun i _ => pathMap_orbit_contDiff P (gradientComponent i) _
    (derivativePath_orbit P (pathMap P scalarEmbed p)
      (pathMap_orbit_contDiff P scalarEmbed p hp) i.succ))

include hp in
theorem scalarGradientPath_block_bound (q n : ℕ) (a : LiftTangent) :
    block standardDirection q
        (fun b : LiftTangent => pathTranslate P b (scalarGradientPath p)) n a ≤
      3 * block standardDirection q (fun b : LiftTangent => pathTranslate P b p) (n+1) a := by
  let u := pathMap P scalarEmbed p
  have hu : ContDiff ℝ ∞ (fun b : LiftTangent => pathTranslate P b u) :=
    pathMap_orbit_contDiff P scalarEmbed p hp
  let v := fun i : Fin 3 => pathMap P (gradientComponent i) (derivativePath P u i.succ)
  have hv (i : Fin 3) : ContDiff ℝ ∞ (fun b : LiftTangent => pathTranslate P b (v i)) :=
    pathMap_orbit_contDiff P (gradientComponent i) _ (derivativePath_orbit P u hu i.succ)
  have hb (i : Fin 3) :
      block standardDirection q (fun b : LiftTangent => pathTranslate P b (v i)) n a ≤
        block standardDirection q (fun b : LiftTangent => pathTranslate P b p) (n+1) a := by
    have h₁ := pathMap_block_bound P standardDirection q (gradientComponent i)
      (derivativePath P u i.succ) (derivativePath_orbit P u hu i.succ) n a
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (gradientComponent_norm i)
      (block_nonneg standardDirection q
        (fun b : LiftTangent => pathTranslate P b (derivativePath P u i.succ)) n a))
    simp only [one_mul] at h₂
    have h₃ := h₂.trans (derivativePath_block_bound P u hu i.succ q n a)
    have h₄ := pathMap_block_bound P standardDirection q scalarEmbed p hp (n+1) a
    rw [scalarEmbed_norm,one_mul] at h₄
    exact h₃.trans h₄
  have hfun :
      (fun b : LiftTangent => pathTranslate P b (scalarGradientPath p)) =
        ∑ i : Fin 3, (fun b : LiftTangent => pathTranslate P b (v i)) := by
    funext b
    simp only [scalarGradientPath,map_sum,Finset.sum_apply,v,u]
  rw [hfun]
  have h := block_finset_sum_le standardDirection q univ
    (fun i : Fin 3 => fun b : LiftTangent => pathTranslate P b (v i)) (fun i _ => hv i) n a
  exact h.trans ((sum_le_sum (fun i _ => hb i)).trans_eq (by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]))

include hp in
theorem scalarGradientPath_majorant (q : ℕ) (R A : ℝ) (d : ℕ)
    (hb : ∀ n, block standardDirection q (fun b : LiftTangent => pathTranslate P b p) n 0 ≤
      A * majorant R d n) (n : ℕ) :
    block standardDirection q
        (fun b : LiftTangent => pathTranslate P b (scalarGradientPath p)) n 0 ≤
      (3*A) * majorant R (d+1) n := by
  have h := (scalarGradientPath_block_bound p hp q n 0).trans
    (mul_le_mul_of_nonneg_left (hb (n+1)) (by norm_num : (0 : ℝ) ≤ 3))
  exact h.trans_eq (by
    simp only [majorant,show n+1+d=n+(d+1) by omega]
    ring)

end Path

section Field

variable {T : ℝ} (raw : ScalarField) (p : C(Icc (0 : ℝ) T,CylinderL2 P ℝ))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (he : ∀ (t : Icc (0 : ℝ) T) x θ,
    raw (t,(x,θ)) = scalarPointField P p hp t (x,(θ : AddCircle P)))

theorem scalarGradientField_path :
    (scalarGradientField raw p hp he).path = scalarGradientPath p := rfl

theorem scalarGradientField_block_bound (q n : ℕ) (a : LiftTangent) :
    block standardDirection q
        (fun b : LiftTangent => pathTranslate P b (scalarGradientField raw p hp he).path) n a ≤
      3 * block standardDirection q (fun b : LiftTangent => pathTranslate P b p) (n+1) a :=
  scalarGradientPath_block_bound p hp q n a

theorem scalarGradientField_majorant (q : ℕ) (R A : ℝ) (d : ℕ)
    (hb : ∀ n, block standardDirection q (fun b : LiftTangent => pathTranslate P b p) n 0 ≤
      A * majorant R d n) (n : ℕ) :
    block standardDirection q
        (fun b : LiftTangent => pathTranslate P b (scalarGradientField raw p hp he).path) n 0 ≤
      (3*A) * majorant R (d+1) n :=
  scalarGradientPath_majorant p hp q R A d hb n

end Field

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact profile normalization of spatial derivative paths and the vector potential. -/

noncomputable section

namespace EulerCylinderPotential

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSmoothOrbit
  EulerLpCylinderTranslation EulerLpCylinderRectangular EulerCylinderAnglePrimitive
  EulerContinuousTimeWeight EulerParameterWordGevrey EulerMeanCoefficients EulerGevrey
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
private local instance : NormedAddCommGroup C(K,LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ C(K,LiftL2 P) := inferInstance

variable (g : C(K,ℝ)) (p : C(K,LiftL2 P))

theorem weighted_orbit (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (weight g p)) := by
  have he : (fun a : LiftTangent => pathTranslate P a (weight g p)) =
      fun a => weight g (pathTranslate P a p) := funext (fun a => translate_weight P g a p)
  rw [he]
  exact (weight g).contDiff.comp hp

/-- The entire spatial/angular word commutes with a time-only scalar factor. -/
theorem wordPath_weight (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
    {n : ℕ} (w : Fin n → Fin 4) :
    wordPath P (weight g p) w = weight g (wordPath P p w) := by
  have he : (fun a : LiftTangent => pathTranslate P a (weight g p)) =
      weight g ∘ (fun a : LiftTangent => pathTranslate P a p) :=
    funext (fun a => translate_weight P g a p)
  unfold wordPath
  rw [he]
  exact wordDerivative_comp_clm EulerCylinderSobolev.standardDirection (weight g)
    (fun a : LiftTangent => pathTranslate P a p) hp w 0

theorem derivativePath_weight (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
    (i : Fin 4) : derivativePath P (weight g p) i = weight g (derivativePath P p i) :=
  wordPath_weight P g p hp (fun _ : Fin 1 => i)

theorem pathPrimitive_weight : pathPrimitive P (weight g p) = weight g (pathPrimitive P p) := by
  apply ContinuousMap.ext
  intro t
  exact (EulerCylinderAnglePrimitive.primitive P).map_smul (g t) (p t)

variable (B : C(K,Space →ᵇ Space →L[ℝ] Space))

theorem fullMultiplier_weight : fullMultiplierMap P B (weight g p) =
    weight g (fullMultiplierMap P B p) := by
  apply ContinuousMap.ext
  intro t
  exact (fullOperatorMap P (B t)).map_smul (g t) (p t)

theorem potentialPath_weight : potentialPath P B (weight g p) = weight g (potentialPath P B p) := by
  unfold potentialPath
  rw [pathPrimitive_weight, fullMultiplier_weight]

theorem potentialPath_normalize (hg : ∀ t, 0 < g t) :
    potentialPath P B (normalize g hg p) = normalize g hg (potentialPath P B p) :=
  potentialPath_weight P (reciprocal g hg) p B

/-- The bound applies to the literal quotient Q/g, without any extrema or derivative of g. -/
theorem normalized_potentialPath_block_bound (hg : ∀ t, 0 < g t)
    (hB : ContDiff ℝ ∞ (translateCoefficientPath B))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (normalize g hg p)))
    {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1)
    (q : ℕ) (Rc C R D : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius ι Rc ≤ R)
    (hbB : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath B) a‖ ≤ C*majorant Rc 0 n)
    (d : ℕ) (hbp : ∀ n, block directions q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg p)) n 0 ≤ D*majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate P a (normalize g hg (potentialPath P B p))) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc C*(P*D))*majorant R d n := by
  rw [← potentialPath_normalize P g p B hg]
  exact potentialPath_block_bound P B hB (normalize g hg p) hp directions hd q Rc C R D
    hRc hC hD hR hbB d hbp n

end EulerCylinderPotential
end
end EulerChunkUnit

section EulerChunkUnit

/-! Pressure-gradient bounds after literal time-profile division, with no profile extrema or time derivative. -/

noncomputable section

namespace EulerPacketCylinderField

open Set ContinuousLinearMap Finset EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderRectangular EulerCylinderConstantMap
  EulerCylinderScalarPrimitive EulerCylinderSmoothOrbit EulerCylinderPotential
  EulerCylinderSobolev EulerParameterWordGevrey EulerGevrey EulerContinuousTimeWeight
  EulerPacketProfileRecursion
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

private theorem pathMap_timeWeight
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (g : C(K,ℝ)) (p : C(K,CylinderL2 P E)) :
    pathMap P L (weight g p) = weight g (pathMap P L p) := by
  apply ContinuousMap.ext
  intro t
  exact (map P L).map_smul (g t) (p t)

variable (p : C(K,CylinderL2 P ℝ))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))

include hp in
theorem scalarWeightedOrbit (g : C(K,ℝ)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (weight g p)) := by
  have he : (fun a : LiftTangent => pathTranslate P a (weight g p)) =
      weight g ∘ (fun a : LiftTangent => pathTranslate P a p) :=
    funext (fun a => translate_weight P g a p)
  rw [he]
  exact (weight g).contDiff.comp hp

include hp in
theorem scalarGradientPath_weight (g : C(K,ℝ)) :
    scalarGradientPath (weight g p) = weight g (scalarGradientPath p) := by
  unfold scalarGradientPath
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [pathMap_timeWeight,derivativePath_weight P g (pathMap P scalarEmbed p)
    (pathMap_orbit_contDiff P scalarEmbed p hp) i.succ,pathMap_timeWeight]

include hp in
theorem scalarGradientPath_normalize (g : C(K,ℝ)) (hg : ∀ t, 0 < g t) :
    scalarGradientPath (normalize g hg p) = normalize g hg (scalarGradientPath p) :=
  scalarGradientPath_weight p hp (reciprocal g hg)

include hp in
theorem scalarGradientPath_normalized_majorant (g : C(K,ℝ)) (hg : ∀ t, 0 < g t)
    (q : ℕ) (R A : ℝ) (d : ℕ)
    (hb : ∀ n, block standardDirection q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg p)) n 0 ≤ A*majorant R d n)
    (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg (scalarGradientPath p))) n 0 ≤
        (3*A)*majorant R (d+1) n := by
  rw [← scalarGradientPath_normalize p hp g hg]
  exact scalarGradientPath_majorant (normalize g hg p)
    (scalarWeightedOrbit p hp (reciprocal g hg)) q R A d hb n

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Profile normalization across the history/forward junction

The profile is exactly one on the history interval and the specified positive
continuous profile on the elapsed forward interval. Normalization commutes
with the actual join, without estimating either extremum of the profile.
-/

noncomputable section

namespace EulerElapsedTimePathGluing

open Set ContinuousLinearMap EulerContinuousTimeWeight EulerTimeIntervalRestriction

attribute [local instance] EulerPacketTimePathGluing.compactInterval

variable (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S)
  (g : C(Icc (0 : ℝ) (S-τ),ℝ))
  (hg0 : g ⟨0,le_rfl,sub_nonneg.mpr hτS⟩ = 1)

/-- The literal piecewise profile; no differentiability of it is required. -/
def profile : C(Icc (0 : ℝ) S,ℝ) :=
  join S τ hτ0 hτS (ContinuousMap.const _ 1) g hg0.symm

theorem profile_left (t : Icc (0 : ℝ) τ) :
    profile S τ hτ0 hτS g hg0 ⟨t,t.property.1,t.property.2.trans hτS⟩ = 1 :=
  join_left S τ hτ0 hτS (ContinuousMap.const _ 1) g hg0.symm t

theorem profile_right (t : Icc τ S) :
    profile S τ hτ0 hτS g hg0 ⟨t,hτ0.trans t.property.1,t.property.2⟩ =
      g ⟨(t : ℝ)-τ,sub_nonneg.mpr t.property.1,sub_le_sub_right t.property.2 τ⟩ :=
  join_right S τ hτ0 hτS (ContinuousMap.const _ 1) g hg0.symm t

theorem profile_pos (hg : ∀ t, 0 < g t) (t : Icc (0 : ℝ) S) :
    0 < profile S τ hτ0 hτS g hg0 t := by
  by_cases ht : (t : ℝ) ≤ τ
  · rw [profile_left S τ hτ0 hτS g hg0 ⟨t,t.property.1,ht⟩]
    norm_num
  · rw [profile_right S τ hτ0 hτS g hg0 ⟨t,(not_le.mp ht).le,t.property.2⟩]
    exact hg _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hg : ∀ t, 0 < g t)
  (u : C(Icc (0 : ℝ) τ,E)) (v : C(Icc (0 : ℝ) (S-τ),E))
  (hm : u ⟨τ,hτ0,le_rfl⟩ = v ⟨0,le_rfl,sub_nonneg.mpr hτS⟩)

include hg0 hm in
theorem normalize_match : u ⟨τ,hτ0,le_rfl⟩ =
    normalize g hg v ⟨0,le_rfl,sub_nonneg.mpr hτS⟩ := by
  simp only [EulerContinuousTimeWeight.normalize_apply,hg0,inv_one,one_smul]
  exact hm

/-- The normalized join is exactly the join of the normalized forward path. -/
theorem normalize_join :
    normalize (profile S τ hτ0 hτS g hg0) (profile_pos S τ hτ0 hτS g hg0 hg)
      (join S τ hτ0 hτS u v hm) =
        join S τ hτ0 hτS u (normalize g hg v)
          (normalize_match S τ hτ0 hτS g hg0 hg u v hm) := by
  apply ContinuousMap.ext
  intro t
  by_cases ht : (t : ℝ) ≤ τ
  · have hp := profile_left S τ hτ0 hτS g hg0 ⟨t,t.property.1,ht⟩
    have hu := join_left S τ hτ0 hτS u v hm ⟨t,t.property.1,ht⟩
    have hv := join_left S τ hτ0 hτS u (normalize g hg v)
      (normalize_match S τ hτ0 hτS g hg0 hg u v hm) ⟨t,t.property.1,ht⟩
    rw [EulerContinuousTimeWeight.normalize_apply,hp,hu,hv,inv_one,one_smul]
  · have hr : τ ≤ (t : ℝ) := (not_le.mp ht).le
    have hp := profile_right S τ hτ0 hτS g hg0 ⟨t,hr,t.property.2⟩
    have hu := join_right S τ hτ0 hτS u v hm ⟨t,hr,t.property.2⟩
    have hv := join_right S τ hτ0 hτS u (normalize g hg v)
      (normalize_match S τ hτ0 hτS g hg0 hg u v hm) ⟨t,hr,t.property.2⟩
    rw [EulerContinuousTimeWeight.normalize_apply,hp,hu,hv,EulerContinuousTimeWeight.normalize_apply]

/-- Restriction of a normalized full path to the history is unchanged. -/
theorem normalize_initial (p : C(Icc (0 : ℝ) S,E)) :
    (normalize (profile S τ hτ0 hτS g hg0) (profile_pos S τ hτ0 hτS g hg0 hg) p).comp
      (initialInclusion S τ hτS) = p.comp (initialInclusion S τ hτS) := by
  apply ContinuousMap.ext
  intro t
  change (profile S τ hτ0 hτS g hg0 ⟨t,t.property.1,t.property.2.trans hτS⟩)⁻¹ • p _ = p _
  rw [profile_left,inv_one,one_smul]

/-- Restriction of the normalized full path to the future uses exactly g. -/
theorem normalize_tail (p : C(Icc (0 : ℝ) S,E)) :
    (normalize (profile S τ hτ0 hτS g hg0) (profile_pos S τ hτ0 hτS g hg0 hg) p).comp
      (tailInclusion S τ hτ0) = normalize g hg (p.comp (tailInclusion S τ hτ0)) := by
  apply ContinuousMap.ext
  intro t
  have hright := profile_right S τ hτ0 hτS g hg0
    ⟨τ+(t : ℝ),by linarith [t.property.1],by linarith [t.property.2]⟩
  have hsub : τ+(t : ℝ)-τ = t := by ring
  simp only [hsub] at hright
  change (profile S τ hτ0 hτS g hg0 ⟨τ+t,by linarith [t.property.1],by linarith [t.property.2]⟩)⁻¹ • p _ =
    (g t)⁻¹ • p _
  rw [hright]

end EulerElapsedTimePathGluing

namespace EulerLpCylinderTranslation

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerElapsedTimePathGluing EulerContinuousTimeWeight EulerParameterWordGevrey
  EulerLpCylinderRectangular
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem normalize_orbit_contDiff {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (g : C(K,ℝ)) (hg : ∀ t, 0 < g t) (p : C(K,CylinderL2 P V))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p)) :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (normalize g hg p)) := by
  have he : (fun a => pathTranslate P a (normalize g hg p)) =
      fun a => normalize g hg (pathTranslate P a p) :=
    funext (fun a => translate_normalize P g hg a p)
  rw [he]
  exact (normalize g hg).contDiff.comp hp

/-- Profile normalization at the join preserves the exact external radius. -/
theorem normalized_join_block (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S)
    (g : C(Icc (0 : ℝ) (S-τ),ℝ)) (hg : ∀ t, 0 < g t)
    (hg0 : g ⟨0,le_rfl,sub_nonneg.mpr hτS⟩ = 1)
    (u : C(Icc (0 : ℝ) τ,CylinderL2 P V)) (v : C(Icc (0 : ℝ) (S-τ),CylinderL2 P V))
    (hm : u ⟨τ,hτ0,le_rfl⟩ = v ⟨0,le_rfl,sub_nonneg.mpr hτS⟩)
    (hu : ContDiff ℝ ∞ (fun a => pathTranslate P a u))
    (hv : ContDiff ℝ ∞ (fun a => pathTranslate P a v))
    {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (q n : ℕ) (a : LiftTangent) :
    block directions q (fun b => pathTranslate P b
      (normalize (profile S τ hτ0 hτS g hg0) (profile_pos S τ hτ0 hτS g hg0 hg)
        (join S τ hτ0 hτS u v hm))) n a ≤
      block directions q (fun b => pathTranslate P b u) n a+
        block directions q (fun b => pathTranslate P b (normalize g hg v)) n a := by
  rw [normalize_join]
  exact join_orbit_block P S τ hτ0 hτS u (normalize g hg v)
    (normalize_match S τ hτ0 hτS g hg0 hg u v hm) hu
    (normalize_orbit_contDiff P g hg v hv) directions q n a

end EulerLpCylinderTranslation
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# The joined pressure is the actual global normal-residual primitive

The two local coercivity constants may differ. Both normal functionals are
nevertheless the literal quotient by the same squared normal, so the joined
pressure equals one global bounded cylinder operator applied to the actual
forcing and velocity. This gives its estimates without any further solve.
-/

noncomputable section

namespace EulerTransversePacketJoin

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerMeanCoefficients
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpCylinderRectangular
  EulerPacketProfileRecursion EulerTransversePacketProvider EulerTimeIntervalRestriction
  EulerSourceNormalCoefficient EulerSourceNormalResidualBounds EulerCylinderScalarPrimitive
  EulerContinuousTimeWeight EulerParameterWordGevrey EulerGevrey EulerTimeLpGramGevrey
  EulerPacketCylinderField EulerCylinderSobolev
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

/-- Actual equality of the whole pressure path, including the junction. -/
theorem pressurePath_eq_source : pressurePath τ hτ hτT B G =
    sourcePressure P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
      (HistoryData.forcingPath G) (velocityPath τ hτ hτT B G) := by
  apply ContinuousMap.ext
  intro t
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    let Dh := D.initial τ hτ hτT.le
    have hN : normalFunctional Dh.normal Dh.normalLower Dh.normalLower_pos Dh.normal_lower th =
        normalFunctional D.normal D.normalLower D.normalLower_pos D.normal_lower t := by
      apply BoundedContinuousFunction.ext
      intro x
      apply ContinuousLinearMap.ext
      intro v
      erw [normalFunctional_apply]
    rw [pressurePath_left τ hτ hτT B G th]
    change primitive P (fullOperatorMap P
      (normalFunctional Dh.normal Dh.normalLower Dh.normalLower_pos Dh.normal_lower th)
      ((HistoryData.forcingPath (G.initial τ hτ hτT.le)) th-(2 : ℝ) •
        fullOperatorMap P (Dh.M.field th) (pastVelocity τ hτ hτT B G th))) =
      primitive P (fullOperatorMap P
        (normalFunctional D.normal D.normalLower D.normalLower_pos D.normal_lower t)
        ((HistoryData.forcingPath G) t-(2 : ℝ) • fullOperatorMap P (D.M.field t)
          (velocityPath τ hτ hτT B G t)))
    rw [hN,velocityPath_left τ hτ hτT B G th]
    rfl
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    let tf : Icc (0 : ℝ) (D.T-τ) :=
      ⟨(t : ℝ)-τ,sub_nonneg.mpr tr.property.1,sub_le_sub_right t.property.2 τ⟩
    let Df := D.tail τ hτ.le hτT
    have he : tailInclusion D.T τ hτ.le tf = t := by
      apply Subtype.ext
      change τ+((t : ℝ)-τ) = t
      ring
    have hN : normalFunctional Df.normal Df.normalLower Df.normalLower_pos Df.normal_lower tf =
        normalFunctional D.normal D.normalLower D.normalLower_pos D.normal_lower t := by
      apply BoundedContinuousFunction.ext
      intro x
      apply ContinuousLinearMap.ext
      intro v
      erw [normalFunctional_apply,normalFunctional_apply]
      change ⟪D.normal.field (tailInclusion D.T τ hτ.le tf) x,v⟫_ℝ/
        ‖D.normal.field (tailInclusion D.T τ hτ.le tf) x‖^2 = _
      rw [he]
    have hM : Df.M.field tf = D.M.field t := by
      change D.M.field (tailInclusion D.T τ hτ.le tf) = _
      rw [he]
    have hf : (HistoryData.forcingPath (G.tail τ hτ.le hτT)) tf = (HistoryData.forcingPath G) t := by
      change (HistoryData.forcingPath G) (tailInclusion D.T τ hτ.le tf) = _
      rw [he]
    rw [pressurePath_right τ hτ hτT B G tr]
    change primitive P (fullOperatorMap P
      (normalFunctional Df.normal Df.normalLower Df.normalLower_pos Df.normal_lower tf)
      ((HistoryData.forcingPath (G.tail τ hτ.le hτT)) tf-(2 : ℝ) •
        fullOperatorMap P (Df.M.field tf) (futureVelocity τ hτ hτT B G tf))) =
      primitive P (fullOperatorMap P
        (normalFunctional D.normal D.normalLower D.normalLower_pos D.normal_lower t)
        ((HistoryData.forcingPath G) t-(2 : ℝ) • fullOperatorMap P (D.M.field t)
          (velocityPath τ hτ hτT B G t)))
    rw [hN,hM,hf,velocityPath_right τ hτ hτT B G tr]

theorem pressurePath_normalized_eq_source
    (g : C(Icc (0 : ℝ) D.T,ℝ)) (hg : ∀ t, 0 < g t) :
    normalize g hg (pressurePath τ hτ hτT B G) =
      sourcePressure P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
        (normalize g hg (HistoryData.forcingPath G))
        (normalize g hg (velocityPath τ hτ hτT B G)) := by
  rw [pressurePath_eq_source]
  exact (sourcePressure_weight P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    (reciprocal g hg) (HistoryData.forcingPath G) (velocityPath τ hτ hτT B G)).symm

/-- Literal pressure bound from the actual normalized forcing and velocity. -/
theorem source_pressure_bound
    (g : C(Icc (0 : ℝ) D.T,ℝ)) (hg : ∀ t, 0 < g t)
    {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (Rc Cm CM Ri R Af Av : ℝ) (hRc : 0 ≤ Rc) (hCm : 0 ≤ Cm) (hCM : 0 ≤ CM)
    (hAf : 0 ≤ Af) (hAv : 0 ≤ Av) (hRi : 2*gramCost D.normalLower Cm 1*(Rc+1) ≤ Ri)
    (hR : sobolevCoefficientRadius ι (4*Ri) ≤ R)
    (hm : ∀ n t x, ‖iteratedFDeriv ℝ n (D.normal.field t : Space → Space) x‖ ≤ Cm*majorant Rc 0 n)
    (hM : ∀ n t x, ‖iteratedFDeriv ℝ n (D.M.field t : Space → Space →L[ℝ] Space) x‖ ≤ CM*majorant Rc 0 n)
    (d : ℕ)
    (hf : ∀ n, block directions q (fun a => pathTranslate P a
      (normalize g hg (HistoryData.forcingPath G))) n 0 ≤ Af*majorant R d n)
    (hv : ∀ n, block directions q (fun a => pathTranslate P a
      (normalize g hg (velocityPath τ hτ hτT B G))) n 0 ≤ Av*majorant R d n) (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize g hg (pressurePath τ hτ hτT B G))) n 0 ≤
        (P*pressureCost ι q Ri Cm CM Af Av)*majorant R d n := by
  rw [pressurePath_normalized_eq_source]
  exact sourcePressure_block_bound P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    _ _ directions hdir q
    (normalize_orbit_contDiff P g hg _ G.path_orbit)
    (normalize_orbit_contDiff P g hg _ (velocityPath_orbit τ hτ hτT B G))
    Rc Cm CM Ri R Af Av hRc hCm hCM hAf hAv hRi hR hm hM d hf hv n

theorem scalarGradientField_normalized_bound
    (g : C(Icc (0 : ℝ) D.T,ℝ)) (hg : ∀ t, 0 < g t)
    (q : ℕ) (R A : ℝ) (d : ℕ)
    (hb : ∀ n, block standardDirection q (fun a => pathTranslate P a
      (normalize g hg (pressurePath τ hτ hτT B G))) n 0 ≤ A*majorant R d n) (n : ℕ) :
    block standardDirection q (fun a => pathTranslate P a
      (normalize g hg (scalarGradientField τ hτ hτT B G).path)) n 0 ≤
        (3*A)*majorant R (d+1) n :=
  scalarGradientPath_normalized_majorant (pressurePath τ hτ hτT B G)
    (pressurePath_orbit τ hτ hτT B G) g hg q R A d hb n

end EulerTransversePacketJoin
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact scalar homogeneity of the constructed history and forward paths. -/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients

open Set ContinuousLinearMap EulerSmoothLimit EulerTimeLp EulerLpCylinderTranslation
  EulerLpCylinderRectangular EulerTransverseGramInverse

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E) (a : ℝ) (f : C(Icc (0 : ℝ) T,CylinderL2 P E))

theorem continuousVelocity_smul :
    D.velocityPath P (pathLp T D.time_pos.le (a • f)) =
      a • D.velocityPath P (pathLp T D.time_pos.le f) := by
  rw [pathLp_smul,map_smul]

theorem accelerationPath_smul : D.accelerationPath P (a • f) = a • D.accelerationPath P f := by
  apply ContinuousMap.ext
  intro t
  change gramInverse (D.frame P t) D.lower D.lower_pos (D.frame_lower P t)
    ((D.frame P t).adjoint ((a • f) t-(2 : ℝ) • D.frameDerivative P t
      (D.velocityPath P (pathLp T D.time_pos.le (a • f)) t))) =
    a • gramInverse (D.frame P t) D.lower D.lower_pos (D.frame_lower P t)
      ((D.frame P t).adjoint (f t-(2 : ℝ) • D.frameDerivative P t
        (D.velocityPath P (pathLp T D.time_pos.le f) t)))
  rw [D.continuousVelocity_smul P a f]
  simp only [ContinuousMap.smul_apply,map_smul]
  rw [smul_comm (2 : ℝ) a,← smul_sub,map_smul,map_smul]

theorem physicalVelocity_smul : D.physicalVelocity P (a • f) = a • D.physicalVelocity P f := by
  apply ContinuousMap.ext
  intro t
  change D.frame P t (D.velocityPath P (pathLp T D.time_pos.le (a • f)) t) =
    a • D.frame P t (D.velocityPath P (pathLp T D.time_pos.le f) t)
  rw [D.continuousVelocity_smul P a f,ContinuousMap.smul_apply,map_smul]

theorem physicalDerivative_smul : D.physicalDerivative P (a • f) = a • D.physicalDerivative P f := by
  apply ContinuousMap.ext
  intro t
  change D.frameDerivative P t (D.velocityPath P (pathLp T D.time_pos.le (a • f)) t)+
    D.frame P t (D.accelerationPath P (a • f) t) =
    a • (D.frameDerivative P t (D.velocityPath P (pathLp T D.time_pos.le f) t)+
      D.frame P t (D.accelerationPath P f t))
  rw [D.continuousVelocity_smul P a f,D.accelerationPath_smul P a f]
  simp only [ContinuousMap.smul_apply,map_smul,smul_add]

end EulerCylinderDirichlet.Coefficients

namespace EulerSourceCylinderEquation

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerLpCylinderTranslation
  EulerLpCylinderPaths EulerLpCylinderRectangular EulerSourceCylinderForward
  EulerSourceCylinderForcing EulerLinearDuhamel
open scoped BoundedContinuousFunction

private theorem solution_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0 : ℝ) T,X →L[ℝ] X)}
    (W : Evolution T hT B) (a : ℝ) (f : C(Icc (0 : ℝ) T,X)) (a₀ : X) :
    W.solution (a • f) (a • a₀) = a • W.solution f a₀ := by
  simp only [Evolution.solution_eq_operators, map_smul, smul_add]

variable (P : ℝ) [Fact (0 < P)] {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (S : Set Space) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothCoefficientPath (Icc (0 : ℝ) T) (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c*‖v‖^2 ≤ ‖Q.field t x v‖^2)
  (a : ℝ) (f : C(Icc (0 : ℝ) T,Supported P E S hS)) (a₀ : Supported P U S hS)

theorem coordinates_smul :
    coordinates P S hS T hT Q Q₁ c hc hQ (a • f) (a • a₀) =
      a • coordinates P S hS T hT Q Q₁ c hc hQ f a₀ := by
  unfold coordinates projectedForcing
  rw [map_smul]
  exact solution_smul (X := Supported P U S hS) _ a _ a₀

theorem velocity_smul :
    velocity P S hS T hT Q Q₁ c hc hQ (a • f) (a • a₀) =
      a • velocity P S hS T hT Q Q₁ c hc hQ f a₀ := by
  unfold velocity physicalVelocity
  rw [coordinates_smul,map_smul]

theorem velocityDerivative_smul :
    velocityDerivative P S hS T hT Q Q₁ c hc hQ (a • f) (a • a₀) =
      a • velocityDerivative P S hS T hT Q Q₁ c hc hQ f a₀ := by
  unfold velocityDerivative coordinateDerivative projectedForcing
  rw [coordinates_smul]
  simp only [map_smul,smul_add,map_add]

end EulerSourceCylinderEquation
end
end EulerChunkUnit


