-- Prove2me | Definitions.hex_c3.hex_f6.Def_EulerChunk3641_016bu
-- name    : EulerChunk3641_016bu
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:35:24.095738+00:00
-- url     : https://prove2.me/theorems/c3f6fbc0-31eb-557c-b263-9910e87b9548
-- title:
--   EulerChunk3641_016bu
-- statement:
--   EulerChunk3641_016bu is a chunk in the Euler development, the 016b successor importing only the published Def_EulerChunk3641_016au module. It develops the exact time-profile normalization of the actual slow curl and its time derivative for the cylinder field argument.

import Definitions.hex_7b.hex_72.Def_EulerChunk3641_016au
section EulerChunkUnit

/-! Exact time-profile normalization of the actual slow curl and its time derivative. -/

noncomputable section

namespace EulerCylinderSlowCurl

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerCylinderSobolev EulerLpCylinderTranslation
  EulerLpCylinderRectangular EulerMeanCoefficients EulerPacketPiola
  EulerParameterWordGevrey EulerGevrey EulerContinuousTimeWeight EulerCylinderPotential
open scoped ContDiff BoundedContinuousFunction

section General

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
private local instance : NormedAddCommGroup C(K,LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ C(K,LiftL2 P) := inferInstance

variable (g : C(K,ℝ)) (G : C(K,Space →ᵇ Space →L[ℝ] Space))
  (p : C(K,LiftL2 P)) (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))

include hp in
theorem term_weight (i : Fin 3) : term P G (weight g p) i = weight g (term P G p i) := by
  unfold term
  rw [derivativePath_weight P g p hp i.succ, fullMultiplier_weight]

include hp in
theorem path_weight : path P G (weight g p) = weight g (path P G p) := by
  unfold path
  simp_rw [term_weight P g G p hp]
  exact (map_sum (weight g) _ _).symm

include hp in
theorem path_normalize (hg : ∀ t, 0 < g t) :
    path P G (normalize g hg p) = normalize g hg (path P G p) :=
  path_weight P (reciprocal g hg) G p hp

include hp in
/-- The literal normalized curl has the same radius, with one spatial derivative. -/
theorem normalized_path_block_bound (hg : ∀ t, 0 < g t)
    (hG : ContDiff ℝ ∞ (translateCoefficientPath G))
    (q : ℕ) (Rc C R D : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hbG : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath G) a‖ ≤ C*majorant Rc 0 n)
    (d : ℕ) (hbp : ∀ n, block standardDirection q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg p)) n 0 ≤ D*majorant R d n)
    (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg (path P G p))) n 0 ≤
      (9*sobolevCoefficientAmplitude (Fin 4) q Rc C*D)*majorant R (d+1) n := by
  rw [← path_normalize P g G p hp hg]
  exact path_block_bound P G hG (normalize g hg p)
    (weighted_orbit P (reciprocal g hg) p hp) q Rc C R D hRc hC hD hR hbG d hbp n

end General

section Time

variable (P : ℝ) [Fact (0 < P)] (T : ℝ)
  (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
  (G G₁ : C(Icc (0 : ℝ) T,Space →ᵇ Space →L[ℝ] Space))
  (p f : C(Icc (0 : ℝ) T,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a f))

include hp hf in
/-- This is C_t/g, so no derivative or extremum of the profile is needed. -/
theorem derivative_normalize :
    normalize g hg (derivative P T G G₁ p f) =
      derivative P T G G₁ (normalize g hg p) (normalize g hg f) := by
  unfold derivative EulerContinuousTimeWeight.normalize
  rw [map_add, path_weight P (reciprocal g hg) G₁ p hp,
    path_weight P (reciprocal g hg) G f hf]

include hp hf in
theorem normalized_derivative_block_bound
    (hG : ContDiff ℝ ∞ (translateCoefficientPath G))
    (hG₁ : ContDiff ℝ ∞ (translateCoefficientPath G₁))
    (q : ℕ) (Rc C R D : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hbG : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath G) a‖ ≤ C*majorant Rc 0 n)
    (hbG₁ : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath G₁) a‖ ≤ C*majorant Rc 0 n)
    (d : ℕ)
    (hbp : ∀ n, block standardDirection q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg p)) n 0 ≤ D*majorant R d n)
    (hbf : ∀ n, block standardDirection q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg f)) n 0 ≤ D*majorant R d n)
    (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg (derivative P T G G₁ p f))) n 0 ≤
      (18*sobolevCoefficientAmplitude (Fin 4) q Rc C*D)*majorant R (d+1) n := by
  rw [derivative_normalize P T g hg G G₁ p f hp hf]
  exact derivative_block_bound P T G G₁ hG hG₁ (normalize g hg p) (normalize g hg f)
    (weighted_orbit P (reciprocal g hg) p hp) (weighted_orbit P (reciprocal g hg) f hf)
    q Rc C R D hRc hC hD hR hbG hbG₁ d hbp hbf n

end Time

end EulerCylinderSlowCurl
end
end EulerChunkUnit

section EulerChunkUnit

/-! Same-radius bounds and literal profile normalization for the constructed potential time derivative. -/

noncomputable section

namespace EulerCylinderPotential

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerMeanCoefficients
  EulerParameterWordGevrey EulerGevrey EulerContinuousTimeWeight
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] (T : ℝ)
  (B B₁ : C(Icc (0 : ℝ) T,Space →ᵇ Space →L[ℝ] Space))
  (hB : ContDiff ℝ ∞ (translateCoefficientPath B))
  (hB₁ : ContDiff ℝ ∞ (translateCoefficientPath B₁))
  (p f : C(Icc (0 : ℝ) T,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a f))

private local instance : NormedAddCommGroup (LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ (LiftL2 P) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,LiftL2 P) := inferInstance

include hB hB₁ hp hf in
theorem potentialDerivative_block_bound {ι : Type*} [Fintype ι]
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (Rc C R D : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius ι Rc ≤ R)
    (hbB : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath B) a‖ ≤ C*majorant Rc 0 n)
    (hbB₁ : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath B₁) a‖ ≤ C*majorant Rc 0 n)
    (d : ℕ)
    (hbp : ∀ n, block directions q (fun a : LiftTangent => pathTranslate P a p) n 0 ≤ D*majorant R d n)
    (hbf : ∀ n, block directions q (fun a : LiftTangent => pathTranslate P a f) n 0 ≤ D*majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent =>
      pathTranslate P a (potentialDerivative P T B B₁ p f)) n 0 ≤
      (6*sobolevCoefficientAmplitude ι q Rc C*(P*D))*majorant R d n := by
  have he : (fun a : LiftTangent => pathTranslate P a (potentialDerivative P T B B₁ p f)) =
      (fun a : LiftTangent => pathTranslate P a (potentialPath P B₁ p)) +
        (fun a : LiftTangent => pathTranslate P a (potentialPath P B f)) := by
    funext a
    exact map_add (pathTranslate P a) _ _
  rw [he]
  have hs := block_add_le directions q _ _
    (potentialPath_orbit P B₁ hB₁ p hp) (potentialPath_orbit P B hB f hf) n (0 : LiftTangent)
  have h₁ := potentialPath_block_bound P B₁ hB₁ p hp directions hd q
    Rc C R D hRc hC hD hR hbB₁ d hbp n
  have h₂ := potentialPath_block_bound P B hB f hf directions hd q
    Rc C R D hRc hC hD hR hbB d hbf n
  exact (hs.trans (add_le_add h₁ h₂)).trans_eq (by ring)

theorem potentialDerivative_normalize (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t) :
    normalize g hg (potentialDerivative P T B B₁ p f) =
      potentialDerivative P T B B₁ (normalize g hg p) (normalize g hg f) := by
  unfold potentialDerivative EulerContinuousTimeWeight.normalize
  rw [map_add, potentialPath_weight P (reciprocal g hg) p B₁,
    potentialPath_weight P (reciprocal g hg) f B]

include hB hB₁ hp hf in
/-- Estimate Q_t/g from A/g and A_t/g, without differentiating the profile g. -/
theorem normalized_potentialDerivative_block_bound
    (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (Rc C R D : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius ι Rc ≤ R)
    (hbB : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath B) a‖ ≤ C*majorant Rc 0 n)
    (hbB₁ : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath B₁) a‖ ≤ C*majorant Rc 0 n)
    (d : ℕ)
    (hbp : ∀ n, block directions q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg p)) n 0 ≤ D*majorant R d n)
    (hbf : ∀ n, block directions q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg f)) n 0 ≤ D*majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent =>
      pathTranslate P a (normalize g hg (potentialDerivative P T B B₁ p f))) n 0 ≤
      (6*sobolevCoefficientAmplitude ι q Rc C*(P*D))*majorant R d n := by
  rw [potentialDerivative_normalize]
  exact potentialDerivative_block_bound P T B B₁ hB hB₁
    (normalize g hg p) (normalize g hg f)
    (weighted_orbit P (reciprocal g hg) p hp) (weighted_orbit P (reciprocal g hg) f hf)
    directions hd q Rc C R D hRc hC hD hR hbB hbB₁ d hbp hbf n

end EulerCylinderPotential
end
end EulerChunkUnit

section EulerChunkUnit

/-! Same-radius estimates for the actual corrector, divided by the prescribed time profile. -/

noncomputable section

namespace EulerTransversePacketPrimary

open Set EulerTransversePacketProvider EulerSmoothLimit EulerLiftedGradientSpace EulerMeanCoefficients EulerGevrey
  EulerPacketProfileRecursion EulerCylinderSobolev EulerParameterWordGevrey
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerContinuousTimeWeight
open scoped ContDiff

private theorem direction_norm_bound (i : Fin 4) : ‖standardDirection i‖ ≤ 1 := by
  cases i using Fin.cases <;> simp [Prod.norm_def]

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D)
  (g : C(Icc (0 : ℝ) D.T,ℝ)) (hg : ∀ t, 0 < g t)
  (q : ℕ) (Rc C R A : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hA : 0 ≤ A)
  (hR : sobolevCoefficientRadius (Fin 4) Rc ≤ R) (d : ℕ)
  (hbA : ∀ n, block standardDirection q
    (fun a : LiftTangent => pathTranslate P a (normalize g hg (velocityPath τ hτ hτT B Y))) n 0 ≤
      A*majorant R d n)
  (hbAt : ∀ n, block standardDirection q
    (fun a : LiftTangent => pathTranslate P a (normalize g hg (derivativePath τ hτ hτT B Y))) n 0 ≤
      A*majorant R d n)
  (hbK : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialCoefficientPath) a‖ ≤
    C*majorant Rc 0 n)
  (hbKt : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialDerivative) a‖ ≤
    C*majorant Rc 0 n)
  (hbI : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.FInv.field) a‖ ≤ C*majorant Rc 0 n)
  (hbIt : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.inverseDerivative) a‖ ≤
    C*majorant Rc 0 n)

include hRc hC hA hR hbA hbK in
theorem potentialPath_normalized_bound (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg (potentialPath τ hτ hτT B Y))) n 0 ≤
      (3*sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A))*majorant R d n :=
  EulerCylinderPotential.normalized_potentialPath_block_bound P g (velocityPath τ hτ hτT B Y)
    D.potentialCoefficientPath hg D.potentialCoefficientPath_orbit
    (EulerCylinderPotential.weighted_orbit P (reciprocal g hg) (velocityPath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y))
    standardDirection direction_norm_bound q Rc C R A hRc hC hA hR hbK d hbA n

include hRc hC hA hR hbA hbAt hbK hbKt in
theorem potentialTimePath_normalized_bound (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg (potentialTimePath τ hτ hτT B Y))) n 0 ≤
      (6*sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A))*majorant R d n :=
  EulerCylinderPotential.normalized_potentialDerivative_block_bound P D.T
    D.potentialCoefficientPath D.potentialDerivative D.potentialCoefficientPath_orbit D.potentialDerivative_orbit
    (velocityPath τ hτ hτT B Y) (derivativePath τ hτ hτT B Y) (velocityPath_orbit τ hτ hτT B Y) (derivativePath_orbit τ hτ hτT B Y)
    g hg standardDirection direction_norm_bound q Rc C R A hRc hC hA hR hbK hbKt d hbA hbAt n

include hRc hC hA hR hbA hbK hbI in
theorem correctorPath_normalized_bound (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg (correctorPath τ hτ hτT B Y))) n 0 ≤
      (27*(sobolevCoefficientAmplitude (Fin 4) q Rc C)^2*(P*A))*majorant R (d+1) n := by
  have hp : 0 ≤ P := (Fact.out : 0 < P).le
  have ha := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q Rc C hRc hC
  have h := EulerCylinderSlowCurl.normalized_path_block_bound P g D.FInv.field
    (potentialPath τ hτ hτT B Y) (potentialPath_orbit τ hτ hτT B Y) hg D.FInv.translation_contDiff
    q Rc C R (3*sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A)) hRc hC (by positivity) hR hbI d
    (potentialPath_normalized_bound τ hτ hτT B Y g hg q Rc C R A hRc hC hA hR d hbA hbK) n
  exact h.trans_eq (by ring)

include hRc hC hA hR hbA hbAt hbK hbKt hbI hbIt in
theorem correctorTimePath_normalized_bound (n : ℕ) :
    block standardDirection q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg (correctorTimePath τ hτ hτT B Y))) n 0 ≤
      (108*(sobolevCoefficientAmplitude (Fin 4) q Rc C)^2*(P*A))*majorant R (d+1) n := by
  have hp : 0 ≤ P := (Fact.out : 0 < P).le
  have ha := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q Rc C hRc hC
  have hRn : 0 ≤ R := (sobolevCoefficientRadius_nonneg (ι := Fin 4) Rc hRc).trans hR
  have hQ (j : ℕ) : block standardDirection q
      (fun a : LiftTangent => pathTranslate P a (normalize g hg (potentialPath τ hτ hτT B Y))) j 0 ≤
        (6*sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A))*majorant R d j := by
    apply (potentialPath_normalized_bound τ hτ hτT B Y g hg q Rc C R A hRc hC hA hR d hbA hbK j).trans
    have hn := mul_nonneg
      (show 0 ≤ sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A) by positivity)
      (majorant_nonneg R hRn d j)
    nlinarith
  have h := EulerCylinderSlowCurl.normalized_derivative_block_bound P D.T g hg
    D.FInv.field D.inverseDerivative (potentialPath τ hτ hτT B Y) (potentialTimePath τ hτ hτT B Y)
    (potentialPath_orbit τ hτ hτT B Y) (potentialTimePath_orbit τ hτ hτT B Y) D.FInv.translation_contDiff D.inverseDerivative_orbit
    q Rc C R (6*sobolevCoefficientAmplitude (Fin 4) q Rc C*(P*A)) hRc hC (by positivity) hR
    hbI hbIt d hQ (potentialTimePath_normalized_bound τ hτ hτT B Y g hg q Rc C R A hRc hC hA hR d hbA hbAt hbK hbKt) n
  exact h.trans_eq (by ring)

end EulerTransversePacketPrimary

namespace EulerTransversePacketPrimary.Budget

open Set ContinuousLinearMap EulerSmoothLimit EulerTransversePacketProvider
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerPacketProfileRecursion
  EulerParameterWordGevrey EulerGevrey EulerContinuousTimeWeight EulerCylinderSobolev
  EulerSourceNormalResidualBounds EulerMeanCoefficients EulerTimeLpGramGevrey
  EulerSourceCylinderTimeBounds EulerCylinderDirichlet.Coefficients EulerTransverseForwardCoefficientGevrey
open scoped ContDiff

private theorem standard_norm (i : Fin 4) : ‖standardDirection i‖ ≤ 1 := by
  cases i using Fin.cases <;> simp [Prod.norm_def]

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)} {q : ℕ}
  {L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) q}
  (H : Budget L) (N : EulerTransversePacketJoin.NormalBudget D q L.R)

theorem derivativeCost_nonneg : 0 ≤ H.derivativeCost := by
  have hi := (inverseRadius_bounds (D.tail τ hτ.le hτT).frameLower L.C₀ L.Rc L.Ri
    (D.tail τ hτ.le hτT).frameLower_pos L.Rc_nonneg L.forward_inverse).1
  have h0 := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q L.Rc L.C₀ L.Rc_nonneg L.C₀_nonneg
  have h1 := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q L.Rc L.C₁ L.Rc_nonneg L.C₁_nonneg
  have hb0 := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q (4*L.Ri) L.C₀ (by positivity) L.C₀_nonneg
  have hb1 := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q (4*L.Ri) L.C₁ (by positivity) L.C₁_nonneg
  have hc0 := L.C₀_nonneg
  have hc1 := L.C₁_nonneg
  have hbb := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q (4*L.Ri) (18*L.Ri*L.C₀*L.C₁)
    (by positivity) (by positivity)
  have hbf := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q (4*L.Ri) (3*L.Ri*L.C₀)
    (by positivity) (by positivity)
  have ht := H.endpointBudget.coordinateCost_nonneg
  unfold derivativeCost EndpointBudget.derivativeCost physicalCost coordinateCost
  change 0 ≤ 3*sobolevCoefficientAmplitude (Fin 4) q L.Rc L.C₁*H.endpointBudget.coordinateCost+
    3*sobolevCoefficientAmplitude (Fin 4) q L.Rc L.C₀+
      (3*sobolevCoefficientAmplitude (Fin 4) q (4*L.Ri) L.C₁*1+
        3*sobolevCoefficientAmplitude (Fin 4) q (4*L.Ri) L.C₀*
          (3*sobolevCoefficientAmplitude (Fin 4) q (4*L.Ri) (18*L.Ri*L.C₀*L.C₁)*1+
            3*sobolevCoefficientAmplitude (Fin 4) q (4*L.Ri) (3*L.Ri*L.C₀)*0))
  positivity

def commonCost : ℝ := H.velocityCost+H.derivativeCost
def pressureAmplitude : ℝ := P*pressureCost (Fin 4) q N.Ri N.C N.C 0 H.commonCost
def potentialAmplitude : ℝ := 3*N.blockAmplitude*(P*H.commonCost)
def potentialTimeAmplitude : ℝ := 6*N.blockAmplitude*(P*H.commonCost)
def correctorAmplitude : ℝ := 27*N.blockAmplitude^2*(P*H.commonCost)
def correctorTimeAmplitude : ℝ := 108*N.blockAmplitude^2*(P*H.commonCost)

theorem commonCost_nonneg : 0 ≤ H.commonCost := add_nonneg H.velocityCost_nonneg H.derivativeCost_nonneg
theorem velocityCost_le_common : H.velocityCost ≤ H.commonCost := le_add_of_nonneg_right H.derivativeCost_nonneg
theorem derivativeCost_le_common : H.derivativeCost ≤ H.commonCost := le_add_of_nonneg_left H.velocityCost_nonneg

theorem pressureAmplitude_nonneg : 0 ≤ H.pressureAmplitude (P := P) N := by
  have hRi := N.Ri_nonneg
  have hC := N.C_nonneg
  have hH := H.commonCost_nonneg
  have hP := (Fact.out : 0 < P).le
  have hm := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q (4*N.Ri) (3*N.Ri*N.C)
    (by positivity) (by positivity)
  have hM := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q (4*N.Ri) N.C (by positivity) hC
  unfold pressureAmplitude pressureCost
  positivity

theorem correctorAmplitude_nonneg : 0 ≤ H.correctorAmplitude (P := P) N := by
  have hH := H.commonCost_nonneg
  have hP := (Fact.out : 0 < P).le
  unfold correctorAmplitude
  positivity

theorem correctorTimeAmplitude_nonneg : 0 ≤ H.correctorTimeAmplitude (P := P) N := by
  have hH := H.commonCost_nonneg
  have hP := (Fact.out : 0 < P).le
  unfold correctorTimeAmplitude
  positivity

variable (Y : InitialData P D) (A : ℝ) (hA : 0 ≤ A) (d : ℕ)
  (hYb : ∀ n, block standardDirection q (fun a => translate P a (Y.value : CylinderL2 P U)) n 0 ≤
    A*majorant L.R d n)

include hA hYb

theorem velocity_common_bound (n : ℕ) :
    block standardDirection q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (velocityPath τ hτ hτT B Y))) n 0 ≤
        (H.commonCost*A)*majorant L.R (d+3) n :=
  (H.velocity_bound Y standardDirection standard_norm A hA d hYb n).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H.velocityCost_le_common hA)
      (majorant_nonneg L.R (zero_le_one.trans L.radius_bounds.1) (d+3) n))

theorem derivative_common_bound (n : ℕ) :
    block standardDirection q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (derivativePath τ hτ hτT B Y))) n 0 ≤
        (H.commonCost*A)*majorant L.R (d+3) n :=
  (H.derivative_bound Y standardDirection standard_norm A hA d hYb n).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H.derivativeCost_le_common hA)
      (majorant_nonneg L.R (zero_le_one.trans L.radius_bounds.1) (d+3) n))

theorem pressure_bound (n : ℕ) :
    block standardDirection q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (pressurePath τ hτ hτT B Y))) n 0 ≤
        (H.pressureAmplitude (P := P) N*A)*majorant L.R (d+3) n := by
  have he : normalize L.fullProfile L.fullProfile_pos (pressurePath τ hτ hτT B Y) =
      sourcePressure P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower 0
        (normalize L.fullProfile L.fullProfile_pos (velocityPath τ hτ hτT B Y)) := by
    simpa only [EulerTransversePacketPrimary.pressurePath,EulerContinuousTimeWeight.normalize,map_zero] using
      (sourcePressure_weight P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
        (reciprocal L.fullProfile L.fullProfile_pos) 0 (velocityPath τ hτ hτT B Y)).symm
  rw [he]
  have hzero : ContDiff ℝ ∞ (fun a : LiftTangent =>
      pathTranslate P a (0 : C(Icc (0 : ℝ) D.T,LiftL2 P))) := by
    simpa only [map_zero] using (contDiff_const : ContDiff ℝ ∞
      (fun _ : LiftTangent => (0 : C(Icc (0 : ℝ) D.T,LiftL2 P))))
  have h := sourcePressure_block_bound P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    0 (normalize L.fullProfile L.fullProfile_pos (velocityPath τ hτ hτT B Y))
    standardDirection standard_norm q hzero
    (normalize_orbit_contDiff P L.fullProfile L.fullProfile_pos _ (velocityPath_orbit τ hτ hτT B Y))
    N.Rc N.C N.C N.Ri L.R 0 (H.commonCost*A) N.Rc_nonneg N.C_nonneg N.C_nonneg le_rfl
    (mul_nonneg H.commonCost_nonneg hA) N.inverse_radius N.pressure_radius N.normal_bound N.strain_bound
    (d+3) (fun j => by simp only [map_zero,block_zero_function,zero_mul,le_refl])
    (H.velocity_common_bound Y A hA d hYb) n
  exact h.trans_eq (by unfold pressureAmplitude pressureCost; ring)

theorem pressure_gradient_bound (n : ℕ) :
    block standardDirection q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (scalarGradientField τ hτ hτT B Y).path)) n 0 ≤
        (3*H.pressureAmplitude (P := P) N*A)*majorant L.R (d+4) n := by
  change block standardDirection q (fun a => pathTranslate P a
    (normalize L.fullProfile L.fullProfile_pos
      (EulerPacketCylinderField.scalarGradientPath (pressurePath τ hτ hτT B Y)))) n 0 ≤ _
  have h := EulerPacketCylinderField.scalarGradientPath_normalized_majorant
    (pressurePath τ hτ hτT B Y) (pressurePath_orbit τ hτ hτT B Y)
    L.fullProfile L.fullProfile_pos q L.R (H.pressureAmplitude (P := P) N*A) (d+3)
    (H.pressure_bound N Y A hA d hYb) n
  simpa only [show d+3+1=d+4 by omega,mul_assoc] using h

theorem potential_bound (n : ℕ) :
    block standardDirection q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (potentialPath τ hτ hτT B Y))) n 0 ≤
        (H.potentialAmplitude (P := P) N*A)*majorant L.R (d+3) n := by
  have hc := N.coefficient_bounds
  have h := potentialPath_normalized_bound τ hτ hτT B Y L.fullProfile L.fullProfile_pos
    q N.coefficientRadius N.coefficientAmplitude L.R (H.commonCost*A)
    hc.1 hc.2.1 (mul_nonneg H.commonCost_nonneg hA) N.radius (d+3)
    (H.velocity_common_bound Y A hA d hYb) (fun j a => (hc.2.2 j a).2.2.1) n
  exact h.trans_eq (by unfold potentialAmplitude EulerTransversePacketJoin.NormalBudget.blockAmplitude; ring)

theorem potential_time_bound (n : ℕ) :
    block standardDirection q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (potentialTimePath τ hτ hτT B Y))) n 0 ≤
        (H.potentialTimeAmplitude (P := P) N*A)*majorant L.R (d+3) n := by
  have hc := N.coefficient_bounds
  have h := potentialTimePath_normalized_bound τ hτ hτT B Y L.fullProfile L.fullProfile_pos
    q N.coefficientRadius N.coefficientAmplitude L.R (H.commonCost*A)
    hc.1 hc.2.1 (mul_nonneg H.commonCost_nonneg hA) N.radius (d+3)
    (H.velocity_common_bound Y A hA d hYb) (H.derivative_common_bound Y A hA d hYb)
    (fun j a => (hc.2.2 j a).2.2.1) (fun j a => (hc.2.2 j a).2.2.2) n
  exact h.trans_eq (by unfold potentialTimeAmplitude EulerTransversePacketJoin.NormalBudget.blockAmplitude; ring)

theorem corrector_bound (n : ℕ) :
    block standardDirection q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (correctorPath τ hτ hτT B Y))) n 0 ≤
        (H.correctorAmplitude (P := P) N*A)*majorant L.R (d+4) n := by
  have hc := N.coefficient_bounds
  have h := correctorPath_normalized_bound τ hτ hτT B Y L.fullProfile L.fullProfile_pos
    q N.coefficientRadius N.coefficientAmplitude L.R (H.commonCost*A)
    hc.1 hc.2.1 (mul_nonneg H.commonCost_nonneg hA) N.radius (d+3)
    (H.velocity_common_bound Y A hA d hYb)
    (fun j a => (hc.2.2 j a).2.2.1) (fun j a => (hc.2.2 j a).1) n
  rw [show d+3+1=d+4 by omega] at h
  exact h.trans_eq (by unfold correctorAmplitude EulerTransversePacketJoin.NormalBudget.blockAmplitude; ring)

theorem corrector_time_bound (n : ℕ) :
    block standardDirection q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (correctorTimePath τ hτ hτT B Y))) n 0 ≤
        (H.correctorTimeAmplitude (P := P) N*A)*majorant L.R (d+4) n := by
  have hc := N.coefficient_bounds
  have h := correctorTimePath_normalized_bound τ hτ hτT B Y L.fullProfile L.fullProfile_pos
    q N.coefficientRadius N.coefficientAmplitude L.R (H.commonCost*A)
    hc.1 hc.2.1 (mul_nonneg H.commonCost_nonneg hA) N.radius (d+3)
    (H.velocity_common_bound Y A hA d hYb) (H.derivative_common_bound Y A hA d hYb)
    (fun j a => (hc.2.2 j a).2.2.1) (fun j a => (hc.2.2 j a).2.2.2)
    (fun j a => (hc.2.2 j a).1) (fun j a => (hc.2.2 j a).2.1) n
  rw [show d+3+1=d+4 by omega] at h
  exact h.trans_eq (by unfold correctorTimeAmplitude EulerTransversePacketJoin.NormalBudget.blockAmplitude; ring)

end EulerTransversePacketPrimary.Budget
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Unit-amplitude bounds for the complete actual transverse inverse

One source-only budget controls the history trace, forward solve and their
joined physical velocity and genuine time derivative. The input and output
use the same fixed mixed-word Sobolev order and the same external radius.
-/

noncomputable section

namespace EulerTransversePacketJoin.Budget

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerTransversePacketProvider
  EulerLiftedGradientSpace EulerGevrey EulerParameterWordGevrey EulerFixedEvolutionSobolev
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerContinuousTimeWeight EulerTimeIntervalRestriction
  EulerElapsedTimePathGluing EulerPacketProfileRecursion
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)} {ι : Type*} [Fintype ι] {q : ℕ}
  (L : Budget D τ hτ hτT B ι q) {raw : VectorField} (G : Forcing P D raw)
  (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1)
  (d : ℕ)
  (hforce : ∀ n, block directions q (fun a => pathTranslate P a
    (normalize L.fullProfile L.fullProfile_pos (HistoryData.forcingPath G))) n 0 ≤ majorant L.R d n)

include hforce

theorem history_forcing_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (HistoryData.forcingPath (G.initial τ hτ hτT.le))) n 0 ≤ majorant L.R d n := by
  have he : (normalize L.fullProfile L.fullProfile_pos (HistoryData.forcingPath G)).comp
      (initialInclusion D.T τ hτT.le) = HistoryData.forcingPath (G.initial τ hτ hτT.le) :=
    normalize_initial D.T τ hτ.le hτT.le L.g L.initial_one L.positive (HistoryData.forcingPath G)
  have hb := timeComp_block_le P directions q
    (normalize L.fullProfile L.fullProfile_pos (HistoryData.forcingPath G))
    (normalize_orbit_contDiff P L.fullProfile L.fullProfile_pos _ G.path_orbit)
    (initialInclusion D.T τ hτT.le) n 0
  rw [he] at hb
  exact hb.trans (hforce n)

theorem forward_forcing_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize L.g L.positive (HistoryData.forcingPath (G.tail τ hτ.le hτT)))) n 0 ≤ majorant L.R d n := by
  have he : (normalize L.fullProfile L.fullProfile_pos (HistoryData.forcingPath G)).comp
      (tailInclusion D.T τ hτ.le) =
        normalize L.g L.positive (HistoryData.forcingPath (G.tail τ hτ.le hτT)) :=
    normalize_tail D.T τ hτ.le hτT.le L.g L.initial_one L.positive (HistoryData.forcingPath G)
  have hb := timeComp_block_le P directions q
    (normalize L.fullProfile L.fullProfile_pos (HistoryData.forcingPath G))
    (normalize_orbit_contDiff P L.fullProfile L.fullProfile_pos _ G.path_orbit)
    (tailInclusion D.T τ hτ.le) n 0
  rw [he] at hb
  exact hb.trans (hforce n)

include hdir

/-- This is the actual datum passed to the forward solution, not a new hypothesis. -/
theorem terminal_bound (n : ℕ) :
    block directions q (fun a => translate P a
      ((forwardInitial τ hτ hτT B G).value : CylinderL2 P U)) n 0 ≤
        traceCost τ*majorant L.R (d+2) n := by
  exact B.source_terminal_bound (G.initial τ hτ hτT.le) directions hdir q
    L.Rc L.C₀ L.C₁ L.CH 1 L.R L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg L.CH_nonneg zero_le_one
    (fun j t x => L.frame_bound j (initialInclusion D.T τ hτT.le t) x)
    (fun j t x => L.frameDerivative_bound j (initialInclusion D.T τ hτT.le t) x)
    L.hessian_bound L.history_weak L.history_strong L.history_length d
    (fun j => by simpa only [one_mul] using L.history_forcing_bound G directions d hforce j) n

theorem past_velocity_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a (pastVelocity τ hτ hτT B G)) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q L.Rc L.C₀*traceCost τ)*majorant L.R (d+2) n := by
  exact B.source_velocity_bound (G.initial τ hτ hτT.le) directions hdir q
    L.Rc L.C₀ L.C₁ L.CH 1 L.R L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg L.CH_nonneg zero_le_one
    (fun j t x => L.frame_bound j (initialInclusion D.T τ hτT.le t) x)
    (fun j t x => L.frameDerivative_bound j (initialInclusion D.T τ hτT.le t) x)
    L.hessian_bound L.history_weak L.history_strong L.history_length d
    (fun j => by simpa only [one_mul] using L.history_forcing_bound G directions d hforce j) n

theorem past_derivative_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a (pastDerivative τ hτ hτT B G)) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q L.Rc L.C₁*traceCost τ+
        3*sobolevCoefficientAmplitude ι q L.Rc L.C₀)*majorant L.R (d+3) n := by
  exact B.source_derivative_bound (G.initial τ hτ hτT.le) directions hdir q
    L.Rc L.C₀ L.C₁ L.CH 1 L.R L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg L.CH_nonneg zero_le_one
    (fun j t x => L.frame_bound j (initialInclusion D.T τ hτT.le t) x)
    (fun j t x => L.frameDerivative_bound j (initialInclusion D.T τ hτT.le t) x)
    L.hessian_bound L.history_weak L.history_strong L.history_length d
    (fun j => by simpa only [one_mul] using L.history_forcing_bound G directions d hforce j)
    L.history_uniform n

theorem future_velocity_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize L.g L.positive (futureVelocity τ hτ hτT B G))) n 0 ≤
        (3*sobolevCoefficientAmplitude ι q L.Rc L.C₀)*majorant L.R (d+3) n := by
  have hf (j : ℕ) : block directions q (fun a => pathTranslate P a
      (normalize L.g L.positive (HistoryData.forcingPath (G.tail τ hτ.le hτT)))) j 0 ≤
        1*majorant L.R (d+2) j := by
    simpa only [one_mul] using (L.forward_forcing_bound G directions d hforce j).trans
      (majorant_mono_shift L.R L.radius_bounds.1 d (d+2) j (by omega))
  dsimp only [futureVelocity]
  rw [show d+3=d+2+1 by omega]
  exact
    (G.tail τ hτ.le hτT).source_velocity_normalized_bound (forwardInitial τ hτ hτT B G)
      L.g L.positive directions hdir q L.neighborhood L.neighborhood_measurable L.neighborhood_open
      L.support_subset L.neighborhood_halfball L.initial_one
      L.C (traceCost τ) 1 L.Rc L.C₀ L.C₁ L.Ri L.R
      L.C_nonneg (traceCost_nonneg τ hτ.le) zero_le_one L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg
      L.forward_inverse
      (fun j t x => L.frame_bound j (tailInclusion D.T τ hτ.le t) x)
      (fun j t x => L.frameDerivative_bound j (tailInclusion D.T τ hτ.le t) x)
      L.forcing_radius L.forward_radius L.propagator (d+2) hf
      (L.terminal_bound G directions hdir d hforce) L.radius_bounds.2 n

theorem future_derivative_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize L.g L.positive (futureDerivative τ hτ hτT B G))) n 0 ≤
        EulerSourceCylinderTimeBounds.physicalCost ι q L.Ri L.C₀ L.C₁ 1 1*majorant L.R (d+3) n := by
  have hf (j : ℕ) : block directions q (fun a => pathTranslate P a
      (normalize L.g L.positive (HistoryData.forcingPath (G.tail τ hτ.le hτT)))) j 0 ≤
        1*majorant L.R (d+2) j := by
    simpa only [one_mul] using (L.forward_forcing_bound G directions d hforce j).trans
      (majorant_mono_shift L.R L.radius_bounds.1 d (d+2) j (by omega))
  dsimp only [futureDerivative]
  rw [show d+3=d+2+1 by omega]
  exact
    (G.tail τ hτ.le hτT).source_derivative_normalized_bound (forwardInitial τ hτ hτT B G)
      L.g L.positive directions hdir q L.neighborhood L.neighborhood_measurable L.neighborhood_open
      L.support_subset L.neighborhood_halfball L.initial_one
      L.C (traceCost τ) 1 L.Rc L.C₀ L.C₁ L.Ri L.R
      L.C_nonneg (traceCost_nonneg τ hτ.le) zero_le_one L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg
      L.forward_inverse
      (fun j t x => L.frame_bound j (tailInclusion D.T τ hτ.le t) x)
      (fun j t x => L.frameDerivative_bound j (tailInclusion D.T τ hτ.le t) x)
      L.forcing_radius L.forward_radius L.propagator (d+2) hf
      (L.terminal_bound G directions hdir d hforce) L.radius_bounds.1 n

/-- The entire constructed A/g, with the input's original external radius. -/
theorem velocity_unit_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (velocityPath τ hτ hτT B G))) n 0 ≤
        L.velocityCost*majorant L.R (d+3) n := by
  have hb := normalized_join_block P D.T τ hτ.le hτT.le L.g L.positive L.initial_one
    (pastVelocity τ hτ hτT B G) (futureVelocity τ hτ hτT B G) (velocity_match τ hτ hτT B G)
    (pastVelocity_orbit τ hτ hτT B G) (futureVelocity_orbit τ hτ hτT B G) directions q n 0
  have ha : 0 ≤ 3*sobolevCoefficientAmplitude ι q L.Rc L.C₀*traceCost τ :=
    mul_nonneg (mul_nonneg (by norm_num) (sobolevCoefficientAmplitude_nonneg q L.Rc L.C₀
      L.Rc_nonneg L.C₀_nonneg)) (traceCost_nonneg τ hτ.le)
  have hp := (L.past_velocity_bound G directions hdir d hforce n).trans
    (mul_le_mul_of_nonneg_left
      (majorant_mono_shift L.R L.radius_bounds.1 (d+2) (d+3) n (by omega)) ha)
  exact hb.trans (by
    simpa only [velocityCost,add_mul] using
      add_le_add hp (L.future_velocity_bound G directions hdir d hforce n))

/-- The entire actual A_t/g. The profile itself is never differentiated. -/
theorem derivative_unit_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (derivativePath τ hτ hτT B G))) n 0 ≤
        L.derivativeCost*majorant L.R (d+3) n := by
  have hb := normalized_join_block P D.T τ hτ.le hτT.le L.g L.positive L.initial_one
    (pastDerivative τ hτ hτT B G) (futureDerivative τ hτ hτT B G) (derivative_match τ hτ hτT B G)
    (pastDerivative_orbit τ hτ hτT B G) (futureDerivative_orbit τ hτ hτT B G) directions q n 0
  exact hb.trans (by
    simpa only [derivativeCost,add_mul] using
      add_le_add (L.past_derivative_bound G directions hdir d hforce n)
        (L.future_derivative_bound G directions hdir d hforce n))

end EulerTransversePacketJoin.Budget
end
end EulerChunkUnit

section EulerChunkUnit

/-! Restoring arbitrary forcing amplitudes by actual scalar homogeneity. -/

noncomputable section

namespace EulerTransversePacketProvider

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerLpCylinderPaths EulerPacketProfileRecursion EulerContinuousTimeWeight
  EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} {ι : Type*} [Fintype ι]

/-- A genuine homogeneous operator's unit-amplitude bound extends to every
nonnegative amplitude without changing its radius or its derivative shifts. -/
theorem amplitude_bound
    (S : ∀ {r : VectorField}, Forcing P D r → C(Icc (0 : ℝ) D.T,LiftL2 P))
    (hs : ∀ {r} (G : Forcing P D r), ContDiff ℝ ∞ (fun a => pathTranslate P a (S G)))
    (hm : ∀ {r r'} (G : Forcing P D r) (H : Forcing P D r') (a : ℝ),
      H.path = a • G.path → S H = a • S G)
    (g : C(Icc (0 : ℝ) D.T,ℝ)) (hg : ∀ t, 0 < g t)
    (directions : ι → LiftTangent) (q : ℕ) (R C : ℝ) (d e : ℕ)
    (hunit : ∀ {r} (G : Forcing P D r),
      (∀ n, block directions q (fun a => pathTranslate P a
        (normalize g hg (HistoryData.forcingPath G))) n 0 ≤ majorant R d n) →
      ∀ n, block directions q (fun a => pathTranslate P a (normalize g hg (S G))) n 0 ≤ C*majorant R e n)
    {r : VectorField} (G : Forcing P D r) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ n, block directions q (fun a => pathTranslate P a
      (normalize g hg (HistoryData.forcingPath G))) n 0 ≤ A*majorant R d n)
    (n : ℕ) :
    block directions q (fun a => pathTranslate P a (normalize g hg (S G))) n 0 ≤
      (C*A)*majorant R e n := by
  by_cases hz : A = 0
  · have hf := value_zero_of_block_zero_bound directions q
      (fun a => pathTranslate P a (normalize g hg (HistoryData.forcingPath G))) 0
      (by simpa only [hz,zero_mul] using hb 0)
    have ht : pathTranslate P 0 (normalize g hg (HistoryData.forcingPath G)) =
        normalize g hg (HistoryData.forcingPath G) := by
      apply ContinuousMap.ext
      intro t
      exact translate_zero P _
    rw [ht] at hf
    have hfull : HistoryData.forcingPath G = 0 := by
      have he := congrArg (weight g) hf
      rw [weight_normalize,map_zero] at he
      exact he
    have hp : G.path = 0 := by
      have he := congrArg (projectPath P D.support D.support_measurable) hfull
      rw [project_include,map_zero] at he
      exact he
    have hS : S G = 0 := by
      have he := hm G G 0 (hp.trans (zero_smul ℝ G.path).symm)
      simpa only [zero_smul] using he
    simp only [hS,map_zero,block_zero_function,hz,mul_zero,zero_mul,le_refl]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hz)
    let H := G.smul A⁻¹
    have hinput : HistoryData.forcingPath H = A⁻¹ • HistoryData.forcingPath G := by
      change includePath P D.support D.support_measurable (A⁻¹ • G.path) = _
      rw [map_smul]
    have hH (j : ℕ) : block directions q (fun a => pathTranslate P a
        (normalize g hg (HistoryData.forcingPath H))) j 0 ≤ majorant R d j := by
      have he : (fun a => pathTranslate P a (normalize g hg (HistoryData.forcingPath H))) =
          fun a => A⁻¹ • pathTranslate P a (normalize g hg (HistoryData.forcingPath G)) := by
        funext a
        rw [hinput,map_smul,map_smul]
      rw [he]
      simpa only [one_mul] using block_normalize_bound directions q
        (fun a => pathTranslate P a (normalize g hg (HistoryData.forcingPath G)))
        (normalize_orbit_contDiff P g hg _ G.path_orbit) A hApos R 1 d j 0
        (by simpa only [one_mul] using hb j)
    have hrestore : S G = A • S H := by
      rw [hm G H A⁻¹ rfl,smul_smul,mul_inv_cancel₀ hz,one_smul]
    have hresult := block_restore_bound directions q
      (fun a => pathTranslate P a (normalize g hg (S H)))
      (fun a => pathTranslate P a (normalize g hg (S G)))
      (normalize_orbit_contDiff P g hg (S H) (hs H)) A hA
      (fun a => by rw [hrestore,map_smul,map_smul]) R C e n 0 (hunit H hH n)
    exact hresult.trans_eq (by ring)

end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-!
The actual complete transverse inverse has one source-only radius budget.
Its bounds are linear in the forcing amplitude and independent of grade.
-/

noncomputable section

namespace EulerTransversePacketJoin.Budget

open Set ContinuousLinearMap EulerSmoothLimit EulerTransversePacketProvider
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerPacketProfileRecursion
  EulerParameterWordGevrey EulerGevrey EulerContinuousTimeWeight
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)} {ι : Type*} [Fintype ι] {q : ℕ}
  (L : Budget D τ hτ hτT B ι q) {raw : VectorField} (G : Forcing P D raw)
  (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1)
  (A : ℝ) (hA : 0 ≤ A) (d : ℕ)
  (hforce : ∀ n, block directions q (fun a => pathTranslate P a
    (normalize L.fullProfile L.fullProfile_pos (HistoryData.forcingPath G))) n 0 ≤ A*majorant L.R d n)

include hdir hA hforce

/-- The genuine joined velocity divided by its actual piecewise profile. -/
theorem velocity_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (velocityPath τ hτ hτT B G))) n 0 ≤
        (L.velocityCost*A)*majorant L.R (d+3) n :=
  amplitude_bound (fun {r} H => velocityPath τ hτ hτT B (H : Forcing P D r))
    (fun H => velocityPath_orbit τ hτ hτT B H)
    (fun H J a he => velocityPath_eq_smul τ hτ hτT B H J a he)
    L.fullProfile L.fullProfile_pos directions q L.R L.velocityCost d (d+3)
    (fun H he => L.velocity_unit_bound H directions hdir d he) G A hA hforce n

/-- The genuine time derivative divided by the same profile, with no g derivative. -/
theorem derivative_bound (n : ℕ) :
    block directions q (fun a => pathTranslate P a
      (normalize L.fullProfile L.fullProfile_pos (derivativePath τ hτ hτT B G))) n 0 ≤
        (L.derivativeCost*A)*majorant L.R (d+3) n :=
  amplitude_bound (fun {r} H => derivativePath τ hτ hτT B (H : Forcing P D r))
    (fun H => derivativePath_orbit τ hτ hτT B H)
    (fun H J a he => derivativePath_eq_smul τ hτ hτT B H J a he)
    L.fullProfile L.fullProfile_pos directions q L.R L.derivativeCost d (d+3)
    (fun H he => L.derivative_unit_bound H directions hdir d he) G A hA hforce n

end EulerTransversePacketJoin.Budget
end
end EulerChunkUnit


