-- Prove2me | Definitions.hex_7c.hex_a2.Def_EulerChunk3641_018ba
-- name    : EulerChunk3641_018ba
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:27:57.401516+00:00
-- url     : https://prove2.me/theorems/7ca211b5-e522-5e7c-81be-76743cb7f7ce
-- title:
--   EulerChunk3641_018ba
-- statement:
--   EulerChunk3641_018ba is the next chunk of the Euler equation development (POST-SEQUENCE row107, order idx123, pred 018bz row106), importing only the published server module Def_EulerChunk3641_018bz. It carries 6 EulerChunkUnit sections (physical-label/deformation/Gevrey estimates) preserved verbatim from the canonical chunk modulo imports. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_018bz (PUBLISHED run483 2nd poll, job 5125bf05, tid 9f1bc859, server sha 427a2698); all 122 canonical imports stripped (sole-L1 successor per keeper report-018bastaging.md COMPLETE pre-stage, EXIT0 final Built 7.7s, body byte-identical from first section EulerChunkUnit, exactly 1 import line); FULL expanded guard ZERO including comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix-reg/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent); hog grep zero (no _path:=rfl/Field.congr); gate483 own olean-deleted rebuild EXIT0 Built 6.7s WALL 7.9s pinned v4.33.1 shared-cache euler-chunk sandbox (sandbox file byte-identical to staged successor, sha asserted), FULL64 recomputed fresh == keeper metadata. Never sole-L1 superseded forms.

import Definitions.hex_9f.hex_1b.Def_EulerChunk3641_018bz

section EulerChunkUnit

/-! The physical-label estimate (21) supplies the multiplier inputs in (H1).
The displacement, velocity and acceleration are the actual L² fields.  The
identity part of the deformation is never asserted to lie in L². -/

noncomputable section

namespace EulerPacketParentLabelBounds

open MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanSmoothRepresentative EulerMeanClassicalWordBounds EulerParameterWordGevrey
  EulerGevrey EulerOperatorGevreyCalculus
open scoped ContDiff

def coefficientRadius (K : ℝ) : ℝ := max 1024 (4*K)
def gradientAmplitude (K : ℝ) : ℝ := embeddingCost*K^2
def frameAmplitude (K : ℝ) : ℝ := 1+gradientAmplitude K

theorem coefficientRadius_lower (K : ℝ) : 1024 ≤ coefficientRadius K := le_max_left _ _
theorem coefficientRadius_nonneg (K : ℝ) : 0 ≤ coefficientRadius K :=
  (by norm_num : (0 : ℝ) ≤ 1024).trans (coefficientRadius_lower K)
theorem gradientAmplitude_nonneg (K : ℝ) : 0 ≤ gradientAmplitude K :=
  mul_nonneg embeddingCost_nonneg (sq_nonneg K)
theorem frameAmplitude_nonneg (K : ℝ) : 0 ≤ frameAmplitude K :=
  add_nonneg zero_le_one (gradientAmplitude_nonneg K)

/-- An actual scalar label scaling with 0≤ℓ≤1 is a linear contraction. -/
theorem labelScaling_norm_le (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    ‖ℓ • ContinuousLinearMap.id ℝ Space‖ ≤ 1 := by
  rw [norm_smul,Real.norm_of_nonneg hℓ]
  exact (mul_le_mul_of_nonneg_left norm_id_le hℓ).trans (by simpa only [mul_one] using hℓ1)

theorem source_block_bound (u : L2) (hu : SmoothOrbit u) (K : ℝ)
    (hb : ∀ n, classicalBlockSize direction 6 u hu n ≤ K^(n+1)*(n.factorial : ℝ)^2)
    (n : ℕ) : block direction 6 (fun a : Space => translation a u) n 0 ≤ K*majorant K 0 n := by
  have h := hb n
  rw [classicalBlockSize_eq] at h
  convert h using 1
  simp only [majorant,Nat.add_zero,pow_succ]
  ring

/-- A velocity or acceleration in the literal physical-label H⁶ word norm
gives its actual spatial Jacobian at one polynomial coefficient radius. -/
theorem source_gradient_bound (u : L2) (hu : SmoothOrbit u)
    (f : Space → Space) (hf : ContDiff ℝ ∞ f) (hrep : (u : Space → Space) =ᵐ[volume] f)
    (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ n, classicalBlockSize direction 6 u hu n ≤ K^(n+1)*(n.factorial : ℝ)^2)
    (L : Space →L[ℝ] Space) (hL : ‖L‖ ≤ 1) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ f (L y)) x‖ ≤
      gradientAmplitude K*majorant (coefficientRadius K) 0 n := by
  have h := gradient_scaled_gevrey u hu f hf hrep 6 (by omega) K K hK hK
    (source_block_bound u hu K hb) L hL n x
  have hr := majorant_radius_mono (4*K) (coefficientRadius K) (by positivity) (le_max_right _ _) 0 n
  have he : embeddingCost*K*K = gradientAmplitude K := by unfold gradientAmplitude; ring
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left hr (gradientAmplitude_nonneg K))

/-- The parent displacement bound gives the full deformation, including
its constant identity, without making the identity an L² datum. -/
theorem source_deformation_bound (u : L2) (hu : SmoothOrbit u)
    (f : Space → Space) (hf : ContDiff ℝ ∞ f) (hrep : (u : Space → Space) =ᵐ[volume] f)
    (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ n, classicalBlockSize direction 6 u hu n ≤ K^(n+1)*(n.factorial : ℝ)^2)
    (L : Space →L[ℝ] Space) (hL : ‖L‖ ≤ 1) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun y => ContinuousLinearMap.id ℝ Space+fderiv ℝ f (L y)) x‖ ≤
      frameAmplitude K*majorant (coefficientRadius K) 0 n := by
  have h := deformation_scaled_gevrey u hu f hf hrep 6 (by omega) K K hK hK
    (source_block_bound u hu K hb) L hL n x
  have hr := majorant_radius_mono (4*K) (coefficientRadius K) (by positivity) (le_max_right _ _) 0 n
  have he : 1+embeddingCost*K*K = frameAmplitude K := by unfold frameAmplitude gradientAmplitude; ring
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left hr (frameAmplitude_nonneg K))

end EulerPacketParentLabelBounds
end
end EulerChunkUnit

section EulerChunkUnit

/-! The normal/pressure/corrector budget follows from the actual deformation
and its first time derivative. Its radius is an explicit polynomial in their
Gevrey radius and amplitudes; no inverse or strain jet bound is an input. -/

noncomputable section

namespace EulerPacketParentNormalBudget

open Set EulerSmoothLimit EulerMeanCoefficients EulerPacketCofactor EulerPacketPiola
  EulerGevrey EulerTimeLpGramGevrey EulerParameterWordGevrey EulerSourceCylinderTimeBounds

def amplitude (C C₁ : ℝ) : ℝ := 9*C^2+27*C^2*C₁

def inverseRadius (R C C₁ : ℝ) : ℝ :=
  2*(1+(1+C)^2*(3*(amplitude C C₁)^2+2))*(R+1)

def radius (R C C₁ : ℝ) : ℝ := 16*(R+4*inverseRadius R C C₁+1)

theorem amplitude_nonneg (C C₁ : ℝ) (hC₁ : 0 ≤ C₁) : 0 ≤ amplitude C C₁ := by
  unfold amplitude
  positivity

theorem inverseRadius_nonneg (R C C₁ : ℝ) (hR : 0 ≤ R) : 0 ≤ inverseRadius R C C₁ := by
  unfold inverseRadius
  positivity

theorem radius_nonneg (R C C₁ : ℝ) (hR : 0 ≤ R) : 0 ≤ radius R C C₁ := by
  have hi := inverseRadius_nonneg R C C₁ hR
  unfold radius
  positivity

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : EulerTransversePacketProvider.Data U)
  (R C C₁ : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
  (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
  (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F.field t : Space → EndSpace) x‖ ≤ C*majorant R 0 n)
  (hF₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F₁.field t : Space → EndSpace) x‖ ≤ C₁*majorant R 0 n)

include hR hC hF in
theorem inverse_guard :
    2*gramCost D.normalLower (amplitude C C₁) 1*(R+1) ≤ inverseRadius R C C₁ := by
  have hzero : ∀ t x, ‖D.F.field t x‖ ≤ C := by
    intro t x
    simpa only [norm_iteratedFDeriv_zero,majorant,Nat.zero_add,Nat.factorial_zero,
      Nat.cast_one,pow_zero,mul_one,one_pow] using hF 0 t x
  have hi := D.normalLower_inv_le_of_frame C hC hzero
  calc
    _ = 2*(1+D.normalLower⁻¹*(3*(amplitude C C₁)^2+2))*(R+1) := by
      unfold gramCost
      ring
    _ ≤ 2*(1+(1+C)^2*(3*(amplitude C C₁)^2+2))*(R+1) := by gcongr

def sourceNormalBudget (q : ℕ) : EulerTransversePacketJoin.NormalBudget D q (radius R C C₁) where
  Rc := R
  C := amplitude C C₁
  Ri := inverseRadius R C C₁
  Rc_nonneg := hR
  C_nonneg := amplitude_nonneg C C₁ hC₁
  inverse_radius := inverse_guard D R C C₁ hR hC hF
  inverse_bound n t x := (coefficientInverse_bound D.F D.FInv.field hdet D.inverse_left
    R C hR hC hF n t x).trans
      (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity : 0 ≤ 27*C^2*C₁))
        (majorant_nonneg R hR 0 n))
  strain_bound n t x := (coefficientStrain_bound D.F D.F₁ D.M hdet D.strain_equation
    R C C₁ hR hC hC₁ hF hF₁ n t x).trans
      (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity : 0 ≤ 9*C^2))
        (majorant_nonneg R hR 0 n))
  radius := by
    norm_num [sobolevCoefficientRadius,EulerTransversePacketProvider.Data.correctorCoefficientRadius,radius]
    ring_nf
    exact le_rfl

end EulerPacketParentNormalBudget
end
end EulerChunkUnit

section EulerChunkUnit

/-! Explicit polynomial bounds for the actual mean Gram and time-form
inverse constants, derived from a determinant-one parent deformation. -/

noncomputable section

namespace EulerPacketParentMeanCoercivity

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerPacketPiola
  EulerPacketCofactor EulerMeanSolenoidal EulerMeanVariationalInverse
  EulerMeanSourceFixedInverse EulerMeanFixedSpaceInverse EulerTimeH1FrameTransport

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance

def gramInverseEnvelope (C : ℝ) : ℝ := (3*C^2+1)^2

def transportEnvelope (C C₁ : ℝ) : ℝ :=
  1+(2*(gramInverseEnvelope C)^2*C^2*C₁+gramInverseEnvelope C*C₁)+gramInverseEnvelope C*C

def inverseEnvelope (C C₁ : ℝ) : ℝ := 2*(transportEnvelope C C₁)^2

theorem transportEnvelope_nonneg (C C₁ : ℝ) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) :
    0 ≤ transportEnvelope C C₁ := by unfold transportEnvelope gramInverseEnvelope; positivity

theorem inverseEnvelope_nonneg (C C₁ : ℝ) : 0 ≤ inverseEnvelope C C₁ := by
  unfold inverseEnvelope
  positivity

variable (D : EulerMeanPacketProvider.Data) (C C₁ : ℝ) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
  (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
  (hF : ∀ t x, ‖D.F.field t x‖ ≤ C)
  (hF₁ : ∀ t x, ‖D.F₁.field t x‖ ≤ C₁)

include hC hdet hF in
theorem inverseOperator_norm : ‖D.opInv‖ ≤ 3*C^2 :=
  (operatorPath_norm_le D.T D.FInv).trans
    (coefficientInverse_norm_le D.F D.FInv hdet D.inverse_left C hC hF)

include hC hdet hF in
theorem gramInverse_bound : D.frameLower⁻¹ ≤ gramInverseEnvelope C := by
  have hi := inverseOperator_norm D C hC hdet hF
  change (((‖D.opInv‖+1)^2)⁻¹)⁻¹ ≤ (3*C^2+1)^2
  rw [inv_inv]
  gcongr

include hC hC₁ hdet hF hF₁ in
theorem transport_bound (hT : D.T ≤ 1) :
    meanTransportCost D.T D.opInv D.opF D.opF₁ ≤ transportEnvelope C C₁ := by
  have hFop : ‖D.opF‖ ≤ C :=
    (operatorPath_norm_le D.T D.F.field).trans (coefficientPath_norm_le D.F C hC hF)
  have hF₁op : ‖D.opF₁‖ ≤ C₁ :=
    (operatorPath_norm_le D.T D.F₁.field).trans (coefficientPath_norm_le D.F₁ C₁ hC₁ hF₁)
  have hQ : ‖solenoidalFrame D.T D.opF‖ ≤ C :=
    (solenoidalFrame_norm_le D.T D.opF).trans hFop
  have hQ₁ : ‖solenoidalFrame D.T D.opF₁‖ ≤ C₁ :=
    (solenoidalFrame_norm_le D.T D.opF₁).trans hF₁op
  have hi := gramInverse_bound D C hC hdet hF
  have hc : 0 ≤ D.frameLower⁻¹ := inv_nonneg.mpr D.frameLower_pos.le
  have hT0 := D.T_pos.le
  have hi0 : 0 ≤ gramInverseEnvelope C := by unfold gramInverseEnvelope; positivity
  change 1+((2*(D.frameLower⁻¹)^2*‖solenoidalFrame D.T D.opF‖^2*‖solenoidalFrame D.T D.opF₁‖+
      D.frameLower⁻¹*‖solenoidalFrame D.T D.opF₁‖)*D.T+D.frameLower⁻¹*‖solenoidalFrame D.T D.opF‖) ≤ _
  unfold transportEnvelope
  calc
    _ ≤ 1+((2*(gramInverseEnvelope C)^2*C^2*C₁+gramInverseEnvelope C*C₁)*1+
        gramInverseEnvelope C*C) := by gcongr
    _ = _ := by ring

include hC hC₁ hdet hF hF₁ in
theorem sourceInverse_bound (hT : D.T ≤ 1) :
    (sourceFixedCoercivity D.T D.F D.F₁ D.opInv)⁻¹ ≤ inverseEnvelope C C₁ := by
  have ht := transport_bound D C C₁ hC hC₁ hdet hF hF₁ hT
  have hp := meanTransportCost_pos D.T D.T_pos.le D.opInv D.opF D.opF₁
  change ((meanTransportCost D.T D.opInv D.opF D.opF₁)⁻¹^2/2)⁻¹ ≤ _
  calc
    _ = 2*(meanTransportCost D.T D.opInv D.opF D.opF₁)^2 := by field_simp
    _ ≤ 2*(transportEnvelope C C₁)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ht 2) (by norm_num : (0 : ℝ) ≤ 2)

end EulerPacketParentMeanCoercivity
end
end EulerChunkUnit

section EulerChunkUnit

/-! Monotonicity of the explicit finite-order inverse polynomials. These
lemmas replace actual operator constants by source-scale upper bounds. -/

noncomputable section

namespace EulerParameterWordGevrey

theorem sobolevInverseCost_mono {I J B C : ℝ}
    (hI : 0 ≤ I) (hB : 0 ≤ B) (hIJ : I ≤ J) (hBC : B ≤ C) (q : ℕ) :
    sobolevInverseCost I B q ≤ sobolevInverseCost J C q := by
  induction q with
  | zero => exact hIJ
  | succ q ih =>
    have hq := sobolevInverseCost_nonneg I B hI hB q
    have hC := hB.trans hBC
    simp only [sobolevInverseCost]
    gcongr

theorem sobolevCoefficientAmplitude_mono {ι : Type*} [Fintype ι]
    (q : ℕ) {R C D : ℝ} (hR : 0 ≤ R) (hCD : C ≤ D) :
    sobolevCoefficientAmplitude ι q R C ≤ sobolevCoefficientAmplitude ι q R D := by
  have hr := sobolevCoefficientRadius_nonneg (ι := ι) R hR
  unfold sobolevCoefficientAmplitude
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCD (by positivity))
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (pow_nonneg hr k) (sq_nonneg _))

theorem inverseBlockCost_mono {ι : Type*} [Fintype ι]
    (q : ℕ) {I J R C C' D D' : ℝ}
    (hI : 0 ≤ I) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hIJ : I ≤ J) (hCC : C ≤ C') (hDD : D ≤ D') :
    inverseBlockCost ι q I R C D ≤ inverseBlockCost ι q J R C' D' := by
  have hB := sobolevCoefficientAmplitude_nonneg (ι := ι) q R C hR hC
  have hBC := sobolevCoefficientAmplitude_mono (ι := ι) q hR hCC
  have hs := sobolevInverseCost_mono hI hB hIJ hBC q
  have hq := sobolevInverseCost_nonneg J (sobolevCoefficientAmplitude ι q R C')
    (hI.trans hIJ) (hB.trans hBC) q
  exact add_le_add le_rfl (mul_le_mul hs (add_le_add hBC hDD) (add_nonneg hB hD) hq)

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine mean-solver budget from parent deformation jets.  All inverse
costs and the final radius are explicit finite polynomials in those jets,
the initial boundary size, and an upper bound for the inverse time length. -/

noncomputable section

namespace EulerPacketParentMeanBudget

open Set Real EulerSmoothLimit EulerMeanCoefficients EulerPacketPiola EulerPacketCofactor
  EulerGevrey EulerParameterWordGevrey EulerMeanBoundary EulerMeanFixedSobolevGevrey
  EulerMeanTranslatedGevrey EulerMeanSourceFixedInverse EulerMeanStrongContinuousGevrey
  EulerTimeLpGramSobolev EulerPacketParentMeanCoercivity

def curvatureAmplitude (C C₂ : ℝ) : ℝ := 27*C^2*C₂

def operatorCost (q : ℕ) (T R C C₁ C₂ L : ℝ) : ℝ :=
  operatorBlockAmplitude (Fin 4) q T R C C₁ (curvatureAmplitude C C₂) C₁
    scaledBoundaryOperatorAmplitude L

def forcingCost (q : ℕ) (T R C C₁ : ℝ) : ℝ :=
  forcingBlockAmplitude (Fin 4) q T R C C₁ 1

def weakCost (q : ℕ) (T R C C₁ C₂ L : ℝ) : ℝ :=
  1+sobolevInverseCost (inverseEnvelope C C₁) (operatorCost q T R C C₁ C₂ L) q*
    (operatorCost q T R C C₁ C₂ L+forcingCost q T R C C₁)

def gramCost (q : ℕ) (R C C₁ V : ℝ) : ℝ :=
  inverseBlockCost (Fin 4) q (gramInverseEnvelope C) R (3*C^2)
    (accelerationBlockAmplitude (Fin 4) q R C C₁ 1 V)

def radius (q : ℕ) (T Ti R C C₁ C₂ L : ℝ) : ℝ :=
  1+2*(weakCost q T R C C₁ C₂ L+gramCost q R C C₁ 1+gramCost q R C C₁ (Ti+2))*
    (sobolevCoefficientRadius (Fin 4) R+1)

theorem operatorCost_nonneg (q : ℕ) (T R C C₁ C₂ L : ℝ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    0 ≤ operatorCost q T R C C₁ C₂ L :=
  sobolevCoefficientAmplitude_nonneg q R _ hR
    (operatorAmplitude_nonneg T C C₁ (curvatureAmplitude C C₂) C₁
      scaledBoundaryOperatorAmplitude L hT (by unfold curvatureAmplitude; positivity)
      hC₁ scaledBoundaryOperatorAmplitude_nonneg)

theorem forcingCost_nonneg (q : ℕ) (T R C C₁ : ℝ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) :
    0 ≤ forcingCost q T R C C₁ := by
  have ha := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q R (T*(T*C₁+C)) hR (by positivity)
  unfold forcingCost forcingBlockAmplitude
  positivity

theorem weakCost_one_le (q : ℕ) (T R C C₁ C₂ L : ℝ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    1 ≤ weakCost q T R C C₁ C₂ L := by
  have ho := operatorCost_nonneg q T R C C₁ C₂ L hT hR hC₁ hC₂
  have hf := forcingCost_nonneg q T R C C₁ hT hR hC hC₁
  have hi := sobolevInverseCost_nonneg (inverseEnvelope C C₁) _
    (inverseEnvelope_nonneg C C₁) ho q
  unfold weakCost
  exact le_add_of_nonneg_right (mul_nonneg hi (add_nonneg ho hf))

theorem gramCost_nonneg (q : ℕ) (R C C₁ V : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hV : 0 ≤ V) :
    0 ≤ gramCost q R C C₁ V := by
  have hi : 0 ≤ gramInverseEnvelope C := by unfold gramInverseEnvelope; positivity
  have hb := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q R (3*C^2) hR (by positivity)
  have hs := sobolevInverseCost_nonneg (gramInverseEnvelope C) _ hi hb q
  have hd := accelerationBlockAmplitude_nonneg (ι := Fin 4) q R C C₁ 1 V hR hC hC₁ zero_le_one hV
  unfold gramCost inverseBlockCost
  positivity

theorem radius_guards (q : ℕ) (T Ti R C C₁ C₂ L : ℝ)
    (hT : 0 ≤ T) (hTi : 0 ≤ Ti) (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    2*weakCost q T R C C₁ C₂ L*(sobolevCoefficientRadius (Fin 4) R+1) ≤ radius q T Ti R C C₁ C₂ L ∧
    2*gramCost q R C C₁ 1*(sobolevCoefficientRadius (Fin 4) R+1) ≤ radius q T Ti R C C₁ C₂ L ∧
    2*gramCost q R C C₁ (Ti+2)*(sobolevCoefficientRadius (Fin 4) R+1) ≤ radius q T Ti R C C₁ C₂ L := by
  have hw := zero_le_one.trans (weakCost_one_le q T R C C₁ C₂ L hT hR hC hC₁ hC₂)
  have hg := gramCost_nonneg q R C C₁ 1 hR hC hC₁ zero_le_one
  have hgc := gramCost_nonneg q R C C₁ (Ti+2) hR hC hC₁ (by positivity)
  have hr := add_nonneg (sobolevCoefficientRadius_nonneg (ι := Fin 4) R hR) zero_le_one
  have hw' := mul_nonneg hw hr
  have hg' := mul_nonneg hg hr
  have hgc' := mul_nonneg hgc hr
  unfold radius
  constructor
  · nlinarith
  constructor <;> nlinarith

variable (D : EulerMeanPacketProvider.Data) (q : ℕ) (Ti R C C₁ C₂ : ℝ)
  (hT : D.T ≤ 1) (hTi : D.T⁻¹ ≤ Ti) (hR : 1024 ≤ R)
  (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
  (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
  (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F.field t : Space → EndSpace) x‖ ≤ C*majorant R 0 n)
  (hF₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F₁.field t : Space → EndSpace) x‖ ≤ C₁*majorant R 0 n)
  (hF₂ : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F₂.field t : Space → EndSpace) x‖ ≤ C₂*majorant R 0 n)

def sourceMeanBudget : EulerMeanPacketProvider.Budget D q (radius q D.T Ti R C C₁ C₂ D.L) := by
  have hR0 : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1024).trans hR
  have hTi0 : 0 ≤ Ti := (inv_nonneg.mpr D.T_pos.le).trans hTi
  have hzero : ∀ t x, ‖D.F.field t x‖ ≤ C := by
    intro t x
    simpa only [norm_iteratedFDeriv_zero,majorant,Nat.zero_add,Nat.factorial_zero,
      Nat.cast_one,pow_zero,mul_one,one_pow] using hF 0 t x
  have hone : ∀ t x, ‖D.F₁.field t x‖ ≤ C₁ := by
    intro t x
    simpa only [norm_iteratedFDeriv_zero,majorant,Nat.zero_add,Nat.factorial_zero,
      Nat.cast_one,pow_zero,mul_one,one_pow] using hF₁ 0 t x
  have hInv := sourceInverse_bound D C C₁ hC hC₁ hdet hzero hone hT
  have hGram := gramInverse_bound D C hC hdet hzero
  have hi0 : 0 ≤ (sourceFixedCoercivity D.T D.F D.F₁ D.opInv)⁻¹ :=
    inv_nonneg.mpr (sourceFixedCoercivity_pos D.T D.T_pos.le D.F D.F₁ D.opInv).le
  have ho := operatorCost_nonneg q D.T R C C₁ C₂ D.L D.T_pos.le hR0 hC₁ hC₂
  have hf := forcingCost_nonneg q D.T R C C₁ D.T_pos.le hR0 hC hC₁
  have hs0 := sobolevInverseCost_nonneg (inverseEnvelope C C₁) _ (inverseEnvelope_nonneg C C₁) ho q
  have hs := sobolevInverseCost_mono hi0 ho hInv le_rfl q
  have hop : sobolevInverseCost (sourceFixedCoercivity D.T D.F D.F₁ D.opInv)⁻¹
      (operatorCost q D.T R C C₁ C₂ D.L) q*operatorCost q D.T R C C₁ C₂ D.L ≤
      weakCost q D.T R C C₁ C₂ D.L := by
    apply (mul_le_mul_of_nonneg_right hs ho).trans
    unfold weakCost
    nlinarith [mul_nonneg hs0 hf]
  have hfp : sobolevInverseCost (sourceFixedCoercivity D.T D.F D.F₁ D.opInv)⁻¹
      (operatorCost q D.T R C C₁ C₂ D.L) q*forcingCost q D.T R C C₁ ≤
      weakCost q D.T R C C₁ C₂ D.L := by
    apply (mul_le_mul_of_nonneg_right hs hf).trans
    unfold weakCost
    nlinarith [mul_nonneg hs0 ho]
  have hsqrt : sqrt D.T ≤ 1 := by nlinarith [sqrt_nonneg D.T, sq_sqrt D.T_pos.le]
  have htrace : coordinateTraceCost D.T ≤ Ti+2 := by
    unfold coordinateTraceCost
    have hmul := mul_le_mul hTi hsqrt (sqrt_nonneg D.T) hTi0
    nlinarith
  have ht0 := coordinateTraceCost_nonneg D.T D.T_pos.le
  have hg0 : 0 ≤ D.frameLower⁻¹ := inv_nonneg.mpr D.frameLower_pos.le
  have hd0 := accelerationBlockAmplitude_nonneg (ι := Fin 4) q R C C₁ 1 1 hR0 hC hC₁ zero_le_one zero_le_one
  have hdt := accelerationBlockAmplitude_nonneg (ι := Fin 4) q R C C₁ 1 (coordinateTraceCost D.T)
    hR0 hC hC₁ zero_le_one ht0
  have hacc : accelerationBlockAmplitude (Fin 4) q R C C₁ 1 (coordinateTraceCost D.T) ≤
      accelerationBlockAmplitude (Fin 4) q R C C₁ 1 (Ti+2) := by
    have ha := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q R C hR0 hC
    have hb := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q R C₁ hR0 hC₁
    unfold accelerationBlockAmplitude
    gcongr
  have hg := inverseBlockCost_mono (ι := Fin 4) q hg0 hR0 (by positivity : 0 ≤ 3*C^2) hd0 hGram le_rfl le_rfl
  have hgc := inverseBlockCost_mono (ι := Fin 4) q hg0 hR0 (by positivity : 0 ≤ 3*C^2) hdt hGram le_rfl hacc
  have hr := radius_guards q D.T Ti R C C₁ C₂ D.L D.T_pos.le hTi0 hR0 hC hC₁ hC₂
  have hr0 := add_nonneg (sobolevCoefficientRadius_nonneg (ι := Fin 4) R hR0) zero_le_one
  refine {
    Rc := R
    M := weakCost q D.T R C C₁ C₂ D.L
    CF := C
    CF₁ := C₁
    CH := curvatureAmplitude C C₂
    CM := C₁
    Cf := 1
    radius_lower := hR
    inverse_cost_lower := weakCost_one_le q D.T R C C₁ C₂ D.L D.T_pos.le hR0 hC hC₁ hC₂
    CF_nonneg := hC
    CF₁_nonneg := hC₁
    CH_nonneg := by unfold curvatureAmplitude; positivity
    CM_nonneg := hC₁
    Cf_nonneg := zero_le_one
    operator_budget := hop
    forcing_budget := hfp
    radius_budget := hr.1
    acceleration_budget := ?_
    continuous_acceleration_budget := ?_
    frame_bound := hF
    frame_derivative_bound := hF₁
    curvature_bound := coefficientCurvature_bound D.F D.F₂ D.H hdet D.second_equation
      R C C₂ hR0 hC hC₂ hF hF₂
    initial_strain_bound := ?_
    forcing_one := le_rfl
    forcing_time := hsqrt }
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 2)) hr0).trans hr.2.1
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgc (by norm_num : (0 : ℝ) ≤ 2)) hr0).trans hr.2.2
  · intro n x
    have he : (D.M0.field : Space → EndSpace) = D.F₁.field ⟨0,le_rfl,D.T_pos.le⟩ :=
      funext (fun y => (D.derivative_initial y).symm)
    rw [he]
    exact hF₁ n ⟨0,le_rfl,D.T_pos.le⟩ x

end EulerPacketParentMeanBudget
end
end EulerChunkUnit

section EulerChunkUnit

/-! Concrete source budgets from (21), stated in the actual classical
physical-label H⁶ word norms of the displacement, velocity and acceleration.
No multiplier bound or inverse-solver estimate is an input. -/

noncomputable section

namespace EulerPacketParentLabelBounds

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerLpTranslation EulerMeanClassicalWordBounds EulerPacketCofactor EulerPacketPiola
  EulerGevrey
open scoped ContDiff BoundedContinuousFunction

/-- The individual component of the literal three-field bound in (21). -/
def HasLabelBound (K : ℝ) (A : SmoothL2Field Space) : Prop :=
  ∀ n, classicalBlockSize direction 6 A.toLp A.translation_contDiff n ≤
    K^(n+1)*(n.factorial : ℝ)^2

variable {J : Type*} [TopologicalSpace J] [CompactSpace J]

theorem coefficient_gradient_bound (F : SmoothCoefficientPath J EndSpace)
    (A : J → SmoothL2Field Space) (L : Space →L[ℝ] Space) (hL : ‖L‖ ≤ 1)
    (heq : ∀ t x, F.field t x = fderiv ℝ (A t).field (L x))
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ t, HasLabelBound K (A t))
    (n : ℕ) (t : J) (x : Space) :
    ‖iteratedFDeriv ℝ n (F.field t : Space → EndSpace) x‖ ≤
      gradientAmplitude K*majorant (coefficientRadius K) 0 n := by
  have he : (F.field t : Space → EndSpace) = fun y => fderiv ℝ (A t).field (L y) := funext (heq t)
  rw [he]
  exact source_gradient_bound (A t).toLp (A t).translation_contDiff (A t).field (A t).smooth
    (A t).toLp_ae K hK (hb t) L hL n x

theorem coefficient_deformation_bound (F : SmoothCoefficientPath J EndSpace)
    (A : J → SmoothL2Field Space) (L : Space →L[ℝ] Space) (hL : ‖L‖ ≤ 1)
    (heq : ∀ t x, F.field t x = ContinuousLinearMap.id ℝ Space+fderiv ℝ (A t).field (L x))
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ t, HasLabelBound K (A t))
    (n : ℕ) (t : J) (x : Space) :
    ‖iteratedFDeriv ℝ n (F.field t : Space → EndSpace) x‖ ≤
      frameAmplitude K*majorant (coefficientRadius K) 0 n := by
  have he : (F.field t : Space → EndSpace) =
      fun y => ContinuousLinearMap.id ℝ Space+fderiv ℝ (A t).field (L y) := funext (heq t)
  rw [he]
  exact source_deformation_bound (A t).toLp (A t).translation_contDiff (A t).field (A t).smooth
    (A t).toLp_ae K hK (hb t) L hL n x

end EulerPacketParentLabelBounds

namespace EulerPacketParentLabelBudgets

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerLpTranslation
  EulerPacketCofactor EulerPacketPiola EulerPacketParentLabelBounds
open scoped ContDiff BoundedContinuousFunction

/-- The full normal/pressure/corrector multiplier budget follows from the
actual parent displacement and velocity in physical initial labels. -/
def normalBudget {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (D : EulerTransversePacketProvider.Data U) (q : ℕ)
    (A V : Icc (0 : ℝ) D.T → SmoothL2Field Space)
    (ℓ K : ℝ) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hK : 0 ≤ K)
    (hA : ∀ t, HasLabelBound K (A t)) (hV : ∀ t, HasLabelBound K (V t))
    (hF : ∀ t x, D.F.field t x = ContinuousLinearMap.id ℝ Space+fderiv ℝ (A t).field (ℓ • x))
    (hF₁ : ∀ t x, D.F₁.field t x = fderiv ℝ (V t).field (ℓ • x))
    (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1) :
    EulerTransversePacketJoin.NormalBudget D q
      (EulerPacketParentNormalBudget.radius (coefficientRadius K) (frameAmplitude K) (gradientAmplitude K)) :=
  EulerPacketParentNormalBudget.sourceNormalBudget D (coefficientRadius K) (frameAmplitude K) (gradientAmplitude K)
    (coefficientRadius_nonneg K) (frameAmplitude_nonneg K) (gradientAmplitude_nonneg K) hdet
    (coefficient_deformation_bound D.F A (ℓ • ContinuousLinearMap.id ℝ Space)
      (labelScaling_norm_le ℓ hℓ hℓ1) hF K hK hA)
    (coefficient_gradient_bound D.F₁ V (ℓ • ContinuousLinearMap.id ℝ Space)
      (labelScaling_norm_le ℓ hℓ hℓ1) hF₁ K hK hV) q

/-- The actual mean variational inverse budget is constructed from the
three literal parent fields in (21), det F=1, and the inverse time length. -/
def meanBudget (D : EulerMeanPacketProvider.Data) (q : ℕ)
    (A V W : Icc (0 : ℝ) D.T → SmoothL2Field Space)
    (Ti K : ℝ) (hT : D.T ≤ 1) (hTi : D.T⁻¹ ≤ Ti) (hK : 0 ≤ K)
    (hA : ∀ t, HasLabelBound K (A t)) (hV : ∀ t, HasLabelBound K (V t))
    (hW : ∀ t, HasLabelBound K (W t))
    (hF : ∀ t x, D.F.field t x = ContinuousLinearMap.id ℝ Space+fderiv ℝ (A t).field (D.ℓ • x))
    (hF₁ : ∀ t x, D.F₁.field t x = fderiv ℝ (V t).field (D.ℓ • x))
    (hF₂ : ∀ t x, D.F₂.field t x = fderiv ℝ (W t).field (D.ℓ • x))
    (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1) :
    EulerMeanPacketProvider.Budget D q
      (EulerPacketParentMeanBudget.radius q D.T Ti (coefficientRadius K)
        (frameAmplitude K) (gradientAmplitude K) (gradientAmplitude K) D.L) :=
  EulerPacketParentMeanBudget.sourceMeanBudget D q Ti (coefficientRadius K)
    (frameAmplitude K) (gradientAmplitude K) (gradientAmplitude K)
    hT hTi (coefficientRadius_lower K) (frameAmplitude_nonneg K) (gradientAmplitude_nonneg K)
    (gradientAmplitude_nonneg K) hdet
    (coefficient_deformation_bound D.F A (D.ℓ • ContinuousLinearMap.id ℝ Space)
      (labelScaling_norm_le D.ℓ D.ℓ_pos.le D.ℓ_le_one) hF K hK hA)
    (coefficient_gradient_bound D.F₁ V (D.ℓ • ContinuousLinearMap.id ℝ Space)
      (labelScaling_norm_le D.ℓ D.ℓ_pos.le D.ℓ_le_one) hF₁ K hK hV)
    (coefficient_gradient_bound D.F₂ W (D.ℓ • ContinuousLinearMap.id ℝ Space)
      (labelScaling_norm_le D.ℓ D.ℓ_pos.le D.ℓ_le_one) hF₂ K hK hW)

end EulerPacketParentLabelBudgets
end
end EulerChunkUnit


