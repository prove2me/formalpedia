-- Prove2me | Definitions.hex_69.hex_10.Def_EulerChunk3641_016cbu
-- name    : EulerChunk3641_016cbu
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:54:41.699169+00:00
-- url     : https://prove2.me/theorems/6910556c-e6c7-5cdb-bc42-7038375a6e00
-- title:
--   EulerChunk3641_016cbu
-- statement:
--   EulerChunk3641_016cbu is a chunk in the Euler development, the 016cb successor importing only the published Def_EulerChunk3641_016cau module. It gives same-radius normalized bounds for the literal slow and fast packet jet expressions.

import Definitions.hex_e4.hex_c9.Def_EulerChunk3641_016cau
section EulerChunkUnit

/-! Same-radius normalized bounds for the literal slow and fast packet jet expressions. -/

noncomputable section

namespace EulerPacketCylinderField

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerPacketPointJets EulerPacketProfileRecursion EulerCylinderPathProduct
  EulerCylinderScalarPrimitive EulerMeanCoefficients EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

namespace SpatialJetField

variable {P T : ℝ} [Fact (0 < P)] {J K : Domain → VectorJet}
  (G : SpatialJetField P T J) (H : SpatialJetField P T K) (hT : 0 ≤ T)
  (g h b : C(Icc (0 : ℝ) T,ℝ))
  (hg : ∀ t, 0 < g t) (hh : ∀ t, 0 < h t) (hb : ∀ t, 0 < b t)

theorem slowAdvection_normalized_bound
    {inverse : Domain → Space →L[ℝ] Space} (F : MatrixCoefficient T inverse)
    {R A B : ℝ} {d e : ℕ}
    (hG : (G.field.normalized hT g hg).WordBound 6 R A d)
    (hH : (H.field.normalized hT h hh).WordBound 6 R B e)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hRF : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hF : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath F.path) a‖ ≤ C*majorant Rc 0 n)
    (c : ℝ) (hc : 0 ≤ c) (hprofile : ∀ t, |productProfileRatio g h b hb t| ≤ c) :
    ((slowAdvection F G H).normalized hT b hb).WordBound 6 R
      (c*(9*productBlockConstant P*(3*sobolevCoefficientAmplitude (Fin 4) 6 Rc C*A)*B))
      (d+e+1) := by
  have hm := Field.WordBound.normalized_multiply hT hG F Rc C hRc hC hA hRF hF
  have ham : 0 ≤ 3*sobolevCoefficientAmplitude (Fin 4) 6 Rc C*A :=
    mul_nonneg (mul_nonneg (by norm_num)
      (sobolevCoefficientAmplitude_nonneg 6 Rc C hRc hC)) hA
  have hs := Field.WordBound.normalized_spatialTransport hT hm hH hR ham hB c hc hprofile
  exact hs.of_path_eq _ rfl

theorem fastAdvection_normalized_bound
    {normal : VectorField} (N : VectorCoefficient T normal)
    {R A B : ℝ} {d e : ℕ}
    (hG : (G.field.normalized hT g hg).WordBound 6 R A d)
    (hH : (H.field.normalized hT h hh).WordBound 6 R B e)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hRN : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hN : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath N.path) a‖ ≤ C*majorant Rc 0 n)
    (c : ℝ) (hc : 0 ≤ c) (hprofile : ∀ t, |productProfileRatio g h b hb t| ≤ c) :
    ((fastAdvection N G H).normalized hT b hb).WordBound 6 R
      (c*(3*productBlockConstant P*(3*sobolevCoefficientAmplitude (Fin 4) 6 Rc C*A)*B))
      (d+e+1) := by
  have hm := Field.WordBound.normalized_multiply hT hG N.normalMatrix Rc C hRc hC hA hRN
    (N.normalMatrix_bound Rc C hN)
  have hd := Field.WordBound.normalized_derivative hT hH 0
  have ham : 0 ≤ 3*sobolevCoefficientAmplitude (Fin 4) 6 Rc C*A :=
    mul_nonneg (mul_nonneg (by norm_num)
      (sobolevCoefficientAmplitude_nonneg 6 Rc C hRc hC)) hA
  have hs := Field.WordBound.normalized_scalarProduct hT hm hd scalarProject
    (le_of_eq scalarProject_norm) hR ham hB c hc hprofile
  have he := hs.of_path_eq ((fastAdvection N G H).normalized hT b hb) rfl
  simpa only [Nat.add_assoc] using he

end SpatialJetField

namespace Field

variable {P T : ℝ} [Fact (0 < P)] (hT : 0 ≤ T)
  (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)

theorem WordBound.normalized_slowPressure
    {inverse : Domain → Space →L[ℝ] Space} (F : MatrixCoefficient T inverse)
    (p : ScalarField) (G : Field P T (pressureGradient p))
    {q d : ℕ} {R A : ℝ} (hG : (G.normalized hT g hg).WordBound q R A d)
    (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hRF : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hF : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath F.path) a‖ ≤ C*majorant Rc 0 n) :
    ((slowPressure F p G).normalized hT g hg).WordBound q R
      (3*sobolevCoefficientAmplitude (Fin 4) q Rc C*A) d := by
  have hm := WordBound.normalized_multiply hT hG F.adjoint Rc C hRc hC hA hRF
    (F.adjoint_bound Rc C hF)
  exact hm.of_path_eq _ rfl

theorem WordBound.normalized_linearPart
    {strain : Domain → Space →L[ℝ] Space} (M : MatrixCoefficient T strain)
    {raw raw_t : VectorField} (G : Field P T raw) (H : Field P T raw_t)
    (hTpos : 0 < T) (hd : TimeDerivative hTpos.le G H)
    (s : Set ℝ) (hs : s = Icc (0 : ℝ) T)
    {q d : ℕ} {R A B : ℝ}
    (hG : (G.normalized hT g hg).WordBound q R A d)
    (hH : (H.normalized hT g hg).WordBound q R B d)
    (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hRM : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hM : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath M.path) a‖ ≤ C*majorant Rc 0 n) :
    ((linearPart M G H hTpos hd s hs).normalized hT g hg).WordBound q R
      (B+3*sobolevCoefficientAmplitude (Fin 4) q Rc C*A) d := by
  have hm := WordBound.normalized_multiply hT hG M Rc C hRc hC hA hRM hM
  have ha := WordBound.normalized_add hT hH hm
  exact ha.of_path_eq _ rfl

end Field
end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! A single coefficient cost bounds every elementary nonlinear packet term. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerMeanCoefficients EulerParameterWordGevrey EulerGevrey EulerCylinderPathProduct
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] {O : Operators}

structure CoefficientBudget (C : CoefficientData P T O) where
  Rc : ℝ
  amplitude : ℝ
  Rc_nonneg : 0 ≤ Rc
  amplitude_nonneg : 0 ≤ amplitude
  inverse_bound : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath C.inverse.path) a‖ ≤
    amplitude*majorant Rc 0 n
  strain_bound : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath C.strain.path) a‖ ≤
    amplitude*majorant Rc 0 n
  normal_bound : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath C.normal.path) a‖ ≤
    amplitude*majorant Rc 0 n

namespace CoefficientBudget

variable {C : CoefficientData P T O} (B : CoefficientBudget C)

def multiplierCost : ℝ := 3*sobolevCoefficientAmplitude (Fin 4) 6 B.Rc B.amplitude
def slowCost : ℝ := 9*productBlockConstant P*B.multiplierCost
def fastCost : ℝ := 3*productBlockConstant P*B.multiplierCost
def linearCost : ℝ := 1+B.multiplierCost
def termCost : ℝ := 2*(1+B.multiplierCost+B.slowCost)

omit [Fact (0 < P)] in
theorem multiplierCost_nonneg : 0 ≤ B.multiplierCost :=
  mul_nonneg (by norm_num) (sobolevCoefficientAmplitude_nonneg 6 B.Rc B.amplitude
    B.Rc_nonneg B.amplitude_nonneg)

theorem slowCost_nonneg : 0 ≤ B.slowCost :=
  mul_nonneg (mul_nonneg (by norm_num) (productBlockConstant_nonneg P)) B.multiplierCost_nonneg

theorem fastCost_nonneg : 0 ≤ B.fastCost :=
  mul_nonneg (mul_nonneg (by norm_num) (productBlockConstant_nonneg P)) B.multiplierCost_nonneg

theorem fastCost_le_slowCost : B.fastCost ≤ B.slowCost := by
  unfold fastCost slowCost
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 9) (productBlockConstant_nonneg P))
    B.multiplierCost_nonneg

omit [Fact (0 < P)] in
theorem linearCost_nonneg : 0 ≤ B.linearCost := add_nonneg zero_le_one B.multiplierCost_nonneg

theorem termCost_nonneg : 0 ≤ B.termCost := by
  have hm := B.multiplierCost_nonneg
  have hs := B.slowCost_nonneg
  unfold termCost
  positivity

theorem one_le_termCost : 1 ≤ B.termCost := by
  have hm := B.multiplierCost_nonneg
  have hs := B.slowCost_nonneg
  unfold termCost
  linarith

theorem twice_slowCost_le : 2*B.slowCost ≤ B.termCost := by
  have hm := B.multiplierCost_nonneg
  unfold termCost
  linarith

theorem twice_fastCost_le : 2*B.fastCost ≤ B.termCost :=
  (mul_le_mul_of_nonneg_left B.fastCost_le_slowCost (by norm_num)).trans B.twice_slowCost_le

theorem twice_linearCost_le : 2*B.linearCost ≤ B.termCost := by
  have hs := B.slowCost_nonneg
  unfold termCost linearCost
  linarith

theorem twice_multiplierCost_le : 2*B.multiplierCost ≤ B.termCost := by
  have hs := B.slowCost_nonneg
  unfold termCost
  linarith

variable {J K : Domain → VectorJet} (G : SpatialJetField P T J) (H : SpatialJetField P T K)
  (hT : 0 ≤ T) (g h b : C(Icc (0 : ℝ) T,ℝ))
  (hg : ∀ t, 0 < g t) (hh : ∀ t, 0 < h t) (hb : ∀ t, 0 < b t)

theorem slow_bound {R : ℝ} {d e : ℕ}
    (hG : (G.field.normalized hT g hg).WordBound 6 R 1 d)
    (hH : (H.field.normalized hT h hh).WordBound 6 R 1 e)
    (hR : 0 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) B.Rc ≤ R)
    (hp : ∀ t, g t*h t ≤ b t) :
    ((SpatialJetField.slowAdvection C.inverse G H).normalized hT b hb).WordBound 6 R
      B.slowCost (d+e+1) := by
  have hbound := G.slowAdvection_normalized_bound H hT g h b hg hh hb C.inverse hG hH
    hR zero_le_one zero_le_one B.Rc B.amplitude B.Rc_nonneg B.amplitude_nonneg hRc
    B.inverse_bound 1 zero_le_one
    (productProfileRatio_abs_le g h b (fun t => (hg t).le) (fun t => (hh t).le) hb 1
      (by simpa only [one_mul] using hp))
  simpa only [one_mul,mul_one,slowCost,multiplierCost] using hbound

theorem fast_bound {R : ℝ} {d e : ℕ}
    (hG : (G.field.normalized hT g hg).WordBound 6 R 1 d)
    (hH : (H.field.normalized hT h hh).WordBound 6 R 1 e)
    (hR : 0 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) B.Rc ≤ R)
    (hp : ∀ t, g t*h t ≤ b t) :
    ((SpatialJetField.fastAdvection C.normal G H).normalized hT b hb).WordBound 6 R
      B.fastCost (d+e+1) := by
  have hbound := G.fastAdvection_normalized_bound H hT g h b hg hh hb C.normal hG hH
    hR zero_le_one zero_le_one B.Rc B.amplitude B.Rc_nonneg B.amplitude_nonneg hRc
    B.normal_bound 1 zero_le_one
    (productProfileRatio_abs_le g h b (fun t => (hg t).le) (fun t => (hh t).le) hb 1
      (by simpa only [one_mul] using hp))
  simpa only [one_mul,mul_one,fastCost,multiplierCost] using hbound

end CoefficientBudget
end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The old-corrector time term and old pressure term use the same fixed coefficient budget. -/

noncomputable section

namespace EulerPacketCylinderField.CoefficientBudget

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerParameterWordGevrey EulerPacketTimeProfile EulerPacketShiftArithmetic

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {C : CoefficientData P T O}
  (B : CoefficientBudget C)

theorem slowCost_le : B.slowCost ≤ B.termCost := by
  have h := B.twice_slowCost_le
  have h0 := B.slowCost_nonneg
  linarith

theorem fastCost_le : B.fastCost ≤ B.termCost := B.fastCost_le_slowCost.trans B.slowCost_le

theorem linearCost_le : B.linearCost ≤ B.termCost := by
  have h := B.twice_linearCost_le
  have h0 := B.linearCost_nonneg
  linarith

theorem multiplierCost_le : B.multiplierCost ≤ B.termCost := by
  have h := B.twice_multiplierCost_le
  have h0 := B.multiplierCost_nonneg
  linarith

variable (hT : 0 < T) (S : Scales (Icc (0 : ℝ) T)) (p : ℕ)
  (b : C(Icc (0 : ℝ) T,ℝ)) (hb : ∀ t, 0 < b t)

theorem previousLinear_bound {raw raw_t : VectorField}
    (G : Field P T raw) (H : Field P T raw_t) (htime : TimeDerivative hT.le G H)
    {R : ℝ}
    (hG : (G.normalized hT.le (S.high (p-1)) (S.high_pos (p-1))).WordBound 6 R 1 (highShift (p-1)))
    (hH : (H.normalized hT.le (S.high (p-1)) (S.high_pos (p-1))).WordBound 6 R 1 (highShift (p-1)))
    (hRc : sobolevCoefficientRadius (Fin 4) B.Rc ≤ R)
    (hprofile : ∀ t, S.high (p-1) t ≤ b t) :
    ((Field.linearPart C.strain G H hT htime O.interval C.interval_eq).normalized hT.le b hb).WordBound
      6 R B.linearCost (highShift (p-1)) := by
  have hm := Field.WordBound.normalized_linearPart hT.le (S.high (p-1)) (S.high_pos (p-1))
    C.strain G H hT htime O.interval C.interval_eq hG hH
    B.Rc B.amplitude B.Rc_nonneg B.amplitude_nonneg zero_le_one hRc B.strain_bound
  have h := hm.enlargeProfile hT.le b hb hprofile
  simpa only [linearCost,multiplierCost,mul_one] using h

theorem previousPressure_bound (q : ScalarField) (G : Field P T (pressureGradient q))
    {R : ℝ}
    (hG : (G.normalized hT.le (S.high (p-1)) (S.high_pos (p-1))).WordBound 6 R 1 (highShift (p-1)))
    (hRc : sobolevCoefficientRadius (Fin 4) B.Rc ≤ R)
    (hprofile : ∀ t, S.high (p-1) t ≤ b t) :
    ((Field.slowPressure C.inverse q G).normalized hT.le b hb).WordBound 6 R B.multiplierCost
      (highShift (p-1)) := by
  have hm := Field.WordBound.normalized_slowPressure hT.le (S.high (p-1)) (S.high_pos (p-1))
    C.inverse q G hG B.Rc B.amplitude B.Rc_nonneg B.amplitude_nonneg zero_le_one hRc B.inverse_bound
  have h := hm.enlargeProfile hT.le b hb hprofile
  simpa only [multiplierCost,mul_one] using h

end EulerPacketCylinderField.CoefficientBudget
end
end EulerChunkUnit

section EulerChunkUnit

/-! Bounds on the actual masked slow and fast products, with zero terms charged no shifts. -/

noncomputable section

namespace EulerPacketCylinderField.PrefixBound

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerPacketTimeProfile EulerParameterWordGevrey

variable {P T : ℝ} [Fact (0 < P)] {p : ℕ} {a : ℕ → Profile}
  {F : PrefixFields P T p a} {hT : 0 ≤ T} {S : Scales (Icc (0 : ℝ) T)} {R : ℝ}
  (BF : PrefixBound F hT S R) {O : Operators} {C : CoefficientData P T O} (BC : CoefficientBudget C)

include BF

theorem maskedSlow_bound (l r : KnownPiece) (i j n : ℕ) {raw : VectorField} (W : Field P T raw)
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(x,θ)) = if i+j=n then
      slowAdvection (O.inverseFrame (t,(x,θ))) (l.jet O p a (t,(x,θ)) i) (r.jet O p a (t,(x,θ)) j) else 0)
    (b : C(Icc (0 : ℝ) T,ℝ)) (hb : ∀ t, 0 < b t)
    (hR : 0 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)
    (hprofile : i+j=n → l.active p i → r.active p j →
      ∀ t, l.profile S i t*r.profile S j t ≤ b t) :
    (W.normalized hT b hb).WordBound 6 R BC.slowCost
      (if i+j=n ∧ l.active p i ∧ r.active p j then l.shift i+r.shift j+1 else 0) := by
  by_cases hactive : i+j=n ∧ l.active p i ∧ r.active p j
  · have hbound := BC.slow_bound (F.pieceJet O l i) (F.pieceJet O r j) hT
      (l.profile S i) (r.profile S j) b (l.profile_pos S i) (r.profile_pos S j) hb
      (BF.pieceJet hR O l i) (BF.pieceJet hR O r j) hR hRc
      (hprofile hactive.1 hactive.2.1 hactive.2.2)
    have ht := hbound.normalized_of_raw_eq W hT b hb (fun t x θ => by
      rw [he t x θ,if_pos hactive.1])
    simpa only [if_pos hactive] using ht
  · have hz : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(x,θ)) = 0 := by
      intro t x θ
      rw [he t x θ]
      by_cases hn : i+j=n
      · rw [if_pos hn]
        by_cases hl : l.active p i
        · have hr : ¬ r.active p j := fun hr => hactive ⟨hn,hl,hr⟩
          rw [r.jet_zero_of_inactive O p a (t,(x,θ)) j hr,map_zero]
        · rw [l.jet_zero_of_inactive O p a (t,(x,θ)) i hl,map_zero,LinearMap.zero_apply]
      · rw [if_neg hn]
    have ht := (Field.wordBound_normalized_of_zero W hz hT b hb 6 R 0).mono_amplitude hR BC.slowCost_nonneg
    simpa only [if_neg hactive] using ht

theorem maskedFast_bound (l r : KnownPiece) (i j n : ℕ) {raw : VectorField} (W : Field P T raw)
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(x,θ)) = if i+j=n then
      fastAdvection (O.normal (t,(x,θ))) (l.jet O p a (t,(x,θ)) i) (r.jet O p a (t,(x,θ)) j) else 0)
    (b : C(Icc (0 : ℝ) T,ℝ)) (hb : ∀ t, 0 < b t)
    (hR : 0 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)
    (hprofile : i+j=n → l.active p i → r.active p j →
      ∀ t, l.profile S i t*r.profile S j t ≤ b t) :
    (W.normalized hT b hb).WordBound 6 R BC.fastCost
      (if i+j=n ∧ l.active p i ∧ r.active p j then l.shift i+r.shift j+1 else 0) := by
  by_cases hactive : i+j=n ∧ l.active p i ∧ r.active p j
  · have hbound := BC.fast_bound (F.pieceJet O l i) (F.pieceJet O r j) hT
      (l.profile S i) (r.profile S j) b (l.profile_pos S i) (r.profile_pos S j) hb
      (BF.pieceJet hR O l i) (BF.pieceJet hR O r j) hR hRc
      (hprofile hactive.1 hactive.2.1 hactive.2.2)
    have ht := hbound.normalized_of_raw_eq W hT b hb (fun t x θ => by
      rw [he t x θ,if_pos hactive.1])
    simpa only [if_pos hactive] using ht
  · have hz : ∀ (t : Icc (0 : ℝ) T) x θ, raw (t,(x,θ)) = 0 := by
      intro t x θ
      rw [he t x θ]
      by_cases hn : i+j=n
      · rw [if_pos hn]
        by_cases hl : l.active p i
        · have hr : ¬ r.active p j := fun hr => hactive ⟨hn,hl,hr⟩
          rw [r.jet_zero_of_inactive O p a (t,(x,θ)) j hr,map_zero]
        · rw [l.jet_zero_of_inactive O p a (t,(x,θ)) i hl,map_zero,LinearMap.zero_apply]
      · rw [if_neg hn]
    have ht := (Field.wordBound_normalized_of_zero W hz hT b hb 6 R 0).mono_amplitude hR BC.fastCost_nonneg
    simpa only [if_neg hactive] using ht

end EulerPacketCylinderField.PrefixBound
end
end EulerChunkUnit

section EulerChunkUnit

/-! Same-radius estimates for the fifteen actual forcing families, before and after angular projection. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerPacketTimeProfile EulerPacketShiftArithmetic EulerParameterWordGevrey

namespace KnownTerm

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {C : CoefficientData P T O}

def amplitude (k : KnownTerm) (B : CoefficientBudget C) : ℝ :=
  match k with
  | .previousLinear => B.linearCost
  | .previousPressure => B.multiplierCost
  | .slow _ _ => B.slowCost
  | _ => B.fastCost

theorem amplitude_nonneg (k : KnownTerm) (B : CoefficientBudget C) : 0 ≤ k.amplitude B := by
  cases k <;> first
    | exact B.linearCost_nonneg
    | exact B.multiplierCost_nonneg
    | exact B.slowCost_nonneg
    | exact B.fastCost_nonneg

theorem twice_amplitude_le (k : KnownTerm) (B : CoefficientBudget C) :
    2*k.amplitude B ≤ B.termCost := by
  cases k <;> first
    | exact B.twice_linearCost_le
    | exact B.twice_multiplierCost_le
    | exact B.twice_slowCost_le
    | exact B.twice_fastCost_le

theorem amplitude_le (k : KnownTerm) (B : CoefficientBudget C) : k.amplitude B ≤ B.termCost := by
  have h := k.twice_amplitude_le B
  have h0 := k.amplitude_nonneg B
  linarith

def meanBudgetShift (k : KnownTerm) (p i j : ℕ) : ℕ := if k.zeroMean then 0 else k.budgetShift p i j

theorem meanBudgetShift_lt (k : KnownTerm) (p i j : ℕ) (hp : 2 ≤ p) :
    k.meanBudgetShift p i j < meanForceShift p := by
  by_cases hz : k.zeroMean = true
  · simp only [meanBudgetShift,if_pos hz]
    have h := force_shift_dominates_grade p hp
    omega
  · simp only [meanBudgetShift,if_neg hz]
    exact k.budgetShift_lt_mean p i j hp (Bool.eq_false_of_not_eq_true hz)

end KnownTerm

namespace PrefixBound

variable {P T : ℝ} [Fact (0 < P)] {p : ℕ} {a : ℕ → Profile}
  {F : PrefixFields P T p a} {O : Operators} {C : CoefficientData P T O}
  (hp : 2 ≤ p) (hT : 0 < T) {corrector_t : VectorField} (Ct : Field P T corrector_t)
  (hCt : TimeDerivative hT.le (F.corrector (p-1) (by omega)) Ct)
  (pressure : Field P T (pressureGradient (a (p-1)).highPressure))
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ}
  (BF : PrefixBound F hT.le S R) (BC : CoefficientBudget C)
  (hCtBound : (Ct.normalized hT.le (S.high (p-1)) (S.high_pos (p-1))).WordBound 6 R 1 (highShift (p-1)))
  (hPressureBound : (pressure.normalized hT.le (S.high (p-1)) (S.high_pos (p-1))).WordBound 6 R 1
    (highShift (p-1)))
  (hR : 0 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)

include BF hCtBound hPressureBound hR hRc

theorem raw_term_bound (k : KnownTerm) (i j : ℕ)
    (b : C(Icc (0 : ℝ) T,ℝ)) (hb : ∀ t, 0 < b t) (hprofile : k.ProfileFits S p i j b) :
    ((F.termField C (by omega) hT Ct hCt pressure k i j).normalized hT.le b hb).WordBound
      6 R (k.amplitude BC) (k.budgetShift p i j) := by
  cases k with
  | previousLinear =>
      by_cases hij : i=0 ∧ j=0
      · have hbound := BC.previousLinear_bound hT S p b hb (F.corrector (p-1) (by omega)) Ct hCt
          (BF.corrector (p-1) (by omega) (by omega)) hCtBound hRc hprofile
        have ht := hbound.normalized_of_raw_eq (F.termField C (by omega) hT Ct hCt pressure .previousLinear i j)
          hT.le b hb (fun t x θ => by simp only [KnownTerm.raw,if_pos hij])
        simpa only [KnownTerm.amplitude,KnownTerm.budgetShift,if_pos hij] using ht
      · have hz : ∀ (t : Icc (0 : ℝ) T) x θ, KnownTerm.previousLinear.raw O p a i j (t,(x,θ)) = 0 := by
          intro t x θ
          simp only [KnownTerm.raw,if_neg hij]
        have ht := (Field.wordBound_normalized_of_zero
          (F.termField C (by omega) hT Ct hCt pressure .previousLinear i j) hz hT.le b hb 6 R 0).mono_amplitude
            hR BC.linearCost_nonneg
        simpa only [KnownTerm.amplitude,KnownTerm.budgetShift,if_neg hij] using ht
  | previousPressure =>
      by_cases hij : i=0 ∧ j=0
      · have hbound := BC.previousPressure_bound hT S p b hb (a (p-1)).highPressure pressure
          hPressureBound hRc hprofile
        have ht := hbound.normalized_of_raw_eq (F.termField C (by omega) hT Ct hCt pressure .previousPressure i j)
          hT.le b hb (fun t x θ => by simp only [KnownTerm.raw,if_pos hij])
        simpa only [KnownTerm.amplitude,KnownTerm.budgetShift,if_pos hij] using ht
      · have hz : ∀ (t : Icc (0 : ℝ) T) x θ, KnownTerm.previousPressure.raw O p a i j (t,(x,θ)) = 0 := by
          intro t x θ
          simp only [KnownTerm.raw,if_neg hij]
        have ht := (Field.wordBound_normalized_of_zero
          (F.termField C (by omega) hT Ct hCt pressure .previousPressure i j) hz hT.le b hb 6 R 0).mono_amplitude
            hR BC.multiplierCost_nonneg
        simpa only [KnownTerm.amplitude,KnownTerm.budgetShift,if_neg hij] using ht
  | slow l r =>
      exact BF.maskedSlow_bound BC l r i j p (F.termField C (by omega) hT Ct hCt pressure (.slow l r) i j)
        (fun _ _ _ => rfl) b hb hR hRc hprofile
  | fastMeanHigh =>
      exact BF.maskedFast_bound BC .mean .high i j (p+1)
        (F.termField C (by omega) hT Ct hCt pressure .fastMeanHigh i j)
        (fun _ _ _ => rfl) b hb hR hRc hprofile
  | fastMeanCorrector =>
      exact BF.maskedFast_bound BC .mean .corrector i j (p+1)
        (F.termField C (by omega) hT Ct hCt pressure .fastMeanCorrector i j)
        (fun _ _ _ => rfl) b hb hR hRc hprofile
  | fastCorrectorHigh =>
      exact BF.maskedFast_bound BC .corrector .high i j (p+1)
        (F.termField C (by omega) hT Ct hCt pressure .fastCorrectorHigh i j)
        (fun _ _ _ => rfl) b hb hR hRc hprofile
  | fastCorrectorCorrector =>
      exact BF.maskedFast_bound BC .corrector .corrector i j (p+1)
        (F.termField C (by omega) hT Ct hCt pressure .fastCorrectorCorrector i j)
        (fun _ _ _ => rfl) b hb hR hRc hprofile

theorem mean_term_bound (k : KnownTerm) (i j : ℕ) :
    ((F.meanTermField C (by omega) hT Ct hCt pressure k i j).normalized hT.le (S.mean p) (S.mean_pos p)).WordBound
      6 R BC.termCost (k.meanBudgetShift p i j) := by
  by_cases hz : k.zeroMean = true
  · have hzraw : ∀ (t : Icc (0 : ℝ) T) x θ, k.meanRaw O p a i j (t,(x,θ)) = 0 := by
      intro t x θ
      simp only [KnownTerm.meanRaw,if_pos hz,Pi.zero_apply]
    have ht := (Field.wordBound_normalized_of_zero
      (F.meanTermField C (by omega) hT Ct hCt pressure k i j) hzraw hT.le
      (S.mean p) (S.mean_pos p) 6 R 0).mono_amplitude hR BC.termCost_nonneg
    simpa only [KnownTerm.meanBudgetShift,if_pos hz] using ht
  · have hbound := raw_term_bound hp hT Ct hCt pressure BF BC hCtBound hPressureBound hR hRc
      k i j (S.mean p) (S.mean_pos p) (k.mean_profile_fits S p i j hp (Bool.eq_false_of_not_eq_true hz))
    have ht := (hbound.normalized_angleMean hT.le).normalized_of_raw_eq
      (F.meanTermField C (by omega) hT Ct hCt pressure k i j) hT.le (S.mean p) (S.mean_pos p)
      (fun t x θ => by simp only [KnownTerm.meanRaw,if_neg hz,C.period_eq])
    have hh := ht.mono_amplitude hR (k.amplitude_le BC)
    simpa only [KnownTerm.meanBudgetShift,if_neg hz] using hh

theorem high_term_bound (k : KnownTerm) (i j : ℕ) :
    ((F.highTermField C (by omega) hT Ct hCt pressure k i j).normalized hT.le (S.high p) (S.high_pos p)).WordBound
      6 R BC.termCost (k.budgetShift p i j) := by
  by_cases hm : k.meanOnly = true
  · have hzraw : ∀ (t : Icc (0 : ℝ) T) x θ, k.highRaw O p a i j (t,(x,θ)) = 0 := by
      intro t x θ
      simp only [KnownTerm.highRaw,if_pos hm,Pi.zero_apply]
    exact (Field.wordBound_normalized_of_zero
      (F.highTermField C (by omega) hT Ct hCt pressure k i j) hzraw hT.le
      (S.high p) (S.high_pos p) 6 R (k.budgetShift p i j)).mono_amplitude hR BC.termCost_nonneg
  · have hbound := raw_term_bound hp hT Ct hCt pressure BF BC hCtBound hPressureBound hR hRc
      k i j (S.high p) (S.high_pos p) (k.high_profile_fits S p i j (Bool.eq_false_of_not_eq_true hm))
    by_cases hz : k.zeroMean = true
    · have ht := hbound.normalized_of_raw_eq (F.highTermField C (by omega) hT Ct hCt pressure k i j)
        hT.le (S.high p) (S.high_pos p)
        (fun t x θ => by simp only [KnownTerm.highRaw,if_neg hm,if_pos hz])
      exact ht.mono_amplitude hR (k.amplitude_le BC)
    · have ht := (hbound.normalized_highPart hT.le (S.high p) (S.high_pos p)).normalized_of_raw_eq
        (F.highTermField C (by omega) hT Ct hCt pressure k i j) hT.le (S.high p) (S.high_pos p)
        (fun t x θ => by simp only [KnownTerm.highRaw,if_neg hm,if_neg hz,C.period_eq])
      exact ht.mono_amplitude hR (k.twice_amplitude_le BC)

end PrefixBound
end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Exact mean and high forcing sums.  Periodic BA/BC terms are absent from the
mean force, and the angle-constant BB term is absent from the high force.
Every summand is the genuine continuous cylinder L² path already constructed.
-/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory Finset EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)]

theorem angleMean_congr_at (P : ℝ) (f g : VectorField) (t : ℝ) (x : Space)
    (h : ∀ θ : ℝ, f (t,(x,θ)) = g (t,(x,θ))) (θ : ℝ) :
    angleMean P f (t,(x,θ)) = angleMean P g (t,(x,θ)) := by
  unfold angleMean
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact h s

theorem angleMean_neg_finsetSum {ι : Type*} (s : Finset ι) (raw : ι → VectorField)
    (G : ∀ i, Field P T (raw i)) (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    angleMean P (fun z => -(∑ i ∈ s, raw i z)) (t,(x,θ)) =
      -(∑ i ∈ s, angleMean P (raw i) (t,(x,θ))) := by
  unfold angleMean
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_finsetSum (fun i _ => ((G i).raw_angle_continuous t x).intervalIntegrable 0 P)]
  simp only [smul_neg, Finset.smul_sum]

variable {O : Operators} {p : ℕ} {a : ℕ → Profile}

theorem PrefixFields.knownForce_decomposition (F : PrefixFields P T p a)
    (hp : 2 ≤ p) (hc : (a 0).corrector = 0) (hB₁ : (a 1).mean = 0)
    (hA : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      inner ℝ (O.normal (t,(x,θ))) ((a i).high (t,(x,θ))) = 0)
    (hB : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      (a i).mean (t,(x,θ)) = (a i).mean (t,(x,0)))
    (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    EulerPacketProfileRecursion.knownForce O p a (t,(x,θ)) =
      -(∑ q ∈ knownTermIndices p, q.1.raw O p a q.2.1 q.2.2 (t,(x,θ))) :=
  knownForce_eq_term_sum O p hp a hc hB₁ (t,(x,θ))
    (fun i => KnownPiece.high_tangent hA i t x θ)
    (fun i => (F.meanPiece_angleIndependent hB i t x).angular θ)

variable (F : PrefixFields P T p a) (C : CoefficientData P T O)
    (hp : 2 ≤ p) (hT : 0 < T) {corrector_t : VectorField}
    (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a (p-1)).highPressure))
    (hc : (a 0).corrector = 0) (hB₁ : (a 1).mean = 0)
    (hA : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      inner ℝ (O.normal (t,(x,θ))) ((a i).high (t,(x,θ))) = 0)
    (hB : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      (a i).mean (t,(x,θ)) = (a i).mean (t,(x,0)))

include C hp hT Ct hCt pressure hc hB₁ hA hB in
theorem PrefixFields.meanForce_decomposition (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    EulerPacketProfileRecursion.meanForce O p a (t,(x,θ)) =
      -(∑ q ∈ knownTermIndices p, q.1.meanRaw O p a q.2.1 q.2.2 (t,(x,θ))) := by
  calc
    _ = angleMean P (fun z => -(∑ q ∈ knownTermIndices p,
        q.1.raw O p a q.2.1 q.2.2 z)) (t,(x,θ)) := by
      unfold EulerPacketProfileRecursion.meanForce
      rw [C.period_eq]
      exact angleMean_congr_at P _ _ t x (F.knownForce_decomposition hp hc hB₁ hA hB t x) θ
    _ = -(∑ q ∈ knownTermIndices p, angleMean P (q.1.raw O p a q.2.1 q.2.2) (t,(x,θ))) :=
      angleMean_neg_finsetSum (knownTermIndices p)
        (fun q => q.1.raw O p a q.2.1 q.2.2)
        (fun q => F.termField C (by omega) hT Ct hCt pressure q.1 q.2.1 q.2.2) t x θ
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro q _
      rw [KnownTerm.meanRaw_eq F C hB, C.period_eq]

include C hp hT Ct hCt pressure hc hB₁ hA hB in
theorem PrefixFields.highForce_decomposition (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    EulerPacketProfileRecursion.highForce O p a (t,(x,θ)) =
      -(∑ q ∈ knownTermIndices p, q.1.highRaw O p a q.2.1 q.2.2 (t,(x,θ))) -
        fastAdvection (O.normal (t,(x,θ)))
          (slicedJet O.interval (meanResult O p a).1 (t,(x,θ)))
          (slicedJet O.interval (a 1).high (t,(x,θ))) := by
  have he : (∑ q ∈ knownTermIndices p, q.1.highRaw O p a q.2.1 q.2.2 (t,(x,θ))) =
      (∑ q ∈ knownTermIndices p, q.1.raw O p a q.2.1 q.2.2 (t,(x,θ))) -
      (∑ q ∈ knownTermIndices p, q.1.meanRaw O p a q.2.1 q.2.2 (t,(x,θ))) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    rw [KnownTerm.highRaw_eq F C hB, KnownTerm.meanRaw_eq F C hB]
  unfold EulerPacketProfileRecursion.highForce
  rw [F.knownForce_decomposition hp hc hB₁ hA hB,
    F.meanForce_decomposition C hp hT Ct hCt pressure hc hB₁ hA hB, he]
  abel

include hc hB₁ hA hB in
theorem PrefixFields.knownForce_term_path :
    (F.knownForce C (by omega) hT Ct hCt pressure).path =
      -(∑ q ∈ knownTermIndices p, (F.termField C (by omega) hT Ct hCt pressure
        q.1 q.2.1 q.2.2).path) := by
  let G := Field.finsetSum (knownTermIndices p) _
    (fun q => F.termField C (by omega) hT Ct hCt pressure q.1 q.2.1 q.2.2)
  change (F.knownForce C (by omega) hT Ct hCt pressure).path = G.neg.path
  apply Field.path_eq_of_raw_eq
  intro t x θ
  simpa only [Pi.neg_apply, Finset.sum_apply] using
    (F.knownForce_decomposition hp hc hB₁ hA hB t x θ).symm

include hc hB₁ hA hB in
theorem PrefixFields.meanForce_term_path :
    (F.meanForce C (by omega) hT Ct hCt pressure).path =
      -(∑ q ∈ knownTermIndices p, (F.meanTermField C (by omega) hT Ct hCt pressure
        q.1 q.2.1 q.2.2).path) := by
  let G := Field.finsetSum (knownTermIndices p) _
    (fun q => F.meanTermField C (by omega) hT Ct hCt pressure q.1 q.2.1 q.2.2)
  change (F.meanForce C (by omega) hT Ct hCt pressure).path = G.neg.path
  apply Field.path_eq_of_raw_eq
  intro t x θ
  simpa only [Pi.neg_apply, Finset.sum_apply] using
    (F.meanForce_decomposition C hp hT Ct hCt pressure hc hB₁ hA hB t x θ).symm

include hc hB₁ hA hB in
theorem PrefixFields.highForce_term_path (newMean : Field P T (meanResult O p a).1) :
    (F.highForce C hp hT Ct hCt pressure newMean).path =
      -(∑ q ∈ knownTermIndices p, (F.highTermField C (by omega) hT Ct hCt pressure
        q.1 q.2.1 q.2.2).path) -
      (SpatialJetField.fastAdvection C.normal (SpatialJetField.ofField O.interval newMean)
        (SpatialJetField.ofField O.interval (F.high 1 (by omega)))).path := by
  let G := Field.finsetSum (knownTermIndices p) _
    (fun q => F.highTermField C (by omega) hT Ct hCt pressure q.1 q.2.1 q.2.2)
  let A := SpatialJetField.fastAdvection C.normal (SpatialJetField.ofField O.interval newMean)
    (SpatialJetField.ofField O.interval (F.high 1 (by omega)))
  rw [sub_eq_add_neg]
  change (F.highForce C hp hT Ct hCt pressure newMean).path = (G.neg.sub A).path
  apply Field.path_eq_of_raw_eq
  intro t x θ
  simpa only [Pi.sub_apply, Pi.neg_apply, Finset.sum_apply] using
    (F.highForce_decomposition C hp hT Ct hCt pressure hc hB₁ hA hB t x θ).symm

end EulerPacketCylinderField
end
end EulerChunkUnit


