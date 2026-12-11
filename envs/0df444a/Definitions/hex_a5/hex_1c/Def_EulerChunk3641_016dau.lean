-- Prove2me | Definitions.hex_a5.hex_1c.Def_EulerChunk3641_016dau
-- name    : EulerChunk3641_016dau
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:58:00.134399+00:00
-- url     : https://prove2.me/theorems/a51c9505-e693-5a6f-8c80-abd24f9417ed
-- title:
--   EulerChunk3641_016dau
-- statement:
--   EulerChunk3641_016dau is a chunk in the Euler development, the 016da successor importing only the published Def_EulerChunk3641_016cbu module. It gives mean and high forcing estimates at one fixed radius, uniform in the packet grade.

import Definitions.hex_69.hex_10.Def_EulerChunk3641_016cbu
section EulerChunkUnit

/-! Actual mean and high forcing estimates at one fixed radius, uniform in the packet grade. -/

noncomputable section

namespace EulerPacketCylinderField.PrefixBound

open Set Finset EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerPacketTimeProfile EulerPacketShiftArithmetic EulerParameterWordGevrey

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
  (hR : 1 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R) (hcost : BC.termCost ≤ R)
  (hc : (a 0).corrector = 0) (hB₁ : (a 1).mean = 0)
  (hA : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
    inner ℝ (O.normal (t,(x,θ))) ((a i).high (t,(x,θ))) = 0)
  (hB : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
    (a i).mean (t,(x,θ)) = (a i).mean (t,(x,0)))

include BF hCtBound hPressureBound hR hRc hcost hc hB₁ hA hB

theorem meanForce_bound :
    ((F.meanForce C (by omega) hT Ct hCt pressure).normalized hT.le (S.mean p) (S.mean_pos p)).WordBound
      6 R 1 (meanForceShift p) := by
  let f : KnownTermIndex → VectorField := fun q => q.1.meanRaw O p a q.2.1 q.2.2
  let W : ∀ q, Field P T (f q) := fun q => F.meanTermField C (by omega) hT Ct hCt pressure q.1 q.2.1 q.2.2
  let G := Field.finsetSum (knownTermIndices p) f W
  have hd : 0 < meanForceShift p := by have h := force_shift_dominates_grade p hp; omega
  have hcount : (knownTermIndices p).card ≤ (meanForceShift p)^2 := by
    have hc0 := knownTermIndices_card_room p
    have hc1 := (padded_grade_count p hp).1
    omega
  have hs : (G.normalized hT.le (S.mean p) (S.mean_pos p)).WordBound 6 R 1 (meanForceShift p) :=
    Field.wordBound_normalized_finset_absorb hT.le (S.mean p) (S.mean_pos p)
      (knownTermIndices p) f W 6 R BC.termCost (meanForceShift p)
      (fun q => q.1.meanBudgetShift p q.2.1 q.2.2) hR BC.termCost_nonneg hcost hd hcount
      (fun q _ => q.1.meanBudgetShift_lt p q.2.1 q.2.2 hp)
      (fun q _ => mean_term_bound hp hT Ct hCt pressure BF BC hCtBound hPressureBound
        (zero_le_one.trans hR) hRc q.1 q.2.1 q.2.2)
  exact (hs.normalized_neg hT.le).normalized_of_raw_eq
    (F.meanForce C (by omega) hT Ct hCt pressure) hT.le (S.mean p) (S.mean_pos p)
    (fun t x θ => by
      simpa only [Pi.neg_apply,Finset.sum_apply,f] using
        F.meanForce_decomposition C hp hT Ct hCt pressure hc hB₁ hA hB t x θ)

theorem highForce_bound (newMean : Field P T (meanResult O p a).1)
    (hnew : (newMean.normalized hT.le (S.mean p) (S.mean_pos p)).WordBound 6 R 1 (meanShift p)) :
    ((F.highForce C hp hT Ct hCt pressure newMean).normalized hT.le (S.high p) (S.high_pos p)).WordBound
      6 R 1 (highForceShift p) := by
  let A := SpatialJetField.fastAdvection C.normal (SpatialJetField.ofField O.interval newMean)
    (SpatialJetField.ofField O.interval (F.high 1 (by omega)))
  have hA0 : (A.normalized hT.le (S.high p) (S.high_pos p)).WordBound 6 R BC.fastCost
      (meanShift p+highShift 1+1) :=
    BC.fast_bound (SpatialJetField.ofField O.interval newMean)
      (SpatialJetField.ofField O.interval (F.high 1 (by omega))) hT.le
      (S.mean p) (S.high 1) (S.high p) (S.mean_pos p) (S.high_pos 1) (S.high_pos p)
      hnew (BF.high 1 (by omega) (by omega)) (zero_le_one.trans hR) hRc
      (fun t => (S.fast_mean_high_bound p 1 p (by omega) (by omega) rfl t).le)
  have hA1 := hA0.mono_amplitude (zero_le_one.trans hR) BC.fastCost_le
  let f : Option KnownTermIndex → VectorField := fun q =>
    match q with
    | none => fun z => fastAdvection (O.normal z) (slicedJet O.interval (meanResult O p a).1 z)
        (slicedJet O.interval (a 1).high z)
    | some q => q.1.highRaw O p a q.2.1 q.2.2
  let W : ∀ q, Field P T (f q) := fun q =>
    match q with
    | none => A
    | some q => F.highTermField C (by omega) hT Ct hCt pressure q.1 q.2.1 q.2.2
  let shift : Option KnownTermIndex → ℕ := fun q =>
    match q with
    | none => meanShift p+highShift 1+1
    | some q => q.1.budgetShift p q.2.1 q.2.2
  let G := Field.finsetSum (knownTermIndices p).insertNone f W
  have hd : 0 < highForceShift p := by have h := force_shift_dominates_grade p hp; omega
  have hcount : (knownTermIndices p).insertNone.card ≤ (highForceShift p)^2 := by
    rw [card_insertNone]
    exact (knownTermIndices_card_room p).trans (padded_grade_count p hp).2
  have hshift : ∀ q ∈ (knownTermIndices p).insertNone, shift q < highForceShift p := by
    intro q _
    cases q with
    | none =>
        change meanShift p+highShift 1+1 < highForceShift p
        have hh := fast_mean_high_room p 1 p hp (by omega) rfl
        omega
    | some q => exact q.1.budgetShift_lt_high p q.2.1 q.2.2 hp
  have hblocks : ∀ q ∈ (knownTermIndices p).insertNone,
      ((W q).normalized hT.le (S.high p) (S.high_pos p)).WordBound 6 R BC.termCost (shift q) := by
    intro q _
    cases q with
    | none => exact hA1
    | some q =>
        exact high_term_bound hp hT Ct hCt pressure BF BC hCtBound hPressureBound
          (zero_le_one.trans hR) hRc q.1 q.2.1 q.2.2
  have hs : (G.normalized hT.le (S.high p) (S.high_pos p)).WordBound 6 R 1 (highForceShift p) :=
    Field.wordBound_normalized_finset_absorb hT.le (S.high p) (S.high_pos p)
      (knownTermIndices p).insertNone f W 6 R BC.termCost (highForceShift p) shift
      hR BC.termCost_nonneg hcost hd hcount hshift hblocks
  apply (hs.normalized_neg hT.le).normalized_of_raw_eq
    (F.highForce C hp hT Ct hCt pressure newMean) hT.le (S.high p) (S.high_pos p)
  intro t x θ
  simp only [Pi.neg_apply,Finset.sum_apply]
  change highForce O p a (t,(x,θ)) = -(∑ q ∈ (knownTermIndices p).insertNone, f q (t,(x,θ)))
  rw [F.highForce_decomposition C hp hT Ct hCt pressure hc hB₁ hA hB,Finset.sum_insertNone]
  dsimp only [f]
  abel

end EulerPacketCylinderField.PrefixBound
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact parameter restriction and injective subalphabet bounds for genuine derivative words. -/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P Q E ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype κ]

/-- Restricting an alphabet only discards nonnegative summands. -/
theorem wordSum_subalphabet_le (directions : κ → P) (e : ι → κ) (he : Function.Injective e)
    (f : P → E) (n : ℕ) (x : P) :
    wordSum (directions ∘ e) f n x ≤ wordSum directions f n x := by
  classical
  have hinj : Function.Injective (fun w : Fin n → ι => e ∘ w) := by
    intro u v h
    exact funext (fun j => he (congrFun h j))
  calc
    _ = ∑ w ∈ univ.image (fun w : Fin n → ι => e ∘ w), ‖wordDerivative directions f w x‖ := by
      rw [sum_image hinj.injOn]
      rfl
    _ ≤ ∑ w : Fin n → κ, ‖wordDerivative directions f w x‖ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)

/-- The same literal subalphabet restriction is contractive on every fixed Sobolev block. -/
theorem block_subalphabet_le (directions : κ → P) (e : ι → κ) (he : Function.Injective e)
    (q : ℕ) (f : P → E) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : P) :
    block (directions ∘ e) q f n x ≤ block directions q f n x := by
  rw [block_eq_sum_levels _ q f hf,block_eq_sum_levels _ q f hf]
  exact sum_le_sum (fun k _ => wordSum_subalphabet_le directions e he f (n+k) x)

omit [Fintype ι] in
/-- A linear parameter map transports the actual directions exactly. -/
theorem wordDerivative_comp_right (directions : ι → P) (A : P →L[ℝ] Q)
    (f : Q → E) (hf : ContDiff ℝ ∞ f) {n : ℕ} (w : Fin n → ι) (x : P) :
    wordDerivative directions (f ∘ A) w x = wordDerivative (A ∘ directions) f w (A x) := by
  have h := congrArg (fun D : P[×n]→L[ℝ] E => D (fun j => directions (w j)))
    (A.iteratedFDeriv_comp_right hf x (i := n) ENat.LEInfty.out)
  exact h

theorem wordSum_comp_right (directions : ι → P) (A : P →L[ℝ] Q)
    (f : Q → E) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : P) :
    wordSum directions (f ∘ A) n x = wordSum (A ∘ directions) f n (A x) := by
  unfold wordSum
  exact sum_congr rfl (fun w _ => congrArg norm (wordDerivative_comp_right directions A f hf w x))

/-- Restricting parameters does not change a fixed block when the directions are transported. -/
theorem block_comp_right (directions : ι → P) (A : P →L[ℝ] Q)
    (q : ℕ) (f : Q → E) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : P) :
    block directions q (f ∘ A) n x = block (A ∘ directions) q f n (A x) := by
  rw [block_eq_sum_levels _ q _ (hf.comp A.contDiff),block_eq_sum_levels _ q _ hf]
  exact sum_congr rfl (fun k _ => wordSum_comp_right directions A f hf (n+k) x)

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Exact parameter restriction transfers the ordinary mean estimates to the
four-letter cylinder word alphabet.  The zero angular direction is retained,
so neither the external radius nor the fixed Sobolev order changes.
-/

noncomputable section

namespace EulerMeanPacketProvider

open Set Real MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerCylinderSpatialEmbedding
  EulerCylinderSpatialMean EulerMeanTimeContinuousTranslation EulerCylinderSobolev
  EulerParameterWordGevrey EulerGevrey EulerPacketCylinderField EulerPacketProfileRecursion
open scoped ContDiff

def spatialDirection (i : Fin 4) : Space := (standardDirection i).1

theorem spatialDirection_norm (i : Fin 4) : ‖spatialDirection i‖ ≤ 1 := by
  cases i using Fin.cases <;> simp [spatialDirection]

variable (P T : ℝ) [Fact (0 < P)]

private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,L2) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,L2) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) T,LiftL2 P) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) T,LiftL2 P) := inferInstance

theorem spatialEmbeddingPath_norm : ‖spatialEmbeddingPath P T‖ ≤ sqrt P := by
  apply opNorm_le_bound _ (sqrt_nonneg P)
  intro p
  apply (ContinuousMap.norm_le _ (mul_nonneg (sqrt_nonneg P) (norm_nonneg p))).mpr
  intro t
  exact ((embedding (V := Space) P).le_of_opNorm_le (embedding_norm P) (p t)).trans
    (mul_le_mul_of_nonneg_left (p.norm_coe_le_norm t) (sqrt_nonneg P))

theorem pathMean_spatialEmbeddingPath (p : C(Icc (0 : ℝ) T,L2)) :
    pathMean P (spatialEmbeddingPath P T p) = p := by
  apply ContinuousMap.ext
  intro t
  exact mean_embedding P (p t)

theorem spatialEmbeddingPath_block_le (p : C(Icc (0 : ℝ) T,L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p))
    (q n : ℕ) (a : LiftTangent) :
    block standardDirection q
      (fun b : LiftTangent => pathTranslate P b (spatialEmbeddingPath P T p)) n a ≤
      sqrt P*block spatialDirection q (fun b : Space => pathTranslation T b p) n a.1 := by
  let f := fun b : Space => pathTranslation T b p
  let fstMap : LiftTangent →L[ℝ] Space := fst ℝ Space ℝ
  have he : (fun b : LiftTangent => pathTranslate P b (spatialEmbeddingPath P T p)) =
      (spatialEmbeddingPath P T) ∘ (f ∘ fstMap) :=
    funext (fun b => spatialEmbeddingPath_translation P T p b)
  refine (congrArg (fun g : LiftTangent → C(Icc (0 : ℝ) T,LiftL2 P) =>
    block standardDirection q g n a) he).trans_le ?_
  have hh := block_comp_clm_le standardDirection q (spatialEmbeddingPath P T)
    (f ∘ fstMap) (hp.comp fstMap.contDiff) n a
  have hh := hh.trans_eq (congrArg (fun r : ℝ => ‖spatialEmbeddingPath P T‖*r)
    (block_comp_right standardDirection fstMap q f hp n a))
  exact hh.trans (mul_le_mul_of_nonneg_right (spatialEmbeddingPath_norm P T)
    (block_nonneg spatialDirection q f n a.1))

theorem ordinaryPath_block_le (p : C(Icc (0 : ℝ) T,L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p))
    (q n : ℕ) (a : Space) :
    block spatialDirection q (fun b : Space => pathTranslation T b p) n a ≤
      (P⁻¹*sqrt P)*block standardDirection q
        (fun b : LiftTangent => pathTranslate P b (spatialEmbeddingPath P T p)) n (a,0) := by
  let f := fun b : Space => pathTranslation T b p
  let fstMap : LiftTangent →L[ℝ] Space := fst ℝ Space ℝ
  let g := fun b : LiftTangent => pathTranslate P b (spatialEmbeddingPath P T p)
  have he : (fun b : LiftTangent => pathMean P (g b)) = f ∘ fstMap := by
    funext b
    change pathMean P (pathTranslate P b (spatialEmbeddingPath P T p)) = f (fstMap b)
    rw [spatialEmbeddingPath_translation, pathMean_spatialEmbeddingPath]
    rfl
  have hh := pathMean_block_bound P standardDirection q g (spatialEmbeddingPath_orbit P T p hp) n (a,0)
  rw [he, block_comp_right standardDirection fstMap q f hp] at hh
  exact hh

theorem ordinaryPath_majorant (p : C(Icc (0 : ℝ) T,L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p))
    (q : ℕ) (R A : ℝ) (d : ℕ)
    (hb : ∀ n, block standardDirection q
      (fun b : LiftTangent => pathTranslate P b (spatialEmbeddingPath P T p)) n 0 ≤ A*majorant R d n)
    (n : ℕ) (a : Space) :
    block spatialDirection q (fun b : Space => pathTranslation T b p) n a ≤
      ((P⁻¹*sqrt P)*A)*majorant R d n := by
  have hh := ordinaryPath_block_le P T p hp q n a
  rw [path_block_constant P standardDirection q (spatialEmbeddingPath P T p)
    (spatialEmbeddingPath_orbit P T p hp)] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (hb n)
    (mul_nonneg (inv_nonneg.mpr (le_of_lt (Fact.out : 0 < P))) (sqrt_nonneg P))).trans_eq (by ring))

theorem spatialEmbeddingPath_majorant (p : C(Icc (0 : ℝ) T,L2))
    (hp : ContDiff ℝ ∞ (fun a : Space => pathTranslation T a p))
    (q : ℕ) (R A : ℝ) (d : ℕ)
    (hb : ∀ n a, block spatialDirection q (fun b : Space => pathTranslation T b p) n a ≤
      A*majorant R d n) (n : ℕ) :
    block standardDirection q
      (fun b : LiftTangent => pathTranslate P b (spatialEmbeddingPath P T p)) n 0 ≤
      (sqrt P*A)*majorant R d n := by
  exact (spatialEmbeddingPath_block_le P T p hp q n 0).trans
    ((mul_le_mul_of_nonneg_left (hb n 0) (sqrt_nonneg P)).trans_eq (by ring))

theorem embedding_mean_norm_product : sqrt P*(P⁻¹*sqrt P) = 1 := by
  have hP := (Fact.out : 0 < P)
  calc
    _ = P⁻¹*(sqrt P)^2 := by ring
    _ = 1 := by rw [sq_sqrt hP.le, inv_mul_cancel₀ hP.ne']

namespace Forcing

variable {T} {D : Data} {raw : VectorField} (G : Forcing D raw)

theorem ordinary_word_bound {q : ℕ} {R A : ℝ} {d : ℕ}
    (hb : (G.toCylinderField P).WordBound q R A d) (n : ℕ) (a : Space) :
    block spatialDirection q (fun b : Space => pathTranslation D.T b G.path) n a ≤
      ((P⁻¹*sqrt P)*A)*majorant R d n :=
  ordinaryPath_majorant P D.T G.path G.path_orbit q R A d hb n a

theorem toCylinderField_word_bound {q : ℕ} {R A : ℝ} {d : ℕ}
    (hb : ∀ n a, block spatialDirection q (fun b : Space => pathTranslation D.T b G.path) n a ≤
      A*majorant R d n) : (G.toCylinderField P).WordBound q R (sqrt P*A) d :=
  spatialEmbeddingPath_majorant P D.T G.path G.path_orbit q R A d hb

end Forcing
end EulerMeanPacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Homogeneity of the genuine mean packet solution

The selected strong representatives inherit the linearity of the actual
coercive inverse. Consequently scalar forcing envelopes remain outside the
velocity, time-derivative, and physical-pressure estimates.
-/

noncomputable section

namespace EulerMeanPacketProvider.Forcing

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanVariationalInverse EulerMeanScalarPressure EulerTimeLp EulerVolterraConvolution
  EulerMeanTimeContinuousTranslation EulerPacketPointJets EulerPacketProfileRecursion
open scoped ContDiff

variable {D : Data} {raw raw' : VectorField}

theorem path_ae_raw (G : Forcing D raw) (t : Icc (0 : ℝ) D.T) (θ : ℝ) :
    (G.path t : Space → Space) =ᵐ[volume] fun x => raw (t,(x,θ)) := by
  rw [G.path_eq]
  exact (G.slices t).toLp_ae.trans (Filter.Eventually.of_forall fun x => (G.raw_eq t x θ).symm)

section Scaling

variable (G : Forcing D raw) (H : Forcing D raw') (a : ℝ)
  (hraw : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw' (t,(x,θ)) = a • raw (t,(x,θ)))

include hraw

theorem path_smul : H.path = a • G.path := by
  apply ContinuousMap.ext
  intro t
  apply Lp.ext
  filter_upwards [G.path_ae_raw t 0, H.path_ae_raw t 0, Lp.coeFn_smul a (G.path t)] with x hG hH ha
  change H.path t x = (a • G.path t) x
  rw [hH, ha, Pi.smul_apply, hG, hraw t x 0]

theorem lp_smul : H.lp = a • G.lp := by
  exact (congrArg (pathLp (E := L2) D.T D.T_pos.le) (path_smul G H a hraw)).trans
    (pathLp_smul D.T D.T_pos.le a G.path)

theorem velocityLp_smul : H.solution.velocityLp = a • G.solution.velocityLp := by
  exact H.velocityLp_eq_coordinateSolver.trans
    ((congrArg D.coordinateSolver (lp_smul G H a hraw)).trans
      ((D.coordinateSolver.map_smul a G.lp).trans
        (congrArg (fun v : TimeLp D.T solenoidalSpace => a • v)
          G.velocityLp_eq_coordinateSolver).symm))

/-- Linearity of the L² solve fixes the continuous coordinate representative at every time. -/
theorem coordinate_velocity_smul (t : Icc (0 : ℝ) D.T) :
    H.solution.velocity t = a • G.solution.velocity t := by
  have hae : (fun r => H.solution.velocity r) =ᵐ[timeMeasure D.T]
      fun r => a • G.solution.velocity r := by
    filter_upwards [H.solution.velocity_ae, G.solution.velocity_ae,
      Lp.coeFn_smul a G.solution.velocityLp] with r hH hG ha
    have he := congrArg (fun z : TimeLp D.T solenoidalSpace => z r) (velocityLp_smul G H a hraw)
    exact hH.symm.trans (he.trans (ha.trans (congrArg (fun v : solenoidalSpace => a • v) hG)))
  have hcG : ContinuousOn G.solution.velocity (Icc (0 : ℝ) D.T) := by
    simpa only [uIcc_of_le D.T_pos.le] using G.solution.velocity_ac.continuousOn
  have hcH : ContinuousOn H.solution.velocity (Icc (0 : ℝ) D.T) := by
    simpa only [uIcc_of_le D.T_pos.le] using H.solution.velocity_ac.continuousOn
  exact Measure.eqOn_Icc_of_ae_eq volume D.T_pos.ne hae hcH (hcG.const_smul a) t.property

theorem coordinateVelocityPath_smul :
    H.solution.coordinateVelocityPath = a • G.solution.coordinateVelocityPath := by
  apply ContinuousMap.ext
  intro t
  exact coordinate_velocity_smul G H a hraw t

theorem velocityPath_smul : H.velocityPath = a • G.velocityPath := by
  let J := EulerContinuousTimeIntegral.multiplier (solenoidalFrame D.T D.opF)
  exact (H.solution.continuousVelocity_eq_frame D.T_pos D.opF_time).trans
    ((congrArg J (coordinateVelocityPath_smul G H a hraw)).trans
      ((J.map_smul a G.solution.coordinateVelocityPath).trans
        (congrArg (fun p : C(Icc (0 : ℝ) D.T,L2) => a • p)
          (G.solution.continuousVelocity_eq_frame D.T_pos D.opF_time)).symm))

/-- The true within-time derivatives scale by uniqueness of the derivative. -/
theorem derivativePath_smul : H.derivativePath = a • G.derivativePath := by
  apply ContinuousMap.ext
  intro t
  have h₁ := H.velocityPath_time t
  have h₂ := (G.velocityPath_time t).const_smul a
  have he : extendPath D.T D.T_pos.le H.velocityPath =
      fun r => a • extendPath D.T D.T_pos.le G.velocityPath r := by
    funext r
    exact congrArg (fun p : C(Icc (0 : ℝ) D.T,L2) => p (projIcc 0 D.T D.T_pos.le r))
      (velocityPath_smul G H a hraw)
  rw [he] at h₁
  exact (h₁.derivWithin ((uniqueDiffOn_Icc D.T_pos) t t.property)).symm.trans
    (h₂.derivWithin ((uniqueDiffOn_Icc D.T_pos) t t.property))

/-- The actual physical pressure residual scales, including at the time endpoints. -/
theorem pressureForcePath_smul : H.pressureForcePath = a • G.pressureForcePath := by
  apply ContinuousMap.ext
  intro t
  have hG := G.solution.pressurePath_equation D.frameLower D.frameLower_pos D.frame_lower
    G.path D.T_pos D.opF_time D.opM D.opStrain_eq t
  have hH := H.solution.pressurePath_equation D.frameLower D.frameLower_pos D.frame_lower
    H.path D.T_pos D.opF_time D.opM D.opStrain_eq t
  have hv : H.velocityPath t = a • G.velocityPath t :=
    congrArg (fun p : C(Icc (0 : ℝ) D.T,L2) => p t) (velocityPath_smul G H a hraw)
  have hd : H.derivativePath t = a • G.derivativePath t :=
    congrArg (fun p : C(Icc (0 : ℝ) D.T,L2) => p t) (derivativePath_smul G H a hraw)
  have hf : H.path t = a • G.path t :=
    congrArg (fun p : C(Icc (0 : ℝ) D.T,L2) => p t) (path_smul G H a hraw)
  change H.derivativePath t+D.opM t (H.velocityPath t)+H.pressureForcePath t=H.path t at hH
  change G.derivativePath t+D.opM t (G.velocityPath t)+G.pressureForcePath t=G.path t at hG
  rw [hd, hv, hf, map_smul] at hH
  have he := congrArg (fun z : L2 => a • z) hG
  simp only [smul_add] at he
  exact add_left_cancel (hH.trans he.symm)

end Scaling

end EulerMeanPacketProvider.Forcing
end
end EulerChunkUnit

section EulerChunkUnit

/-! Zero forcing produces the actual zero velocity, derivative, and pressure force. -/

noncomputable section

namespace EulerMeanPacketProvider.Forcing

open Set MeasureTheory EulerSmoothLimit EulerMeanSolenoidal EulerPacketProfileRecursion

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

theorem raw_zero_of_path_zero (hp : G.path = 0) (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    raw (t,(x,θ)) = 0 := by
  have hpt : G.path t = 0 := congrArg (fun p : C(Icc (0 : ℝ) D.T,L2) => p t) hp
  have hz : (G.path t : Space → Space) =ᵐ[volume] (fun _ => (0 : Space)) := by
    rw [hpt]
    exact Lp.coeFn_zero Space 2 volume
  have hc : Continuous (fun y => raw (t,(y,θ))) := by
    have he : (fun y => raw (t,(y,θ))) = (G.slices t).field := funext (fun y => G.raw_eq t y θ)
    rw [he]
    exact (G.slices t).smooth.continuous
  exact congrFun (Measure.eq_of_ae_eq ((G.path_ae_raw t θ).symm.trans hz) hc continuous_const) x

theorem paths_zero_of_raw_zero
    (hz : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t,(x,θ)) = 0) :
    G.velocityPath = 0 ∧ G.derivativePath = 0 ∧ G.pressureForcePath = 0 := by
  have hs : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t,(x,θ)) = (0 : ℝ) • raw (t,(x,θ)) := by
    intro t x θ
    rw [hz t x θ, zero_smul]
  exact ⟨by simpa only [zero_smul] using velocityPath_smul G G 0 hs,
    by simpa only [zero_smul] using derivativePath_smul G G 0 hs,
    by simpa only [zero_smul] using pressureForcePath_smul G G 0 hs⟩

theorem paths_zero_of_path_zero (hp : G.path = 0) :
    G.velocityPath = 0 ∧ G.derivativePath = 0 ∧ G.pressureForcePath = 0 :=
  paths_zero_of_raw_zero G (raw_zero_of_path_zero G hp)

end EulerMeanPacketProvider.Forcing
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine fixed-Hq bounds for the constructed mean inverse

The input and output use the same ordered spatial words, the same fixed base
Sobolev order, and the same radius. Only the known coefficient estimates are
converted from tensor bounds. Their finite Sobolev cost is paid once, before
applying the actual inverse recurrence.
-/

noncomputable section

namespace EulerMeanFixedSobolevGevrey

open Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal EulerTimeLp
  EulerMeanTimeTranslation EulerMeanOperatorTranslation EulerMeanFixedSpaceInverse
  EulerMeanFixedTranslation EulerMeanTranslatedInverse EulerMeanFixedCoefficientRegularity
  EulerMeanFixedCoefficientGevrey EulerMeanTranslatedGevrey EulerCoerciveProjection
  EulerGevrey EulerOperatorGevreyCalculus EulerTransverseGramInverse
  EulerParameterWordGevrey EulerTerminalTimePrimitive EulerTimeLpCoefficientGevrey
open scoped ContDiff

-- Reuse the nested Hilbert-space instances in the adjoint and inverse estimates.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

/-- Coefficient-only amplitude of the full mean form in a fixed base order. -/
def operatorBlockAmplitude (ι : Type*) [Fintype ι] (q : ℕ)
    (T Rc CF CF₁ CH CM CA L : ℝ) : ℝ :=
  sobolevCoefficientAmplitude ι q Rc (operatorAmplitude T CF CF₁ CH CM CA L)

/-- Pulling back the right side is a multiplication in the same Sobolev block. -/
def forcingBlockAmplitude (ι : Type*) [Fintype ι] (q : ℕ)
    (T Rc CF CF₁ Cf : ℝ) : ℝ :=
  3*sobolevCoefficientAmplitude ι q Rc (T*(T*CF₁+CF))*Cf

/-- Actual derivatives of the force-pullback operator, before applying it to
any forcing. No forcing derivative is converted to a tensor norm. -/
theorem forcingOperator_bound {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (T : ℝ) (hT : 0 ≤ T)
    (F F₁ : P → C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (hF : ContDiff ℝ ∞ F) (hF₁ : ContDiff ℝ ∞ F₁)
    (Rc CF CF₁ : ℝ) (hRc : 0 ≤ Rc) (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ CF*majorant Rc 0 n)
    (hF₁b : ∀ n x, ‖iteratedFDeriv ℝ n F₁ x‖ ≤ CF₁*majorant Rc 0 n)
    (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => -(fixedMeanPrimitive T hT (F y) (F₁ y)).adjoint) x‖ ≤
      (T*(T*CF₁+CF))*majorant Rc 0 n := by
  have hD := contDiff_fixedMeanDerivative T hT F F₁ hF hF₁
  have hJ := contDiff_fixedMeanPrimitive T hT F F₁ hF hF₁
  have hD0 : 0 ≤ T*CF₁+CF := by positivity
  have hJb (k : ℕ) (y : P) :
      ‖iteratedFDeriv ℝ k (fun z => fixedMeanPrimitive T hT (F z) (F₁ z)) y‖ ≤
        (T*(T*CF₁+CF))*majorant Rc 0 k := by
    have hb := clm_comp_const_left_bound (primitiveTimeLp (E := L2) T hT)
      (fun z => fixedMeanDerivative T hT (F z) (F₁ z)) hD Rc (T*CF₁+CF) hRc hD0 0
      (fixedMeanDerivative_bound T hT F F₁ hF hF₁ Rc CF CF₁ hRc hCF hCF₁ 0 hFb hF₁b) k y
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (primitive_norm_le_time (E := L2) T hT) hD0)
      (majorant_nonneg Rc hRc 0 k))
  exact neg_bound (fun y => (fixedMeanPrimitive T hT (F y) (F₁ y)).adjoint)
    Rc (T*(T*CF₁+CF)) 0
    (adjoint_bound (fun y => fixedMeanPrimitive T hT (F y) (F₁ y)) hJ
      Rc (T*(T*CF₁+CF)) hRc (by positivity) 0 hJb) n x

variable {ι : Type*} [Fintype ι]
  (directions : ι → Space) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (T : ℝ) (hT : 0 ≤ T)
  (F F₁ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2) (L c : ℝ)
  (hc : 0 < c)
  (hcoercive : ∀ v, c*‖v‖^2 ≤ ⟪fixedMeanOperator T hT F F₁ H M0 A L v,v⟫_ℝ)

include hd in
/-- A genuine one-shift fixed-Hq estimate for the spatial orbit of the actual
mean solution, at the identical forcing radius and with grade-independent
constants. The fixed-Hq cost is computed from the original L² inverse. -/
theorem solution_translation_block_gevrey
    (hF : ContDiff ℝ ∞ (fun a : Space => translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : Space => translatePath T a F₁))
    (hH : ContDiff ℝ ∞ (fun a : Space => translatePath T a H))
    (hM0 : ContDiff ℝ ∞ (fun a : Space => translateOperator a M0))
    (hA : ContDiff ℝ ∞ (fun a : Space => translateOperator a A))
    (f : TimeLp T L2) (hf : ContDiff ℝ ∞ (fun a : Space => timeTranslation T a f))
    (Rc R M CF CF₁ CH CM CA Cf : ℝ)
    (hRc : 0 ≤ Rc) (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCH : 0 ≤ CH)
    (hCM : 0 ≤ CM) (hCA : 0 ≤ CA) (hCf : 0 ≤ Cf)
    (hM : 1 ≤ M)
    (hMC : sobolevInverseCost c⁻¹ (operatorBlockAmplitude ι q T Rc CF CF₁ CH CM CA L) q*
      operatorBlockAmplitude ι q T Rc CF CF₁ CH CM CA L ≤ M)
    (hMD : sobolevInverseCost c⁻¹ (operatorBlockAmplitude ι q T Rc CF CF₁ CH CM CA L) q*
      forcingBlockAmplitude ι q T Rc CF CF₁ Cf ≤ M)
    (hR : 2*M*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F) a‖ ≤ CF*majorant Rc 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b F₁) a‖ ≤ CF₁*majorant Rc 0 n)
    (hHb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translatePath T b H) a‖ ≤ CH*majorant Rc 0 n)
    (hMb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translateOperator b M0) a‖ ≤ CM*majorant Rc 0 n)
    (hAb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : Space => translateOperator b A) a‖ ≤ CA*majorant Rc 0 n)
    (d : ℕ) (hfb : ∀ n a, block directions q (fun b : Space => timeTranslation T b f) n a ≤ Cf*majorant R d n)
    (n : ℕ) (x : Space) :
    block directions q (fun a : Space => timeSolenoidalTranslation T a
      (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive
        (-(fixedMeanPrimitive T hT F F₁).adjoint f))) n x ≤ majorant R (d+1) n := by
  let O := fun a : Space => translatedMeanOperator T hT a F F₁ H M0 A L
  let J := fun a : Space => -(translatedMeanPrimitive T hT a F F₁).adjoint
  let u := fun a : Space => timeSolenoidalTranslation T a
    (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive
      (-(fixedMeanPrimitive T hT F F₁).adjoint f))
  let g := fun a : Space => J a (timeTranslation T a f)
  have hO : ContDiff ℝ ∞ O :=
    contDiff_fixedMeanOperator T hT (fun a => translatePath T a F) (fun a => translatePath T a F₁)
      (fun a => translatePath T a H) (fun a => translateOperator a M0) (fun a => translateOperator a A)
      L hF hF₁ hH hM0 hA
  have hJ0 : ContDiff ℝ ∞ (fun a : Space => translatedMeanPrimitive T hT a F F₁) :=
    contDiff_fixedMeanPrimitive T hT (fun a => translatePath T a F) (fun a => translatePath T a F₁) hF hF₁
  have hJ : ContDiff ℝ ∞ J :=
    ((realAdjoint (U := TimeLp T solenoidalSpace) (E := TimeLp T L2)).contDiff.comp hJ0).neg
  have hu : ContDiff ℝ ∞ u := solution_translation_contDiff T hT F F₁ H M0 A L c hc hcoercive f hO hJ0 hf
  have hg : ContDiff ℝ ∞ g := hJ.clm_apply hf
  have heq (a : Space) : O a (u a) = g a := by
    dsimp only [u]
    exact (congrArg (O a)
      (translatedMeanSolver_covariance T hT F F₁ H M0 A L c hc hcoercive a f).symm).trans
        (operator_inverse_apply (O a) c hc
          (translatedMeanOperator_coercive T hT a F F₁ H M0 A L c hcoercive) _)
  have hOb (k a) : ‖iteratedFDeriv ℝ k O a‖ ≤ operatorAmplitude T CF CF₁ CH CM CA L*majorant Rc 0 k :=
    fixedMeanOperator_bound T hT (fun a => translatePath T a F)
      (fun a => translatePath T a F₁) (fun a => translatePath T a H)
      (fun a => translateOperator a M0) (fun a => translateOperator a A) L hF hF₁ hH hM0 hA
      Rc CF CF₁ CH CM CA hRc hCF hCF₁ hCH hCM hCA hFb hF₁b hHb hMb hAb k a
  have hJb (k a) : ‖iteratedFDeriv ℝ k J a‖ ≤ (T*(T*CF₁+CF))*majorant Rc 0 k :=
    forcingOperator_bound T hT (fun a => translatePath T a F) (fun a => translatePath T a F₁)
      hF hF₁ Rc CF CF₁ hRc hCF hCF₁ hFb hF₁b k a
  have hO0 := operatorAmplitude_nonneg T CF CF₁ CH CM CA L hT hCH hCM hCA
  have hOA0 : 0 ≤ operatorBlockAmplitude ι q T Rc CF CF₁ CH CM CA L :=
    sobolevCoefficientAmplitude_nonneg q Rc _ hRc hO0
  have hJA0 : 0 ≤ sobolevCoefficientAmplitude ι q Rc (T*(T*CF₁+CF)) :=
    sobolevCoefficientAmplitude_nonneg q Rc _ hRc (by positivity)
  have hD0 : 0 ≤ forcingBlockAmplitude ι q T Rc CF CF₁ Cf := by
    unfold forcingBlockAmplitude
    positivity
  have hr₀ : 0 ≤ sobolevCoefficientRadius ι Rc := sobolevCoefficientRadius_nonneg Rc hRc
  have hrR : sobolevCoefficientRadius ι Rc ≤ R := by nlinarith
  have hbO (k a) := coefficientBlock_of_tensor_bound directions hd q O hO Rc _ hRc hO0 hOb k a
  have hbJ (k a) := coefficientBlock_of_tensor_bound directions hd q J hJ Rc _ hRc
    (show 0 ≤ T*(T*CF₁+CF) by positivity) hJb k a
  have hgb (k a) : block directions q g k a ≤ forcingBlockAmplitude ι q T Rc CF CF₁ Cf*majorant R d k :=
    block_clm_apply_gevrey directions q J (fun a => timeTranslation T a f) hJ hf
      (sobolevCoefficientRadius ι Rc) R _ Cf hr₀ hrR hJA0 hCf hbJ d hfb k a
  apply block_inverse_gevrey directions q O u g hO hu hg heq
    (translatedMeanInverse T hT F F₁ H M0 A L c hc hcoercive)
    (fun a v => inverse_operator_apply (O a) c hc
      (translatedMeanOperator_coercive T hT a F F₁ H M0 A L c hcoercive) v)
    c⁻¹ (operatorBlockAmplitude ι q T Rc CF CF₁ CH CM CA L)
    (operatorBlockAmplitude ι q T Rc CF CF₁ CH CM CA L)
    (forcingBlockAmplitude ι q T Rc CF CF₁ Cf) M (sobolevCoefficientRadius ι Rc) R
    hOA0 hD0 hM hMC hMD hr₀ hR
    (translatedMeanInverse_norm T hT F F₁ H M0 A L c hc hcoercive)
    (baseSize_of_tensor_bound directions hd q O hO Rc _ hRc hO0 hOb) _ d hgb n x
  intro j a
  simpa only [majorant, Nat.add_zero, operatorBlockAmplitude] using hbO (j+1) a

end EulerMeanFixedSobolevGevrey
end
end EulerChunkUnit


