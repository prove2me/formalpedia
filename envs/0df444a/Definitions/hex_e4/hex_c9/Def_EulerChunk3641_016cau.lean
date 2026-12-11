-- Prove2me | Definitions.hex_e4.hex_c9.Def_EulerChunk3641_016cau
-- name    : EulerChunk3641_016cau
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:52:40.314376+00:00
-- url     : https://prove2.me/theorems/e4c9ae71-5b6b-55b9-a084-16640f8de22c
-- title:
--   EulerChunk3641_016cau
-- statement:
--   EulerChunk3641_016cau is a chunk in the Euler development, the 016ca successor importing only the published Def_EulerChunk3641_016bbu module. It initializes the mean-time packet budget for the compact terminal wave.

import Definitions.hex_2e.hex_9a.Def_EulerChunk3641_016bbu
section EulerChunkUnit

/-! The literal compact terminal wave initializes the mean-time packet budget. -/

noncomputable section

namespace EulerPacketTerminalDatum

open Set EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion EulerPacketTimeProfile

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T=D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6)
  (H : EulerTransversePacketPrimary.Budget L)
  (NB : EulerTransversePacketJoin.NormalBudget D 6 L.R)
  (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ) (hα : 0 < α)
  (hR : wordRadius (Fin 4) δ ≤ L.R)
  (W : EulerTransversePacketPrimary.Budget.GradeGuards (P := period) H NB (wordCost (Fin 4) 6 δ*‖ξ‖))

include hδ1 hα hR W

theorem joinedTerminalPrimary_budget (S : Scales (Icc (0 : ℝ) M.T))
    (hgrowth : timeProfileChange S.growth hTime=α • L.fullProfile) :
    ProfileBudget (joinedTerminalPrimaryWitness period M D hTime τ hτ hτT B
      (initialData D δ hδ (α • ξ) hs)) S L.R 1 := by
  have hg : (S.changeTime hTime).growth=α • L.fullProfile :=
    (S.growth_changeTime hTime).trans hgrowth
  have hD := primary_profile_budget H NB δ hδ hδ1 ξ hs α hα hR W
    (joinedSourceOperators period M D τ hτ hτT B) rfl (S.changeTime hTime) hg
  have hM := hD.changeTime hTime.symm M.T_pos.le
  simpa only [Scales.changeTime_roundtrip, joinedTerminalPrimaryWitness, joinedTerminalPrimary] using hM

end EulerPacketTerminalDatum
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Exact finite A/B/C decomposition of the known force.  The only fast products
retained are BA, BC, CA and CC.  This is raw algebra on the actual sliced jets.
-/

noncomputable section

namespace EulerPacketCylinderField

open Set Finset EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion EulerFiniteGrades

theorem sum_knownPiece {E : Type*} [AddCommMonoid E] (f : KnownPiece → E) :
    ∑ k, f k = f .high + f .mean + f .corrector := by
  have hu : (univ : Finset KnownPiece) = {.high, .mean, .corrector} := by decide
  rw [hu]
  simp [add_assoc]

/-- Fifteen named summand kinds before the final new-mean/primary interaction. -/
inductive KnownTerm where
  | previousLinear
  | previousPressure
  | slow (left right : KnownPiece)
  | fastMeanHigh
  | fastMeanCorrector
  | fastCorrectorHigh
  | fastCorrectorCorrector
  deriving DecidableEq, Fintype

theorem card_knownTerm : Fintype.card KnownTerm = 15 := by decide

theorem sum_knownTerm {E : Type*} [AddCommMonoid E] (f : KnownTerm → E) :
    ∑ k, f k = f .previousLinear + f .previousPressure +
      (∑ l : KnownPiece, ∑ r : KnownPiece, f (.slow l r)) +
      f .fastMeanHigh + f .fastMeanCorrector + f .fastCorrectorHigh + f .fastCorrectorCorrector := by
  have hu : (univ : Finset KnownTerm) =
      {.previousLinear, .previousPressure, .slow .high .high, .slow .high .mean,
       .slow .high .corrector, .slow .mean .high, .slow .mean .mean, .slow .mean .corrector,
       .slow .corrector .high, .slow .corrector .mean, .slow .corrector .corrector,
       .fastMeanHigh, .fastMeanCorrector, .fastCorrectorHigh, .fastCorrectorCorrector} := by decide
  rw [hu]
  simp [sum_knownPiece, add_assoc]

namespace KnownTerm

def raw (k : KnownTerm) (O : Operators) (p : ℕ) (a : ℕ → Profile)
    (i j : ℕ) : VectorField := fun z =>
  match k with
  | .previousLinear => if i=0 ∧ j=0 then
      linearPart (O.strain z) (slicedJet O.interval (a (p-1)).corrector z) else 0
  | .previousPressure => if i=0 ∧ j=0 then
      slowPressure (O.inverseFrame z) (pressureJet (a (p-1)).highPressure z) else 0
  | .slow l r => if i+j=p then
      slowAdvection (O.inverseFrame z) (l.jet O p a z i) (r.jet O p a z j) else 0
  | .fastMeanHigh => if i+j=p+1 then
      fastAdvection (O.normal z) (KnownPiece.mean.jet O p a z i) (KnownPiece.high.jet O p a z j) else 0
  | .fastMeanCorrector => if i+j=p+1 then
      fastAdvection (O.normal z) (KnownPiece.mean.jet O p a z i) (KnownPiece.corrector.jet O p a z j) else 0
  | .fastCorrectorHigh => if i+j=p+1 then
      fastAdvection (O.normal z) (KnownPiece.corrector.jet O p a z i) (KnownPiece.high.jet O p a z j) else 0
  | .fastCorrectorCorrector => if i+j=p+1 then
      fastAdvection (O.normal z) (KnownPiece.corrector.jet O p a z i) (KnownPiece.corrector.jet O p a z j) else 0

/-- These two families have zero angular mean by periodicity. -/
def zeroMean (k : KnownTerm) : Bool :=
  match k with
  | .fastMeanHigh | .fastMeanCorrector => true
  | _ => false

/-- The pure mean slow product is constant in angle. -/
def meanOnly (k : KnownTerm) : Bool :=
  match k with
  | .slow .mean .mean => true
  | _ => false

end KnownTerm

abbrev KnownTermIndex := KnownTerm × (ℕ × ℕ)

def knownTermIndices (p : ℕ) : Finset KnownTermIndex :=
  Finset.univ.product ((Finset.range (p+2)).product (Finset.range (p+2)))

theorem knownTermIndices_card (p : ℕ) :
    (knownTermIndices p).card = 15*(p+2)^2 := by
  have h₁ := Finset.card_product (Finset.univ : Finset KnownTerm)
    ((Finset.range (p+2)).product (Finset.range (p+2)))
  have h₂ := Finset.card_product (Finset.range (p+2)) (Finset.range (p+2))
  change (knownTermIndices p).card = _ at h₁
  change ((Finset.range (p+2)).product (Finset.range (p+2))).card = _ at h₂
  rw [h₁, h₂, Finset.card_univ, card_knownTerm, Finset.card_range]
  ring

theorem knownTermIndices_card_room (p : ℕ) :
    (knownTermIndices p).card+1 ≤ 100*(p+2)^2 := by
  rw [knownTermIndices_card]
  have hs : 0 < (p+2)^2 := by positivity
  omega

theorem sum_knownTerm_raw (O : Operators) (p : ℕ) (a : ℕ → Profile) (z : Domain) :
    (∑ q ∈ knownTermIndices p, q.1.raw O p a q.2.1 q.2.2 z) =
      linearPart (O.strain z) (slicedJet O.interval (a (p-1)).corrector z) +
      slowPressure (O.inverseFrame z) (pressureJet (a (p-1)).highPressure z) +
      (∑ l : KnownPiece, ∑ r : KnownPiece,
        convolution (p+1) (slowAdvection (O.inverseFrame z))
          (l.jet O p a z) (r.jet O p a z) p) +
      convolution (p+1) (fastAdvection (O.normal z))
        (KnownPiece.mean.jet O p a z) (KnownPiece.high.jet O p a z) (p+1) +
      convolution (p+1) (fastAdvection (O.normal z))
        (KnownPiece.mean.jet O p a z) (KnownPiece.corrector.jet O p a z) (p+1) +
      convolution (p+1) (fastAdvection (O.normal z))
        (KnownPiece.corrector.jet O p a z) (KnownPiece.high.jet O p a z) (p+1) +
      convolution (p+1) (fastAdvection (O.normal z))
        (KnownPiece.corrector.jet O p a z) (KnownPiece.corrector.jet O p a z) (p+1) := by
  simp [knownTermIndices, sum_product, sum_knownTerm, KnownTerm.raw, ite_and, convolution]

private theorem convolution_sum_pieces (M n : ℕ)
    (B : VectorJet →ₗ[ℝ] VectorJet →ₗ[ℝ] Space) (u : KnownPiece → ℕ → VectorJet) :
    convolution M B (fun i => ∑ k, u k i) (fun i => ∑ k, u k i) n =
      ∑ l : KnownPiece, ∑ r : KnownPiece, convolution M B (u l) (u r) n := by
  simp only [sum_knownPiece]
  unfold convolution
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp only [map_add, LinearMap.add_apply, add_zero]
  abel

private theorem fast_pieces_reduced (M n : ℕ) (m : Space)
    (u : KnownPiece → ℕ → VectorJet)
    (ha : ∀ i, inner ℝ m (u .high i).1 = 0)
    (hb : ∀ i, (u .mean i).2 angleDirection = 0) :
    (∑ l : KnownPiece, ∑ r : KnownPiece, convolution M (fastAdvection m) (u l) (u r) n) =
      convolution M (fastAdvection m) (u .mean) (u .high) n +
      convolution M (fastAdvection m) (u .mean) (u .corrector) n +
      convolution M (fastAdvection m) (u .corrector) (u .high) n +
      convolution M (fastAdvection m) (u .corrector) (u .corrector) n := by
  have hl (r : KnownPiece) : convolution M (fastAdvection m) (u .high) (u r) n = 0 := by
    unfold convolution
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    simp only [fastAdvection_tangent_left m _ _ (ha i), ite_self]
  have hr (l : KnownPiece) : convolution M (fastAdvection m) (u l) (u .mean) n = 0 := by
    unfold convolution
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    simp only [fastAdvection_angleConstant_right m _ _ (hb j), ite_self]
  simp only [sum_knownPiece, hl, hr, zero_add, add_zero]
  abel

/-- Exact raw known force, with all identically zero fast interactions removed. -/
theorem knownForce_eq_term_sum (O : Operators) (p : ℕ) (hp : 2 ≤ p)
    (a : ℕ → Profile) (hc : (a 0).corrector = 0) (hB₁ : (a 1).mean = 0)
    (z : Domain)
    (ha : ∀ i, inner ℝ (O.normal z) (KnownPiece.high.jet O p a z i).1 = 0)
    (hb : ∀ i, (KnownPiece.mean.jet O p a z i).2 angleDirection = 0) :
    knownForce O p a z = -(∑ q ∈ knownTermIndices p, q.1.raw O p a q.2.1 q.2.2 z) := by
  have hu : knownJets O p a z = fun i => ∑ k : KnownPiece, k.jet O p a z i := by
    funext i
    rw [sum_knownPiece]
    exact knownJets_eq_pieces O p hp a hc hB₁ z i
  rw [sum_knownTerm_raw]
  unfold knownForce nonlinearGrade
  rw [hu, convolution_sum_pieces, convolution_sum_pieces,
    fast_pieces_reduced _ _ _ _ ha hb]
  abel

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine cylinder-path witnesses for each of the fifteen known-force families. -/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory Finset EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {p : ℕ} {a : ℕ → Profile}

def PrefixFields.termField (F : PrefixFields P T p a) (C : CoefficientData P T O)
    (hp : 1 ≤ p) (hT : 0 < T) {corrector_t : VectorField}
    (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a (p-1)).highPressure))
    (k : KnownTerm) (i j : ℕ) : Field P T (k.raw O p a i j) := by
  cases k with
  | previousLinear =>
    by_cases h : i=0 ∧ j=0
    · exact (Field.linearPart C.strain (F.corrector (p-1) (by omega)) Ct hT hCt
        O.interval C.interval_eq).congr (fun _ _ _ => by simp [KnownTerm.raw, h])
    · exact (Field.zero P T).congr (fun _ _ _ => by simp [KnownTerm.raw, h])
  | previousPressure =>
    by_cases h : i=0 ∧ j=0
    · exact (Field.slowPressure C.inverse (a (p-1)).highPressure pressure).congr
        (fun _ _ _ => by simp [KnownTerm.raw, h])
    · exact (Field.zero P T).congr (fun _ _ _ => by simp [KnownTerm.raw, h])
  | slow l r =>
    by_cases h : i+j=p
    · exact (SpatialJetField.slowAdvection C.inverse (F.pieceJet O l i) (F.pieceJet O r j)).congr
        (fun _ _ _ => by simp [KnownTerm.raw, h])
    · exact (Field.zero P T).congr (fun _ _ _ => by simp [KnownTerm.raw, h])
  | fastMeanHigh =>
    by_cases h : i+j=p+1
    · exact (SpatialJetField.fastAdvection C.normal (F.pieceJet O .mean i) (F.pieceJet O .high j)).congr
        (fun _ _ _ => by simp [KnownTerm.raw, h])
    · exact (Field.zero P T).congr (fun _ _ _ => by simp [KnownTerm.raw, h])
  | fastMeanCorrector =>
    by_cases h : i+j=p+1
    · exact (SpatialJetField.fastAdvection C.normal (F.pieceJet O .mean i) (F.pieceJet O .corrector j)).congr
        (fun _ _ _ => by simp [KnownTerm.raw, h])
    · exact (Field.zero P T).congr (fun _ _ _ => by simp [KnownTerm.raw, h])
  | fastCorrectorHigh =>
    by_cases h : i+j=p+1
    · exact (SpatialJetField.fastAdvection C.normal (F.pieceJet O .corrector i) (F.pieceJet O .high j)).congr
        (fun _ _ _ => by simp [KnownTerm.raw, h])
    · exact (Field.zero P T).congr (fun _ _ _ => by simp [KnownTerm.raw, h])
  | fastCorrectorCorrector =>
    by_cases h : i+j=p+1
    · exact (SpatialJetField.fastAdvection C.normal (F.pieceJet O .corrector i) (F.pieceJet O .corrector j)).congr
        (fun _ _ _ => by simp [KnownTerm.raw, h])
    · exact (Field.zero P T).congr (fun _ _ _ => by simp [KnownTerm.raw, h])

theorem KnownTerm.integral_zero_of_zeroMean (F : PrefixFields P T p a)
    (C : CoefficientData P T O)
    (hB : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      (a i).mean (t,(x,θ)) = (a i).mean (t,(x,0)))
    (k : KnownTerm) (hk : k.zeroMean = true) (i j : ℕ)
    (t : Icc (0 : ℝ) T) (x : Space) :
    (∫ θ in (0 : ℝ)..P, k.raw O p a i j (t,(x,θ))) = 0 := by
  cases k <;> simp only [KnownTerm.zeroMean, Bool.false_eq_true] at hk
  · by_cases h : i+j=p+1
    · simpa only [KnownTerm.raw, h, ite_true, KnownPiece.jet] using
        mean_primary_integral_zero C.normal (F.piece .high j) O.interval
          (KnownPiece.mean_angle hB i) t x
    · simp only [KnownTerm.raw, h, ite_false, intervalIntegral.integral_zero]
  · by_cases h : i+j=p+1
    · simpa only [KnownTerm.raw, h, ite_true, KnownPiece.jet] using
        mean_primary_integral_zero C.normal (F.piece .corrector j) O.interval
          (KnownPiece.mean_angle hB i) t x
    · simp only [KnownTerm.raw, h, ite_false, intervalIntegral.integral_zero]

theorem KnownTerm.angleIndependent_of_meanOnly (F : PrefixFields P T p a)
    (C : CoefficientData P T O)
    (hB : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      (a i).mean (t,(x,θ)) = (a i).mean (t,(x,0)))
    (k : KnownTerm) (hk : k.meanOnly = true) (i j : ℕ)
    (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    k.raw O p a i j (t,(x,θ)) = k.raw O p a i j (t,(x,0)) := by
  cases k with
  | slow l r =>
    cases l <;> cases r <;> simp only [KnownTerm.meanOnly, Bool.false_eq_true] at hk
    by_cases h : i+j=p
    · have hA : ∀ s : ℝ, O.inverseFrame (t,(x,s)) = O.inverseFrame (t,(x,0)) := by
        intro s
        rw [C.inverse.raw_eq,C.inverse.raw_eq]
      simpa only [KnownTerm.raw, h, ite_true] using
        (F.meanPiece_angleIndependent hB i t x).slowAdvection
          (F.meanPiece_angleIndependent hB j t x) (fun s => O.inverseFrame (t,(x,s))) hA θ
    · simp [KnownTerm.raw, h]
  | _ => simp only [KnownTerm.meanOnly, Bool.false_eq_true] at hk

theorem angleMean_eq_of_angleIndependent {raw : VectorField}
    (t : ℝ) (x : Space) (h : ∀ θ : ℝ, raw (t,(x,θ)) = raw (t,(x,0))) (θ : ℝ) :
    angleMean P raw (t,(x,θ)) = raw (t,(x,θ)) := by
  have he : (fun s : ℝ => raw (t,(x,s))) = fun _ => raw (t,(x,0)) := funext h
  unfold angleMean
  rw [he, intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ (ne_of_gt (Fact.out : 0 < P)), one_smul]
  exact (h θ).symm

namespace KnownTerm

def meanRaw (k : KnownTerm) (O : Operators) (p : ℕ) (a : ℕ → Profile) (i j : ℕ) : VectorField :=
  if k.zeroMean then 0 else angleMean O.period (k.raw O p a i j)

def highRaw (k : KnownTerm) (O : Operators) (p : ℕ) (a : ℕ → Profile) (i j : ℕ) : VectorField :=
  if k.meanOnly then 0 else if k.zeroMean then k.raw O p a i j else
    k.raw O p a i j-angleMean O.period (k.raw O p a i j)

theorem meanRaw_eq (F : PrefixFields P T p a) (C : CoefficientData P T O)
    (hB : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      (a i).mean (t,(x,θ)) = (a i).mean (t,(x,0)))
    (k : KnownTerm) (i j : ℕ) (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    k.meanRaw O p a i j (t,(x,θ)) = angleMean O.period (k.raw O p a i j) (t,(x,θ)) := by
  by_cases hk : k.zeroMean = true
  · simp only [meanRaw, if_pos hk, Pi.zero_apply, angleMean, C.period_eq,
      integral_zero_of_zeroMean F C hB k hk i j t x, smul_zero]
  · simp only [meanRaw, if_neg hk]

theorem highRaw_eq (F : PrefixFields P T p a) (C : CoefficientData P T O)
    (hB : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      (a i).mean (t,(x,θ)) = (a i).mean (t,(x,0)))
    (k : KnownTerm) (i j : ℕ) (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) :
    k.highRaw O p a i j (t,(x,θ)) =
      k.raw O p a i j (t,(x,θ))-angleMean O.period (k.raw O p a i j) (t,(x,θ)) := by
  by_cases hm : k.meanOnly = true
  · simp only [highRaw, if_pos hm, Pi.zero_apply, C.period_eq]
    rw [angleMean_eq_of_angleIndependent (t : ℝ) x (angleIndependent_of_meanOnly F C hB k hm i j t x), sub_self]
  · by_cases hz : k.zeroMean = true
    · simp only [highRaw, if_neg hm, if_pos hz, angleMean, C.period_eq,
        integral_zero_of_zeroMean F C hB k hz i j t x, smul_zero, sub_zero]
    · simp only [highRaw, if_neg hm, if_neg hz, Pi.sub_apply]

end KnownTerm

def PrefixFields.meanTermField (F : PrefixFields P T p a) (C : CoefficientData P T O)
    (hp : 1 ≤ p) (hT : 0 < T) {corrector_t : VectorField}
    (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a (p-1)).highPressure))
    (k : KnownTerm) (i j : ℕ) : Field P T (k.meanRaw O p a i j) := by
  by_cases h : k.zeroMean = true
  · exact (Field.zero P T).congr (fun _ _ _ => by simp [KnownTerm.meanRaw, h])
  · exact (F.termField C hp hT Ct hCt pressure k i j).angleMean.congr
      (fun _ _ _ => by simp [KnownTerm.meanRaw, h, C.period_eq])

def PrefixFields.highTermField (F : PrefixFields P T p a) (C : CoefficientData P T O)
    (hp : 1 ≤ p) (hT : 0 < T) {corrector_t : VectorField}
    (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a (p-1)).highPressure))
    (k : KnownTerm) (i j : ℕ) : Field P T (k.highRaw O p a i j) := by
  by_cases hm : k.meanOnly = true
  · exact (Field.zero P T).congr (fun _ _ _ => by simp [KnownTerm.highRaw, hm])
  · by_cases hz : k.zeroMean = true
    · exact (F.termField C hp hT Ct hCt pressure k i j).congr
        (fun _ _ _ => by simp [KnownTerm.highRaw, hm, hz])
    · exact (F.termField C hp hT Ct hCt pressure k i j).highPart.congr
        (fun _ _ _ => by simp [KnownTerm.highRaw, hm, hz, C.period_eq])

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Every nonzero known summand fits strictly below its target forcing shift. -/

namespace EulerPacketCylinderField.KnownTerm

open EulerPacketShiftArithmetic

def budgetShift (k : KnownTerm) (p i j : ℕ) : ℕ :=
  match k with
  | .previousLinear | .previousPressure => if i=0 ∧ j=0 then highShift (p-1) else 0
  | .slow l r => if i+j=p ∧ l.active p i ∧ r.active p j then l.shift i+r.shift j+1 else 0
  | .fastMeanHigh =>
      if i+j=p+1 ∧ KnownPiece.mean.active p i ∧ KnownPiece.high.active p j then
        KnownPiece.mean.shift i+KnownPiece.high.shift j+1 else 0
  | .fastMeanCorrector =>
      if i+j=p+1 ∧ KnownPiece.mean.active p i ∧ KnownPiece.corrector.active p j then
        KnownPiece.mean.shift i+KnownPiece.corrector.shift j+1 else 0
  | .fastCorrectorHigh =>
      if i+j=p+1 ∧ KnownPiece.corrector.active p i ∧ KnownPiece.high.active p j then
        KnownPiece.corrector.shift i+KnownPiece.high.shift j+1 else 0
  | .fastCorrectorCorrector =>
      if i+j=p+1 ∧ KnownPiece.corrector.active p i ∧ KnownPiece.corrector.active p j then
        KnownPiece.corrector.shift i+KnownPiece.corrector.shift j+1 else 0

private theorem previous_shift_lt (p : ℕ) (hp : 2 ≤ p) : highShift (p-1) < meanForceShift p := by
  have h := previous_linear_room p hp
  omega

theorem budgetShift_lt_mean (k : KnownTerm) (p i j : ℕ) (hp : 2 ≤ p)
    (hk : k.zeroMean = false) : k.budgetShift p i j < meanForceShift p := by
  have hpos : 0 < meanForceShift p := by have h := force_shift_dominates_grade p hp; omega
  cases k with
  | previousLinear =>
      simp only [budgetShift]
      split_ifs <;> first | exact previous_shift_lt p hp | exact hpos
  | previousPressure =>
      simp only [budgetShift]
      split_ifs <;> first | exact previous_shift_lt p hp | exact hpos
  | slow l r =>
      simp only [budgetShift]
      split_ifs with h
      · exact KnownPiece.slow_shift_room l r i j p (l.active_one_le p i h.2.1)
          (r.active_one_le p j h.2.2) h.1
      · exact hpos
  | fastMeanHigh => simp [zeroMean] at hk
  | fastMeanCorrector => simp [zeroMean] at hk
  | fastCorrectorHigh =>
      simp only [budgetShift]
      split_ifs with h
      · exact KnownPiece.fast_corrector_shift_room .high i j p h.2.1.1 h.2.2.1 h.1
      · exact hpos
  | fastCorrectorCorrector =>
      simp only [budgetShift]
      split_ifs with h
      · exact KnownPiece.fast_corrector_shift_room .corrector i j p h.2.1.1
          (KnownPiece.active_one_le .corrector p j h.2.2) h.1
      · exact hpos

theorem budgetShift_lt_high (k : KnownTerm) (p i j : ℕ) (hp : 2 ≤ p) :
    k.budgetShift p i j < highForceShift p := by
  by_cases hk : k.zeroMean = false
  · exact lt_of_lt_of_le (k.budgetShift_lt_mean p i j hp hk) (mean_force_le_high_force p)
  have hpos : 0 < highForceShift p := by have h := force_shift_dominates_grade p hp; omega
  cases k <;> simp only [zeroMean, not_true_eq_false] at hk
  all_goals simp only [budgetShift]
  all_goals split_ifs with h
  · exact KnownPiece.fast_mean_shift_room .high i j p h.2.1.1 h.2.2.1 h.1
  · exact hpos
  · exact KnownPiece.fast_mean_shift_room .corrector i j p h.2.1.1
      (KnownPiece.active_one_le .corrector p j h.2.2) h.1
  · exact hpos

end EulerPacketCylinderField.KnownTerm
end EulerChunkUnit

section EulerChunkUnit

/-! The time-profile inequalities for every surviving term of the mean and high forces. -/

namespace EulerPacketCylinderField.KnownTerm

open EulerPacketTimeProfile

variable {K : Type*} [TopologicalSpace K]

def ProfileFits (k : KnownTerm) (S : Scales K) (p i j : ℕ) (b : C(K,ℝ)) : Prop :=
  match k with
  | .previousLinear | .previousPressure => ∀ t, S.high (p-1) t ≤ b t
  | .slow l r => i+j=p → l.active p i → r.active p j →
      ∀ t, l.profile S i t*r.profile S j t ≤ b t
  | .fastMeanHigh => i+j=p+1 → KnownPiece.mean.active p i → KnownPiece.high.active p j →
      ∀ t, KnownPiece.mean.profile S i t*KnownPiece.high.profile S j t ≤ b t
  | .fastMeanCorrector => i+j=p+1 → KnownPiece.mean.active p i → KnownPiece.corrector.active p j →
      ∀ t, KnownPiece.mean.profile S i t*KnownPiece.corrector.profile S j t ≤ b t
  | .fastCorrectorHigh => i+j=p+1 → KnownPiece.corrector.active p i → KnownPiece.high.active p j →
      ∀ t, KnownPiece.corrector.profile S i t*KnownPiece.high.profile S j t ≤ b t
  | .fastCorrectorCorrector => i+j=p+1 → KnownPiece.corrector.active p i → KnownPiece.corrector.active p j →
      ∀ t, KnownPiece.corrector.profile S i t*KnownPiece.corrector.profile S j t ≤ b t

theorem mean_profile_fits (k : KnownTerm) (S : Scales K) (p i j : ℕ)
    (hp : 2 ≤ p) (hk : k.zeroMean = false) : k.ProfileFits S p i j (S.mean p) := by
  cases k with
  | previousLinear => exact S.previous_linear_mean_bound p hp
  | previousPressure => exact S.previous_linear_mean_bound p hp
  | slow l r =>
      intro hn hl hr
      exact KnownPiece.slow_profile_mean l r S i j p
        (l.active_one_le p i hl) (r.active_one_le p j hr) hn
  | fastMeanHigh => simp [zeroMean] at hk
  | fastMeanCorrector => simp [zeroMean] at hk
  | fastCorrectorHigh =>
      intro hn hl hr
      exact KnownPiece.fast_corrector_profile_mean .high S i j p (by decide) hl.1 hr.1 hn
  | fastCorrectorCorrector =>
      intro hn hl hr
      exact KnownPiece.fast_corrector_profile_mean .corrector S i j p (by decide) hl.1
        (KnownPiece.active_one_le .corrector p j hr) hn

theorem high_profile_fits (k : KnownTerm) (S : Scales K) (p i j : ℕ)
    (hk : k.meanOnly = false) : k.ProfileFits S p i j (S.high p) := by
  cases k with
  | previousLinear => exact S.high_mono (Nat.sub_le p 1)
  | previousPressure => exact S.high_mono (Nat.sub_le p 1)
  | slow l r =>
      have hnot : ¬ (l = .mean ∧ r = .mean) := by
        rintro ⟨rfl,rfl⟩
        simp [meanOnly] at hk
      intro hn hl hr
      exact KnownPiece.slow_profile_high l r S i j p
        (l.active_one_le p i hl) (r.active_one_le p j hr) hn hnot
  | fastMeanHigh =>
      intro hn hl hr
      exact KnownPiece.fast_mean_profile_high .high S i j p (by decide)
        (KnownPiece.active_one_le .mean p i hl) hr.1 hn
  | fastMeanCorrector =>
      intro hn hl hr
      exact KnownPiece.fast_mean_profile_high .corrector S i j p (by decide)
        (KnownPiece.active_one_le .mean p i hl) (KnownPiece.active_one_le .corrector p j hr) hn
  | fastCorrectorHigh =>
      intro hn hl hr
      exact KnownPiece.fast_corrector_profile_high .high S i j p (by decide) hl.1 hr.1 hn
  | fastCorrectorCorrector =>
      intro hn hl hr
      exact KnownPiece.fast_corrector_profile_high .corrector S i j p (by decide) hl.1
        (KnownPiece.active_one_le .corrector p j hr) hn

end EulerPacketCylinderField.KnownTerm
end EulerChunkUnit

section EulerChunkUnit

/-! Norm-one coefficient constructions used by the actual slow and fast packet terms. -/

noncomputable section

namespace EulerPacketCylinderField

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerLiftedGradientSpace
  EulerMeanCoefficients EulerCylinderScalarPrimitive EulerBoundedFieldCalculus
  EulerPacketPointJets EulerPacketProfileRecursion EulerGevrey
open scoped ContDiff BoundedContinuousFunction

private theorem mapped_derivative_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (f : Space → E) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (a : Space) : ‖iteratedFDeriv ℝ n (L ∘ f) a‖ ≤ ‖iteratedFDeriv ℝ n f a‖ := by
  have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := Space)
    L (hf.contDiffAt (x := a)) (n := n) ENat.LEInfty.out
  exact h.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hL (norm_nonneg (iteratedFDeriv ℝ n f a)))

theorem normalComponentMap_norm : ‖normalComponentMap‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro m
  rw [one_mul]
  apply opNorm_le_bound _ (norm_nonneg m)
  intro v
  rw [normalComponentMap_apply,scalarEmbed,toSpanSingleton_apply,norm_smul,unitVector_norm,mul_one]
  exact norm_inner_le_norm m v

private theorem mapCoefficientPath_norm_le
    {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) : ‖mapCoefficientPath (K := K) L‖ ≤ ‖L‖ := by
  apply opNorm_le_bound _ (norm_nonneg L)
  intro A
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg L) (norm_nonneg A))).mpr
  intro t
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg L) (norm_nonneg A))).mpr
  intro x
  exact (L.le_opNorm (A t x)).trans (mul_le_mul_of_nonneg_left
    (((A t).norm_coe_le_norm x).trans (A.norm_coe_le_norm t)) (norm_nonneg L))

namespace VectorCoefficient

variable {T : ℝ} {raw : VectorField} (N : VectorCoefficient T raw)

def normalMatrix : MatrixCoefficient T (fun z => normalComponentMap (raw z)) where
  path := normalComponentPath N.path
  orbit := normalComponentPath_orbit N.path N.orbit
  raw_eq t x θ := by rw [N.raw_eq]; rfl

theorem normalMatrix_bound (Rc C : ℝ)
    (hN : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath N.path) a‖ ≤ C*majorant Rc 0 n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath N.normalMatrix.path) a‖ ≤ C*majorant Rc 0 n := by
  have he : translateCoefficientPath N.normalMatrix.path =
      (mapCoefficientPath (K := Icc (0 : ℝ) T) normalComponentMap) ∘ translateCoefficientPath N.path := by
    funext b
    apply ContinuousMap.ext
    intro t
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  rw [he]
  exact (mapped_derivative_le (mapCoefficientPath (K := Icc (0 : ℝ) T) normalComponentMap)
    ((mapCoefficientPath_norm_le normalComponentMap).trans normalComponentMap_norm)
    _ N.orbit n a).trans (hN n a)

end VectorCoefficient

namespace MatrixCoefficient

variable {T : ℝ} {raw : Domain → Space →L[ℝ] Space} (K : MatrixCoefficient T raw)

theorem adjoint_bound (Rc C : ℝ)
    (hK : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath K.path) a‖ ≤ C*majorant Rc 0 n)
    (n : ℕ) (a : Space) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath K.adjoint.path) a‖ ≤ C*majorant Rc 0 n := by
  let A : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    EulerTransverseGramInverse.realAdjoint
  have hA : ‖A‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    change ‖v.adjoint‖ ≤ 1*‖v‖
    rw [LinearIsometryEquiv.norm_map,one_mul]
  have he : translateCoefficientPath K.adjoint.path =
      (mapCoefficientPath (K := Icc (0 : ℝ) T) A) ∘ translateCoefficientPath K.path := by
    funext b
    apply ContinuousMap.ext
    intro t
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  rw [he]
  have hm := mapped_derivative_le
    (mapCoefficientPath (K := Icc (0 : ℝ) T) A)
    ((mapCoefficientPath_norm_le A).trans hA)
    (translateCoefficientPath K.path) K.orbit n a
  exact hm.trans (hK n a)

end MatrixCoefficient
end EulerPacketCylinderField
end
end EulerChunkUnit


