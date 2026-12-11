-- Prove2me | Definitions.hex_98.hex_7e.Def_EulerChunk3641_015ebu
-- name    : EulerChunk3641_015ebu
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:07:04.682313+00:00
-- url     : https://prove2.me/theorems/987eb895-24e8-5f03-9cdf-ac6a185776de
-- title:
--   EulerChunk3641_015ebu
-- statement:
--   EulerChunk3641_015ebu is a chunk in the Euler development, the 015eb successor importing only the published Def_EulerChunk3641_015eau module. It develops the transfer of quantitative bounds between genuine witnesses of the same raw field on the interval.

import Definitions.hex_42.hex_6c.Def_EulerChunk3641_015eau
section EulerChunkUnit

/-! Transfer quantitative bounds between genuine witnesses of the same raw field on the interval. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set EulerPacketProfileRecursion EulerContinuousTimeWeight

variable {P T : ℝ} [Fact (0 < P)] {raw raw' : VectorField}
  {G : Field P T raw} (H : Field P T raw')

theorem WordBound.of_raw_eq {q d : ℕ} {R A : ℝ} (hG : G.WordBound q R A d)
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw' (t,(x,θ)) = raw (t,(x,θ))) :
    H.WordBound q R A d :=
  hG.of_path_eq H (H.path_eq_of_raw_eq G (fun t x θ => (he t x θ).symm))

theorem WordBound.normalized_of_raw_eq (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    {q d : ℕ} {R A : ℝ} (hG : (G.normalized hT g hg).WordBound q R A d)
    (he : ∀ (t : Icc (0 : ℝ) T) x θ, raw' (t,(x,θ)) = raw (t,(x,θ))) :
    (H.normalized hT g hg).WordBound q R A d := by
  apply hG.of_raw_eq
  intro t x θ
  change (g (projIcc 0 T hT t))⁻¹ • raw' (t,(x,θ)) =
    (g (projIcc 0 T hT t))⁻¹ • raw (t,(x,θ))
  rw [he t x θ]

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine time-derivative witnesses are unique, including at both endpoints. -/

namespace EulerPacketCylinderField.TimeDerivative

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketPointJets

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 < T}
  {raw raw₁ raw₂ : VectorField} {G H : Field P T raw}
  {G₁ : Field P T raw₁} {H₁ : Field P T raw₂}

theorem raw_eq (hG : TimeDerivative hT.le G G₁) (hH : TimeDerivative hT.le H H₁)
    (t : Icc (0 : ℝ) T) (x : Space) (θ : ℝ) : raw₁ (t,(x,θ)) = raw₂ (t,(x,θ)) :=
  (G.slicedJet_temporal hT G₁ hG t x θ).symm.trans (H.slicedJet_temporal hT H₁ hH t x θ)

theorem path_eq (hG : TimeDerivative hT.le G G₁) (hH : TimeDerivative hT.le H H₁) :
    G₁.path = H₁.path := G₁.path_eq_of_raw_eq H₁ (fun t x θ => (raw_eq (hT := hT) hG hH t x θ).symm)

end EulerPacketCylinderField.TimeDerivative
end EulerChunkUnit

section EulerChunkUnit

/-! The actual field estimates needed to close the recursive packet construction. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketTimeProfile EulerPacketShiftArithmetic

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 ≤ T} {support : Set Space} {a : Profile}

structure ProfileBudget (G : ProfileRegularity P T hT support a)
    (S : Scales (Icc (0 : ℝ) T)) (R : ℝ) (p : ℕ) : Prop where
  high : (G.high.normalized hT (S.high p) (S.high_pos p)).WordBound 6 R 1 (highShift p)
  highDerivative : (G.highDerivative.normalized hT (S.high p) (S.high_pos p)).WordBound 6 R 1 (highShift p)
  mean : (G.mean.normalized hT (S.mean p) (S.mean_pos p)).WordBound 6 R 1 (meanShift p)
  meanDerivative : (G.meanDerivative.normalized hT (S.mean p) (S.mean_pos p)).WordBound 6 R 1 (meanShift p)
  corrector : (G.corrector.normalized hT (S.high p) (S.high_pos p)).WordBound 6 R 1 (highShift p)
  correctorDerivative : (G.correctorDerivative.normalized hT (S.high p) (S.high_pos p)).WordBound 6 R 1
    (highShift p)
  pressure : (G.pressure.normalized hT (S.high p) (S.high_pos p)).WordBound 6 R 1 (highShift p)

theorem Field.normalized_wordBound_congr {raw : VectorField}
    (A : Field P T raw) (hT : 0 ≤ T)
    (g k : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t) (hk : ∀ t, 0 < k t)
    (he : g = k) (q d : ℕ) (R C : ℝ)
    (hb : (A.normalized hT k hk).WordBound q R C d) :
    (A.normalized hT g hg).WordBound q R C d := by
  subst k
  exact hb

namespace ProfileBudget

variable {S : Scales (Icc (0 : ℝ) T)} {R : ℝ}

theorem prefixBound {p : ℕ} {a : ℕ → Profile}
    (G : ∀ i, i < p → ProfileRegularity P T hT support (a i))
    (hG : ∀ i (hi : i < p), ProfileBudget (G i hi) S R i) :
    PrefixBound (ProfileRegularity.prefixFields G) hT S R where
  high i hi _ := (hG i hi).high
  mean i hi _ := (hG i hi).mean
  corrector i hi _ := (hG i hi).corrector

theorem transfer {p : ℕ} {support' : Set Space} (hTpos : 0 < T)
    {G : ProfileRegularity P T hT support a} (hG : ProfileBudget G S R p)
    (H : ProfileRegularity P T hT support' a) : ProfileBudget H S R p where
  high := hG.high.normalized_of_raw_eq H.high hT (S.high p) (S.high_pos p) (fun _ _ _ => rfl)
  mean := hG.mean.normalized_of_raw_eq H.mean hT (S.mean p) (S.mean_pos p) (fun _ _ _ => rfl)
  corrector := hG.corrector.normalized_of_raw_eq H.corrector hT (S.high p) (S.high_pos p) (fun _ _ _ => rfl)
  pressure := hG.pressure.normalized_of_raw_eq H.pressure hT (S.high p) (S.high_pos p) (fun _ _ _ => rfl)
  highDerivative := hG.highDerivative.normalized_of_raw_eq H.highDerivative hT (S.high p) (S.high_pos p)
    (TimeDerivative.raw_eq (hT := hTpos) H.high_time G.high_time)
  meanDerivative := hG.meanDerivative.normalized_of_raw_eq H.meanDerivative hT (S.mean p) (S.mean_pos p)
    (TimeDerivative.raw_eq (hT := hTpos) H.mean_time G.mean_time)
  correctorDerivative := hG.correctorDerivative.normalized_of_raw_eq H.correctorDerivative hT (S.high p)
    (S.high_pos p) (TimeDerivative.raw_eq (hT := hTpos) H.corrector_time G.corrector_time)

end ProfileBudget
end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Time-endpoint equality transports the actual path norm and its profile without changing any bound. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerPacketProfileRecursion EulerPacketTimeProfile

def timeProfileChange {T T' : ℝ} (g : C(Icc (0 : ℝ) T,ℝ)) (h : T = T') :
    C(Icc (0 : ℝ) T',ℝ) := h ▸ g

theorem timeProfileChange_pos {T T' : ℝ} (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    (h : T = T') (t : Icc (0 : ℝ) T') : 0 < timeProfileChange g h t := by
  subst T'
  exact hg t

@[simp] theorem timeProfileChange_roundtrip {T T' : ℝ} (g : C(Icc (0 : ℝ) T,ℝ)) (h : T = T') :
    timeProfileChange (timeProfileChange g h) h.symm = g := by
  subst T'
  rfl

namespace Field

variable {P T T' : ℝ} [Fact (0 < P)] {raw : VectorField} {G : Field P T raw}
  {q d : ℕ} {R A : ℝ}

theorem WordBound.changeTime (hG : G.WordBound q R A d) (h : T = T') :
    (G.changeTime h).WordBound q R A d := by
  subst T'
  exact hG

theorem WordBound.normalized_profile_eq {hT : 0 ≤ T}
    {g : C(Icc (0 : ℝ) T,ℝ)} {hg : ∀ t, 0 < g t}
    (hG : (G.normalized hT g hg).WordBound q R A d)
    (g' : C(Icc (0 : ℝ) T,ℝ)) (hg' : ∀ t, 0 < g' t) (he : g = g') :
    (G.normalized hT g' hg').WordBound q R A d := by
  subst g'
  exact hG

theorem WordBound.normalized_changeTime (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    (hG : (G.normalized hT g hg).WordBound q R A d)
    (h : T = T') (hT' : 0 ≤ T')
    (g' : C(Icc (0 : ℝ) T',ℝ)) (hg' : ∀ t, 0 < g' t) (he : timeProfileChange g h = g') :
    ((G.changeTime h).normalized hT' g' hg').WordBound q R A d := by
  subst T'
  change g = g' at he
  subst g'
  exact hG

end Field
end EulerPacketCylinderField

namespace EulerPacketTimeProfile.Scales

open Set EulerPacketCylinderField

def changeTime {T T' : ℝ} (S : Scales (Icc (0 : ℝ) T)) (h : T = T') :
    Scales (Icc (0 : ℝ) T') := h ▸ S

@[simp] theorem high_changeTime {T T' : ℝ} (S : Scales (Icc (0 : ℝ) T)) (h : T = T') (p : ℕ) :
    (S.changeTime h).high p = timeProfileChange (S.high p) h := by
  subst T'
  rfl

@[simp] theorem mean_changeTime {T T' : ℝ} (S : Scales (Icc (0 : ℝ) T)) (h : T = T') (p : ℕ) :
    (S.changeTime h).mean p = timeProfileChange (S.mean p) h := by
  subst T'
  rfl

@[simp] theorem changeTime_roundtrip {T T' : ℝ} (S : Scales (Icc (0 : ℝ) T)) (h : T = T') :
    (S.changeTime h).changeTime h.symm = S := by
  subst T'
  rfl

end EulerPacketTimeProfile.Scales
end
end EulerChunkUnit

section EulerChunkUnit

/-! Profile budgets and their actual path witnesses transport across equal time endpoints. -/

noncomputable section

namespace EulerPacketCylinderField.ProfileBudget

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketTimeProfile

theorem changeTime {P T T' : ℝ} [Fact (0 < P)] {hT : 0 ≤ T} {support : Set Space}
    {a : Profile} {G : ProfileRegularity P T hT support a}
    {S : Scales (Icc (0 : ℝ) T)} {R : ℝ} {p : ℕ}
    (B : ProfileBudget G S R p) (h : T=T') (hT' : 0 ≤ T') :
    ProfileBudget (G.changeTime h hT') (S.changeTime h) R p := by
  subst T'
  exact B

end EulerPacketCylinderField.ProfileBudget

namespace EulerPacketTimeProfile.Scales

open Set EulerPacketCylinderField

theorem growth_changeTime {T T' : ℝ} (S : Scales (Icc (0 : ℝ) T)) (h : T=T') :
    (S.changeTime h).growth = timeProfileChange S.growth h := by
  subst T'
  rfl

end EulerPacketTimeProfile.Scales
end
end EulerChunkUnit

section EulerChunkUnit

/-! The genuine endpoint primary supplies all qualitative inputs to the joined recursion. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hTime : M.T=D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))
  (Y : EulerTransversePacketProvider.InitialData P D)

def joinedTerminalPrimary : Profile :=
  primaryProfile (joinedSourceOperators P M D τ hτ hτT B)
    (EulerTransversePacketPrimary.vector τ hτ hτT B Y)
    (EulerTransversePacketPrimary.scalar τ hτ hτT B Y)

def joinedTerminalPrimaryWitness :
    ProfileRegularity P M.T M.T_pos.le D.support (joinedTerminalPrimary P M D τ hτ hτT B Y) :=
  (EulerTransversePacketPrimary.profileRegularity τ hτ hτT B Y
    (joinedSourceOperators P M D τ hτ hτT B) rfl).changeTime hTime.symm M.T_pos.le

theorem joinedTerminalPrimary_mean : (joinedTerminalPrimary P M D τ hτ hτT B Y).mean=0 := rfl

include hTime in
theorem joinedTerminalPrimary_tangent (t : Icc (0 : ℝ) M.T) (x : Space) (θ : ℝ) :
    inner ℝ (D.normalField (t,(x,θ))) ((joinedTerminalPrimary P M D τ hτ hτT B Y).high (t,(x,θ)))=0 := by
  let td : Icc (0 : ℝ) D.T := ⟨t.val,by simpa only [← hTime] using t.property⟩
  exact EulerTransversePacketPrimary.vector_tangent τ hτ hτT B Y td x θ

theorem joinedTerminalPrimary_pressure_smooth (t : ℝ) :
    ContDiff ℝ ∞ (fun y : Space × ℝ =>
      (joinedTerminalPrimary P M D τ hτ hτT B Y).highPressure (t,y)) :=
  EulerTransversePacketPrimary.scalar_smooth τ hτ hτT B Y t

include hTime in
theorem joinedTerminalPrimary_equation (t : Icc (0 : ℝ) M.T) (x : Space) (θ : ℝ) :
    linearPart (D.strain (t,(x,θ)))
      (slicedJet (Icc (0 : ℝ) M.T) (joinedTerminalPrimary P M D τ hτ hτT B Y).high (t,(x,θ)))+
    fastPressure (D.normalField (t,(x,θ)))
      (pressureJet (joinedTerminalPrimary P M D τ hτ hτT B Y).highPressure (t,(x,θ)))=0 := by
  let td : Icc (0 : ℝ) D.T := ⟨t.val,by simpa only [← hTime] using t.property⟩
  change linearPart (D.strain (t,(x,θ)))
    (slicedJet (Icc (0 : ℝ) M.T) (EulerTransversePacketPrimary.vector τ hτ hτT B Y) (t,(x,θ)))+
    fastPressure (D.normalField (t,(x,θ)))
      (pressureJet (EulerTransversePacketPrimary.scalar τ hτ hτT B Y) (t,(x,θ)))=0
  have hjet := congrArg (fun I : Set ℝ => slicedJet I
    (EulerTransversePacketPrimary.vector τ hτ hτT B Y) (t.val,(x,θ)))
    (congrArg (fun s : ℝ => Icc (0 : ℝ) s) hTime)
  rw [hjet]
  exact EulerTransversePacketPrimary.jet_equation τ hτ hτT B Y td x θ

end EulerPacketCylinderField
end
end EulerChunkUnit


