-- Prove2me | Definitions.hex_09.hex_50.Def_EulerChunk3641_016fbu
-- name    : EulerChunk3641_016fbu
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:14:48.104923+00:00
-- url     : https://prove2.me/theorems/0950c28f-644c-5739-991f-5e340ca772d4
-- title:
--   EulerChunk3641_016fbu
-- statement:
--   EulerChunk3641_016fbu is the next chunk of the Euler development after EulerChunk3641_016fau, importing only the published Def_EulerChunk3641_016fau module. It contains the next group of Euler chunk units, continuing the section-boundary decomposition of the former monolith for server-feasible verification.

import Definitions.hex_5c.hex_00.Def_EulerChunk3641_016fau
section EulerChunkUnit

/-! Every grade constructed with the joined inverse has the prescribed joint parity. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))
  {O : Operators} (C : CoefficientData P M.T O)
  (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve M)
  (hhigh : O.highSolve = EulerTransversePacketJoin.highSolve (P := P) τ hτ hτT B)
  (hcorrector : O.curlCorrector = D.curlCorrector P)
  (E : CoefficientEven M.T O) (eM : EulerMeanPacketProvider.EvenData M)
  (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hDM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hBH : ∀ t x, B.H.field t (-x) = B.H.field t x)
  (primary : Profile) (hprimary : ProfileRegularity P M.T M.T_pos.le D.support primary)
  (hprimaryParity : ProfileParity M.T primary)

include hT τ hτ hτT B C hmean hhigh hcorrector E eM hSym hF hDM hBH hprimary hprimaryParity in
theorem joined_profiles_parity (p : ℕ) : ProfileParity M.T (profiles O primary p) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp0 : p = 0
    · subst p
      rw [profiles_zero]
      exact ProfileParity.zero M.T
    by_cases hp1 : p = 1
    · subst p
      rw [profiles_one]
      exact hprimaryParity
    have hp : 2 ≤ p := by omega
    let G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (profiles O primary i) :=
      fun i _ => joinedProfileWitness M D hT τ hτ hτT B C hmean hhigh hcorrector primary hprimary i
    rw [profiles_step O primary p hp]
    exact ProfileParity.joinedStep M D hT τ hτ hτT B C hmean hhigh hcorrector E eM
      hSym hF hDM hBH hp G ih

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-!
Actual source profiles for the complete high inverse. The primary datum is a
genuine profile with its path/time witnesses; every later forcing is proved
admissible and every later profile is constructed by the two source inverses.
-/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketProfileRecursion

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : EulerTransversePacketProvider.HistoryData (D.initial τ hτ hτT.le))
  (primary : Profile) (hprimary : ProfileRegularity P M.T M.T_pos.le D.support primary)

def joinedSourceProfiles : ℕ → Profile :=
  profiles (joinedSourceOperators P M D τ hτ hτT B) primary

def joinedSourceProfileWitness (p : ℕ) :
    ProfileRegularity P M.T M.T_pos.le D.support (joinedSourceProfiles P M D τ hτ hτT B primary p) :=
  joinedProfileWitness M D hT τ hτ hτT B (joinedSourceCoefficientData P M D τ hτ hτT B hT)
    rfl rfl rfl primary hprimary p

def joinedSource_meanForcing (p : ℕ) (hp : 2 ≤ p) :
    EulerMeanPacketProvider.Forcing M
      (meanForce (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary)) :=
  joined_profiles_meanForcing M D hT τ hτ hτT B (joinedSourceCoefficientData P M D τ hτ hτT B hT)
    rfl rfl rfl primary hprimary p hp

def joinedSource_highForcing (p : ℕ) (hp : 2 ≤ p) :
    EulerTransversePacketProvider.Forcing P D
      (highForce (joinedSourceOperators P M D τ hτ hτT B) p
        (joinedSourceProfiles P M D τ hτ hτT B primary)) :=
  joined_profiles_highForcing M D hT τ hτ hτT B (joinedSourceCoefficientData P M D τ hτ hτT B hT)
    rfl rfl rfl primary hprimary p hp

theorem joinedSourceCoefficientEven
    (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (hM : ∀ t x, D.M.field t (-x) = D.M.field t x) :
    CoefficientEven M.T (joinedSourceOperators P M D τ hτ hτT B) where
  inverse t x _ := D.inverse_even hF (D.clamp t) x
  strain t x _ := hM (D.clamp t) x
  normal t x _ := D.normal_even hF (D.clamp t) x

include hT hprimary in
theorem joinedSourceProfiles_parity
    (eM : EulerMeanPacketProvider.EvenData M)
    (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
    (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (hDM : ∀ t x, D.M.field t (-x) = D.M.field t x)
    (hBH : ∀ t x, B.H.field t (-x) = B.H.field t x)
    (hprimaryParity : ProfileParity M.T primary) (p : ℕ) :
    ProfileParity M.T (joinedSourceProfiles P M D τ hτ hτT B primary p) :=
  joined_profiles_parity M D hT τ hτ hτT B (joinedSourceCoefficientData P M D τ hτ hτT B hT)
    rfl rfl rfl (joinedSourceCoefficientEven P M D τ hτ hτT B hF hDM) eM
    hSym hF hDM hBH primary hprimary hprimaryParity p

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual cylinder witnesses for the total high-solve operator and its literal corrector. -/

noncomputable section

namespace EulerTransversePacketProvider

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketCylinderField
  EulerCylinderSmoothOrbit EulerLpCylinderPaths

variable (P : ℝ) [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (I : InitialData P D) (raw : VectorField)

def highSolveDerivative : VectorField := by
  classical
  exact if h : Nonempty (Forcing P D raw) then (Classical.choice h).vectorDerivative I else 0

def highSolveCorrectorDerivative : VectorField := by
  classical
  exact if h : Nonempty (Forcing P D raw) then (Classical.choice h).correctorDerivative I else 0

variable (h : Nonempty (Forcing P D raw))

def highSolveField : Field P D.T (highSolve P D I raw).1 where
  path := (Classical.choice h).fullVelocityPath I
  orbit := (Classical.choice h).velocityPath_orbit I
  raw_eq t x θ := by
    rw [highSolve_of_admissible D I raw h]
    exact ((Classical.choice h).vectorField I).raw_eq t x θ

def highSolveDerivativeField : Field P D.T (highSolveDerivative P D I raw) where
  path := (Classical.choice h).fullDerivativePath I
  orbit := (Classical.choice h).derivativePath_orbit I
  raw_eq t x θ := by
    simp only [highSolveDerivative, dif_pos h]
    exact ((Classical.choice h).vectorDerivativeField I).raw_eq t x θ

theorem highSolveField_time :
    TimeDerivative D.T_pos.le (highSolveField P D I raw h) (highSolveDerivativeField P D I raw h) :=
  (Classical.choice h).fullVelocityPath_time I

def highSolveCorrectorField : Field P D.T (D.curlCorrector P (highSolve P D I raw).1) where
  path := (Classical.choice h).correctorPath I
  orbit := (Classical.choice h).correctorPath_orbit I
  raw_eq t x θ := by
    rw [highSolve_of_admissible D I raw h]
    exact ((Classical.choice h).curlCorrectorField I).raw_eq t x θ

def highSolveCorrectorDerivativeField : Field P D.T (highSolveCorrectorDerivative P D I raw) where
  path := (Classical.choice h).correctorTimePath I
  orbit := (Classical.choice h).correctorTimePath_orbit I
  raw_eq t x θ := by
    simp only [highSolveCorrectorDerivative, dif_pos h]
    exact ((Classical.choice h).correctorDerivativeField I).raw_eq t x θ

theorem highSolveCorrectorField_time :
    TimeDerivative D.T_pos.le (highSolveCorrectorField P D I raw h)
      (highSolveCorrectorDerivativeField P D I raw h) :=
  (Classical.choice h).correctorPath_time I

theorem highSolveField_supported (t : Icc (0 : ℝ) D.T) :
    (highSolveField P D I raw h).path t ∈ Supported P Space D.support D.support_measurable :=
  ((Classical.choice h).velocityPath I t).property

theorem highSolveDerivativeField_supported (t : Icc (0 : ℝ) D.T) :
    (highSolveDerivativeField P D I raw h).path t ∈ Supported P Space D.support D.support_measurable :=
  ((Classical.choice h).derivativePath I t).property

theorem highSolveCorrectorField_supported (t : Icc (0 : ℝ) D.T) :
    (highSolveCorrectorField P D I raw h).path t ∈ Supported P Space D.support D.support_measurable :=
  (Classical.choice h).correctorPath_supported I t

theorem highSolveCorrectorDerivativeField_supported (t : Icc (0 : ℝ) D.T) :
    (highSolveCorrectorDerivativeField P D I raw h).path t ∈
      Supported P Space D.support D.support_measurable :=
  (Classical.choice h).correctorTimePath_supported I t

include h in
theorem highSolveCorrector_mean_zero (t : Icc (0 : ℝ) D.T) (x : Space) :
    (∫ θ in (0 : ℝ)..P, D.curlCorrector P (highSolve P D I raw).1 (t,(x,θ))) = 0 := by
  rw [highSolve_of_admissible D I raw h]
  exact (Classical.choice h).curlCorrector_mean_zero I t x

end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-! One literal profile-recursion step carries genuine path, time-derivative and locality witnesses. -/

noncomputable section

namespace EulerPacketCylinderField.ProfileRegularity

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (I : EulerTransversePacketProvider.InitialData P D)
  {O : Operators} (C : CoefficientData P M.T O)
  (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve M)
  (hhigh : O.highSolve = EulerTransversePacketProvider.highSolve P D I)
  (hcorrector : O.curlCorrector = D.curlCorrector P)
  {p : ℕ} {a : ℕ → Profile}

/-- The prefix hypotheses are regularity of known fields, never equations for the new profile. -/
def step (hp : 2 ≤ p)
    (G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (a i)) :
    ProfileRegularity P M.T M.T_pos.le D.support (EulerPacketProfileRecursion.step O p a) := by
  let F := prefixFields G
  let W := G (p-1) (by omega)
  let hm : Nonempty (EulerMeanPacketProvider.Forcing M (EulerPacketProfileRecursion.meanForce O p a)) :=
    ⟨F.meanForcing M C (by omega) W.correctorDerivative W.corrector_time W.pressure⟩
  let hh : Nonempty (EulerTransversePacketProvider.Forcing P D (EulerPacketProfileRecursion.highForce O p a)) :=
    ⟨F.highForcing M D hT C hp W.correctorDerivative W.corrector_time W.pressure hmean
      (prefixLocality G) W.pressure_zero⟩
  let GM := Classical.choice hm
  let GH := Classical.choice hh
  let high : Field P M.T (EulerPacketProfileRecursion.step O p a).high :=
    ((GH.vectorField I).changeTime hT.symm).congr (fun _ _ _ => by
      change (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).1 _ = _
      rw [hhigh,EulerTransversePacketProvider.highSolve_of_admissible D I _ hh])
  let mean : Field P M.T (EulerPacketProfileRecursion.step O p a).mean :=
    (GM.vectorCylinderField P).congr (fun _ _ _ => by
      change (O.meanSolve (EulerPacketProfileRecursion.meanForce O p a)).1 _ = _
      rw [hmean,EulerMeanPacketProvider.meanSolve_of_admissible M _ hm])
  let corrector : Field P M.T (EulerPacketProfileRecursion.step O p a).corrector :=
    ((GH.curlCorrectorField I).changeTime hT.symm).congr (fun _ _ _ => by
      change O.curlCorrector (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).1 _ = _
      rw [hcorrector,hhigh,EulerTransversePacketProvider.highSolve_of_admissible D I _ hh])
  let pressure : Field P M.T (pressureGradient (EulerPacketProfileRecursion.step O p a).highPressure) :=
    ((GH.scalarGradientField I).changeTime hT.symm).congr (fun _ _ _ => by
      change pressureGradient (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).2 _ = _
      rw [hhigh,EulerTransversePacketProvider.highSolve_of_admissible D I _ hh])
  refine {
    high := high
    mean := mean
    corrector := corrector
    pressure := pressure
    high_t := GH.vectorDerivative I
    mean_t := GM.vectorDerivative
    corrector_t := GH.correctorDerivative I
    highDerivative := (GH.vectorDerivativeField I).changeTime hT.symm
    meanDerivative := GM.vectorDerivativeCylinderField P
    correctorDerivative := (GH.correctorDerivativeField I).changeTime hT.symm
    high_time := ?_
    mean_time := ?_
    corrector_time := ?_
    high_zero := ?_
    corrector_zero := ?_
    pressure_zero := ?_
    mean_angle := ?_
  }
  · exact (GH.vectorField I).changeTime_derivative (GH.vectorDerivativeField I) hT.symm
      D.T_pos.le M.T_pos.le (GH.vectorField_time I)
  · exact GM.vectorCylinderField_time P
  · exact (GH.curlCorrectorField I).changeTime_derivative (GH.correctorDerivativeField I) hT.symm
      D.T_pos.le M.T_pos.le (GH.curlCorrectorField_time I)
  · intro t x hx θ
    change (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).1 (t,(x,θ)) = 0
    rw [hhigh,EulerTransversePacketProvider.highSolve_of_admissible D I _ hh]
    exact GH.vector_zero_outside I t x hx θ
  · intro t x hx θ
    change O.curlCorrector (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).1 (t,(x,θ)) = 0
    rw [hcorrector,hhigh,EulerTransversePacketProvider.highSolve_of_admissible D I _ hh]
    let td : Icc (0 : ℝ) D.T := ⟨t,by rw [← hT]; exact t.property⟩
    exact (GH.curlCorrector_eq I td x θ).trans (GH.corrector_zero_outside I t x hx θ)
  · intro t x hx θ
    change pressureGradient (O.highSolve (EulerPacketProfileRecursion.highForce O p a)).2 (t,(x,θ)) = 0
    rw [hhigh,EulerTransversePacketProvider.highSolve_of_admissible D I _ hh]
    exact GH.scalarGradient_zero_outside I t x hx θ
  · intro t x θ
    change (O.meanSolve (EulerPacketProfileRecursion.meanForce O p a)).1 (t,(x,θ)) =
      (O.meanSolve (EulerPacketProfileRecursion.meanForce O p a)).1 (t,(x,0))
    rw [hmean,EulerMeanPacketProvider.meanSolve_of_admissible M _ hm]
    exact GM.vector_angle_independent t x θ 0

end EulerPacketCylinderField.ProfileRegularity
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Genuine regularity through the full literal profile recursion

Strong induction applies the constructed mean and high solvers at each grade.
Only the primary profile is supplied; later forcing admissibility is proved.
-/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (I : EulerTransversePacketProvider.InitialData P D)
  {O : Operators} (C : CoefficientData P M.T O)
  (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve M)
  (hhigh : O.highSolve = EulerTransversePacketProvider.highSolve P D I)
  (hcorrector : O.curlCorrector = D.curlCorrector P)
  (primary : Profile) (hprimary : ProfileRegularity P M.T M.T_pos.le D.support primary)

include hT I C hmean hhigh hcorrector hprimary in
theorem profiles_regular (p : ℕ) :
    Nonempty (ProfileRegularity P M.T M.T_pos.le D.support (profiles O primary p)) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp0 : p = 0
    · subst p
      rw [profiles_zero]
      exact ⟨ProfileRegularity.zero P M.T M.T_pos.le D.support⟩
    by_cases hp1 : p = 1
    · subst p
      rw [profiles_one]
      exact ⟨hprimary⟩
    have hp : 2 ≤ p := by omega
    let G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (profiles O primary i) :=
      fun i hi => Classical.choice (ih i hi)
    rw [profiles_step O primary p hp]
    exact ⟨ProfileRegularity.step M D hT I C hmean hhigh hcorrector hp G⟩

def profileWitness (p : ℕ) : ProfileRegularity P M.T M.T_pos.le D.support (profiles O primary p) :=
  Classical.choice (profiles_regular M D hT I C hmean hhigh hcorrector primary hprimary p)

/-- The literal mean forcing at every nonprimary grade has actual smooth spatial L² slices. -/
def profiles_meanForcing (p : ℕ) (hp : 2 ≤ p) :
    EulerMeanPacketProvider.Forcing M (meanForce O p (profiles O primary)) := by
  let G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (profiles O primary i) :=
    fun i _ => profileWitness M D hT I C hmean hhigh hcorrector primary hprimary i
  let F := ProfileRegularity.prefixFields G
  let W := G (p-1) (by omega)
  exact F.meanForcing M C (by omega) W.correctorDerivative W.corrector_time W.pressure

/-- The actual supported zero-mean transverse input is built from the already generated profiles. -/
def profiles_highForcing (p : ℕ) (hp : 2 ≤ p) :
    EulerTransversePacketProvider.Forcing P D (highForce O p (profiles O primary)) := by
  let G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (profiles O primary i) :=
    fun i _ => profileWitness M D hT I C hmean hhigh hcorrector primary hprimary i
  let F := ProfileRegularity.prefixFields G
  let W := G (p-1) (by omega)
  exact F.highForcing M D hT C hp W.correctorDerivative W.corrector_time W.pressure hmean
    (ProfileRegularity.prefixLocality G) W.pressure_zero

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual homogeneous primary and recursively solved profiles

The initial transverse datum and coefficient data determine every profile.
Admissibility at all later grades follows from the genuine nonlinear paths,
the source mean inverse and the source transverse inverse.
-/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  (I Iprimary : EulerTransversePacketProvider.InitialData P D)
  {O : Operators} (C : CoefficientData P M.T O)
  (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve M)
  (hhigh : O.highSolve = EulerTransversePacketProvider.highSolve P D I)
  (hcorrector : O.curlCorrector = D.curlCorrector P)

def constructedProfileWitness (p : ℕ) :
    ProfileRegularity P M.T M.T_pos.le D.support (profiles O (homogeneousPrimary D Iprimary O) p) :=
  profileWitness M D hT I C hmean hhigh hcorrector (homogeneousPrimary D Iprimary O)
    ((homogeneousPrimaryRegularity D Iprimary O hcorrector).changeTime hT.symm M.T_pos.le) p

def constructed_meanForcing (p : ℕ) (hp : 2 ≤ p) :
    EulerMeanPacketProvider.Forcing M
      (meanForce O p (profiles O (homogeneousPrimary D Iprimary O))) :=
  profiles_meanForcing M D hT I C hmean hhigh hcorrector (homogeneousPrimary D Iprimary O)
    ((homogeneousPrimaryRegularity D Iprimary O hcorrector).changeTime hT.symm M.T_pos.le) p hp

def constructed_highForcing (p : ℕ) (hp : 2 ≤ p) :
    EulerTransversePacketProvider.Forcing P D
      (highForce O p (profiles O (homogeneousPrimary D Iprimary O))) :=
  profiles_highForcing M D hT I C hmean hhigh hcorrector (homogeneousPrimary D Iprimary O)
    ((homogeneousPrimaryRegularity D Iprimary O hcorrector).changeTime hT.symm M.T_pos.le) p hp

end EulerPacketCylinderField
end
end EulerChunkUnit


