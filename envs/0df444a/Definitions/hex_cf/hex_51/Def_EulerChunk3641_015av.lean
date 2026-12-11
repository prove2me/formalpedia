-- Prove2me | Definitions.hex_cf.hex_51.Def_EulerChunk3641_015av
-- name    : EulerChunk3641_015av
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:29:10.896743+00:00
-- url     : https://prove2.me/theorems/cf51e8fc-2f0a-51b5-9196-86bc3351c932
-- title:
--   EulerChunk3641_015av
-- statement:
--   EulerChunk3641_015av is a chunk in the Euler development, following the published Def_EulerChunk3641_015au chunk. It continues the predecessor argument in the staged cascade sequence.

import Definitions.hex_66.hex_01.Def_EulerChunk3641_015au
section EulerChunkUnit

/-! Supported, zero-mean raw cylinder witnesses feed the actual high-mode solver. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderPaths
  EulerCylinderPathProduct EulerCylinderSmoothOrbit EulerLpCylinderTranslation
  EulerPacketProfileRecursion EulerCylinderAngleAverage

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Only actual support and literal mean zero are added to the existing field witness. -/
def transverseForcing (D : EulerTransversePacketProvider.Data U) {raw : VectorField}
    (G : Field P D.T raw)
    (hs : ∀ t, G.path t ∈ Supported P Space D.support D.support_measurable)
    (hm : ∀ (t : Icc (0 : ℝ) D.T) x,
      (∫ θ in (0 : ℝ)..P, raw (t,(x,θ))) = 0) :
    EulerTransversePacketProvider.Forcing P D raw where
  path := supportedPath P D.support D.support_measurable G.path hs
  path_orbit := by simpa only [include_supportedPath] using G.orbit
  raw_eq t x θ := by simpa only [include_supportedPath] using G.raw_eq t x θ
  mean_zero t := G.average_zero_of_raw_integral hm t

/-- A literal compact-support proof may be used directly, without selecting a new representative. -/
def transverseForcingOfRaw (D : EulerTransversePacketProvider.Data U) {raw : VectorField}
    (G : Field P D.T raw)
    (hs : ∀ (t : Icc (0 : ℝ) D.T) x, x ∉ D.support → ∀ θ : ℝ, raw (t,(x,θ)) = 0)
    (hm : ∀ (t : Icc (0 : ℝ) D.T) x,
      (∫ θ in (0 : ℝ)..P, raw (t,(x,θ))) = 0) :
    EulerTransversePacketProvider.Forcing P D raw :=
  G.transverseForcing D (G.supported_of_raw_zero D.support D.support_measurable hs) hm

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal recursive high forcing is admissible for the constructed transverse inverse. -/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)]

def Field.changeTime {raw : VectorField} {T' : ℝ} (G : Field P T raw) (h : T = T') :
    Field P T' raw := h ▸ G

theorem Field.changeTime_derivative {raw raw_t : VectorField} {T' : ℝ}
    (G : Field P T raw) (H : Field P T raw_t) (h : T = T') (hT : 0 ≤ T) (hT' : 0 ≤ T')
    (hd : TimeDerivative hT G H) :
    TimeDerivative hT' (G.changeTime h) (H.changeTime h) := by
  subst T'
  exact hd

def Field.transverseForcingOfRawTime
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (D : EulerTransversePacketProvider.Data U) {raw : VectorField} (G : Field P T raw)
    (hT : T = D.T)
    (hs : ∀ (t : Icc (0 : ℝ) T) x, x ∉ D.support → ∀ θ : ℝ, raw (t,(x,θ)) = 0)
    (hm : ∀ (t : Icc (0 : ℝ) T) x, (∫ θ in (0 : ℝ)..P, raw (t,(x,θ))) = 0) :
    EulerTransversePacketProvider.Forcing P D raw := by
  subst T
  exact G.transverseForcingOfRaw D hs hm

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (hT : M.T = D.T)
  {O : Operators} {p : ℕ} {a : ℕ → Profile}

/-- Every hypothesis concerns already constructed prefix fields or the actual prescribed coefficients. -/
def PrefixFields.highForcing (F : PrefixFields P M.T p a) (C : CoefficientData P M.T O)
    (hp : 2 ≤ p) {corrector_t : VectorField} (Ct : Field P M.T corrector_t)
    (hCt : TimeDerivative M.T_pos.le (F.corrector (p-1) (by omega)) Ct)
    (pressure : Field P M.T (pressureGradient (a (p-1)).highPressure))
    (hmean : O.meanSolve = EulerMeanPacketProvider.meanSolve M)
    (L : PrefixLocality M.T p a D.support)
    (hpressure : ∀ (t : Icc (0 : ℝ) M.T) x, x ∉ D.support → ∀ θ : ℝ,
      pressureGradient (a (p-1)).highPressure (t,(x,θ)) = 0) :
    EulerTransversePacketProvider.Forcing P D (EulerPacketProfileRecursion.highForce O p a) :=
  (F.actualHighForce M C hp Ct hCt pressure hmean).transverseForcingOfRawTime D hT
    (F.highForce_zero_outside C hp M.T_pos Ct hCt D.support D.support_compact.isClosed L hpressure)
    (F.actualHighForce_mean_zero M C hp Ct hCt pressure hmean)

end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine regularity and locality data carried by each recursively constructed profile. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerLiftedGradientSpace EulerPacketPointJets EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)]

theorem Field.zero_time (hT : 0 ≤ T) :
    TimeDerivative hT (Field.zero P T) (Field.zero P T) := by
  intro t
  exact hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) T) (0 : LiftL2 P)

theorem raw_zero_changeTime {raw : VectorField} {T' : ℝ} (h : T = T') (S : Set Space)
    (hs : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ, raw (t,(x,θ)) = 0) :
    ∀ (t : Icc (0 : ℝ) T') x, x ∉ S → ∀ θ : ℝ, raw (t,(x,θ)) = 0 := by
  subst T'
  exact hs

structure ProfileRegularity (P T : ℝ) [Fact (0 < P)] (hT : 0 ≤ T)
    (S : Set Space) (a : Profile) where
  high : Field P T a.high
  mean : Field P T a.mean
  corrector : Field P T a.corrector
  pressure : Field P T (pressureGradient a.highPressure)
  high_t : VectorField
  mean_t : VectorField
  corrector_t : VectorField
  highDerivative : Field P T high_t
  meanDerivative : Field P T mean_t
  correctorDerivative : Field P T corrector_t
  high_time : TimeDerivative hT high highDerivative
  mean_time : TimeDerivative hT mean meanDerivative
  corrector_time : TimeDerivative hT corrector correctorDerivative
  high_zero : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ, a.high (t,(x,θ)) = 0
  corrector_zero : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ, a.corrector (t,(x,θ)) = 0
  pressure_zero : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ,
    pressureGradient a.highPressure (t,(x,θ)) = 0
  mean_angle : ∀ (t : Icc (0 : ℝ) T) x θ, a.mean (t,(x,θ)) = a.mean (t,(x,0))

namespace ProfileRegularity

variable {hT : 0 ≤ T} {S : Set Space} {a b : Profile}

def congr (G : ProfileRegularity P T hT S a) (h : a = b) : ProfileRegularity P T hT S b := h ▸ G

def zero (P T : ℝ) [Fact (0 < P)] (hT : 0 ≤ T) (S : Set Space) :
    ProfileRegularity P T hT S (0 : Profile) where
  high := Field.zero P T
  mean := Field.zero P T
  corrector := Field.zero P T
  pressure := (Field.zero P T).congr (fun t x θ => by
    change pressureGradient (0 : ScalarField) (t,(x,θ)) = 0
    simp [pressureGradient,pressureJet_zero])
  high_t := 0
  mean_t := 0
  corrector_t := 0
  highDerivative := Field.zero P T
  meanDerivative := Field.zero P T
  correctorDerivative := Field.zero P T
  high_time := Field.zero_time hT
  mean_time := Field.zero_time hT
  corrector_time := Field.zero_time hT
  high_zero _ _ _ _ := rfl
  corrector_zero _ _ _ _ := rfl
  pressure_zero t x _ θ := by
    change pressureGradient (0 : ScalarField) (t,(x,θ)) = 0
    simp [pressureGradient,pressureJet_zero]
  mean_angle _ _ _ := rfl

def prefixFields {p : ℕ} {a : ℕ → Profile}
    (G : ∀ i, i < p → ProfileRegularity P T hT S (a i)) : PrefixFields P T p a where
  high i hi := (G i hi).high
  mean i hi := (G i hi).mean
  corrector i hi := (G i hi).corrector

theorem prefixLocality {p : ℕ} {a : ℕ → Profile}
    (G : ∀ i, i < p → ProfileRegularity P T hT S (a i)) : PrefixLocality T p a S where
  high_zero i hi := (G i hi).high_zero
  corrector_zero i hi := (G i hi).corrector_zero
  mean_angle i hi := (G i hi).mean_angle

end ProfileRegularity
end EulerPacketCylinderField
end
end EulerChunkUnit

section EulerChunkUnit

/-! The constructed recursive forcing equals the full nonlinear coefficient forcing. -/

noncomputable section

namespace EulerPacketProfileRecursion

open EulerSmoothLimit EulerPacketPointJets EulerFiniteGrades InnerProductSpace

@[simp] theorem zero_high : (0 : Profile).high=0 := rfl
@[simp] theorem zero_mean : (0 : Profile).mean=0 := rfl
@[simp] theorem zero_corrector : (0 : Profile).corrector=0 := rfl
@[simp] theorem zero_highPressure : (0 : Profile).highPressure=0 := rfl
@[simp] theorem zero_meanPressure : (0 : Profile).meanPressure=0 := rfl

theorem slicedJet_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set ℝ) (z : Domain) : slicedJet s (0 : Domain → E) z=0 := by
  simp [slicedJet, joinDerivative]

def assembledJets (O : Operators) (N : ℕ) (a : ℕ → Profile) (z : Domain) : ℕ → VectorJet :=
  assemble N (fun i => slicedJet O.interval (a i).high z+slicedJet O.interval (a i).mean z)
    (fun i => slicedJet O.interval (a i).corrector z)

theorem assembledJets_eq_velocityJet (O : Operators) (N : ℕ) (a : ℕ → Profile)
    (ha : a 0=0) (z : Domain) (i : ℕ) (hi : i ≤ N) :
    assembledJets O N a z i=velocityJet O.interval a z i := by
  by_cases hz : i=0
  · subst i
    unfold assembledJets
    rw [assemble_zero N _ _ (by rw [ha]; simp [slicedJet_zero])]
    simp [velocityJet]
  · unfold assembledJets
    rw [assemble_interior N i (by omega) hi]
    simp only [velocityJet, hz, ite_false]

theorem velocityJet_primary (O : Operators) (a : ℕ → Profile) (ha : a 0=0)
    (hmean : (a 1).mean=0) (z : Domain) :
    velocityJet O.interval a z 1=slicedJet O.interval (a 1).high z := by
  simp only [velocityJet, one_ne_zero, ite_false, hmean, Nat.sub_self, ha]
  simp [slicedJet_zero]

theorem nonlinearGrade_cutoff (M K p : ℕ) (hM : p+1 ≤ M) (hK : p+1 ≤ K)
    (FInv : Space →L[ℝ] Space) (m : Space) (u : ℕ → VectorJet) :
    nonlinearGrade M p FInv m u=nonlinearGrade K p FInv m u := by
  unfold nonlinearGrade
  rw [convolution_eq_range M p (by omega), convolution_eq_range K p (by omega),
    convolution_eq_range M (p+1) hM, convolution_eq_range K (p+1) hK]

/-- Substituting the newly solved mean is the only change from the known forcing. -/
theorem assembled_nonlinear_eq_known (O : Operators) (N p : ℕ) (hp : 2 ≤ p) (hpN : p ≤ N)
    (a : ℕ → Profile) (ha : a 0=0) (hmean : (a 1).mean=0) (z : Domain)
    (hprimary : ⟪O.normal z,(a 1).high z⟫_ℝ=0) (hhigh : ⟪O.normal z,(a p).high z⟫_ℝ=0) :
    nonlinearGrade (N+1) p (O.inverseFrame z) (O.normal z) (assembledJets O N a z)=
      nonlinearGrade (p+1) p (O.inverseFrame z) (O.normal z) (knownJets O p a z)+
      fastAdvection (O.normal z) (slicedJet O.interval (a p).mean z)
        (slicedJet O.interval (a 1).high z) := by
  have h₀ : knownJets O p a z 0=0 := by
    simp [knownJets, history, velocityJet, show 0<p by omega]
  have h₁ : knownJets O p a z 1=slicedJet O.interval (a 1).high z := by
    simp only [knownJets, history, show 1<p by omega, ite_true]
    exact velocityJet_primary O a ha hmean z
  have hsame : ∀ i<p, assembledJets O N a z i=knownJets O p a z i := by
    intro i hi
    rw [assembledJets_eq_velocityJet O N a ha z i (by omega)]
    simp only [knownJets, history, hi, ite_true]
  have hnew : assembledJets O N a z p=knownJets O p a z p+
      (slicedJet O.interval (a p).high z+slicedJet O.interval (a p).mean z) := by
    unfold assembledJets
    rw [assemble_interior N p (by omega) hpN]
    simp only [knownJets, history, lt_irrefl, ite_false, ite_true]
    abel
  have h := nonlinearGrade_update (N+1) p hp (by omega) (O.inverseFrame z) (O.normal z)
    (knownJets O p a z) (assembledJets O N a z) (slicedJet O.interval (a p).high z)
    (slicedJet O.interval (a p).mean z) h₀ hsame hnew
    (by rw [h₁]; exact hprimary) hhigh
  rw [h, h₁, nonlinearGrade_cutoff (N+1) (p+1) p (by omega) le_rfl]

def fullForce (O : Operators) (N p : ℕ) (a : ℕ → Profile) : VectorField :=
  fun z => -(linearPart (O.strain z) (slicedJet O.interval (a (p-1)).corrector z)+
    slowPressure (O.inverseFrame z) (pressureJet (a (p-1)).highPressure z)+
    nonlinearGrade (N+1) p (O.inverseFrame z) (O.normal z) (assembledJets O N a z))

theorem knownForce_sub_interaction (O : Operators) (N p : ℕ) (hp : 2 ≤ p) (hpN : p ≤ N)
    (a : ℕ → Profile) (ha : a 0=0) (hmean : (a 1).mean=0) (z : Domain)
    (hprimary : ⟪O.normal z,(a 1).high z⟫_ℝ=0) (hhigh : ⟪O.normal z,(a p).high z⟫_ℝ=0) :
    knownForce O p a z-fastAdvection (O.normal z) (slicedJet O.interval (a p).mean z)
      (slicedJet O.interval (a 1).high z)=fullForce O N p a z := by
  unfold knownForce fullForce
  rw [assembled_nonlinear_eq_known O N p hp hpN a ha hmean z hprimary hhigh]
  abel

/-- The two right-hand sides actually generated by recursion sum to source (14). -/
theorem recursive_forces_sum (O : Operators) (primary : Profile) (hmean : primary.mean=0)
    (N p : ℕ) (hp : 2 ≤ p) (hpN : p ≤ N) (z : Domain)
    (hprimary : ⟪O.normal z,primary.high z⟫_ℝ=0)
    (hhigh : ⟪O.normal z,(profiles O primary p).high z⟫_ℝ=0) :
    meanForce O p (profiles O primary) z+highForce O p (profiles O primary) z=
      fullForce O N p (profiles O primary) z := by
  have hm : (profiles O primary 1).mean=0 := by rw [profiles_one, hmean]
  have ht : ⟪O.normal z,(profiles O primary 1).high z⟫_ℝ=0 := by
    rw [profiles_one]
    exact hprimary
  have h := knownForce_sub_interaction O N p hp hpN (profiles O primary)
    (profiles_zero O primary) hm z ht hhigh
  unfold highForce
  rw [← profiles_mean O primary p hp]
  exact (by abel : meanForce O p (profiles O primary) z+
    (knownForce O p (profiles O primary) z-meanForce O p (profiles O primary) z-
      fastAdvection (O.normal z) (slicedJet O.interval (profiles O primary p).mean z)
        (slicedJet O.interval (profiles O primary 1).high z))=
      knownForce O p (profiles O primary) z-
      fastAdvection (O.normal z) (slicedJet O.interval (profiles O primary p).mean z)
        (slicedJet O.interval (profiles O primary 1).high z)).trans h

end EulerPacketProfileRecursion
end
end EulerChunkUnit

section EulerChunkUnit

/-! The graded expansion and tail estimate for the actual normalized momentum expression. -/

noncomputable section

namespace EulerPacketPointJets

open Finset EulerSmoothLimit EulerFiniteGrades EulerPacketResidual

def momentumGrade (N : ℕ) (FInv M : Space →L[ℝ] Space) (m : Space)
    (u : ℕ → Domain → Space) (p : ℕ → Domain → ℝ) (z : Domain) (n : ℕ) : Space :=
  coefficient N (linearPart M) (slowPressure FInv) (fastPressure m)
    (slowAdvection FInv) (fastAdvection m) (fun i => jet (u i) z) (fun i => jet (p i) z) n

/-- The equality expands the actual derivatives of the finite velocity and pressure sums. -/
theorem momentum_fieldSum_eq (N : ℕ) (κ : ℝ) (hκ : κ ≠ 0)
    (FInv M : Space →L[ℝ] Space) (m : Space)
    (u : ℕ → Domain → Space) (p : ℕ → Domain → ℝ) (z : Domain)
    (hu : ∀ i ≤ N, DifferentiableAt ℝ (u i) z)
    (hp : ∀ i ≤ N, DifferentiableAt ℝ (p i) z)
    (hu0 : jet (u 0) z=0) (hp0 : fastPressure m (jet (p 0) z)=0) :
    momentumResidual κ FInv M m (fieldSum N κ u) (fieldSum N κ p) z =
      evaluate (2*N) κ (momentumGrade N FInv M m u p z) := by
  unfold momentumResidual
  rw [jet_fieldSum N κ u z hu, jet_fieldSum N κ p z hp]
  exact residual_eq_evaluate N κ hκ (linearPart M) (slowPressure FInv) (fastPressure m)
    (slowAdvection FInv) (fastAdvection m) (fun i => jet (u i) z) (fun i => jet (p i) z) hu0 hp0

/-- The source's finite packet has no residual grades through N once its coefficient equations hold. -/
theorem momentum_fieldSum_tail (N : ℕ) (κ : ℝ) (hκ : κ ≠ 0)
    (FInv M : Space →L[ℝ] Space) (m : Space)
    (u : ℕ → Domain → Space) (p : ℕ → Domain → ℝ) (z : Domain)
    (hu : ∀ i ≤ N+1, DifferentiableAt ℝ (u i) z)
    (hp : ∀ i ≤ N+1, DifferentiableAt ℝ (p i) z)
    (hu0 : jet (u 0) z=0) (hp0 : fastPressure m (jet (p 0) z)=0)
    (hcancel : ∀ n ≤ N, momentumGrade (N+1) FInv M m u p z n=0) :
    momentumResidual κ FInv M m (fieldSum (N+1) κ u) (fieldSum (N+1) κ p) z =
      ∑ n ∈ Ico (N+1) (2*N+3), κ^n • momentumGrade (N+1) FInv M m u p z n := by
  unfold momentumResidual
  rw [jet_fieldSum (N+1) κ u z hu, jet_fieldSum (N+1) κ p z hp]
  exact packet_residual_eq_tail N κ hκ (linearPart M) (slowPressure FInv) (fastPressure m)
    (slowAdvection FInv) (fastAdvection m) (fun i => jet (u i) z) (fun i => jet (p i) z)
    hu0 hp0 hcancel

/-- A bound on the actual residual follows from the surviving coefficient norms. -/
theorem norm_momentum_fieldSum_le (N : ℕ) (κ : ℝ) (hκ : κ ≠ 0)
    (FInv M : Space →L[ℝ] Space) (m : Space)
    (u : ℕ → Domain → Space) (p : ℕ → Domain → ℝ) (z : Domain)
    (hu : ∀ i ≤ N+1, DifferentiableAt ℝ (u i) z)
    (hp : ∀ i ≤ N+1, DifferentiableAt ℝ (p i) z)
    (hu0 : jet (u 0) z=0) (hp0 : fastPressure m (jet (p 0) z)=0)
    (hcancel : ∀ n ≤ N, momentumGrade (N+1) FInv M m u p z n=0) :
    ‖momentumResidual κ FInv M m (fieldSum (N+1) κ u) (fieldSum (N+1) κ p) z‖ ≤
      ∑ n ∈ Ico (N+1) (2*N+3), |κ|^n * ‖momentumGrade (N+1) FInv M m u p z n‖ := by
  rw [momentum_fieldSum_tail N κ hκ FInv M m u p z hu hp hu0 hp0 hcancel]
  calc
    _ ≤ ∑ n ∈ Ico (N+1) (2*N+3), ‖κ^n • momentumGrade (N+1) FInv M m u p z n‖ :=
      norm_sum_le _ _
    _ = _ := by simp only [norm_smul, norm_pow, Real.norm_eq_abs]

end EulerPacketPointJets
end
end EulerChunkUnit

section EulerChunkUnit

/-! The low coefficients of the actual packet residual, before solving their equations. -/

noncomputable section

namespace EulerPacketResidual

open Finset EulerFiniteGrades

variable {V Q W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup Q] [Module ℝ Q] [AddCommGroup W] [Module ℝ W]

theorem coefficient_eq_diagonal (M n : ℕ) (hn : n+1 ≤ M)
    (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W) (B C : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (u : ℕ → V) (p : ℕ → Q) :
    coefficient M L G H B C u p n =
      L (u n) + G (p n) + H (p (n+1)) +
      (∑ i ∈ range (n+1), B (u i) (u (n-i))) +
      (∑ i ∈ range (n+2), C (u i) (u (n+1-i))) := by
  unfold coefficient shiftDown
  rw [truncate_of_le M n _ (by omega), truncate_of_le M n _ (by omega),
    truncate_of_le M (n+1) _ hn, truncate_of_le (2*M) (n+1) _ (by omega),
    convolution_eq_range M n (by omega), convolution_eq_range M (n+1) hn]

end EulerPacketResidual

namespace EulerPacketPointJets

open Finset EulerSmoothLimit EulerPacketResidual

/-- This is the coefficient equation used in the source recursion, with actual derivatives. -/
theorem momentumGrade_eq_diagonal (N n : ℕ) (hn : n+1 ≤ N)
    (FInv M : Space →L[ℝ] Space) (m : Space)
    (u : ℕ → Domain → Space) (p : ℕ → Domain → ℝ) (z : Domain) :
    momentumGrade N FInv M m u p z n =
      linearPart M (jet (u n) z) + slowPressure FInv (jet (p n) z) +
      fastPressure m (jet (p (n+1)) z) +
      (∑ i ∈ range (n+1), slowAdvection FInv (jet (u i) z) (jet (u (n-i)) z)) +
      (∑ i ∈ range (n+2), fastAdvection m (jet (u i) z) (jet (u (n+1-i)) z)) :=
  coefficient_eq_diagonal N n hn _ _ _ _ _ _ _

end EulerPacketPointJets
end
end EulerChunkUnit


