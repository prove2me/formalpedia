-- Prove2me | Definitions.hex_f9.hex_1b.Def_EulerChunk3641_015bau
-- name    : EulerChunk3641_015bau
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:34:06.347487+00:00
-- url     : https://prove2.me/theorems/f91ba494-bf65-5d0c-a518-ffa2b9e331b6
-- title:
--   EulerChunk3641_015bau
-- statement:
--   EulerChunk3641_015bau is a chunk in the Euler development, successor of the published EulerChunk3641_015av chunk. It continues the Euler packet residual argument: the coefficient equations of the literal assembled packet give the force in (14).

import Definitions.hex_cf.hex_51.Def_EulerChunk3641_015av
section EulerChunkUnit

/-! The coefficient equations of the literal assembled packet give the force in (14). -/

noncomputable section

namespace EulerPacketResidual

open Finset EulerFiniteGrades

variable {V Q W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup Q] [Module ℝ Q] [AddCommGroup W] [Module ℝ W]

theorem assembled_fast_pressure (N p : ℕ) (hp : p ≤ N)
    (H : Q →ₗ[ℝ] W) (q π : ℕ → Q) (hq : ∀ i ≤ N, H (q i)=0) :
    H (assemble N q π (p+1)) = H (π p) := by
  by_cases h : p+1 ≤ N
  · rw [assemble_interior N (p+1) (by omega) h, Nat.add_sub_cancel, map_add,
      hq (p+1) h, zero_add]
  · have hpN : p=N := by omega
    rw [hpN, assemble_last]

/-- Both pressure contributions and the final corrector are retained in this identity. -/
theorem coefficient_assembled (N p : ℕ) (hp : 1 ≤ p) (hpN : p ≤ N)
    (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W) (B C : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (a b c : ℕ → V) (q π : ℕ → Q) (hq : ∀ i ≤ N, H (q i)=0) :
    coefficient (N+1) L G H B C (assemble N (fun i => a i+b i) c) (assemble N q π) p =
      (L (a p)+H (π p)) + (L (b p)+G (q p)) + (L (c (p-1))+G (π (p-1))) +
      convolution (N+1) B (assemble N (fun i => a i+b i) c)
        (assemble N (fun i => a i+b i) c) p +
      convolution (N+1) C (assemble N (fun i => a i+b i) c)
        (assemble N (fun i => a i+b i) c) (p+1) := by
  unfold coefficient shiftDown
  rw [truncate_of_le (N+1) p _ (by omega), truncate_of_le (N+1) p _ (by omega),
    truncate_of_le (N+1) (p+1) _ (by omega),
    truncate_of_le (2*(N+1)) (p+1) _ (by omega),
    assemble_interior N p hp hpN, assemble_interior N p hp hpN,
    assembled_fast_pressure N p hpN H q π hq]
  simp only [map_add]
  abel

/-- The two actual linear equations imply cancellation; no residual equation is assumed. -/
theorem coefficient_assembled_eq_zero (N p : ℕ) (hp : 1 ≤ p) (hpN : p ≤ N)
    (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W) (B C : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (a b c : ℕ → V) (q π : ℕ → Q) (hq : ∀ i ≤ N, H (q i)=0) (fmean : W)
    (hmean : L (b p)+G (q p)=fmean)
    (hhigh : L (a p)+H (π p)=
      -(L (c (p-1))+G (π (p-1))+
        convolution (N+1) B (assemble N (fun i => a i+b i) c)
          (assemble N (fun i => a i+b i) c) p+
        convolution (N+1) C (assemble N (fun i => a i+b i) c)
          (assemble N (fun i => a i+b i) c) (p+1))-fmean) :
    coefficient (N+1) L G H B C (assemble N (fun i => a i+b i) c) (assemble N q π) p=0 := by
  rw [coefficient_assembled N p hp hpN L G H B C a b c q π hq, hmean, hhigh]
  abel

theorem coefficient_zero_grade (N : ℕ) (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W)
    (B C : V →ₗ[ℝ] V →ₗ[ℝ] W) (u : ℕ → V) (q : ℕ → Q)
    (hu0 : u 0=0) (hq0 : G (q 0)=0) (hq1 : H (q 1)=0) :
    coefficient (N+1) L G H B C u q 0=0 := by
  rw [coefficient_eq_diagonal (N+1) 0 (by omega)]
  simp [hu0, hq0, hq1, sum_range_succ]

end EulerPacketResidual
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual coefficient equations of the recursively constructed packet fields. -/

noncomputable section

namespace EulerPacketProfileRecursion

open EulerSmoothLimit EulerPacketPointJets EulerFiniteGrades EulerPacketResidual InnerProductSpace

def assembledVelocity (N : ℕ) (a : ℕ → Profile) : ℕ → VectorField :=
  assemble N (fun i => (a i).high+(a i).mean) (fun i => (a i).corrector)

def assembledPressure (N : ℕ) (a : ℕ → Profile) : ℕ → ScalarField :=
  assemble N (fun i => (a i).meanPressure) (fun i => (a i).highPressure)

def pressureJets (N : ℕ) (a : ℕ → Profile) (z : Domain) : ℕ → ScalarJet :=
  assemble N (fun i => pressureJet (a i).meanPressure z) (fun i => pressureJet (a i).highPressure z)

def recursiveGrade (O : Operators) (N : ℕ) (a : ℕ → Profile) (z : Domain) (p : ℕ) : Space :=
  coefficient (N+1) (linearPart (O.strain z)) (slowPressure (O.inverseFrame z))
    (fastPressure (O.normal z)) (slowAdvection (O.inverseFrame z)) (fastAdvection (O.normal z))
    (assembledJets O N a z) (pressureJets N a z) p

theorem slicedJet_assembledVelocity (O : Operators) (N : ℕ) (a : ℕ → Profile) (z : Domain)
    (hA : ∀ i, SliceDifferentiable O.interval (a i).high z)
    (hB : ∀ i, SliceDifferentiable O.interval (a i).mean z)
    (hC : ∀ i, SliceDifferentiable O.interval (a i).corrector z) (i : ℕ) :
    slicedJet O.interval (assembledVelocity N a i) z=assembledJets O N a z i := by
  unfold assembledVelocity
  rw [slicedJet_assemble O.interval N i _ _ z (fun j _ => (hA j).add (hB j)) (fun j _ => hC j)]
  have h : (fun j => slicedJet O.interval ((a j).high+(a j).mean) z)=
      (fun j => slicedJet O.interval (a j).high z+slicedJet O.interval (a j).mean z) :=
    funext fun j => slicedJet_add (hA j) (hB j)
  rw [h]
  rfl

theorem pressureJet_assembledPressure (N : ℕ) (a : ℕ → Profile) (z : Domain)
    (hq : ∀ i, DifferentiableAt ℝ (fun y => (a i).meanPressure (z.1,y)) z.2)
    (hπ : ∀ i, DifferentiableAt ℝ (fun y => (a i).highPressure (z.1,y)) z.2) (i : ℕ) :
    pressureJet (assembledPressure N a i) z=pressureJets N a z i :=
  pressureJet_assemble N i _ _ z (fun j _ => hq j) (fun j _ => hπ j)

/-- The coefficient is that of the literal finite sum, with actual interval derivatives. -/
theorem recursiveGrade_eq_actual (O : Operators) (N : ℕ) (a : ℕ → Profile) (z : Domain)
    (hA : ∀ i, SliceDifferentiable O.interval (a i).high z)
    (hB : ∀ i, SliceDifferentiable O.interval (a i).mean z)
    (hC : ∀ i, SliceDifferentiable O.interval (a i).corrector z)
    (hq : ∀ i, DifferentiableAt ℝ (fun y => (a i).meanPressure (z.1,y)) z.2)
    (hπ : ∀ i, DifferentiableAt ℝ (fun y => (a i).highPressure (z.1,y)) z.2) (p : ℕ) :
    slicedMomentumGrade O.interval (N+1) (O.inverseFrame z) (O.strain z) (O.normal z)
      (assembledVelocity N a) (assembledPressure N a) z p=recursiveGrade O N a z p := by
  have hv := funext (slicedJet_assembledVelocity O N a z hA hB hC)
  have hp := funext (pressureJet_assembledPressure N a z hq hπ)
  unfold slicedMomentumGrade
  rw [hv, hp]
  rfl

/-- Solving the two linear equations used by the recursion cancels the whole grade. -/
theorem recursiveGrade_eq_zero (O : Operators) (primary : Profile) (hm : primary.mean=0)
    (N p : ℕ) (hp : 2 ≤ p) (hpN : p ≤ N) (z : Domain)
    (hprimary : ⟪O.normal z,primary.high z⟫_ℝ=0)
    (hhigh : ⟪O.normal z,(profiles O primary p).high z⟫_ℝ=0)
    (hqθ : ∀ i ≤ N, fastPressure (O.normal z) (pressureJet (profiles O primary i).meanPressure z)=0)
    (hmeanEquation : linearPart (O.strain z) (slicedJet O.interval (profiles O primary p).mean z)+
      slowPressure (O.inverseFrame z) (pressureJet (profiles O primary p).meanPressure z)=
        meanForce O p (profiles O primary) z)
    (hhighEquation : linearPart (O.strain z) (slicedJet O.interval (profiles O primary p).high z)+
      fastPressure (O.normal z) (pressureJet (profiles O primary p).highPressure z)=
        highForce O p (profiles O primary) z) :
    recursiveGrade O N (profiles O primary) z p=0 := by
  have he :
      (linearPart (O.strain z) (slicedJet O.interval (profiles O primary p).high z)+
        fastPressure (O.normal z) (pressureJet (profiles O primary p).highPressure z))+
      (linearPart (O.strain z) (slicedJet O.interval (profiles O primary p).mean z)+
        slowPressure (O.inverseFrame z) (pressureJet (profiles O primary p).meanPressure z))=
      fullForce O N p (profiles O primary) z := by
    rw [hhighEquation, hmeanEquation, add_comm]
    exact recursive_forces_sum O primary hm N p hp hpN z hprimary hhigh
  unfold recursiveGrade assembledJets pressureJets
  rw [coefficient_assembled N p (by omega) hpN _ _ _ _ _ _ _ _ _ _ hqθ, he]
  unfold fullForce nonlinearGrade assembledJets
  abel

end EulerPacketProfileRecursion
end
end EulerChunkUnit

section EulerChunkUnit

/-! The initial profile and the zero/first grades of the actual recursive packet. -/

noncomputable section

namespace EulerPacketProfileRecursion

open EulerSmoothLimit EulerPacketPointJets EulerFiniteGrades EulerPacketResidual InnerProductSpace Finset

def primaryProfile (O : Operators) (A : VectorField) (π : ScalarField) : Profile :=
  ⟨A,0,O.curlCorrector A,π,0⟩

theorem assembledJets_zero (O : Operators) (N : ℕ) (a : ℕ → Profile) (ha : a 0=0) (z : Domain) :
    assembledJets O N a z 0=0 := by
  unfold assembledJets
  apply assemble_zero
  rw [ha]
  simp [EulerPacketPointJets.slicedJet_zero']

theorem pressureJets_zero (N : ℕ) (a : ℕ → Profile) (ha : a 0=0) (z : Domain) :
    pressureJets N a z 0=0 := by
  unfold pressureJets
  apply assemble_zero
  rw [ha]
  simp [pressureJet_zero]

theorem recursiveGrade_zero (O : Operators) (primary : Profile) (N : ℕ) (z : Domain)
    (hqθ : ∀ i ≤ N, fastPressure (O.normal z) (pressureJet (profiles O primary i).meanPressure z)=0) :
    recursiveGrade O N (profiles O primary) z 0=0 := by
  have hv := assembledJets_zero O N (profiles O primary) (profiles_zero O primary) z
  have hq := pressureJets_zero N (profiles O primary) (profiles_zero O primary) z
  have hp : fastPressure (O.normal z) (pressureJets N (profiles O primary) z 1)=0 := by
    unfold pressureJets
    rw [assembled_fast_pressure N 0 (Nat.zero_le N) _ _ _ hqθ]
    simp [pressureJet_zero]
  exact coefficient_zero_grade N _ _ _ _ _ _ _ hv (by rw [hq, map_zero]) hp

theorem nonlinearGrade_one (M : ℕ) (hM : 2 ≤ M) (FInv : Space →L[ℝ] Space) (m : Space)
    (u : ℕ → VectorJet) (hu0 : u 0=0) (htan : ⟪m,(u 1).1⟫_ℝ=0) :
    nonlinearGrade M 1 FInv m u=0 := by
  unfold nonlinearGrade
  rw [convolution_eq_range M 1 (by omega), convolution_eq_range M 2 hM]
  have hfast := fastAdvection_tangent_left m (u 1) (u 1) htan
  simp [sum_range_succ, hu0, hfast, map_zero, LinearMap.zero_apply]

theorem recursiveGrade_one (O : Operators) (A : VectorField) (π : ScalarField)
    (N : ℕ) (hN : 1 ≤ N) (z : Domain)
    (hqθ : ∀ i ≤ N, fastPressure (O.normal z)
      (pressureJet (profiles O (primaryProfile O A π) i).meanPressure z)=0)
    (htan : ⟪O.normal z,A z⟫_ℝ=0)
    (hlinear : linearPart (O.strain z) (slicedJet O.interval A z)+
      fastPressure (O.normal z) (pressureJet π z)=0) :
    recursiveGrade O N (profiles O (primaryProfile O A π)) z 1=0 := by
  let a := profiles O (primaryProfile O A π)
  have ha : a 0=0 := profiles_zero O _
  have hmean : (a 1).mean=0 := by simp [a, primaryProfile]
  have hu1 : assembledJets O N a z 1=slicedJet O.interval A z := by
    rw [assembledJets_eq_velocityJet O N a ha z 1 hN, velocityJet_primary O a ha hmean z]
    simp [a, primaryProfile]
  have hnl : nonlinearGrade (N+1) 1 (O.inverseFrame z) (O.normal z) (assembledJets O N a z)=0 :=
    nonlinearGrade_one (N+1) (by omega) _ _ _ (assembledJets_zero O N a ha z)
      (by rw [hu1]; exact htan)
  have he : recursiveGrade O N a z 1=
      (linearPart (O.strain z) (slicedJet O.interval (a 1).high z)+
        fastPressure (O.normal z) (pressureJet (a 1).highPressure z))+
      (linearPart (O.strain z) (slicedJet O.interval (a 1).mean z)+
        slowPressure (O.inverseFrame z) (pressureJet (a 1).meanPressure z))+
      (linearPart (O.strain z) (slicedJet O.interval (a 0).corrector z)+
        slowPressure (O.inverseFrame z) (pressureJet (a 0).highPressure z))+
      nonlinearGrade (N+1) 1 (O.inverseFrame z) (O.normal z) (assembledJets O N a z) := by
    unfold recursiveGrade assembledJets pressureJets
    have h := coefficient_assembled N 1 le_rfl hN (linearPart (O.strain z))
      (slowPressure (O.inverseFrame z)) (fastPressure (O.normal z))
      (slowAdvection (O.inverseFrame z)) (fastAdvection (O.normal z))
      (fun i => slicedJet O.interval (a i).high z) (fun i => slicedJet O.interval (a i).mean z)
      (fun i => slicedJet O.interval (a i).corrector z) (fun i => pressureJet (a i).meanPressure z)
      (fun i => pressureJet (a i).highPressure z) hqθ
    simpa only [Nat.sub_self, nonlinearGrade, add_assoc] using h
  change recursiveGrade O N a z 1=0
  rw [he, hnl]
  simpa only [a, profiles_one, profiles_zero, primaryProfile, zero_corrector, zero_highPressure,
    EulerPacketPointJets.slicedJet_zero', pressureJet_zero, map_zero, add_zero, zero_add] using hlinear

end EulerPacketProfileRecursion
end
end EulerChunkUnit

section EulerChunkUnit

/-! Even parity of the actual normalized transverse pressure from the odd solved velocity. -/

noncomputable section

namespace EulerTransversePacketProvider

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerLiftedGradientSpace
  EulerPacketProfileRecursion EulerCylinderFieldReflection EulerLpCylinderTranslation
  EulerCylinderScalarPrimitive

namespace Forcing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

abbrev normalResidualField := EulerSourceCylinderClassical.normalResidual
  P D.support D.support_measurable D.support_compact D.T D.T_pos.le
  D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower G.path I.value
  G.path_orbit I.orbit D.M D.normal

theorem normalResidualField_formula (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    G.normalResidualField I t (x,(θ : AddCircle P)) =
      (⟪D.normal.field t x,raw (t,(x,θ))⟫_ℝ -
        2*⟪D.normal.field t x,D.M.field t x (G.vector I (t,(x,θ)))⟫_ℝ) / ‖D.normal.field t x‖^2 := by
  simp only [normalResidualField,EulerSourceCylinderClassical.normalResidual,
    vector,Data.clamp_coe,G.raw_eq]

variable (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hraw : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t,(-x,-θ)) = -raw (t,(x,θ)))
  (hinit : reflection P (I.value : CylinderL2 P U) = -(I.value : CylinderL2 P U))

include hSym hF hM hraw hinit in
theorem normalResidualField_odd (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    G.normalResidualField I t (-x,((-θ : ℝ) : AddCircle P)) =
      -G.normalResidualField I t (x,(θ : AddCircle P)) := by
  rw [G.normalResidualField_formula,G.normalResidualField_formula,
    D.normal_even hF,hM,hraw,G.vector_odd I hSym hF hM hraw hinit]
  simp only [map_neg,inner_neg_right]
  ring

include hSym hF hM hraw hinit in
theorem scalar_even (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    G.scalar I (t,(-x,-θ)) = G.scalar I (t,(x,θ)) := by
  unfold scalar
  simp only [Data.clamp_coe]
  exact classicalPrimitive_joint_even P (G.normalResidualField I t) _ _
    (G.normalResidualField_odd I hSym hF hM hraw hinit t) x θ

end Forcing

variable (P : ℝ) [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (I : InitialData P D) (raw : VectorField) (h : Nonempty (Forcing P D raw))

include h in
theorem highSolve_parity (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
    (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
    (hraw : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t,(-x,-θ)) = -raw (t,(x,θ)))
    (hinit : reflection P (I.value : CylinderL2 P U) = -(I.value : CylinderL2 P U)) :
    (∀ (t : Icc (0 : ℝ) D.T) x θ,
      (highSolve P D I raw).1 (t,(-x,-θ)) = -(highSolve P D I raw).1 (t,(x,θ))) ∧
    (∀ (t : Icc (0 : ℝ) D.T) x θ,
      (highSolve P D I raw).2 (t,(-x,-θ)) = (highSolve P D I raw).2 (t,(x,θ))) := by
  rw [highSolve_of_admissible D I raw h]
  exact ⟨(Classical.choice h).vector_odd I hSym hF hM hraw hinit,
    (Classical.choice h).scalar_even I hSym hF hM hraw hinit⟩

end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-! Support and joint odd parity of the actual high-pressure gradient used in the recursion. -/

noncomputable section

namespace EulerTransversePacketProvider

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketCylinderField
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerCylinderFieldReflection

namespace Forcing

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

theorem scalarGradient_zero_outside (t : ℝ) (x : Space) (hx : x ∉ D.support) (θ : ℝ) :
    pressureGradient (G.scalar I) (t,(x,θ)) = 0 :=
  pressureGradient_zero_outside (G.scalar I) t D.support D.support_compact.isClosed
    (G.scalar_zero_outside I t) x hx θ

theorem scalarGradientField_supported (t : Icc (0 : ℝ) D.T) :
    (G.scalarGradientField I).path t ∈ Supported P Space D.support D.support_measurable :=
  (G.scalarGradientField I).supported_of_raw_zero D.support D.support_measurable
    (fun t => G.scalarGradient_zero_outside I t) t

theorem scalarGradient_odd
    (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
    (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
    (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)
    (hraw : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t,(-x,-θ)) = -raw (t,(x,θ)))
    (hinit : reflection P (I.value : CylinderL2 P U) = -(I.value : CylinderL2 P U))
    (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    pressureGradient (G.scalar I) (t,(-x,-θ)) = -pressureGradient (G.scalar I) (t,(x,θ)) :=
  pressureGradient_odd (G.scalar I) t (G.scalar_spatial_smooth I t)
    (G.scalar_even I hSym hF hM hraw hinit t) x θ

end Forcing

variable (P : ℝ) [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (I : InitialData P D) (raw : VectorField)
  (h : Nonempty (Forcing P D raw))

theorem highSolvePressureGradientField_supported (t : Icc (0 : ℝ) D.T) :
    (highSolvePressureGradientField P D I raw h).path t ∈
      Supported P Space D.support D.support_measurable :=
  (Classical.choice h).scalarGradientField_supported I t

end EulerTransversePacketProvider
end
end EulerChunkUnit

section EulerChunkUnit

/-! The genuine homogeneous high-mode solution supplies the primary profile's regularity. -/

noncomputable section

namespace EulerPacketCylinderField

open Set MeasureTheory EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)]

def ProfileRegularity.changeTime {T' : ℝ} {hT : 0 ≤ T} {S : Set Space} {a : Profile}
    (G : ProfileRegularity P T hT S a) (h : T = T') (hT' : 0 ≤ T') :
    ProfileRegularity P T' hT' S a := by
  subst T'
  exact G

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : EulerTransversePacketProvider.Data U} {raw : VectorField}

def ProfileRegularity.primary (G : EulerTransversePacketProvider.Forcing P D raw)
    (I : EulerTransversePacketProvider.InitialData P D) (O : Operators)
    (hcorrector : O.curlCorrector = D.curlCorrector P) :
    ProfileRegularity P D.T D.T_pos.le D.support (primaryProfile O (G.vector I) (G.scalar I)) where
  high := G.vectorField I
  mean := Field.zero P D.T
  corrector := (G.curlCorrectorField I).congr (fun _ _ _ => by
    change O.curlCorrector (G.vector I) _ = D.curlCorrector P (G.vector I) _
    rw [hcorrector])
  pressure := G.scalarGradientField I
  high_t := G.vectorDerivative I
  mean_t := 0
  corrector_t := G.correctorDerivative I
  highDerivative := G.vectorDerivativeField I
  meanDerivative := Field.zero P D.T
  correctorDerivative := G.correctorDerivativeField I
  high_time := G.vectorField_time I
  mean_time := Field.zero_time D.T_pos.le
  corrector_time := G.curlCorrectorField_time I
  high_zero t x hx θ := G.vector_zero_outside I t x hx θ
  corrector_zero t x hx θ := by
    change O.curlCorrector (G.vector I) (t,(x,θ)) = 0
    rw [hcorrector,G.curlCorrector_eq I t x θ]
    exact G.corrector_zero_outside I t x hx θ
  pressure_zero t x hx θ := G.scalarGradient_zero_outside I t x hx θ
  mean_angle _ _ _ := rfl

/-- Zero forcing is an actual supported smooth cylinder path with zero angular integral. -/
def homogeneousForcing (D : EulerTransversePacketProvider.Data U) :
    EulerTransversePacketProvider.Forcing P D (0 : VectorField) :=
  (Field.zero P D.T).transverseForcingOfRaw D (fun _ _ _ _ => rfl) (fun _ _ => by simp)

def homogeneousPrimary (D : EulerTransversePacketProvider.Data U)
    (I : EulerTransversePacketProvider.InitialData P D) (O : Operators) : Profile :=
  primaryProfile O ((homogeneousForcing (P := P) D).vector I) ((homogeneousForcing (P := P) D).scalar I)

def homogeneousPrimaryRegularity (D : EulerTransversePacketProvider.Data U)
    (I : EulerTransversePacketProvider.InitialData P D) (O : Operators)
    (hcorrector : O.curlCorrector = D.curlCorrector P) :
    ProfileRegularity P D.T D.T_pos.le D.support (homogeneousPrimary D I O) :=
  ProfileRegularity.primary (homogeneousForcing D) I O hcorrector

end EulerPacketCylinderField
end
end EulerChunkUnit


