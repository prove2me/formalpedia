-- Prove2me | solution 1 for HKOT23.FiniteSampler.rational_walk_design
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:29:49.665401+00:00
-- url     : https://prove2.me/submissions/59bfd3c8-02e0-49bc-85b5-aeb43bd42811

import Theorems.hex_e0.hex_06.Thm_HKOT23_FiniteSampler_rational_step_moment_gap
import Theorems.hex_0f.hex_0f.Thm_HKOT23_FiniteSampler_polynomial_walk_step_budget
import Theorems.hex_a4.hex_bc.Thm_HKOT23_FiniteSampler_finite_representation_walk
import Theorems.hex_3b.hex_14.Thm_HKOT23_FiniteSampler_walk_accuracy_log_budget
import Theorems.hex_33.hex_a7.Thm_HKOT23_FiniteSampler_walk_steps_for_accuracy
import Theorems.hex_45.hex_1c.Thm_HKOT23_FiniteSampler_exact_rational_product
import Theorems.hex_b0.hex_f5.Thm_HKOT23_FiniteSampler_balanced_moment_representation
import Theorems.hex_dc.hex_c5.Thm_HKOT23_lazy_moment_contraction
import Theorems.hex_c3.hex_fb.Thm_HKOT23_FiniteDecoder_hkot_sample_budget
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Mathlib
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 250000
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace MeasureTheory HKOT23
open scoped Matrix.Norms.L2Operator ENNReal

set_option maxHeartbeats 1500000
set_option linter.all false

private theorem nnrat_actions (A : Type*) [NormedRing A] [NormedAlgebra ℝ A]
    [Module ℚ≥0 A] [IsScalarTower ℚ≥0 ℝ A] :
    IsScalarTower ℚ≥0 A A ∧ SMulCommClass ℚ≥0 A A := by
  constructor
  · exact ⟨fun q U V => by
      change (q • U)*V = q • (U*V)
      rw [← NNRat.cast_smul_eq_nnqsmul ℝ,← NNRat.cast_smul_eq_nnqsmul ℝ,smul_mul_assoc]⟩
  · exact ⟨fun q U V => by
      change q • (U*V) = U*(q • V)
      rw [← NNRat.cast_smul_eq_nnqsmul ℝ,← NNRat.cast_smul_eq_nnqsmul ℝ,mul_smul_comm]⟩

open Classical in
theorem solution :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ k : ℕ,
      ∀ b : ℕ, 1 ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      let d : ℕ := 2^b
      let r₀ := Real.sqrt τ/2000
      let p := ⌈204*(Real.log (d:ℝ)+1)⌉₊
      ∃ (m L h₀ : ℕ) (g : Qubits h₀ → Matrix.unitaryGroup (Qubits b) ℂ)
        (num : Qubits h₀ → Section5IntegerMatrix d)
        (H : IncoherentPurity.Adaptive.HaarBasis d)
        (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ))
        (V : Qubits (L*h₀) → Matrix.unitaryGroup (Fin d) ℂ),
        (m:ℝ) ≤ C*(d:ℝ)/τ ∧
        (∃ hbatch : ℕ, m = 2^hbatch) ∧
        IsProbabilityMeasure μ ∧ 0 < m ∧
        16*145920*(204*(d:ℝ))/r₀^2 ≤ (m:ℝ) ∧
        (L:ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ)) ∧
        (2:ℝ)^h₀ ≤ C*(b+1)^k ∧
        (∀ w, (num w).Bounded 5) ∧
        (∀ w, ∃ (q : ℕ) (e : Fin q ↪ Fin b) (A : Matrix.unitaryGroup (Qubits q) ℂ),
          q ≤ 2 ∧ (g w).val = embedOp A.val e ∧
          ∀ i j, ∃ re im : Fin 11, A.val i j = ((re.val:ℂ)-5+((im.val:ℂ)-5)*Complex.I)/5) ∧
        (∀ s : ℕ, s ≤ 2*p →
          let lam := (((1/(d:ℝ)^100)/2)*r₀^(2*p))/
            (((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*Real.sqrt d)
          ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam) ∧
        μ = (Fintype.card (Qubits (L*h₀)):ℝ≥0∞)⁻¹ • ∑ r : Qubits (L*h₀), Measure.dirac (V r) ∧
        ∀ r,
          let block (t : Fin L) := fun i : Fin h₀ => r (finProdFinEquiv (t,i))
          (V r).val =
            Matrix.reindex (bitsEquivFin b) (bitsEquivFin b)
              (List.ofFn (fun t : Fin L => (g (block t)).val)).reverse.prod ∧
          (V r).val = ((5:ℂ)^L)⁻¹ •
            ((List.ofFn (fun t : Fin L => num (block t))).foldl
              (fun A B => B.mul A) (Section5IntegerMatrix.one d)).toRational.toComplex := by 
  classical
  obtain ⟨A,hA,k,hSteps⟩ := HKOT23.FiniteSampler.rational_step_moment_gap
  let S : ℝ := 4*16*145920*204*4000000
  have hS : 1 ≤ S := by norm_num [S]
  obtain ⟨B,hB,hAccuracy⟩ := HKOT23.FiniteSampler.walk_accuracy_log_budget S hS
  let C := S+A+(2+B*A*411^k)
  have hWC : 2+B*A*411^k ≤ C := by dsimp [C]; linarith
  have hPart : 0 ≤ B*A*411^k := by positivity
  have hAC : A ≤ C := by dsimp [C]; linarith
  have hSC : S ≤ C := by dsimp [C]; linarith
  refine ⟨C,hS.trans hSC,2*k+2,?_⟩
  intro b hb τ hτ hτ' d r₀ p
  let x := (b:ℝ)+1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) b]
  have hd : 1 ≤ d := Nat.two_pow_pos b
  obtain ⟨hbatch,hs,mBound⟩ := HKOT23.FiniteDecoder.hkot_sample_budget d hd τ hτ hτ'
  let m := (2:ℕ)^hbatch
  have hm : 0 < m := by dsimp [m]; positivity
  have hmB : (m:ℝ) ≤ S*(d:ℝ)/τ := by
    simpa only [m,S,Nat.cast_pow,Nat.cast_ofNat] using mBound
  have hmB' : (m:ℝ) ≤ S*(2:ℝ)^b/τ := by
    simpa only [d,Nat.cast_pow,Nat.cast_ofNat] using hmB
  let lam : ℝ := (((1/(d:ℝ)^100)/2)*r₀^(2*p))/
     (((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*Real.sqrt d)
  have hat : 0 < lam ∧ lam ≤ 1 ∧ Real.log (1/lam) ≤ B*x^2*(1+Real.log (1/τ)) := by
    simpa only [lam,p,r₀,d,x,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using hAccuracy b m τ hτ hτ' hm hmB'
  obtain ⟨h₀,g,num,v,H,δ,hCodes,hδ,hδ₁,hδinv,hNum,hLocal,hv,hGap⟩ := hSteps b hb (2*p)
  obtain ⟨L,hL,hPow,hUp⟩ := HKOT23.FiniteSampler.walk_steps_for_accuracy δ lam hδ hδ₁ hat.1 hat.2.1
  have hp : ((2*p:ℕ):ℝ)+1 ≤ 411*x := by
    have Hlog2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    have Hlog : Real.log (d:ℝ) ≤ (b:ℝ) := by
      simp only [d,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
      exact mul_le_of_le_one_right (Nat.cast_nonneg b) (by linarith)
    have Hp := Nat.ceil_lt_add_one (show 0 ≤ 204*(Real.log (d:ℝ)+1) by
      have := Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
      positivity)
    change (p:ℝ) < 204*(Real.log (d:ℝ)+1)+1 at Hp
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    dsimp [x]
    linarith [Nat.cast_nonneg (α := ℝ) b]
  have hLB : (L:ℝ) ≤ C*x^(2*k+2)*(1+Real.log (1/τ)) := by
    have H := HKOT23.FiniteSampler.polynomial_walk_step_budget A B hA hB k b (2*p) L δ lam τ
      hτ hτ' hδ hp hδinv hat.1 hat.2.1 hat.2.2 hUp
    have ht : 0 ≤ Real.log (1/τ) :=
      Real.log_nonneg (show 1 ≤ 1/τ from (le_div_iff₀ hτ).mpr (by linarith))
    exact H.trans (by gcongr)
  let e : Qubits (L*h₀) ≃ (Fin L → Qubits h₀) :=
    { toFun := fun r j i => r (finProdFinEquiv (j,i))
      invFun := fun r i => r (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      left_inv := fun r => funext (fun i => congrArg r (finProdFinEquiv.apply_symm_apply i))
      right_inv := by
        intro r
        funext j i
        change r (finProdFinEquiv.symm (finProdFinEquiv (j,i))).1 (finProdFinEquiv.symm (finProdFinEquiv (j,i))).2 = _
        rw [Equiv.symm_apply_apply] }
  let W (w : Fin L → Qubits h₀) := (List.ofFn (fun t => v (w t))).reverse.prod
  let V (r : Qubits (L*h₀)) := W (e r)
  let μ : Measure (Matrix.unitaryGroup (Fin d) ℂ) :=
    (Fintype.card (Qubits (L*h₀)):ℝ≥0∞)⁻¹ • ∑ r : Qubits (L*h₀), Measure.dirac (V r)
  have μW : μ = (Fintype.card (Fin L → Qubits h₀):ℝ≥0∞)⁻¹ • ∑ w : Fin L → Qubits h₀, Measure.dirac (W w) := by
    change (Fintype.card (Qubits (L*h₀)):ℝ≥0∞)⁻¹ • ∑ r : Qubits (L*h₀), Measure.dirac (W (e r)) = _
    have Hsum := Fintype.sum_equiv e (fun r => Measure.dirac (W (e r))) (fun w => Measure.dirac (W w)) (by intro r; rfl)
    rw [Fintype.card_congr e,Hsum]
  have prob : IsProbabilityMeasure μ := by
    rw [μW]
    exact (HKOT23.FiniteSampler.finite_representation_walk (1 : Matrix.unitaryGroup (Fin d) ℂ →* ℝ) v L).1
  refine ⟨m,L,h₀,g,num,H,μ,V,?_,⟨hbatch,rfl⟩,prob,hm,?_,hLB,?_,hNum,hLocal,?_,rfl,?_⟩
  · exact hmB.trans (by gcongr)
  · exact_mod_cast hs
  · exact hCodes.trans (mul_le_mul hAC (pow_le_pow_right₀ hx (by omega)) (by positivity) (by positivity))
  · intro j hj
    obtain ⟨R,hR,hRval⟩ := HKOT23.FiniteSampler.balanced_moment_representation d j
    let val : Matrix.unitaryGroup (MomentIndex d j) ℂ →* Matrix (MomentIndex d j) (MomentIndex d j) ℂ :=
      { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ => rfl }
    let T := Matrix.toEuclideanCLM (n := MomentIndex d j) (𝕜 := ℂ)
    let ρ := T.toAlgEquiv.toRingEquiv.toMonoidHom.comp (val.comp R)
    have Hρ (U : Matrix.unitaryGroup (Fin d) ℂ) : ρ U = unitaryMomentMap d j U := by
      change T (R U).val = _
      rw [hRval]
      rfl
    let E := EuclideanSpace ℂ (MomentIndex d j) →L[ℂ] EuclideanSpace ℂ (MomentIndex d j)
    letI : IsScalarTower ℚ≥0 E E := (nnrat_actions E).1
    letI : SMulCommClass ℚ≥0 E E := (nnrat_actions E).2
    have M : averagedMoment d j μ =
      ((Fintype.card (Qubits h₀):ℝ)⁻¹ • ∑ w, unitaryMomentMap d j (v w))^L := by
      rw [averagedMoment,μW]
      simpa only [Hρ] using (HKOT23.FiniteSampler.finite_representation_walk ρ v L).2
    rw [M]
    obtain ⟨hAP,hPA,hPP,hComp,hContraction⟩ := hGap j hj
    obtain ⟨l,rfl⟩ : ∃ l, L=l+1 := ⟨L-1,by omega⟩
    have Z := HKOT23.lazy_moment_contraction _ _ hAP hPA hPP hComp 1 δ
      (by norm_num) (by norm_num) hContraction l
    exact (by simpa using Z : ‖_ - _‖ ≤ (1-δ)^(l+1)).trans hPow
  · intro r
    let B₀ := fun t : Fin L => e r t
    have Hmat : (V r).val = (List.ofFn (fun t : Fin L => (v (B₀ t)).val)).reverse.prod := by
      let F : Matrix.unitaryGroup (Fin d) ℂ →* Matrix (Fin d) (Fin d) ℂ := { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ => rfl }
      change F ((List.ofFn (fun t : Fin L => v (B₀ t))).reverse.prod) = _
      rw [map_list_prod,List.map_reverse,List.map_ofFn]
      rfl
    refine ⟨?_,?_⟩
    · let F := Matrix.reindexRingEquiv ℂ (bitsEquivFin b)
      have E (w : Qubits h₀) := (hv w).1
      rw [Hmat]
      simp_rw [E]
      change (List.ofFn (fun t : Fin L => F (g (B₀ t)).val)).reverse.prod =
        F (List.ofFn (fun t : Fin L => (g (B₀ t)).val)).reverse.prod
      rw [map_list_prod,List.map_reverse,List.map_ofFn]
      rfl
    · rw [Hmat]
      simp_rw [fun w => (hv w).2]
      have E := HKOT23.FiniteSampler.exact_rational_product d (List.ofFn (fun t : Fin L => num (B₀ t)))
      have hB (t : Fin L) : B₀ t = (fun i : Fin h₀ => r (finProdFinEquiv (t,i))) := rfl
      simpa only [List.map_ofFn,List.length_ofFn,Function.comp_def,hB] using E
