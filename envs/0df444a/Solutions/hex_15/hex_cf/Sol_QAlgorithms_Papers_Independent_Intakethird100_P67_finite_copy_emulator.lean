-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P67.finite_copy_emulator
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T04:07:44.998551+00:00
-- url     : https://prove2.me/submissions/612903c7-189b-45c3-8f1d-f4f177c1a204
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_10.hex_3d.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_controlled_swap_history_dilation
import Theorems.hex_09.hex_61.Thm_TraceNormSeminorm_traceNorm_add_le
import Theorems.hex_1a.hex_0c.Thm_TraceNormSeminorm_traceNorm_smul
import Theorems.hex_3b.hex_b7.Thm_TraceNormBasics_traceNorm_of_posSemidef
import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P67 Matrix
open TraceNormSeminorm TraceNormBasics
open scoped Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
omit [DecidableEq I] in
private lemma pure_sq (v : EuclideanSpace ℂ I) (hv : IsState v) :
    pureDensity v * pureDensity v = pureDensity v := by
  have h : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
    simp [show ‖v‖ = 1 from hv]
  change vecMulVec v.ofLp (star v.ofLp) * vecMulVec v.ofLp (star v.ofLp) = _
  rw [vecMulVec_mul_vecMulVec, h, one_smul]
  rfl

private lemma prob (a : K) (hk : 2 ≤ Fintype.card K) :
    (∀ k, 0 ≤ nonanchorProbability a k) ∧
    (∑ k, nonanchorProbability a k = 1) ∧
    (∀ k, k ≠ a → 0 < nonanchorProbability a k) := by
  have hn : 0 < Fintype.card K - 1 := by omega
  refine ⟨fun k => by unfold nonanchorProbability; split <;> positivity, ?_, ?_⟩
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    simp only [nonanchorProbability, if_true, add_zero]
    rw [Finset.sum_congr rfl (g := fun _ => ((↑(Fintype.card K - 1) : ℝ)⁻¹))
      (fun i hi => if_neg (Finset.mem_erase.mp hi).1), Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, mul_inv_cancel₀ (by positivity)]
  intro k h
  rw [nonanchorProbability, if_neg h]
  positivity

omit [DecidableEq I] in
private lemma partialR {J : Type*} [Fintype J] (M : Matrix (I × J) (I × J) ℂ)
    (h : M.PosSemidef) :
    (traceRight M).PosSemidef ∧ (traceRight M).trace = M.trace := by
  have e : traceRight M = ∑ j : J, M.submatrix (fun i => (i,j)) (fun i => (i,j)) := by
    ext a b
    simp [traceRight,Matrix.sum_apply]
  constructor
  · rw [e]
    exact posSemidef_sum _ (fun j _ => h.submatrix _)
  simp [traceRight,Matrix.trace,Fintype.sum_prod_type]
private lemma conj_trace (V X : Matrix I I ℂ) (hv : V ∈ unitary _) :
    (densityConjugation V X).trace = X.trace := by
  rw [densityConjugation,trace_mul_cycle, show Vᴴ * V = 1 from hv.1,one_mul]

omit [DecidableEq K] in
private lemma weights (p : K → ℝ) (hp : ∑ k, p k = 1) (T : ℕ) :
    ∑ h : Fin T → K, historyWeight p h = 1 := by
  unfold historyWeight
  rw [← Fintype.prod_sum (fun (_ : Fin T) k => p k)]
  simp [hp]


-- Each reference outcome contributes a positive summand to the partial trace.
omit [DecidableEq I] in
private lemma retained (X : Matrix I I ℂ) (hx : X.PosSemidef)
    (J : Matrix (I × K) I ℂ) (e : K) :
    let B := J.submatrix (fun x => (x,e)) id
    (traceRight (J * X * Jᴴ) - B * X * Bᴴ).PosSemidef := by
  intro B
  let M := J * X * Jᴴ
  let f := fun k : K => M.submatrix (fun x => (x,k)) (fun x => (x,k))
  have h : traceRight M = ∑ k, f k := by
    ext i j
    simp [f,traceRight, Matrix.sum_apply]
  have hb : B * X * Bᴴ = f e := by
    ext i j
    simp [B,f,M,Matrix.mul_apply]
  rw [hb,h,← Finset.sum_erase_add _ _ (Finset.mem_univ e),add_sub_cancel_right]
  exact posSemidef_sum _ (fun i _ => (hx.mul_mul_conjTranspose_same J).submatrix _)

private lemma projection_mass (X Q : Matrix I I ℂ) (hx : IsDensityMatrix X)
    (hh : Qᴴ = Q) (hq : Q*Q = Q) :
    (Q * X * Q).trace.re ≤ 1 := by
  have ht := (hx.1.mul_mul_conjTranspose_same (1-Q)).trace_nonneg
  rw [trace_mul_cycle,conjTranspose_sub,conjTranspose_one,hh,
    sub_mul,one_mul,mul_sub,mul_one,hq,sub_self,sub_zero,sub_mul,one_mul,
    trace_sub,hx.2] at ht
  rw [trace_mul_cycle,hq]
  exact sub_nonneg.mp (show 0 ≤ (1:ℝ) - (Q*X).trace.re from (RCLike.nonneg_iff.mp ht).1)

-- A positive correction bounds the loss without a sign assumption on cos θ.
private lemma defect (X Q : Matrix I I ℂ) (hx : X.PosSemidef) (hh : Qᴴ = Q)
    (δ : ℝ) (hd : 0 ≤ δ) :
    let D := 1 - (δ : ℂ) • Q
    (D * X * Dᴴ + δ • (X + Q * X * Q) - X).PosSemidef := by
  intro D
  have h1 := (hx.mul_mul_conjTranspose_same (1-Q)).smul hd
  have h2 := (hx.mul_mul_conjTranspose_same Q).smul (sq_nonneg δ)
  rw [conjTranspose_sub,conjTranspose_one,hh] at h1
  rw [hh] at h2
  convert h1.add h2 using 1
  unfold D
  simp only [Complex.coe_smul,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,
    star_trivial,hh,sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
    smul_sub,smul_add,smul_smul]
  module

-- B bounds Y-X from above. Its trace increases by at most twice the amplitude defect.
private lemma propagate (X Y B V Q : Matrix I I ℂ) (J : Matrix (I × K) I ℂ)
    (e : K) (δ : ℝ) (hd : 0 ≤ δ)
    (hx : IsDensityMatrix X) (hy : IsDensityMatrix Y) (hb : B.PosSemidef)
    (hgap : (X+B-Y).PosSemidef) (hv : V ∈ unitary _) (hh : Qᴴ = Q) (hq : Q * Q = Q)
    (hj : Jᴴ * J = 1)
    (he : J.submatrix (fun x => (x,e)) id = V * (1 - (δ : ℂ) • Q)) :
    let X' := traceRight (J * X * Jᴴ)
    let Y' := densityConjugation V Y
    IsDensityMatrix X' ∧ IsDensityMatrix Y' ∧ ∃ B' : Matrix I I ℂ,
      B'.PosSemidef ∧ (X'+B'-Y').PosSemidef ∧ B'.trace.re ≤ B.trace.re + 2*δ := by
  intro X' Y'
  have h := partialR _ (hx.1.mul_mul_conjTranspose_same J)
  have ht : X'.trace = 1 := by rw [h.2,trace_mul_cycle,hj,one_mul,hx.2]
  let C := δ • (X + Q * X * Q)
  have hc : C.PosSemidef := by
    have hp := hx.1.mul_mul_conjTranspose_same Q
    rw [hh] at hp
    exact (hx.1.add hp).smul hd
  refine ⟨⟨h.1,ht⟩, ⟨hy.1.mul_mul_conjTranspose_same V,(conj_trace V Y hv).trans hy.2⟩,
    densityConjugation V (B+C), (hb.add hc).mul_mul_conjTranspose_same V, ?_, ?_⟩
  · have hr := retained X hx.1 J e
    dsimp only at hr
    rw [he] at hr
    let D := 1 - (δ : ℂ) • Q
    have heq : V * D * X * (V * D)ᴴ = V * (D * X * Dᴴ) * Vᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [heq] at hr
    have haux : (D * X * Dᴴ + C - X).PosSemidef := defect X Q hx.1 hh δ hd
    have hm := hr.add ((haux.add hgap).mul_mul_conjTranspose_same V)
    convert hm using 1
    unfold X' Y' densityConjugation
    simp only [mul_add,add_mul,mul_sub,sub_mul]
    abel
  · rw [conj_trace _ _ hv,trace_add,Complex.add_re]
    apply add_le_add_right
    unfold C
    rw [trace_smul,trace_add,hx.2,← Complex.coe_smul, smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.one_re,zero_mul,sub_zero]
    nlinarith [projection_mass X Q hx hh hq]

private lemma accumulate (L : ℕ) (δ : ℝ) (hd : 0 ≤ δ) (e : K)
    (V Q : ℕ → Matrix I I ℂ) (J : ℕ → Matrix (I × K) I ℂ)
    (X Y : ℕ → Matrix I I ℂ) (hx : IsDensityMatrix (X 0)) (hy : Y 0 = X 0)
    (hg : ∀ i < L, V i ∈ unitary _ ∧ (Q i)ᴴ = Q i ∧ Q i * Q i = Q i ∧
      (J i)ᴴ * J i = 1 ∧ (J i).submatrix (fun x => (x,e)) id = V i * (1 - (δ : ℂ) • Q i))
    (hs : ∀ i < L, X (i+1) = traceRight (J i * X i * (J i)ᴴ) ∧
      Y (i+1) = densityConjugation (V i) (Y i)) :
    IsDensityMatrix (X L) ∧ IsDensityMatrix (Y L) ∧ ∃ B : Matrix I I ℂ,
      B.PosSemidef ∧ (X L + B - Y L).PosSemidef ∧ B.trace.re ≤ L * (2*δ) := by
  induction L with
  | zero => exact ⟨hx,hy.symm ▸ hx,0,PosSemidef.zero,by simp [hy,PosSemidef.zero],by simp⟩
  | succ i ih =>
    obtain ⟨h1,h2,B,h3,h4,h5⟩ := ih (fun j hj => hg j (by omega)) (fun j hj => hs j (by omega))
    obtain ⟨hv,hh,hq,hj,he⟩ := hg i (by omega)
    obtain ⟨hx',hy'⟩ := hs i (by omega)
    rw [hx',hy']
    obtain ⟨h6,h7,B',h8,h9,h10⟩ := propagate _ _ _ _ _ _ e δ hd h1 h2 h3 h4 hv hh hq hj he
    exact ⟨h6,h7,B',h8,h9,by push_cast; linarith⟩

-- Tracing out the workspace preserves the positive decomposition and its masses.
omit [DecidableEq K] in
private lemma marginal (X Y B : Matrix (I × K) (I × K) ℂ)
    (hx : IsDensityMatrix X) (hy : IsDensityMatrix Y) (hb : B.PosSemidef)
    (hc : (X+B-Y).PosSemidef) :
    traceDistance (traceRight X) (traceRight Y) ≤ B.trace.re := by
  let C := X+B-Y
  have ht : C.trace = B.trace := by
    unfold C
    rw [trace_sub,trace_add,hx.2,hy.2,add_sub_cancel_left]
  have he : traceRight X - traceRight Y = traceRight C + (-1:ℂ) • traceRight B := by
    ext i j
    simp [C,traceRight,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  rw [traceDistance,he]
  have h := traceNorm_add_le (traceRight C) ((-1:ℂ) • traceRight B)
  rw [traceNorm_smul,norm_neg,norm_one,one_mul,traceNorm_of_posSemidef (partialR _ hc).1,
    traceNorm_of_posSemidef (partialR _ hb).1,(partialR _ hc).2,(partialR _ hb).2,ht] at h
  linarith

private lemma trace_mix (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (X Y : K → Matrix I I ℂ) (c : ℝ) (hc : ∀ k, traceDistance (X k) (Y k) ≤ c)
    (Z : Matrix I I ℂ) :
    traceDistance (∑ k, (p k : ℂ) • X k) Z ≤ traceDistance (∑ k, (p k : ℂ) • Y k) Z + c := by
  have hsum (s : Finset K) :
      traceNorm (∑ k ∈ s, (p k : ℂ) • (X k - Y k)) ≤ (∑ k ∈ s, p k) * (2*c) := by
    induction s using Finset.induction_on with
    | empty => simp [traceNorm]
    | @insert k s h ih =>
      rw [Finset.sum_insert h,Finset.sum_insert h,add_mul]
      refine (traceNorm_add_le _ _).trans (add_le_add ?_ ih)
      rw [traceNorm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp k)]
      apply mul_le_mul_of_nonneg_left _ (hp k)
      have h0 := hc k
      unfold traceDistance at h0
      linarith
  have h := hsum Finset.univ
  rw [hs,one_mul] at h
  let A := ∑ k, (p k : ℂ) • X k
  let B := ∑ k, (p k : ℂ) • Y k
  let D := ∑ k, (p k : ℂ) • (X k - Y k)
  have he : A - Z = D + (B - Z) := by
    unfold A B D
    simp only [smul_sub,Finset.sum_sub_distrib]
    abel
  change (2:ℝ)⁻¹ * traceNorm (A-Z) ≤ (2:ℝ)⁻¹ * traceNorm (B-Z) + c
  rw [he]
  change traceNorm D ≤ _ at h
  linarith [traceNorm_add_le D (B-Z)]

private lemma cost_error (T m : ℕ) (hm : 1 ≤ m) (A : ℝ) (ha : Real.pi^2 ≤ A) :
    (((4*T+1)*m : ℕ) : ℝ) * (2*(1 - Real.cos (Real.pi / m))) ≤ A * (4*T+1) / m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h : 2*(1 - Real.cos (Real.pi / m)) ≤ (Real.pi / m)^2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi / m)]
  push_cast
  calc
    _ ≤ (4*(T:ℝ)+1) * m * (Real.pi / m)^2 := by gcongr
    _ = Real.pi^2 * (4*T+1) / m := by field_simp
    _ ≤ _ := by gcongr

-- A measurement on a discarded subsystem can be omitted when its outcome is unused.
omit [DecidableEq I] in
private lemma cycleL (P : Matrix I I ℂ) (X : Matrix (I × K) (I × K) ℂ) :
    traceLeft (X * (P ⊗ₖ (1 : Matrix K K ℂ))) =
    traceLeft ((P ⊗ₖ (1 : Matrix K K ℂ)) * X) := by
  ext i j
  simp [traceLeft,Matrix.mul_apply,kroneckerMap_apply,Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma discard (v : EuclideanSpace ℂ I) (hv : IsState v)
    (X : Matrix (I × K) (I × K) ℂ) :
    let A := pureDensity v
    let f := fun P : Matrix I I ℂ => traceLeft (densityConjugation (P ⊗ₖ (1 : Matrix K K ℂ)) X)
    f A + f (1-A) = traceLeft X := by
  intro A f
  have he (P : Matrix I I ℂ) (hh : Pᴴ = P) (hi : P*P = P) :
      f P = traceLeft ((P ⊗ₖ (1 : Matrix K K ℂ)) * X) := by
    unfold f densityConjugation
    rw [conjTranspose_kronecker,conjTranspose_one,hh,cycleL,← Matrix.mul_assoc,
      ← mul_kronecker_mul,hi,one_mul]
  have hh : Aᴴ = A := (pureDensity_posSemidef v).isHermitian
  have hi : A*A = A := pure_sq _ hv
  have hadd (M N : Matrix (I × K) (I × K) ℂ) :
      traceLeft M + traceLeft N = traceLeft (M+N) := by
    ext i j
    simp [traceLeft,Finset.sum_add_distrib]
  rw [he A hh hi,he (1-A) (by rw [conjTranspose_sub,conjTranspose_one,hh])
    (by rw [sub_mul,one_mul,mul_sub,mul_one,hi,sub_self,sub_zero]),hadd,← add_mul,
    ← add_kronecker,add_sub_cancel,one_kronecker_one,one_mul]

private def idealPath {T : ℕ} (phi : K → EuclideanSpace ℂ I) (a : K) (u : Matrix I I ℂ)
    (rho : Matrix I I ℂ) (h : Fin T → K) :=
  let W := erasureGate phi a
  traceRight (densityConjugation (historyUnitary (transportedGate u W) h)ᴴ
    (pureDensity (act u (phi a)) ⊗ₖ traceLeft (densityConjugation (historyUnitary W h)
      (rho ⊗ₖ pureDensity (minusRegister T)))))

private lemma average_ideal (phi : K → EuclideanSpace ℂ I) (a : K) (hv : IsState (phi a))
    (u rho : Matrix I I ℂ) (T : ℕ) :
    emulate phi a u T rho = ∑ h : Fin T → K,
      (historyWeight (nonanchorProbability a) h : ℂ) • idealPath phi a u rho h := by
  let W := erasureGate phi a
  let V := transportedGate u W
  let Y := fun (h : Fin T → K) b => jointBranchHistory W V (phi a) (act u (phi a)) h b rho
  let p := fun h : Fin T → K => (historyWeight (nonanchorProbability a) h : ℂ)
  have h1 (h : Fin T → K) : traceRight (Y h false + Y h true) = idealPath phi a u rho h := by
    let A := pureDensity (phi a)
    let X := densityConjugation (historyUnitary W h) (rho ⊗ₖ pureDensity (minusRegister T))
    let f := fun P : Matrix I I ℂ => traceLeft (densityConjugation
      (P ⊗ₖ (1 : Matrix (Qubits T) (Qubits T) ℂ)) X)
    let g := fun Z : Matrix (Qubits T) (Qubits T) ℂ => densityConjugation
      (historyUnitary V h)ᴴ (pureDensity (act u (phi a)) ⊗ₖ Z)
    have hd : f A + f (1-A) = traceLeft X := discard _ hv X
    change traceRight (g (f A) + g (f (1-A))) = traceRight (g (traceLeft X))
    rw [← hd]
    unfold g densityConjugation
    rw [kronecker_add,mul_add,add_mul]
  change traceRight ((∑ h, p h • Y h false) + (∑ h, p h • Y h true)) = ∑ h, p h • _
  rw [← Finset.sum_add_distrib]
  simp_rw [← smul_add,← h1]
  ext i j
  simp only [traceRight,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,Finset.smul_sum]
  exact Finset.sum_comm
theorem solution :
    ∃ (A : ℝ) (F : EmulatorFamily), 0 < A ∧
    ∀ (n k : ℕ), 2 ≤ k → ∀ (a : Fin k) (T m : ℕ), 1 ≤ m →
      let calls : ℝ := 4 * T + 1
      let cost := A * calls * m
      (∀ h : Fin T → Fin k, ((F n k a T m h).copies : ℝ) ≤ cost ∧
        ((F n k a T m h).gates.length : ℝ) ≤ cost * n) ∧
      (∀ (phi : Fin k → EuclideanSpace ℂ (Qubits n)), (∀ j, IsState (phi j)) →
      ∀ (U : Matrix.unitaryGroup (Qubits n) ℂ) (rho : Matrix (Qubits n) (Qubits n) ℂ),
        IsDensityMatrix rho → InSampleSupport (pureSamples phi) rho →
        traceDistance
          (∑ h : Fin T → Fin k, (historyWeight (nonanchorProbability a) h : ℂ) •
            (F n k a T m h).output (inputOutputRecords phi (U : Matrix (Qubits n) (Qubits n) ℂ)) rho)
          (densityConjugation (U : Matrix (Qubits n) (Qubits n) ℂ) rho)
          ≤ traceDistance (emulate phi a (U : Matrix (Qubits n) (Qubits n) ℂ) T rho)
              (densityConjugation (U : Matrix (Qubits n) (Qubits n) ℂ) rho) +
            A * calls / m) := by
  obtain ⟨B,F,hb,hf⟩ := controlled_swap_history_dilation
  let A := max B (Real.pi ^ 2)
  refine ⟨A,F,lt_of_lt_of_le hb (le_max_left _ _),?_⟩
  intro n k hk a T m hm calls cost
  have hcost : B * (4 * (T:ℝ)+1) * m ≤ cost := by
    unfold cost calls
    have hba : B ≤ A := le_max_left _ _
    gcongr
  constructor
  · intro h
    obtain ⟨h1,h2,_⟩ := hf n k hk a T m hm h
    exact ⟨h1.trans hcost,h2.trans (mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg n))⟩
  intro phi hv U rho hr _
  let u := (U : Matrix (Qubits n) (Qubits n) ℂ)
  let p := nonanchorProbability a
  have hp := prob a (show 2 ≤ Fintype.card (Fin k) by simpa using hk)
  let w := fun h : Fin T → Fin k => historyWeight p h
  let actual := fun h : Fin T → Fin k => (F n k a T m h).output (inputOutputRecords phi u) rho
  have hw (h : Fin T → Fin k) : 0 ≤ w h := Finset.prod_nonneg fun i _ => hp.1 (h i)
  rw [average_ideal phi a (hv a)]
  refine trace_mix w hw (weights p hp.2.1 T) actual (idealPath phi a u rho) _ ?_ _
  intro h
  obtain ⟨_,_,hs⟩ := hf n k hk a T m hm h
  obtain ⟨r,σ,V,Q,J,hσ,hg,he⟩ := hs phi hv U
  obtain ⟨X,Y,hx,hy,hstep,hact,hideal⟩ := he rho hr
  have hx0 : IsDensityMatrix (X 0) := by
    rw [hx]
    exact ⟨hr.1.kronecker hσ.1,by rw [trace_kronecker,hr.2,hσ.2,one_mul]⟩
  let δ := 1 - Real.cos (Real.pi / m)
  have hd : 0 ≤ δ := sub_nonneg.mpr (Real.cos_le_one _)
  obtain ⟨hX,hY,C,hC,hh,hsize⟩ := accumulate ((4*T+1)*m) δ hd (fun _ => false)
    V Q J X Y hx0 hy hg hstep
  change traceRight _ = actual h at hact
  change traceRight _ = idealPath phi a u rho h at hideal
  rw [← hact,← hideal]
  exact (marginal _ _ C hX hY hC hh).trans
    (hsize.trans (cost_error T m hm A (le_max_right _ _)))
