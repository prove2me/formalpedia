-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_degree_phase_blocks
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T21:35:00.068241+00:00
-- url     : https://prove2.me/submissions/cf9f2bda-d71e-4708-981a-39a7f4ef9250

import Mathlib
import Definitions.hex_f4.hex_89.Def_Section5Verified_Section5OscillatorFactors
import Theorems.hex_b6.hex_5a.Thm_section5_elementary_qft
import Theorems.hex_2e.hex_80.Thm_QuantumLTF_Membership_Supplement_qht_controlled_eigenphase
import Theorems.hex_8d.hex_fc.Thm_QuantumLTF_Membership_Supplement_qht_controlled_clock_layout
import Theorems.hex_84.hex_1d.Thm_QuantumLTF_Membership_Supplement_qht_clock_register_embedding
import Theorems.hex_3a.hex_ef.Thm_QuantumLTF_Membership_Supplement_qht_sample_clock_swap
import Theorems.hex_4b.hex_81.Thm_QuantumLTF_Membership_Supplement_qht_clock_inverse_fourier_column

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement QuantumLTF.Example Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 3000000

private def regs (q a : ℕ) : (Qubits q×Qubits q×Qubits a) ≃ Qubits (q+(q+a)) where
  toFun p := Fin.append p.1 (Fin.append p.2.1 p.2.2)
  invFun z := (z ∘ Fin.castAddEmb (q+a),
    (fun j => z (Fin.natAdd q (j.castAdd a))), fun j => z (Fin.natAdd q (Fin.natAdd q j)))
  left_inv p := by
    rcases p with ⟨x,u,w⟩
    ext j <;> simp [Fin.append_left,Fin.append_right]
  right_inv z := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact Fin.append_left _ _ _
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp [Fin.append_left,Fin.append_right]
      · simp only [Fin.append_right]

private noncomputable def state {q a : ℕ} (u v : EuclideanSpace ℂ (Qubits q)) :
    EuclideanSpace ℂ (Qubits (q+(q+a))) :=
  WithLp.toLp 2 fun z =>
    (if ∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false then
      u (z ∘ Fin.castAddEmb (q+a)) else 0) *
        v (fun j => z (Fin.natAdd q (j.castAdd a)))

private theorem state_append {q a : ℕ} (u v : EuclideanSpace ℂ (Qubits q))
    (x y : Qubits q) (w : Qubits a) :
    (state (a := a) u v) (Fin.append x (Fin.append y w)) =
      (if ∀ j, w j = false then u x else 0)*v y := by
  have ha : Fin.append x (Fin.append y w) ∘ Fin.castAddEmb (q+a) = x := by
    funext j
    exact Fin.append_left _ _ _
  unfold state
  change (if ∀ j : Fin a, Fin.append x (Fin.append y w) (Fin.natAdd q (Fin.natAdd q j)) = false then
    u (Fin.append x (Fin.append y w) ∘ Fin.castAddEmb (q+a)) else 0) *
    v (fun j => Fin.append x (Fin.append y w) (Fin.natAdd q (j.castAdd a))) = _
  rw [ha]
  simp only [Fin.append_right,Fin.append_left]

private theorem column (q : ℕ) (A : Matrix (Qubits q) (Qubits q) ℂ) (z : Qubits q) :
    act A (ket z) = WithLp.toLp 2 (fun y => A y z) := by
  classical
  ext p
  change (∑ x, A p x * (ket z : EuclideanSpace ℂ (Qubits q)) x) = A p z
  simp [ket,Pi.single_apply, mul_ite, Finset.sum_ite_eq', eq_comm]

private theorem act_swap {q a : ℕ} {S : Circuit gates12 (q+(q+a))}
    (hS : ∀ (x y : Qubits q) (w : Qubits a),
      act S.unitary (ket (Fin.append x (Fin.append y w))) =
        ket (Fin.append y (Fin.append x w)))
    (f : EuclideanSpace ℂ (Qubits (q+(q+a)))) (x y : Qubits q) (w : Qubits a) :
    act S.unitary f (Fin.append x (Fin.append y w)) = f (Fin.append y (Fin.append x w)) := by
  classical
  let e := regs q a
  let p := e (x,y,w)
  let r := e (y,x,w)
  change (∑ z, S.unitary p z*f z) = f r
  have hentry (s : Qubits (q+(q+a))) :
      S.unitary p s = if s = r then 1 else 0 := by
    obtain ⟨⟨x',y',w'⟩,rfl⟩ := e.surjective s
    have H := hS x' y' w'
    change act S.unitary (ket (e (x',y',w'))) = ket (e (y',x',w')) at H
    rw [column] at H
    have H := congrFun (congrArg (WithLp.ofLp (p := 2)) H) p
    have he : e (y',x',w') = p ↔ e (x',y',w') = r := by
      constructor
      · intro h
        have h' := e.injective h
        injection h' with h₁ h₂
        injection h₂ with h₃ h₄
        simp [r,h₁,h₃,h₄]
      · intro h
        have h' := e.injective h
        injection h' with h₁ h₂
        injection h₂ with h₃ h₄
        simp [p,h₁,h₃,h₄]
    change S.unitary p (e (x',y',w')) = (ket (e (y',x',w')) : EuclideanSpace ℂ _) p at H
    rw [H]
    rw [show (ket (e (y',x',w')) : EuclideanSpace ℂ _) p =
      (if p = e (y',x',w') then 1 else 0) by simp [ket,Pi.single_apply]]
    exact ite_congr (propext (eq_comm.trans he)) (fun _ => rfl) (fun _ => rfl)
  simp_rw [hentry]
  simp

private theorem erased_form {q a : ℕ} (u : EuclideanSpace ℂ (Qubits q)) :
    state (a := a) u (ket (fun _ : Fin q => false)) =
      (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
        if ∀ j : Fin (q+a), z (Fin.natAdd q j) = false then
          u (z ∘ Fin.castAddEmb (q+a)) else 0) := by
  ext z
  let e := regs q a
  obtain ⟨⟨x,y,w⟩,rfl⟩ := e.surjective z
  change state (a := a) u (ket (fun _ : Fin q => false)) (Fin.append x (Fin.append y w)) =
    (if ∀ j : Fin (q+a), Fin.append x (Fin.append y w) (Fin.natAdd q j) = false then
      u (Fin.append x (Fin.append y w) ∘ Fin.castAddEmb (q+a)) else 0)
  rw [state_append]
  have hx : Fin.append x (Fin.append y w) ∘ Fin.castAddEmb (q+a) = x := by
    funext j
    exact Fin.append_left _ _ _
  simp only [WithLp.ofLp_toLp,hx,Fin.append_right]
  have he : (∀ j : Fin (q+a), Fin.append y w j = false) ↔
      y = (fun _ => false) ∧ (∀ j, w j = false) := by
    constructor
    · intro h
      constructor
      · funext j
        simpa [Fin.append_left] using h (Fin.castAdd a j)
      · intro j
        simpa [Fin.append_right] using h (Fin.natAdd q j)
    · rintro ⟨rfl,h⟩ j
      refine Fin.addCases (fun i => by simp [Fin.append_left]) (fun i => ?_) j
      simpa only [Fin.append_right] using h i
  simp only [he]
  have H : (ket (fun _ : Fin q => false) : EuclideanSpace ℂ _) y =
      (if y = (fun _ : Fin q => false) then 1 else 0) := by
    classical
    simp [ket, Pi.single_apply]
  rw [H]
  by_cases hy : y = (fun _ : Fin q => false) <;>
    by_cases hw : ∀ j, w j = false <;> simp only [hy,hw,if_true,if_false,true_and,and_true,false_and,and_false,mul_one,mul_zero,zero_mul]

private theorem tagged_form {q a : ℕ} (u : EuclideanSpace ℂ (Qubits q)) (k : ℕ) :
    ∀ x y : Qubits q, ∀ w : Qubits a,
      state (a := a) u (ket (natToBits q k)) (Fin.append y (Fin.append x w)) =
        (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
          if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
            (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
          u (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
          (Fin.append x (Fin.append y w)) := by
  intro x y w
  rw [state_append]
  have hx : Fin.append x (Fin.append y w) ∘ Fin.castAddEmb (q+a) = x := by
    funext j
    exact Fin.append_left _ _ _
  simp only [WithLp.ofLp_toLp,hx,Fin.append_right,Fin.append_left]
  have H : (ket (natToBits q k) : EuclideanSpace ℂ _) x =
      (if x = natToBits q k then 1 else 0) := by
    classical
    simp [ket,Pi.single_apply]
  rw [H]
  by_cases hy : x = natToBits q k <;>
    by_cases hw : ∀ j, w j = false <;> simp only [hy,hw,if_true,if_false,true_and,and_true,false_and,and_false,mul_one,mul_zero,zero_mul]

private noncomputable def clockUniform (q : ℕ) : EuclideanSpace ℂ (Qubits q) :=
  WithLp.toLp 2 fun _ => 1/(Real.sqrt ((2:ℝ)^q):ℂ)

private noncomputable def exactClock (q k : ℕ) : EuclideanSpace ℂ (Qubits q) :=
  WithLp.toLp 2 fun y =>
    (∏ j : Fin q, section5_phase
      (if y j then -2*Real.pi*(k:ℝ)*(2:ℝ)^(q-1-j.val)/(2:ℝ)^q else 0)) /
      (Real.sqrt ((2:ℝ)^q):ℂ)

private theorem before_clock (q : ℕ) (D : Circuit gates12 q) (hD : D.unitary = qftQubits q) :
    act D.unitary (ket (fun _ : Fin q => false)) = clockUniform q := by
  rw [column,hD]
  ext y
  have hz : bitsToNat (fun _ : Fin q => false) = 0 := by simp [bitsToNat]
  change qftQubits q y (fun _ => false) = _
  unfold qftQubits clockUniform
  rw [Matrix.submatrix_apply,qftMatrix_apply,bitsEquivFin_apply,bitsEquivFin_apply,hz]
  simp

private theorem after_clock (q k : ℕ) (hk : k < 2^q)
    (D : Circuit gates12 q) (hD : D.unitary = qftQubits q) :
    act D.unitary (exactClock q k) = ket (natToBits q k) := by
  have he : exactClock q k = act (star D.unitary) (ket (natToBits q k)) := by
    rw [column,hD]
    ext y
    exact (qht_clock_inverse_fourier_column q k hk y).symm
  rw [he,← act_mul]
  have hU := Matrix.mem_unitaryGroup_iff.mp (circuit_unitary_mem_unitaryGroup D)
  rw [hU,act_one]

private theorem physical_clock_op {q a : ℕ} (C : Circuit gates12 (q+(q+a))) (D : Circuit gates12 q)
    (hC : ∀ (ψ : Qubits q → Qubits a → ℂ) (v : EuclideanSpace ℂ (Qubits q))
        (x u : Qubits q) (w : Qubits a),
        act C.unitary (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
          ψ (z ∘ Fin.castAddEmb (q+a)) (fun j => z (Fin.natAdd q (Fin.natAdd q j))) *
            v (fun j => z (Fin.natAdd q (j.castAdd a))))
          (Fin.append x (Fin.append u w)) =
        ψ x w * act D.unitary v u)
    (u v : EuclideanSpace ℂ (Qubits q)) :
    act C.unitary (state (a := a) u v) = state (a := a) u (act D.unitary v) := by
  ext z
  let e := regs q a
  obtain ⟨⟨x,y,w⟩,rfl⟩ := e.surjective z
  have H := hC (fun x w => if ∀ j, w j = false then u x else 0) v x y w
  change act C.unitary (state (a := a) u v) (Fin.append x (Fin.append y w)) =
    state (a := a) u (act D.unitary v) (Fin.append x (Fin.append y w))
  rw [state_append]
  exact H

theorem oscillator_exact_clock_endpoints (q a : ℕ) :
    ∃ (before after : Circuit gates12 (q+(q+a))),
      before.size ≤ q^2 ∧ after.size ≤ q^2+2*q ∧
      (∀ u : EuclideanSpace ℂ (Qubits q),
          act before.unitary (state (a := a) u (ket (fun _ : Fin q => false))) =
            state (a := a) u (clockUniform q)) ∧
      (∀ (k : ℕ), k < 2^q → ∀ u : EuclideanSpace ℂ (Qubits q),
          act after.unitary (state (a := a) u (exactClock q k)) =
            (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
                (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
              u (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)) := by
  obtain ⟨D,hDs,hDu⟩ := section5_elementary_qft q
  obtain ⟨C,hCs,hCu⟩ := qht_clock_register_embedding q a D
  obtain ⟨S,hSs,hSu⟩ := qht_sample_clock_swap q a
  refine ⟨C,C++S,hCs.trans_le hDs,?_ ,?_ ,?_⟩
  · simp only [Circuit.size,List.length_append] at *
    omega
  · intro u
    rw [physical_clock_op C D hCu, before_clock q D hDu]
  · intro k hk u
    rw [circuit_unitary_append C S,act_mul,physical_clock_op C D hCu,after_clock q k hk D hDu]
    ext z
    let e := regs q a
    obtain ⟨⟨x,y,w⟩,rfl⟩ := e.surjective z
    change act S.unitary (state (a := a) u (ket (natToBits q k))) (Fin.append x (Fin.append y w)) = _
    rw [act_swap hSu]
    exact tagged_form u k x y w

private noncomputable def clockTime (q : ℕ) (j : Fin q) : ℝ :=
  2*Real.pi*(2:ℝ)^(q-1-j.val)/(2:ℝ)^q

private noncomputable def clockFactor (q k : ℕ) (j : Fin q) (y : Qubits q) : ℂ :=
  if y j then section5_phase (-(k:ℝ)*clockTime q j) else 1

private noncomputable def partialClock (q k m : ℕ) : EuclideanSpace ℂ (Qubits q) :=
  WithLp.toLp 2 fun y =>
    (∏ j ∈ Finset.univ.filter (fun j : Fin q => j.val < m), clockFactor q k j y) /
      (Real.sqrt ((2:ℝ)^q):ℂ)

private theorem partial_zero (q k : ℕ) : partialClock q k 0 = clockUniform q := by
  ext y
  simp [partialClock,clockUniform]

private theorem partial_final (q k : ℕ) : partialClock q k q = exactClock q k := by
  ext y
  change (∏ j ∈ Finset.univ.filter (fun j : Fin q => j.val < q), clockFactor q k j y) /
      (Real.sqrt ((2:ℝ)^q):ℂ) = _
  rw [Finset.filter_true_of_mem]
  · unfold exactClock
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    unfold clockFactor clockTime
    cases h : y j
    · simp [h,section5_phase]
    · simp [h]
      congr 1
      ring
  · intro j _
    exact j.isLt

private theorem partial_update (q k : ℕ) (j : Fin q) (y : Qubits q) :
    partialClock q k (j.val+1) y = partialClock q k j.val y * clockFactor q k j y := by
  have H : Finset.univ.filter (fun i : Fin q => i.val < j.val+1) =
      insert j (Finset.univ.filter (fun i : Fin q => i.val < j.val)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · intro h
      by_cases h' : i.val = j.val
      · exact Or.inl (Fin.ext h')
      · exact Or.inr (by omega)
    · rintro (rfl | h)
      · omega
      · omega
  unfold partialClock
  change (∏ i ∈ Finset.univ.filter (fun i : Fin q => i.val < j.val+1), clockFactor q k i y) / _ =
    ((∏ i ∈ Finset.univ.filter (fun i : Fin q => i.val < j.val), clockFactor q k i y) / _) * _
  rw [H,Finset.prod_insert (by simp)]
  ring

private theorem partial_norm (q k m : ℕ) : ‖partialClock q k m‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.norm_sq_eq]
  have hM : 0 < (2:ℝ)^q := by positivity
  have hn (y : Qubits q) : ‖partialClock q k m y‖^2 = (1:ℝ)/(2:ℝ)^q := by
    unfold partialClock
    change ‖(∏ j ∈ Finset.univ.filter (fun i : Fin q => i.val < m), clockFactor q k j y) /
      (Real.sqrt ((2:ℝ)^q):ℂ)‖^2 = _
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),norm_prod,
      div_pow,Real.sq_sqrt hM.le]
    have hterm (j : Fin q) : ‖clockFactor q k j y‖ = 1 := by
      unfold clockFactor
      split_ifs <;> simp [section5_phase,Complex.norm_exp,Complex.mul_re]
    simp [hterm]
  simp_rw [hn]
  simp [Fintype.card_fun, hM.ne']

private theorem clock_time_range (q : ℕ) (j : Fin q) :
    0 ≤ clockTime q j ∧ clockTime q j ≤ Real.pi := by
  constructor
  · unfold clockTime; positivity
  · unfold clockTime
    apply (div_le_iff₀ (by positivity)).2
    have H : (2:ℝ)^(q-1-j.val) * 2 ≤ (2:ℝ)^q := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by have := j.isLt; omega)
    calc
      _ = Real.pi*((2:ℝ)^(q-1-j.val)*2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H Real.pi_pos.le

private theorem oscillator_clock_block_action {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (M : J → Matrix I I ℂ) (v : EuclideanSpace ℂ I) (c : J → ℂ) :
    act (Matrix.blockDiagonal M)
      (WithLp.toLp 2 fun p : I×J => c p.2*v p.1) =
      (WithLp.toLp 2 fun p : I×J => c p.2*act (M p.2) v p.1) := by
  ext p
  rcases p with ⟨i,j⟩
  change (∑ p : I×J, Matrix.blockDiagonal M (i,j) p * (c p.2*v p.1)) =
    c j*(∑ k : I, M j i k*v k)
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single j]
  · simp only [Matrix.blockDiagonal_apply_eq]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro j' _ hj
    simp [Matrix.blockDiagonal_apply,Ne.symm hj]
  · simp

private theorem oscillator_register_reindex_action {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (M : Matrix J J ℂ) (v : EuclideanSpace ℂ J) :
    act (M.submatrix e e) (WithLp.toLp 2 fun i : I => v (e i)) =
      (WithLp.toLp 2 fun i : I => act M v (e i)) := by
  ext z
  change (∑ i : I, M (e z) (e i)*v (e i)) = ∑ j : J, M (e z) j*v j
  exact Equiv.sum_comp e (fun j => M (e z) j*v j)

private theorem oscillator_clock_step_error {I J : Type*} [Fintype I] [Fintype J]
    (active : J → Bool) (u v : EuclideanSpace ℂ I) (clock : J → ℂ) (phase : ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hclock : (∑ j, ‖clock j‖^2) = 1)
    (huv : ‖v-phase • u‖ ≤ ε) :
    ‖(WithLp.toLp 2 (fun p : I×J =>
      clock p.2*((if active p.2 then v p.1 else u p.1) -
        (if active p.2 then phase*u p.1 else u p.1))) : EuclideanSpace ℂ (I×J))‖ ≤ ε := by
  apply (sq_le_sq₀ (norm_nonneg _) hε).1
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type_right]
  have hnorm : (∑ i : I, ‖v i-phase*u i‖^2) ≤ ε^2 := by
    have H := (sq_le_sq₀ (norm_nonneg _) hε).2 huv
    rw [EuclideanSpace.norm_sq_eq] at H
    exact H
  calc
    _ ≤ ∑ j : J, ‖clock j‖^2*ε^2 := by
      apply Finset.sum_le_sum
      intro j _
      cases h : active j
      · simp [h]
        positivity
      · simp only [h,if_true,norm_mul,mul_pow,← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul,hclock,one_mul]

private def appendSplit (q n : ℕ) : Qubits (q+n) ≃ Qubits q × Qubits n where
  toFun z := (z ∘ Fin.castAddEmb n, fun j => z (Fin.natAdd q j))
  invFun u := Fin.append u.1 u.2
  left_inv z := by
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  right_inv u := by
    apply Prod.ext
    · funext j
      exact Fin.append_left _ _ _
    · funext j
      exact Fin.append_right _ _ _

private noncomputable def tensorClock {q n : ℕ} (u : EuclideanSpace ℂ (Qubits q))
    (v : Qubits n → ℂ) : EuclideanSpace ℂ (Qubits (q+n)) :=
  WithLp.toLp 2 fun z => v (fun j => z (Fin.natAdd q j)) * u (z ∘ Fin.castAddEmb n)

theorem oscillator_physical_clock_step {q n : ℕ} (j : Fin n)
    (U : Matrix (Qubits q) (Qubits q) ℂ)
    (V : Matrix (Qubits (q+n)) (Qubits (q+n)) ℂ)
    (hV : ∀ (x y : Qubits q) (u v : Qubits n),
      V (Fin.append x u) (Fin.append y v) =
        if u = v then if u j then U x y else (1 : Matrix (Qubits q) (Qubits q) ℂ) x y
        else 0)
    (u : EuclideanSpace ℂ (Qubits q)) (v : Qubits n → ℂ) (phase : ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hv : (∑ z, ‖v z‖^2) = 1)
    (hstep : ‖act U u-phase • u‖ ≤ ε) :
    ‖act V (tensorClock u v) -
        tensorClock u (fun z => v z*(if z j then phase else 1))‖ ≤ ε := by
  classical
  let e := appendSplit q n
  let B (z : Qubits n) : Matrix (Qubits q) (Qubits q) ℂ := if z j then U else 1
  let M := Matrix.blockDiagonal B
  have hVB : V = M.submatrix e e := by
    as_aux_lemma =>
      ext x y
      obtain ⟨p,hp⟩ := e.symm.surjective x
      obtain ⟨s,hs⟩ := e.symm.surjective y
      rcases p with ⟨x₀,x₁⟩
      rcases s with ⟨y₀,y₁⟩
      subst x
      subst y
      change V (Fin.append x₀ x₁) (Fin.append y₀ y₁) = _
      rw [hV,Matrix.submatrix_apply,e.apply_symm_apply,e.apply_symm_apply]
      simp only [M,Matrix.blockDiagonal_apply]
      by_cases h : x₁=y₁
      · subst y₁
        cases b : x₁ j <;> simp [b,B]
      · simp [h,B]
  let W : EuclideanSpace ℂ (Qubits q×Qubits n) := WithLp.toLp 2 fun p => v p.2*u p.1
  have hact : act V (tensorClock u v) =
      WithLp.toLp 2 fun z => v (e z).2 * act (B (e z).2) u (e z).1 := by
    as_aux_lemma =>
      rw [hVB]
      change act (M.submatrix e e) (WithLp.toLp 2 fun z => W (e z)) = _
      rw [oscillator_register_reindex_action,oscillator_clock_block_action]
  let E : EuclideanSpace ℂ (Qubits q×Qubits n) :=
    WithLp.toLp 2 (fun p => v p.2*((if p.2 j then act U u p.1 else u p.1) -
      (if p.2 j then phase*u p.1 else u p.1)))
  have hE : ‖E‖ ≤ ε := by
    unfold E
    exact @oscillator_clock_step_error (Qubits q) (Qubits n) _ _
      (fun z : Qubits n => z j) u (act U u) v phase ε hε hv hstep
  have heq : act V (tensorClock u v)-tensorClock u (fun z => v z*(if z j then phase else 1)) =
      WithLp.toLp 2 (fun p => E (e p)) := by
    as_aux_lemma =>
      ext p
      rw [hact]
      change v (e p).2*act (B (e p).2) u (e p).1-
        (v (e p).2*(if (e p).2 j then phase else 1))*u (e p).1 = E (e p)
      by_cases h : (e p).2 j
      · simp [E,B,h]
        ring
      · simp [E,B,h,act_one]
  have hnorm :
      ‖(WithLp.toLp 2 (fun p : Qubits (q+n) => E (e p)) : EuclideanSpace ℂ (Qubits (q+n)))‖ = ‖E‖ := by
    as_aux_lemma =>
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e (fun p => ‖E p‖^2)
  calc
    _ = ‖(WithLp.toLp 2 (fun p : Qubits (q+n) => E (e p)) : EuclideanSpace ℂ (Qubits (q+n)))‖ :=
      congrArg norm heq
    _ = ‖E‖ := hnorm
    _ ≤ ε := hE

private theorem oscillator_exp_degree_budget (K b : ℝ) (hK : 0 < K) (hb : 0 < b) :
    ∃ Cg : ℝ, 1 ≤ Cg ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        K*Real.exp (-b*(2:ℝ)^q) ≤ δ/(2*Real.sqrt (D:ℝ)*(q+1)) := by
  let Cg : ℝ := max 1 (96*K/b^4)
  refine ⟨Cg,le_max_left _ _,?_⟩
  intro D q hD hDq δ hδ hδ' hgrid
  let M : ℝ := (2:ℝ)^q
  have hM : 0 < M := by dsimp [M]; positivity
  have hM₁ : 1 ≤ M := by dsimp [M]; exact one_le_pow₀ (by norm_num)
  have hCg : 1 ≤ Cg := le_max_left _ _
  have hD₁ : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hDp : 1 ≤ (D:ℝ)^(9/4:ℝ) := Real.one_le_rpow hD₁ (by norm_num)
  have hδbase : 1 ≤ 1/δ := (le_div_iff₀ hδ).2 (by linarith)
  have hδp : 1/δ ≤ (1/δ)^(13/4:ℝ) := by
    nth_rw 1 [← Real.rpow_one (1/δ)]
    exact Real.rpow_le_rpow_of_exponent_le hδbase (by norm_num)
  have hCgM : Cg ≤ M := by
    calc
      _ = Cg*1*1 := by ring
      _ ≤ Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) := by gcongr; exact hδbase.trans hδp
      _ ≤ _ := hgrid
  have hδM : 1/δ ≤ M := by
    calc
      _ = 1*1*(1/δ) := by ring
      _ ≤ Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) := by gcongr
      _ ≤ _ := hgrid
  have hqM : (q:ℝ)+1 ≤ M := by
    have H (p : ℕ) : p+1 ≤ 2^p := by
      induction p with
      | zero => norm_num
      | succ p ih =>
        rw [pow_succ]
        omega
    dsimp [M]
    exact_mod_cast H q
  have hDM : (D:ℝ) ≤ M := by dsimp [M]; exact_mod_cast hDq
  have hsqrt : Real.sqrt (D:ℝ) ≤ M := by
    apply (Real.sqrt_le_iff).2
    exact ⟨hM.le,hDM.trans (by nlinarith [mul_le_mul_of_nonneg_left hM₁ hM.le])⟩
  have h1δ : 1 ≤ δ*M := (div_le_iff₀ hδ).1 hδM |>.trans_eq (mul_comm M δ)
  have hDpos : 0 < (D:ℝ) := by positivity
  have hden : 0 < 2*Real.sqrt (D:ℝ)*((q:ℝ)+1) := by positivity
  have hscale : 1/(4*M^3) ≤ δ/(2*Real.sqrt (D:ℝ)*((q:ℝ)+1)) := by
    apply (div_le_div_iff₀ (by positivity) hden).2
    have he : 2*Real.sqrt (D:ℝ)*((q:ℝ)+1) ≤ 2*M*M := by gcongr
    have him := mul_le_mul_of_nonneg_right h1δ (show 0 ≤ M^2 by positivity)
    nlinarith
  have hseries := Real.pow_div_factorial_le_exp (b*M) (show 0 ≤ b*M by positivity) 4
  norm_num [Nat.factorial] at hseries
  have hrec : Real.exp (-b*M) ≤ 24/(b*M)^4 := by
    rw [neg_mul,Real.exp_neg]
    apply (le_div_iff₀ (by positivity)).2
    apply (mul_le_mul_iff_right₀ (Real.exp_pos (b*M))).1
    have H : (b*M)^4 ≤ 24*Real.exp (b*M) := by linarith
    calc
      _ = (b*M)^4 := by field_simp [Real.exp_ne_zero]
      _ ≤ _ := by simpa [mul_comm] using H
  have hGc : 96*K/b^4 ≤ M := (le_max_right _ _).trans hCgM
  have hG : 96*K ≤ M*b^4 := (div_le_iff₀ (by positivity)).1 hGc
  calc
    _ ≤ K*(24/(b*M)^4) := mul_le_mul_of_nonneg_left hrec hK.le
    _ ≤ 1/(4*M^3) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hh := mul_le_mul_of_nonneg_right hG (show 0 ≤ M^3 by positivity)
      nlinarith
    _ ≤ _ := hscale

private noncomputable def clockWithWork {q a : ℕ} (v : EuclideanSpace ℂ (Qubits q))
    (z : Qubits (q+a)) : ℂ :=
  if ∀ j : Fin a, z (Fin.natAdd q j) = false then v (z ∘ Fin.castAddEmb a) else 0

private theorem clockWithWork_append {q a : ℕ} (v : EuclideanSpace ℂ (Qubits q))
    (y : Qubits q) (w : Qubits a) :
    clockWithWork v (Fin.append y w) = if ∀ j, w j = false then v y else 0 := by
  have H : Fin.append y w ∘ Fin.castAddEmb a = y := by
    funext j
    exact Fin.append_left _ _ _
  simp only [clockWithWork, H, Fin.append_right]

private theorem work_tensor {q a : ℕ} (u v : EuclideanSpace ℂ (Qubits q)) :
    tensorClock u (clockWithWork (a := a) v) = state (a := a) u v := by
  ext z
  let e := regs q a
  obtain ⟨⟨x,y,w⟩,rfl⟩ := e.surjective z
  change clockWithWork v (fun j => Fin.append x (Fin.append y w) (Fin.natAdd q j)) *
    u (Fin.append x (Fin.append y w) ∘ Fin.castAddEmb (q+a)) =
      state (a := a) u v (Fin.append x (Fin.append y w))
  have H : Fin.append x (Fin.append y w) ∘ Fin.castAddEmb (q+a) = x := by
    funext j
    exact Fin.append_left _ _ _
  simp only [H,Fin.append_right,state_append,clockWithWork_append]
  split_ifs <;> ring

private theorem clockWithWork_norm {q a : ℕ} (v : EuclideanSpace ℂ (Qubits q))
    (h : ‖v‖ = 1) : (∑ z : Qubits (q+a), ‖clockWithWork v z‖^2) = 1 := by
  classical
  let e := (appendSplit q a).symm
  have H := Equiv.sum_comp e (fun z : Qubits (q+a) => ‖clockWithWork v z‖^2)
  change (∑ p : Qubits q × Qubits a, ‖clockWithWork v (Fin.append p.1 p.2)‖^2) = _ at H
  rw [← H,Fintype.sum_prod_type]
  have hw (w : Qubits a) : (∀ j, w j = false) ↔ w = fun _ => false := by
    exact ⟨fun h => funext h, fun h j => congrFun h j⟩
  simp_rw [clockWithWork_append, hw, apply_ite (fun x : ℂ => ‖x‖^2), norm_zero, zero_pow (by decide : 2 ≠ 0)]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [← EuclideanSpace.norm_sq_eq, h, one_pow]

private theorem clockWithWork_step {q a : ℕ} (k : ℕ) (j : Fin q) (z : Qubits (q+a)) :
    clockWithWork (partialClock q k (j.val+1)) z =
      clockWithWork (partialClock q k j.val) z *
        (if z (j.castAdd a) then section5_phase (-(k:ℝ)*clockTime q j) else 1) := by
  unfold clockWithWork
  by_cases h : ∀ i : Fin a, z (Fin.natAdd q i) = false
  · rw [if_pos h, if_pos h]
    exact partial_update q k j (z ∘ Fin.castAddEmb a)
  · simp only [h,if_false,zero_mul]

theorem solution :
    ∃ Cg Cs : ℝ, 0 < Cg ∧ 0 < Cs ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
          ∃ (before after : Circuit gates12 (q+(q+a)))
            (steps : List (Circuit gates12 (q+(q+a)))),
          ((before ++ steps.flatten ++ after).length : ℝ) ≤
            Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧ steps.length ≤ q ∧
          ∀ k : Fin D,
            let tagged := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
                (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
                discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
            let erased := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if ∀ j : Fin (q+a), z (Fin.natAdd q j) = false then
                discreteHermiteKet q k (z ∘ Fin.castAddEmb (q+a)) else 0)
            ∃ path : ℕ → EuclideanSpace ℂ (Qubits (q+(q+a))),
              act before.unitary erased = path 0 ∧
              act after.unitary (path steps.length) = tagged ∧
              ∀ (j : ℕ) (hj : j < steps.length),
                ‖act (steps[j]).unitary (path j) - path (j+1)‖ ≤
                  δ / (2 * Real.sqrt D * (q+1)) := by
  classical
  obtain ⟨B,c,hB,hc,hEigen⟩ := qht_controlled_eigenphase
  obtain ⟨Cg,hCg,hbudget⟩ := oscillator_exp_degree_budget B c hB hc
  let Cs : ℝ := 79 / (Real.log 2)^4
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Cg,Cs,by linarith,by dsimp [Cs]; positivity,?_⟩
  intro D q hD hDq δ hδ hδ' _ hgrid
  have hq : 0 < q := by
    by_contra! h
    have H : q = 0 := by omega
    subst q
    norm_num at hDq
    omega
  have hsmall (k : Fin D) : (k.val:ℝ) ≤ ((2:ℝ)^q)^(4/9:ℝ) := by
    have hδbase : 1 ≤ 1/δ := (le_div_iff₀ hδ).2 (by linarith)
    have hδp : 1 ≤ (1/δ)^(13/4:ℝ) := Real.one_le_rpow hδbase (by norm_num)
    have hdp : (D:ℝ)^(9/4:ℝ) ≤ (2:ℝ)^q := calc
      _ = 1*(D:ℝ)^(9/4:ℝ)*1 := by ring
      _ ≤ Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) := by gcongr
      _ ≤ _ := hgrid
    have hr := Real.rpow_le_rpow (by positivity) hdp (show (0:ℝ) ≤ 4/9 by norm_num)
    rw [← Real.rpow_mul (by positivity : 0 ≤ (D:ℝ))] at hr
    norm_num at hr
    exact (by exact_mod_cast k.isLt.le : (k.val:ℝ) ≤ D).trans hr
  have H (j : Fin q) := hEigen q hq (clockTime q j) (clock_time_range q j).1 (clock_time_range q j).2
  choose V C hCsz hC hPhase using H
  refine ⟨0,fun a _ => ?_⟩
  have L (j : Fin q) :=
    qht_controlled_clock_layout q (q+a) (j.castAdd a) (C j) (V j) (by
      intro x y b b'
      rw [hC,Fin.snoc_last,Fin.snoc_last]
      have hx : Fin.init (Fin.snoc (α := fun _ => Bool) x b) = x := Fin.init_snoc _ _
      have hy : Fin.init (Fin.snoc (α := fun _ => Bool) y b') = y := Fin.init_snoc _ _
      rw [hx,hy])
  choose G hG hLayout using L
  obtain ⟨before,after,hBefore,hAfter,hStart,hEnd⟩ := oscillator_exact_clock_endpoints q a
  let steps := List.ofFn G
  have hLen : steps.length = q := List.length_ofFn
  have hFlat : steps.flatten.length ≤ q*(38*q^2+22*q+15) := by
    rw [List.length_flatten]
    change ((List.ofFn G).map List.length).sum ≤ _
    rw [List.map_ofFn, List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin q, (38*q^2+22*q+15) := by
        apply Finset.sum_le_sum
        intro j _
        exact (hG j).le.trans (hCsz j)
      _ = _ := by simp
  refine ⟨before,after,steps,?_,hLen.le,?_⟩
  · have hSz : (before ++ steps.flatten ++ after).length ≤ 79*q^3 := by
      simp only [List.length_append]
      change before.size + steps.flatten.length + after.size ≤ _
      have h := show 1 ≤ q by omega
      nlinarith [Nat.mul_le_mul_right q h,Nat.mul_le_mul_right (q^2) h]
    apply (show (((before ++ steps.flatten ++ after).length : ℕ):ℝ) ≤ 79*(q:ℝ)^3 by exact_mod_cast hSz).trans
    have hLog : Real.log 2 ≤ Real.log (1/δ) :=
      Real.log_le_log (by norm_num) ((le_div_iff₀ hδ).2 (by linarith))
    rw [Real.log_pow]
    calc
      _ = Cs*((q:ℝ)*Real.log 2)^3*Real.log 2 := by dsimp [Cs]; field_simp [hlog2.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLog (by dsimp [Cs]; positivity)
  · intro k
    dsimp only
    let ψ := discreteHermiteKet q k
    refine ⟨fun j => state (a := a) ψ (partialClock q k j),?_,?_,?_⟩
    · change _ = state (a := a) ψ (partialClock q k 0)
      rw [partial_zero,← erased_form ψ]
      exact hStart ψ
    · change act after.unitary (state (a := a) ψ (partialClock q k steps.length)) = _
      rw [hLen,partial_final]
      exact hEnd k (k.isLt.trans_le hDq) ψ
    · intro j hj
      let i : Fin q := ⟨j,hLen ▸ hj⟩
      have hget : steps[j] = G i := List.getElem_ofFn hj
      change ‖act (steps[j]).unitary (state (a := a) ψ (partialClock q k j)) -
        state (a := a) ψ (partialClock q k (j+1))‖ ≤ _
      rw [hget,← work_tensor,← work_tensor]
      have hφ : clockWithWork (a := a) (partialClock q k (j+1)) =
          fun z => clockWithWork (partialClock q k j) z *
            (if z (i.castAdd a) then section5_phase (-(k.val:ℝ)*clockTime q i) else 1) :=
        funext (clockWithWork_step k i)
      rw [hφ]
      exact (oscillator_physical_clock_step (i.castAdd a) (V i) (G i).unitary (hLayout i)
        ψ (clockWithWork (partialClock q k j)) _ (by positivity)
        (clockWithWork_norm _ (partial_norm q k j)) (hPhase i k (hsmall k))).trans
        (hbudget D q hD hDq δ hδ hδ' hgrid)
