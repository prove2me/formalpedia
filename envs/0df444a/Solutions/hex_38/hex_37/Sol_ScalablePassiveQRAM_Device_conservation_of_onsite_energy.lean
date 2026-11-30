-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.conservation_of_onsite_energy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:48:16.637134+00:00
-- url     : https://prove2.me/submissions/d1df1ff5-f051-4378-9964-e6a08d4b579e

import Theorems.hex_55.hex_2c.Thm_ScalablePassiveQRAM_Device_valid_states
import Theorems.hex_87.hex_d3.Thm_ScalablePassiveQRAM_Device_passive_hamiltonian_qram
import Theorems.hex_e4.hex_91.Thm_ScalablePassiveQRAM_Device_matrix_exp_toolkit

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device

/-- Real pinning energy of a basis configuration. -/
def mcER (n : ℕ) (Δ : ℝ) (u : Basis n) : ℝ := ∑ q, Δ * pinningWeight q * (if u q then 1 else 0)

def mcShifts {a : Type} [Fintype a] (D T : Matrix a a ℂ) (δ : ℂ) : Prop := D * T = T * D + δ • T

theorem mcShifts_mul {a : Type} [Fintype a] {D A B : Matrix a a ℂ} {δ₁ δ₂ : ℂ}
    (hA : mcShifts D A δ₁) (hB : mcShifts D B δ₂) : mcShifts D (A * B) (δ₁ + δ₂) := by
  unfold mcShifts at *
  rw [← Matrix.mul_assoc, hA, Matrix.add_mul, Matrix.mul_assoc, hB, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, add_smul]
  abel

theorem mcShifts_one {a : Type} [Fintype a] [DecidableEq a] (D : Matrix a a ℂ) :
    mcShifts D 1 0 := by
  unfold mcShifts; simp

theorem mcShifts_add {a : Type} [Fintype a] {D A B : Matrix a a ℂ} {δ : ℂ}
    (hA : mcShifts D A δ) (hB : mcShifts D B δ) : mcShifts D (A + B) δ := by
  unfold mcShifts at *
  rw [Matrix.mul_add, hA, hB, Matrix.add_mul, smul_add]; abel

theorem mcShifts_diag {a : Type} [Fintype a] [DecidableEq a] (E : a → ℂ) (T : Matrix a a ℂ)
    (δ : ℂ) (h : ∀ u v, T u v ≠ 0 → E u = E v + δ) : mcShifts (Matrix.diagonal E) T δ := by
  unfold mcShifts
  ext u v
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  by_cases hT : T u v = 0
  · simp [hT]
  · rw [h u v hT]; ring

theorem mcNumber_eq {n : ℕ} [DecidableEq (Basis n)] (q : Qubit n) :
    number q = Matrix.diagonal (fun u : Basis n => if u q then (1:ℂ) else 0) := by
  ext u v
  simp only [number, onQubit, outer, ket, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv; cases u q <;> simp
  · rw [if_neg huv]
    split_ifs with h1 h2 h3 <;> try simp
    all_goals (apply huv; funext r; by_cases hr : r = q
               · subst hr; simp_all
               · exact h1 r hr)

theorem mcPinning_eq (n : ℕ) (Δ : ℝ) [DecidableEq (Basis n)] :
    pinning n Δ = Matrix.diagonal (fun u => ((mcER n Δ u : ℝ) : ℂ)) := by
  unfold pinning
  ext u v
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, mcNumber_eq, Matrix.diagonal_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv; simp only [if_true, mcER]; push_cast
    apply Finset.sum_congr rfl; intro q _; split_ifs <;> simp
  · simp [huv]

theorem mcER_single {n : ℕ} (Δ : ℝ) (q : Qubit n) (u v : Basis n) (h : ∀ r, r ≠ q → u r = v r) :
    mcER n Δ u = mcER n Δ v + Δ * pinningWeight q *
      ((if u q then 1 else 0) - (if v q then 1 else 0)) := by
  have : mcER n Δ u - mcER n Δ v = Δ * pinningWeight q *
      ((if u q then 1 else 0) - (if v q then 1 else 0)) := by
    unfold mcER
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single q]
    · ring
    · intro r _ hr; rw [h r hr]; ring
    · intro hq; exact absurd (Finset.mem_univ q) hq
  linarith

theorem mcRaising_shift {n : ℕ} (Δ : ℝ) (q : Qubit n) :
    mcShifts (Matrix.diagonal (fun u => ((mcER n Δ u : ℝ) : ℂ))) (raising q)
      ((Δ * pinningWeight q : ℝ) : ℂ) := by
  apply mcShifts_diag
  intro u v huv
  simp only [raising, onQubit, outer, ket] at huv
  split_ifs at huv with h1 h2 h3 <;> simp at huv
  · rw [mcER_single Δ q u v h1]
    rw [show u q = true by simpa using h2, show v q = false by simpa using h3]
    simp

theorem mcLowering_shift {n : ℕ} (Δ : ℝ) (q : Qubit n) :
    mcShifts (Matrix.diagonal (fun u => ((mcER n Δ u : ℝ) : ℂ))) (lowering q)
      (-((Δ * pinningWeight q : ℝ) : ℂ)) := by
  apply mcShifts_diag
  intro u v huv
  simp only [lowering, raising, Matrix.conjTranspose_apply, onQubit, outer, ket] at huv
  split_ifs at huv with h1 h2 h3 <;> simp at huv
  · rw [mcER_single Δ q v u h1]
    rw [show v q = true by simpa using h2, show u q = false by simpa using h3]
    simp

theorem mcProj_shift {n : ℕ} (Δ : ℝ) (q : Qubit n) (c : Bool) :
    mcShifts (Matrix.diagonal (fun u => ((mcER n Δ u : ℝ) : ℂ)))
      (onQubit q (outer (ket c) (ket c))) 0 := by
  apply mcShifts_diag
  intro u v huv
  simp only [onQubit, outer, ket] at huv
  split_ifs at huv with h1 h2 h3 <;> simp at huv
  · rw [mcER_single Δ q u v h1]
    rw [show u q = c by simpa using h2, show v q = c by simpa using h3]
    simp

def mcMonoShift {n : ℕ} (Δ : ℝ) (qs : List (Qubit n × Bool)) : ℂ :=
  (qs.map fun x => if x.2 then ((Δ * pinningWeight x.1 : ℝ) : ℂ)
    else -((Δ * pinningWeight x.1 : ℝ) : ℂ)).sum

theorem mcMonomial_shift {n : ℕ} (Δ : ℝ) (qs : List (Qubit n × Bool)) :
    mcShifts (Matrix.diagonal (fun u => ((mcER n Δ u : ℝ) : ℂ))) (monomial qs).operator
      (mcMonoShift Δ qs) := by
  induction qs with
  | nil =>
    simp only [monomial, List.map_nil, List.prod_nil, mcMonoShift, List.sum_nil]
    exact mcShifts_one _
  | cons x rest ih =>
    obtain ⟨q, up⟩ := x
    have e : (monomial ((q, up) :: rest)).operator =
        (if up then raising q else lowering q) * (monomial rest).operator := by
      simp only [monomial, List.map_cons, List.prod_cons]
    rw [e]
    have e2 : mcMonoShift Δ ((q, up) :: rest) =
        (if up then ((Δ * pinningWeight q : ℝ) : ℂ) else -((Δ * pinningWeight q : ℝ) : ℂ)) +
          mcMonoShift Δ rest := by
      simp only [mcMonoShift, List.map_cons, List.sum_cons]
    rw [e2]
    cases up
    · simpa using mcShifts_mul (mcLowering_shift Δ q) ih
    · simpa using mcShifts_mul (mcRaising_shift Δ q) ih

theorem mcW_carrier (n j : ℕ) (p : ℕ → Bool) (s : Fin 3) :
    pinningWeight (carrierQ n j p s) = if s = 0 then 1 else 2 := by
  simp [carrierQ, pinningWeight]

theorem mcW_port (n k : ℕ) (b : Bool) : pinningWeight (portQ n k b) = 1 := by
  simp [portQ, pinningWeight]

theorem mcW_switch (n d r : ℕ) (p : ℕ → Bool) (b : Bool) (q : Qubit n)
    (h : switchQ n d r p b = some q) : pinningWeight q = 1 := by
  unfold switchQ at h
  split_ifs at h
  cases h; simp [pinningWeight]

theorem mcW_exchange (n : ℕ) (p : ℕ → Bool) (r : ExchangePort) (c : Bool) (q : Qubit n)
    (h : exchangeQ n p r c = some q) : pinningWeight q = 1 := by
  cases r with
  | address k => simp only [exchangeQ, Option.some.injEq] at h; subst h; exact mcW_port _ _ _
  | bus => simp only [exchangeQ, Option.some.injEq] at h; subst h; exact mcW_port _ _ _
  | switch d r => exact mcW_switch _ _ _ _ _ _ h

theorem mcW_flavor (n j : ℕ) (p : ℕ → Bool) (c : Bool) :
    pinningWeight (carrierQ n j p (bitFlavor c)) = 2 := by
  rw [mcW_carrier]; cases c <;> simp [bitFlavor]

theorem mcTrans_shift (n j : ℕ) (Δ : ℝ) :
    ∀ t ∈ transitions n j,
      mcShifts (Matrix.diagonal (fun u => ((mcER n Δ u : ℝ) : ℂ))) t.operator 0 := by
  intro t ht
  unfold transitions at ht
  split at ht
  · simp at ht
  · simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at ht
    obtain ⟨v, -, c, -, q, hq, rfl⟩ := ht
    have hw := mcW_exchange _ _ _ _ _ hq
    have hbf : bitFlavor c ≠ 0 := by cases c <;> decide
    split_ifs
    · have h := mcMonomial_shift Δ [(carrierQ n (j + 1) (bits _ v) (bitFlavor c), true),
        (carrierQ n j (bits _ v) 0, false), (q, false)]
      convert h using 1
      simp only [mcMonoShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_true,
        Bool.false_eq_true, if_false, mcW_carrier, hw, hbf]
      push_cast; ring
    · have h := mcMonomial_shift Δ [(carrierQ n (j + 1) (bits _ v) 0, true),
        (carrierQ n j (bits _ v) (bitFlavor c), false), (q, true)]
      convert h using 1
      simp only [mcMonoShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_true,
        Bool.false_eq_true, if_false, mcW_carrier, hw, hbf]
      push_cast; ring
  · simp only [List.mem_flatMap, List.mem_filterMap] at ht
    obtain ⟨v, -, c, -, s, -, hm⟩ := ht
    split at hm
    · rename_i old new hold hnew
      simp only [Option.some.injEq] at hm
      subst hm
      convert mcMonomial_shift Δ _ using 1
      simp only [mcMonoShift, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_true,
        Bool.false_eq_true, if_false, mcW_carrier, mcW_switch _ _ _ _ _ _ hold,
        mcW_switch _ _ _ _ _ _ hnew]
      ring
    · simp at hm
  · simp only [List.mem_flatMap, List.mem_map] at ht
    obtain ⟨v, -, c, -, rfl⟩ := ht
    have ha := mcShifts_mul (mcShifts_mul (mcRaising_shift Δ (carrierQ n (j + 1) (bits n v) (bitFlavor c)))
      (mcLowering_shift Δ (carrierQ n j (bits n v) (bitFlavor c))))
      (mcProj_shift Δ (memoryQ n v) false)
    have hb := mcShifts_mul (mcShifts_mul (mcRaising_shift Δ (carrierQ n (j + 1) (bits n v) (bitFlavor (!c))))
      (mcLowering_shift Δ (carrierQ n j (bits n v) (bitFlavor c))))
      (mcProj_shift Δ (memoryQ n v) true)
    simp only [mcW_flavor, add_neg_cancel, add_zero] at ha hb
    exact mcShifts_add ha hb

theorem mcConj_a (n : ℕ) (Δ : ℝ) (j : ℕ) :
    ∀ t ∈ transitions n j, pinning n Δ * t.operator = t.operator * pinning n Δ := by
  intro t ht
  have h := mcTrans_shift n j Δ t ht
  unfold mcShifts at h
  rw [mcPinning_eq, h, zero_smul, add_zero]

theorem mcConj_aH (n : ℕ) (Δ : ℝ) (j : ℕ) :
    ∀ t ∈ transitions n j, pinning n Δ * t.operator.conjTranspose =
      t.operator.conjTranspose * pinning n Δ := by
  intro t ht
  have h := congrArg Matrix.conjTranspose (mcConj_a n Δ j t ht)
  have hP : (pinning n Δ).conjTranspose = pinning n Δ := by
    rw [mcPinning_eq, Matrix.diagonal_conjTranspose]
    congr 1; funext u; simp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP] at h
  exact h.symm

theorem mcConj_b (n : ℕ) (Ω Δ : ℝ) :
    pinning n Δ * hamiltonian n Ω = hamiltonian n Ω * pinning n Δ := by
  have : Commute (pinning n Δ) (hamiltonian n Ω) := by
    unfold hamiltonian
    apply Commute.list_sum_right
    intro b hb
    simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨j, -, rfl⟩ := hb
    apply Commute.list_sum_right
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨t, ht, rfl⟩ := hc
    unfold interaction
    apply Commute.smul_right
    exact Commute.add_right (mcConj_a n Δ j t ht) (mcConj_aH n Δ j t ht)
  exact this

theorem mc_beq {α : Type} (d : DecidableEq α) (a b : α) :
    (@BEq.beq α (@instBEqOfDecidableEq α d) a b) = @decide (a = b) (d a b) := rfl

theorem mc_ite_bool (Δ : ℝ) (β : Bool) :
    Δ * 1 * (if β = true then (1:ℝ) else 0) + Δ * 1 * (if (!β) = true then (1:ℝ) else 0) = Δ := by
  cases β <;> simp

theorem mcER_endpoint (n : ℕ) (Δ : ℝ) (x : Address n) (b : Bool) (D : Database n) :
    mcER n Δ (endpoint n 0 x b D) = ((n+2 : ℕ) : ℝ) * Δ := by
  unfold mcER
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ q : Ports n, Δ * pinningWeight (Sum.inl q : Qubit n) *
      (if endpoint n 0 x b D (Sum.inl q) then 1 else 0) = ((n + 1 : ℕ) : ℝ) * Δ := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, pinningWeight]
    have : ∀ k : Fin (n+1), (Δ * 1 * (if endpoint n 0 x b D (Sum.inl (k, true)) = true
        then (1:ℝ) else 0) + Δ * 1 * (if endpoint n 0 x b D (Sum.inl (k, false)) = true
        then (1:ℝ) else 0)) = Δ := by
      intro k
      have e : endpoint n 0 x b D (Sum.inl (k, false)) = !(endpoint n 0 x b D (Sum.inl (k, true))) := by
        have e1 : endpoint n 0 x b D (Sum.inl (k, false)) =
          (false == (if h : k.val < n then x ⟨k.val, h⟩ else b)) := rfl
        have e2 : endpoint n 0 x b D (Sum.inl (k, true)) =
          (true == (if h : k.val < n then x ⟨k.val, h⟩ else b)) := rfl
        rw [e1, e2]
        cases (if h : k.val < n then x ⟨k.val, h⟩ else b) <;> rfl
      rw [e]; exact mc_ite_bool Δ _
    rw [Finset.sum_congr rfl (fun k _ => this k)]
    simp
  have h3 : ∑ q : Address n, Δ * pinningWeight (Sum.inr (Sum.inr q) : Qubit n) *
      (if endpoint n 0 x b D (Sum.inr (Sum.inr q)) then 1 else 0) = 0 := by
    simp [pinningWeight]
  have h2 : ∑ q : Auxiliary n, Δ * pinningWeight (Sum.inr (Sum.inl q) : Qubit n) *
      (if endpoint n 0 x b D (Sum.inr (Sum.inl q)) then 1 else 0) = Δ := by
    rw [Finset.sum_eq_single (Sum.inl ⟨⟨0 % (length n + 1), Nat.mod_lt _ (by omega)⟩,
      (fun i => (fun _ : ℕ => false) i, (0 : Fin 3))⟩)]
    · have e : endpoint n 0 x b D (Sum.inr (Sum.inl (Sum.inl ⟨⟨0 % (length n + 1),
          Nat.mod_lt _ (by omega)⟩, (fun i => (fun _ : ℕ => false) i, (0 : Fin 3))⟩))) = true := by
        have e0 : endpoint n 0 x b D (Sum.inr (Sum.inl (Sum.inl ⟨⟨0 % (length n + 1),
          Nat.mod_lt _ (by omega)⟩, (fun i => (fun _ : ℕ => false) i, (0 : Fin 3))⟩))) =
          ((⟨⟨0 % (length n + 1), Nat.mod_lt _ (by omega)⟩,
            (fun i => (fun _ : ℕ => false) i, (0 : Fin 3))⟩ : Carrier n) ==
           (⟨⟨0 % (length n + 1), Nat.mod_lt _ (by omega)⟩,
            (fun i => (fun _ : ℕ => false) i, (0 : Fin 3))⟩ : Carrier n)) := rfl
        rw [e0]
        exact beq_self_eq_true _
      rw [e]; simp [pinningWeight]
    · intro a _ ha
      have e : endpoint n 0 x b D (Sum.inr (Sum.inl a)) = false := by
        rcases a with c | sw
        · have e0 : endpoint n 0 x b D (Sum.inr (Sum.inl (Sum.inl c))) =
            (c == (⟨⟨0 % (length n + 1), Nat.mod_lt _ (by omega)⟩,
              (fun i => (fun _ : ℕ => false) i, (0 : Fin 3))⟩ : Carrier n)) := rfl
          rw [e0]
          apply beq_eq_false_iff_ne.mpr
          intro h; apply ha; rw [h]
        · rfl
      rw [e]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, h3]
  push_cast; ring

theorem mcPin_ket {n : ℕ} (Δ : ℝ) {d : DecidableEq (Basis n)} (u : Basis n) :
    pinning n Δ *ᵥ @ket _ d u = ((mcER n Δ u : ℝ) : ℂ) • @ket _ d u := by
  rw [@mcPinning_eq n Δ d]
  funext i
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, ket, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · simp

theorem mcPin_vec {n : ℕ} (Δ : ℝ) (u : Basis n) (w : Basis n → ℂ)
    (hw : ∀ k, w k ≠ 0 → k = u) :
    pinning n Δ *ᵥ w = ((mcER n Δ u : ℝ) : ℂ) • w := by
  rw [mcPinning_eq]
  funext i
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : w i = 0
  · simp [h]
  · rw [hw i h]

theorem mcConj_c (n : ℕ) (hn : 1 ≤ n) (Δ : ℝ) (x : Address n) (b : Bool) (D : Database n) :
    ∀ j, j ≤ length n → pinning n Δ *ᵥ history n j x b D =
      ((((n+2 : ℕ) : ℝ)*Δ : ℝ) : ℂ) • history n j x b D := by
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : historyConfig n 0 x b D = endpoint n 0 x b D := by simp [historyConfig]
    unfold history
    rw [mcPin_ket, h0, mcER_endpoint]
  | succ j ih =>
    intro hj
    have hjl : j < length n := by omega
    obtain ⟨t, ht1, -⟩ := ((valid_states n hn x b D).2 j hjl).2.2
    have hmem : (transitions n j)[t] ∈ transitions n j := List.getElem_mem _
    rw [← ht1, Matrix.mulVec_mulVec, mcConj_a n Δ j _ hmem, ← Matrix.mulVec_mulVec,
      ih (by omega), Matrix.mulVec_smul]

end ScalablePassiveQRAM.Device

open ScalablePassiveQRAM.Device

section
local instance mexpCoeDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance mexpCoeDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem mcConj_d (n : ℕ) (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 < Ω) :
    evolve (physicalHamiltonian n Ω Δ) (Real.pi/Ω) * endpointEmbedding n 0 =
      Complex.exp (Complex.I * ((phase (length n) - (n+2)*Δ*(Real.pi/Ω) : ℝ) : ℂ)) •
        (endpointEmbedding n (length n) * queryUnitary n) := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := passive_hamiltonian_qram n hn Ω hΩ
  have hT := matrix_exp_toolkit
  set c : ℝ := ((n+2:ℕ):ℝ)*Δ with hcdef
  have hPE : pinning n Δ * endpointEmbedding n 0 =
      endpointEmbedding n 0 * Matrix.diagonal (fun _ : Logical n × Database n => (c:ℂ)) := by
    ext i l
    rw [Matrix.mul_diagonal]
    have h := congrFun (mcPin_vec Δ (endpoint n 0 l.1.1 l.1.2 l.2)
      (fun k => endpointEmbedding n 0 k l) (by
        intro k hk
        by_contra hne
        exact hk (if_neg hne))) i
    rw [mcER_endpoint] at h
    have e : (pinning n Δ * endpointEmbedding n 0) i l =
        (pinning n Δ *ᵥ (fun k => endpointEmbedding n 0 k l)) i := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [e, h]
    simp only [Pi.smul_apply, smul_eq_mul, hcdef]
    ring
  have hev : evolve (pinning n Δ) (Real.pi/Ω) * endpointEmbedding n 0 =
      Complex.exp (-((Real.pi/Ω : ℝ) : ℂ) * Complex.I * (c:ℂ)) • endpointEmbedding n 0 := by
    rw [hT.1 _ _ _ _ hPE, hT.2.2.2.2.1]
    ext i l
    simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    ring
  unfold physicalHamiltonian
  rw [hT.2.2.1 _ _ _ (mcConj_b n Ω Δ).symm, Matrix.mul_assoc, hev, Matrix.mul_smul, h6, smul_smul]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  rw [hcdef]
  push_cast
  ring

theorem solution (n : ℕ) (hn : 1 ≤ n) (Ω Δ : ℝ) (hΩ : 0 < Ω) :
    (∀ j, j < length n → ∀ t ∈ transitions n j,
      pinning n Δ * t.operator = t.operator * pinning n Δ) ∧
    pinning n Δ * hamiltonian n Ω = hamiltonian n Ω * pinning n Δ ∧
    (∀ x b D j, j ≤ length n → pinning n Δ *ᵥ history n j x b D =
      ((((n+2 : ℕ) : ℝ)*Δ : ℝ) : ℂ) • history n j x b D) ∧
    evolve (physicalHamiltonian n Ω Δ) (Real.pi/Ω) * endpointEmbedding n 0 =
      Complex.exp (Complex.I * ((phase (length n) - (n+2)*Δ*(Real.pi/Ω) : ℝ) : ℂ)) •
        (endpointEmbedding n (length n) * queryUnitary n) :=
  ⟨fun j _ t ht => mcConj_a n Δ j t ht, mcConj_b n Ω Δ,
    fun x b D j hj => mcConj_c n hn Δ x b D j hj, mcConj_d n hn Ω Δ hΩ⟩
end
