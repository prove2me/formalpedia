-- Prove2me | solution 1 for QuantumKtSoI.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T07:09:03.55114+00:00
-- url     : https://prove2.me/submissions/88a89571-88e5-4025-b884-e2203eeb5206

import Mathlib
import Definitions.hex_1f.hex_f1.Def_QuantumKtSoI_qKt

open Classical
open QuantumKtSoI

namespace QuantumKtSoI_Lemma33_Aux

variable {M : Machine}

/-- Standard `ℓ²` inner product on finite-support configuration vectors. -/
noncomputable def inner (u v : M.Config →₀ ℂ) : ℂ :=
  u.sum fun C a => star a * v C

lemma inner_single_left (C : M.Config) (a : ℂ) (v : M.Config →₀ ℂ) :
    inner (Finsupp.single C a) v = star a * v C := by
  unfold inner
  exact Finsupp.sum_single_index (by simp)

lemma inner_single_single (C₁ C₂ : M.Config) (a b : ℂ) :
    inner (Finsupp.single C₁ a) (Finsupp.single C₂ b) =
      if C₁ = C₂ then star a * b else 0 := by
  by_cases h : C₁ = C₂
  · subst h; simp [inner_single_left]
  · simp [inner_single_left, h]

lemma inner_zero_left (v : M.Config →₀ ℂ) : inner (0 : M.Config →₀ ℂ) v = 0 := by
  simp [inner]

lemma inner_zero_right (u : M.Config →₀ ℂ) : inner u (0 : M.Config →₀ ℂ) = 0 := by
  simp [inner]

lemma inner_add_left (u₁ u₂ v : M.Config →₀ ℂ) :
    inner (u₁ + u₂) v = inner u₁ v + inner u₂ v := by
  unfold inner
  exact Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])

lemma inner_add_right (u v₁ v₂ : M.Config →₀ ℂ) :
    inner u (v₁ + v₂) = inner u v₁ + inner u v₂ := by
  unfold inner Finsupp.sum
  simp [mul_add, Finset.sum_add_distrib]

lemma inner_smul_left (a : ℂ) (u v : M.Config →₀ ℂ) :
    inner (a • u) v = star a * inner u v := by
  unfold inner
  rw [Finsupp.sum_of_support_subset (a • u) Finsupp.support_smul _ (by simp)]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc, ← Finset.mul_sum]
  rfl

lemma inner_smul_right (b : ℂ) (u v : M.Config →₀ ℂ) :
    inner u (b • v) = b * inner u v := by
  unfold inner Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma inner_sum_left {ι : Type*} (s : Finset ι) (f : ι → M.Config →₀ ℂ) (v : M.Config →₀ ℂ) :
    inner (∑ i ∈ s, f i) v = ∑ i ∈ s, inner (f i) v := by
  induction s using Finset.induction_on with
  | empty => simp [inner_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, inner_add_left, ih, Finset.sum_insert ha]

lemma inner_sum_right {ι : Type*} (u : M.Config →₀ ℂ) (s : Finset ι) (f : ι → M.Config →₀ ℂ) :
    inner u (∑ i ∈ s, f i) = ∑ i ∈ s, inner u (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [inner_zero_right]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, inner_add_right, ih, Finset.sum_insert ha]

lemma inner_self_eq_sqNorm (v : M.Config →₀ ℂ) :
    inner v v = (M.sqNorm v : ℂ) := by
  unfold inner Machine.sqNorm Finsupp.sum
  push_cast
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [show star (v C) * v C = (Complex.normSq (v C) : ℂ) by
    simpa [RCLike.star_def, mul_comm] using (Complex.mul_conj (v C))]
  rw [Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma sqNorm_step_of_orthonormal (v : M.Config →₀ ℂ)
    (horth : ∀ C₁ ∈ v.support, ∀ C₂ ∈ v.support,
      inner C₁.stepBasis C₂.stepBasis = if C₁ = C₂ then 1 else 0) :
    M.sqNorm (M.step v) = M.sqNorm v := by
  apply Complex.ofReal_injective
  rw [← inner_self_eq_sqNorm, ← inner_self_eq_sqNorm]
  have hstep : M.step v = ∑ C ∈ v.support, v C • C.stepBasis := by
    simp [Machine.step, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hstep, inner_sum_left]
  calc
    ∑ C₁ ∈ v.support, inner (v C₁ • C₁.stepBasis) (∑ C₂ ∈ v.support, v C₂ • C₂.stepBasis)
        = ∑ C₁ ∈ v.support, ∑ C₂ ∈ v.support,
            star (v C₁) * (v C₂ * inner C₁.stepBasis C₂.stepBasis) := by
          refine Finset.sum_congr rfl fun C₁ _ => ?_
          rw [inner_smul_left, inner_sum_right, Finset.mul_sum]
          refine Finset.sum_congr rfl fun C₂ _ => ?_
          rw [inner_smul_right]
    _ = ∑ C₁ ∈ v.support, ∑ C₂ ∈ v.support,
          if C₁ = C₂ then star (v C₁) * v C₂ else 0 := by
          refine Finset.sum_congr rfl fun C₁ h₁ => Finset.sum_congr rfl fun C₂ h₂ => ?_
          rw [horth C₁ h₁ C₂ h₂]
          split_ifs <;> simp
    _ = ∑ C₁ ∈ v.support, star (v C₁) * v C₁ := by
          refine Finset.sum_congr rfl fun C₁ h₁ => ?_
          rw [Finset.sum_ite_eq v.support C₁]
          simp [h₁]
    _ = inner v v := rfl

/-! ### Unitarity of the five gates -/

private lemma sum_perm_orthonormal {α : Type*} [Fintype α] [DecidableEq α]
    (perm : α → α) (hperm : Function.Injective perm)
    (amp : α → α → ℂ) (hamp : ∀ o i, amp o i = if o = perm i then 1 else 0)
    (b₁ b₂ : α) :
    ∑ o : α, star (amp o b₁) * amp o b₂ = if b₁ = b₂ then 1 else 0 := by
  have h1 : ∀ o : α, star (amp o b₁) * amp o b₂ =
      if o = perm b₁ then (if perm b₁ = perm b₂ then 1 else 0) else 0 := by
    intro o
    rw [hamp o b₁, hamp o b₂]
    split_ifs <;> simp_all
  simp_rw [h1]
  simp [hperm.eq_iff]

lemma gate_amp_orthonormal (g : Gate) (b₁ b₂ : Fin g.arity → Bool) :
    ∑ ζ' : Fin g.arity → Bool, star (g.amp ζ' b₁) * g.amp ζ' b₂ =
      if b₁ = b₂ then 1 else 0 := by
  cases g with
  | H =>
      have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
        rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hmul : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
        rw [← sq, hsq]
      have huniv : (Finset.univ : Finset (Fin Gate.H.arity → Bool)) =
          {fun _ => false, fun _ => true} := by
        ext f
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hf : f ⟨0, by decide⟩
        · left; ext i; fin_cases i; exact hf
        · right; ext i; fin_cases i; exact hf
      have hne_ft : (fun _ : Fin Gate.H.arity => false) ≠ (fun _ => true) := by
        intro h
        have := congr_fun h ⟨0, by decide⟩
        simp at this
      rw [Finset.sum_congr huniv (fun _ _ => rfl), Finset.sum_pair hne_ft]
      have heq : (b₁ = b₂) ↔ (b₁ ⟨0, by decide⟩ = b₂ ⟨0, by decide⟩) := by
        constructor
        · intro h; rw [h]
        · intro h; ext i; fin_cases i; exact h
      rw [show (if b₁ = b₂ then (1 : ℂ) else 0) =
          (if b₁ ⟨0, by decide⟩ = b₂ ⟨0, by decide⟩ then 1 else 0) by simp [heq]]
      cases hb1 : b₁ ⟨0, by decide⟩ <;> cases hb2 : b₂ ⟨0, by decide⟩ <;>
        simp [Gate.amp, hb1, hb2, hmul] <;> norm_num
  | X =>
      let perm : (Fin Gate.X.arity → Bool) → (Fin Gate.X.arity → Bool) :=
        fun i _ => !(i ⟨0, by decide⟩)
      have hperm : Function.Injective perm := by
        intro i₁ i₂ h
        ext k
        fin_cases k
        have hk := congr_fun h ⟨0, by decide⟩
        simpa [perm] using hk
      have hamp : ∀ o i, Gate.X.amp o i = if o = perm i then 1 else 0 := by
        intro o i
        have hiff : o ⟨0, by decide⟩ = !(i ⟨0, by decide⟩) ↔ o = perm i := by
          constructor
          · intro h; ext k; fin_cases k; exact h
          · intro h; exact congr_fun h ⟨0, by decide⟩
        simp [Gate.amp, hiff]
      simpa using sum_perm_orthonormal perm hperm Gate.X.amp hamp b₁ b₂
  | CNOT =>
      let perm : (Fin Gate.CNOT.arity → Bool) → (Fin Gate.CNOT.arity → Bool) :=
        fun i k => if k.val = 0 then i ⟨0, by decide⟩ else xor (i ⟨0, by decide⟩) (i ⟨1, by decide⟩)
      have hperm : Function.Injective perm := by
        intro i₁ i₂ h
        have h0 : i₁ ⟨0, by decide⟩ = i₂ ⟨0, by decide⟩ :=
          congr_fun h ⟨0, by decide⟩
        have h1 : xor (i₁ ⟨0, by decide⟩) (i₁ ⟨1, by decide⟩) =
            xor (i₂ ⟨0, by decide⟩) (i₂ ⟨1, by decide⟩) :=
          congr_fun h ⟨1, by decide⟩
        rw [h0] at h1
        have h1' : i₁ ⟨1, by decide⟩ = i₂ ⟨1, by decide⟩ := by
          cases a : i₂ ⟨0, by decide⟩ <;> cases b : i₁ ⟨1, by decide⟩ <;>
            cases c : i₂ ⟨1, by decide⟩ <;> simp_all
        ext k; fin_cases k <;> assumption
      have hamp : ∀ o i, Gate.CNOT.amp o i = if o = perm i then 1 else 0 := by
        intro o i
        have hiff : (o ⟨0, by decide⟩ = i ⟨0, by decide⟩ ∧
            o ⟨1, by decide⟩ = xor (i ⟨0, by decide⟩) (i ⟨1, by decide⟩)) ↔ o = perm i := by
          constructor
          · rintro ⟨h0, h1⟩; ext k; fin_cases k <;> simpa [perm]
          · intro h; exact ⟨congr_fun h ⟨0, by decide⟩, congr_fun h ⟨1, by decide⟩⟩
        simp [Gate.amp, hiff]
      simpa using sum_perm_orthonormal perm hperm Gate.CNOT.amp hamp b₁ b₂
  | SWAP =>
      let perm : (Fin Gate.SWAP.arity → Bool) → (Fin Gate.SWAP.arity → Bool) :=
        fun i k => if k.val = 0 then i ⟨1, by decide⟩ else i ⟨0, by decide⟩
      have hperm : Function.Injective perm := by
        intro i₁ i₂ h
        have h0 : i₁ ⟨1, by decide⟩ = i₂ ⟨1, by decide⟩ :=
          congr_fun h ⟨0, by decide⟩
        have h1 : i₁ ⟨0, by decide⟩ = i₂ ⟨0, by decide⟩ :=
          congr_fun h ⟨1, by decide⟩
        ext k; fin_cases k <;> assumption
      have hamp : ∀ o i, Gate.SWAP.amp o i = if o = perm i then 1 else 0 := by
        intro o i
        have hiff : (o ⟨0, by decide⟩ = i ⟨1, by decide⟩ ∧
            o ⟨1, by decide⟩ = i ⟨0, by decide⟩) ↔ o = perm i := by
          constructor
          · rintro ⟨h0, h1⟩; ext k; fin_cases k <;> simpa [perm]
          · intro h; exact ⟨congr_fun h ⟨0, by decide⟩, congr_fun h ⟨1, by decide⟩⟩
        simp [Gate.amp, hiff]
      simpa using sum_perm_orthonormal perm hperm Gate.SWAP.amp hamp b₁ b₂
  | Toff =>
      let perm : (Fin Gate.Toff.arity → Bool) → (Fin Gate.Toff.arity → Bool) :=
        fun i k =>
          if k.val = 0 then i ⟨0, by decide⟩
          else if k.val = 1 then i ⟨1, by decide⟩
          else xor (i ⟨2, by decide⟩) (i ⟨0, by decide⟩ && i ⟨1, by decide⟩)
      have hperm : Function.Injective perm := by
        intro i₁ i₂ h
        have h0 : i₁ ⟨0, by decide⟩ = i₂ ⟨0, by decide⟩ :=
          congr_fun h ⟨0, by decide⟩
        have h1 : i₁ ⟨1, by decide⟩ = i₂ ⟨1, by decide⟩ :=
          congr_fun h ⟨1, by decide⟩
        have h2 : xor (i₁ ⟨2, by decide⟩) (i₁ ⟨0, by decide⟩ && i₁ ⟨1, by decide⟩) =
            xor (i₂ ⟨2, by decide⟩) (i₂ ⟨0, by decide⟩ && i₂ ⟨1, by decide⟩) :=
          congr_fun h ⟨2, by decide⟩
        rw [h0, h1] at h2
        have h2' : i₁ ⟨2, by decide⟩ = i₂ ⟨2, by decide⟩ := by
          cases a : (i₂ ⟨0, by decide⟩ && i₂ ⟨1, by decide⟩) <;>
            cases b : i₁ ⟨2, by decide⟩ <;> cases c : i₂ ⟨2, by decide⟩ <;> simp_all
        ext k; fin_cases k <;> assumption
      have hamp : ∀ o i, Gate.Toff.amp o i = if o = perm i then 1 else 0 := by
        intro o i
        have hiff : (o ⟨0, by decide⟩ = i ⟨0, by decide⟩ ∧
            o ⟨1, by decide⟩ = i ⟨1, by decide⟩ ∧
            o ⟨2, by decide⟩ = xor (i ⟨2, by decide⟩) (i ⟨0, by decide⟩ && i ⟨1, by decide⟩)) ↔
            o = perm i := by
          constructor
          · rintro ⟨h0, h1, h2⟩; ext k; fin_cases k <;> simpa [perm]
          · intro h
            exact ⟨congr_fun h ⟨0, by decide⟩, congr_fun h ⟨1, by decide⟩,
              congr_fun h ⟨2, by decide⟩⟩
        simp [Gate.amp, hiff]
      simpa using sum_perm_orthonormal perm hperm Gate.Toff.amp hamp b₁ b₂

/-! ### Pointwise behavior of `Config.writeBits` -/

private lemma foldl_writeBits_ne_tape (C : M.Config) {a : ℕ} (tp : Fin a → M.T)
    (ζ' : Fin a → Bool) (l : List (Fin a)) (acc : M.T → ℤ → Sym) (t : M.T) (z : ℤ)
    (ht : ∀ i ∈ l, tp i ≠ t) :
    (l.foldl
      (fun acc i => Function.update acc (tp i) (Function.update (acc (tp i)) (C.head (tp i))
        (Sym.ofBit (ζ' i)))) acc) t z = acc t z := by
  induction l generalizing acc with
  | nil => rfl
  | cons j l' ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun i hi => ht i (List.mem_cons_of_mem j hi))]
      have hne : t ≠ tp j := (ht j (List.mem_cons_self ..)).symm
      simp [Function.update, hne]

private lemma foldl_writeBits_at (C : M.Config) {a : ℕ} (tp : Fin a → M.T)
    (htp : Function.Injective tp) (ζ' : Fin a → Bool) (l : List (Fin a)) (hl : l.Nodup)
    (acc : M.T → ℤ → Sym) (i : Fin a) (hi : i ∈ l) :
    (l.foldl
      (fun acc i => Function.update acc (tp i) (Function.update (acc (tp i)) (C.head (tp i))
        (Sym.ofBit (ζ' i)))) acc) (tp i) (C.head (tp i)) = Sym.ofBit (ζ' i) := by
  induction l generalizing acc with
  | nil => cases hi
  | cons j l' ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hi with rfl | hi'
      · rw [foldl_writeBits_ne_tape C tp ζ' l' _ (tp i) (C.head (tp i))
            (fun k hk h => hl.1 (htp h ▸ hk))]
        simp [Function.update]
      · exact ih hl.2 _ hi'

private lemma foldl_writeBits_ne_head (C : M.Config) {a : ℕ} (tp : Fin a → M.T)
    (ζ' : Fin a → Bool) (l : List (Fin a)) (acc : M.T → ℤ → Sym) (t : M.T) (z : ℤ)
    (hz : ∀ i ∈ l, tp i = t → z ≠ C.head (tp i)) :
    (l.foldl
      (fun acc i => Function.update acc (tp i) (Function.update (acc (tp i)) (C.head (tp i))
        (Sym.ofBit (ζ' i)))) acc) t z = acc t z := by
  induction l generalizing acc with
  | nil => rfl
  | cons j l' ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun i hi => hz i (List.mem_cons_of_mem j hi))]
      by_cases hjt : tp j = t
      · subst hjt
        have hne : z ≠ C.head (tp j) := hz j (List.mem_cons_self ..) rfl
        simp [Function.update, hne]
      · have hne : t ≠ tp j := Ne.symm hjt
        simp [Function.update, hne]

lemma writeBits_at (C : M.Config) {a : ℕ} (tp : Fin a → M.T) (htp : Function.Injective tp)
    (ζ' : Fin a → Bool) (i : Fin a) :
    C.writeBits tp ζ' (tp i) (C.head (tp i)) = Sym.ofBit (ζ' i) :=
  foldl_writeBits_at C tp htp ζ' (List.finRange a) (List.nodup_finRange a) C.cont i
    (List.mem_finRange i)

lemma writeBits_ne_cell (C : M.Config) {a : ℕ} (tp : Fin a → M.T) (ζ' : Fin a → Bool)
    (t : M.T) (z : ℤ) (h : ∀ i, tp i = t → z ≠ C.head (tp i)) :
    C.writeBits tp ζ' t z = C.cont t z :=
  foldl_writeBits_ne_head C tp ζ' (List.finRange a) C.cont t z (fun i _ => h i)

lemma writeBits_ne_tape (C : M.Config) {a : ℕ} (tp : Fin a → M.T) (ζ' : Fin a → Bool)
    (t : M.T) (h : ∀ i, tp i ≠ t) :
    C.writeBits tp ζ' t = C.cont t := by
  funext z
  exact foldl_writeBits_ne_tape C tp ζ' (List.finRange a) C.cont t z (fun i _ => h i)

lemma sym_ofBit_inj : Function.Injective Sym.ofBit := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂ <;> simp [Sym.ofBit] at h ⊢

lemma writeBits_inj (C : M.Config) {a : ℕ} (tp : Fin a → M.T) (htp : Function.Injective tp) :
    Function.Injective (C.writeBits tp) := by
  intro ζ₁ ζ₂ h
  funext i
  have hi := congr_fun (congr_fun h (tp i)) (C.head (tp i))
  rw [writeBits_at C tp htp ζ₁ i, writeBits_at C tp htp ζ₂ i] at hi
  exact sym_ofBit_inj hi

/-! ### Orthonormality of `stepBasis` on each record fiber -/

lemma record_fn_iff (C : M.Config) (p : M.Q) :
    C.record = Machine.Record.fn p ↔ M.isFinal C.state = true ∧ C.state = p := by
  unfold Machine.Config.record
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

lemma record_gt_iff (C : M.Config) (p : M.Q) :
    C.record = Machine.Record.gt p ↔
      M.isFinal C.state = false ∧ M.isGate C.state = true ∧ C.state = p := by
  unfold Machine.Config.record
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1, h2]
  · simp [h1, h2]

lemma record_cl_iff (C : M.Config) (p : M.Q) (σ : M.T → Sym) :
    C.record = Machine.Record.cl p σ ↔
      M.isFinal C.state = false ∧ M.isGate C.state = false ∧
        C.state = p ∧ M.mask p C.scanned = σ := by
  unfold Machine.Config.record
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1, h2]
  · constructor
    · intro h
      injection h with hp hσ
      subst hp
      exact ⟨by simp [h1], by simp [h2], rfl, hσ⟩
    · rintro ⟨_, _, rfl, hσ⟩
      exact congrArg (Machine.Record.cl C.state) hσ

lemma classicalNext_inj_on_record (p : M.Q) (σ : M.T → Sym)
    (C₁ C₂ : M.Config)
    (h₁ : C₁.record = Machine.Record.cl p σ) (h₂ : C₂.record = Machine.Record.cl p σ)
    (heq : C₁.classicalNext = C₂.classicalNext) : C₁ = C₂ := by
  rcases (record_cl_iff C₁ p σ).mp h₁ with ⟨_, _, hs₁, hm₁⟩
  rcases (record_cl_iff C₂ p σ).mp h₂ with ⟨_, _, hs₂, hm₂⟩
  have hhead : C₁.head = C₂.head := by
    funext t
    have ht := congr_fun (congrArg Machine.Config.head heq) t
    simp only [Machine.Config.classicalNext, hs₁, hs₂, hm₁, hm₂] at ht
    omega
  have hcont : C₁.cont = C₂.cont := by
    funext t z
    have htz := congr_fun (congr_fun (congrArg Machine.Config.cont heq) t) z
    simp only [Machine.Config.classicalNext, hs₁, hs₂, hm₁, hm₂] at htz
    by_cases hact : t ∈ M.act p
    · simp only [hact, ↓reduceIte, hhead] at htz
      by_cases hz : z = C₂.head t
      · subst hz
        have hsc₁ : C₁.scanned t = σ t := by
          have := congr_fun hm₁ t
          simpa [Machine.mask, hact] using this
        have hsc₂ : C₂.scanned t = σ t := by
          have := congr_fun hm₂ t
          simpa [Machine.mask, hact] using this
        calc
          C₁.cont t (C₂.head t) = C₁.cont t (C₁.head t) := by rw [hhead]
          _ = C₁.scanned t := rfl
          _ = σ t := hsc₁
          _ = C₂.scanned t := hsc₂.symm
          _ = C₂.cont t (C₂.head t) := rfl
      · simpa [Function.update, hz] using htz
    · simpa [hact] using htz
  cases C₁; cases C₂
  simp only at hs₁ hs₂ hhead hcont
  subst hs₁; subst hs₂; subst hhead; subst hcont
  rfl

lemma stepBasis_orthonormal_on_record (hM : M.Valid) (r : M.Record)
    (C₁ C₂ : M.Config) (h₁ : C₁.record = r) (h₂ : C₂.record = r) :
    inner C₁.stepBasis C₂.stepBasis = if C₁ = C₂ then 1 else 0 := by
  cases r with
  | fn p =>
      rcases (record_fn_iff C₁ p).mp h₁ with ⟨hf₁, _⟩
      rcases (record_fn_iff C₂ p).mp h₂ with ⟨hf₂, _⟩
      simp [Machine.Config.stepBasis, hf₁, hf₂, inner_single_single]
  | cl p σ =>
      rcases (record_cl_iff C₁ p σ).mp h₁ with ⟨hf₁, hg₁, _, _⟩
      rcases (record_cl_iff C₂ p σ).mp h₂ with ⟨hf₂, hg₂, _, _⟩
      simp only [Machine.Config.stepBasis, hf₁, hg₁, hf₂, hg₂, Bool.false_eq_true, ↓reduceIte,
        inner_single_single]
      have hiff : C₁.classicalNext = C₂.classicalNext ↔ C₁ = C₂ :=
        ⟨classicalNext_inj_on_record p σ C₁ C₂ h₁ h₂, fun h => by rw [h]⟩
      simp [hiff]
  | gt p =>
      rcases (record_gt_iff C₁ p).mp h₁ with ⟨hf₁, hg₁, hs₁⟩
      rcases (record_gt_iff C₂ p).mp h₂ with ⟨hf₂, hg₂, hs₂⟩
      have hgp : M.IsGateState p := ⟨hs₁ ▸ hf₁, hs₁ ▸ hg₁⟩
      have htp : Function.Injective (M.gtapes p) := hM.gate_inj p hgp
      simp only [Machine.Config.stepBasis, hf₁, hg₁, hf₂, hg₂, Bool.false_eq_true, ↓reduceIte]
      dsimp only [Machine.Config.gateImage]
      rw [hs₁, hs₂]
      set tp := M.gtapes p
      let g := M.gate p
      let mv : M.Config → (M.T → ℤ → Sym) → M.Config := fun C c =>
        { state := M.gnext p, cont := c, head := fun t => C.head t + (M.gmove p t).toInt }
      have hmv_head : ∀ C₁' C₂' c₁ c₂, mv C₁' c₁ = mv C₂' c₂ → C₁'.head = C₂'.head := by
        intro C₁' C₂' c₁ c₂ h
        funext t
        have ht := congr_fun (congrArg Machine.Config.head h) t
        simp only [mv] at ht
        omega
      have hmv_cont : ∀ C₁' C₂' c₁ c₂, mv C₁' c₁ = mv C₂' c₂ → c₁ = c₂ :=
        fun _ _ _ _ h => congrArg Machine.Config.cont h
      by_cases hb₁ : ∀ i : Fin (M.gate p).arity, C₁.scanned (tp i) = Sym.b0 ∨ C₁.scanned (tp i) = Sym.b1
      · by_cases hb₂ : ∀ i : Fin (M.gate p).arity, C₂.scanned (tp i) = Sym.b0 ∨ C₂.scanned (tp i) = Sym.b1
        · -- Both C₁ and C₂ scan bits on all active qubit tapes
          rw [if_pos hb₁, if_pos hb₂]
          rw [inner_sum_left]
          have hterm : ∀ ζ₁ : Fin g.arity → Bool,
              inner (Finsupp.single (mv C₁ (C₁.writeBits tp ζ₁))
                  (g.amp ζ₁ fun i => decide (C₁.scanned (tp i) = Sym.b1)))
                (∑ ζ₂ : Fin g.arity → Bool,
                  Finsupp.single (mv C₂ (C₂.writeBits tp ζ₂))
                    (g.amp ζ₂ fun i => decide (C₂.scanned (tp i) = Sym.b1))) =
              ∑ ζ₂ : Fin g.arity → Bool,
                if mv C₁ (C₁.writeBits tp ζ₁) = mv C₂ (C₂.writeBits tp ζ₂) then
                  star (g.amp ζ₁ fun i => decide (C₁.scanned (tp i) = Sym.b1)) *
                    g.amp ζ₂ fun i => decide (C₂.scanned (tp i) = Sym.b1)
                else 0 := by
            intro ζ₁
            rw [inner_sum_right]
            refine Finset.sum_congr rfl fun ζ₂ _ => ?_
            rw [inner_single_single]
          change (∑ ζ₁ : Fin g.arity → Bool,
              inner (Finsupp.single (mv C₁ (C₁.writeBits tp ζ₁))
                  (g.amp ζ₁ fun i => decide (C₁.scanned (tp i) = Sym.b1)))
                (∑ ζ₂ : Fin g.arity → Bool,
                  Finsupp.single (mv C₂ (C₂.writeBits tp ζ₂))
                    (g.amp ζ₂ fun i => decide (C₂.scanned (tp i) = Sym.b1)))) = _
          simp_rw [hterm]
          by_cases hagree : C₁.head = C₂.head ∧
              ∀ t z, (∀ i, tp i = t → z ≠ C₁.head (tp i)) → C₁.cont t z = C₂.cont t z
          · rcases hagree with ⟨hhead, hoff⟩
            have hwb_eq : ∀ ζ : Fin g.arity → Bool, C₁.writeBits tp ζ = C₂.writeBits tp ζ := by
              intro ζ
              funext t z
              by_cases hex : ∃ i, tp i = t ∧ z = C₁.head (tp i)
              · rcases hex with ⟨i, rfl, rfl⟩
                rw [writeBits_at C₁ tp htp ζ i, hhead, writeBits_at C₂ tp htp ζ i]
              · push Not at hex
                rw [writeBits_ne_cell C₁ tp ζ t z hex,
                    writeBits_ne_cell C₂ tp ζ t z (fun i hi => by rw [← hhead]; exact hex i hi)]
                exact hoff t z hex
            have hmv_iff : ∀ ζ₁ ζ₂, mv C₁ (C₁.writeBits tp ζ₁) = mv C₂ (C₂.writeBits tp ζ₂) ↔
                ζ₁ = ζ₂ := by
              intro ζ₁ ζ₂
              constructor
              · intro h
                have hc : C₁.writeBits tp ζ₁ = C₂.writeBits tp ζ₂ :=
                  congrArg Machine.Config.cont h
                rw [← hwb_eq ζ₂] at hc
                exact writeBits_inj C₁ tp htp hc
              · rintro rfl
                simp [mv, hhead, hwb_eq]
            simp only [hmv_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            rw [gate_amp_orthonormal]
            have hbit_iff : (fun i => decide (C₁.scanned (tp i) = Sym.b1)) =
                (fun i => decide (C₂.scanned (tp i) = Sym.b1)) ↔ C₁ = C₂ := by
              constructor
              · intro hb
                have hcont : C₁.cont = C₂.cont := by
                  funext t z
                  by_cases hex : ∃ i, tp i = t ∧ z = C₁.head (tp i)
                  · rcases hex with ⟨i, rfl, rfl⟩
                    have hbi := congr_fun hb i
                    have hsc₁ : C₁.cont (tp i) (C₁.head (tp i)) = C₁.scanned (tp i) := rfl
                    have hsc₂ : C₂.cont (tp i) (C₁.head (tp i)) = C₂.scanned (tp i) := by
                      rw [hhead]; rfl
                    rw [hsc₁, hsc₂]
                    rcases hb₁ i with h0₁ | h1₁ <;> rcases hb₂ i with h0₂ | h1₂
                    · rw [h0₁, h0₂]
                    · simp [h0₁, h1₂] at hbi
                    · simp [h1₁, h0₂] at hbi
                    · rw [h1₁, h1₂]
                  · push Not at hex
                    exact hoff t z hex
                cases C₁; cases C₂
                simp only at hs₁ hs₂ hhead hcont
                subst hs₁; subst hs₂; subst hhead; subst hcont
                rfl
              · rintro rfl; rfl
            by_cases hC : C₁ = C₂
            · simp [hC]
            · have hne : (fun i => decide (C₁.scanned (tp i) = Sym.b1)) ≠
                  (fun i => decide (C₂.scanned (tp i) = Sym.b1)) := mt hbit_iff.mp hC
              simp only [hC, ↓reduceIte]
              exact if_neg hne
          · -- C₁ and C₂ disagree either on head or on some off-active cell
            have hne_cfg : C₁ ≠ C₂ := by
              rintro rfl
              exact hagree ⟨rfl, fun _ _ _ => rfl⟩
            have hdisj : ∀ ζ₁ ζ₂, mv C₁ (C₁.writeBits tp ζ₁) ≠ mv C₂ (C₂.writeBits tp ζ₂) := by
              intro ζ₁ ζ₂ h
              apply hagree
              have hhead := hmv_head C₁ C₂ _ _ h
              refine ⟨hhead, fun t z hz => ?_⟩
              have htz := congr_fun (congr_fun (hmv_cont C₁ C₂ _ _ h) t) z
              rw [writeBits_ne_cell C₁ tp ζ₁ t z hz,
                  writeBits_ne_cell C₂ tp ζ₂ t z (fun i hi => by rw [← hhead]; exact hz i hi)] at htz
              exact htz
            simp [hne_cfg, hdisj]
        · -- C₁ scans bits, C₂ does not
          rw [if_pos hb₁, if_neg hb₂]
          have hne_cfg : C₁ ≠ C₂ := by rintro rfl; exact hb₂ hb₁
          rw [inner_sum_left]
          have hzero : ∀ ζ₁ : Fin g.arity → Bool,
              inner (Finsupp.single (mv C₁ (C₁.writeBits tp ζ₁))
                  (g.amp ζ₁ fun i => decide (C₁.scanned (tp i) = Sym.b1)))
                (Finsupp.single (mv C₂ C₂.cont) 1) = 0 := by
            intro ζ₁
            rw [inner_single_single]
            have hne : mv C₁ (C₁.writeBits tp ζ₁) ≠ mv C₂ C₂.cont := by
              intro h
              have hhead := hmv_head C₁ C₂ _ _ h
              apply hb₂
              intro i
              have hi := congr_fun (congr_fun (hmv_cont C₁ C₂ _ _ h) (tp i)) (C₁.head (tp i))
              rw [writeBits_at C₁ tp htp ζ₁ i, hhead] at hi
              change C₂.scanned (tp i) = Sym.b0 ∨ C₂.scanned (tp i) = Sym.b1
              rw [Machine.Config.scanned, ← hi]
              cases ζ₁ i <;> simp [Sym.ofBit]
            simp [hne]
          change (∑ ζ₁ : Fin g.arity → Bool,
              inner (Finsupp.single (mv C₁ (C₁.writeBits tp ζ₁))
                  (g.amp ζ₁ fun i => decide (C₁.scanned (tp i) = Sym.b1)))
                (Finsupp.single (mv C₂ C₂.cont) 1)) = _
          simp [hne_cfg, hzero]
      · by_cases hb₂ : ∀ i : Fin (M.gate p).arity, C₂.scanned (tp i) = Sym.b0 ∨ C₂.scanned (tp i) = Sym.b1
        · -- C₁ does not scan bits, C₂ does
          rw [if_neg hb₁, if_pos hb₂]
          have hne_cfg : C₁ ≠ C₂ := by rintro rfl; exact hb₁ hb₂
          rw [inner_sum_right]
          have hzero : ∀ ζ₂ : Fin g.arity → Bool,
              inner (Finsupp.single (mv C₁ C₁.cont) 1)
                (Finsupp.single (mv C₂ (C₂.writeBits tp ζ₂))
                  (g.amp ζ₂ fun i => decide (C₂.scanned (tp i) = Sym.b1))) = 0 := by
            intro ζ₂
            rw [inner_single_single]
            have hne : mv C₁ C₁.cont ≠ mv C₂ (C₂.writeBits tp ζ₂) := by
              intro h
              have hhead := hmv_head C₁ C₂ _ _ h
              apply hb₁
              intro i
              have hi := congr_fun (congr_fun (hmv_cont C₁ C₂ _ _ h) (tp i)) (C₂.head (tp i))
              rw [writeBits_at C₂ tp htp ζ₂ i, ← hhead] at hi
              change C₁.scanned (tp i) = Sym.b0 ∨ C₁.scanned (tp i) = Sym.b1
              rw [Machine.Config.scanned, hi]
              cases ζ₂ i <;> simp [Sym.ofBit]
            simp [hne]
          change (∑ ζ₂ : Fin g.arity → Bool,
              inner (Finsupp.single (mv C₁ C₁.cont) 1)
                (Finsupp.single (mv C₂ (C₂.writeBits tp ζ₂))
                  (g.amp ζ₂ fun i => decide (C₂.scanned (tp i) = Sym.b1)))) = _
          simp [hne_cfg, hzero]
        · -- Neither C₁ nor C₂ scans bits
          rw [if_neg hb₁, if_neg hb₂]
          change inner (Finsupp.single (mv C₁ C₁.cont) 1) (Finsupp.single (mv C₂ C₂.cont) 1) = _
          rw [inner_single_single]
          have hiff : mv C₁ C₁.cont = mv C₂ C₂.cont ↔ C₁ = C₂ := by
            constructor
            · intro h
              have hhead := hmv_head C₁ C₂ _ _ h
              have hcont : C₁.cont = C₂.cont := hmv_cont C₁ C₂ _ _ h
              cases C₁; cases C₂
              simp only at hs₁ hs₂ hhead hcont
              subst hs₁; subst hs₂; subst hhead; subst hcont
              rfl
            · rintro rfl; rfl
          simp [hiff]

/-! ### Part (i) and Part (ii) -/

lemma part_i (hM : M.Valid) (φ : M.Config →₀ ℂ) (r : M.Record) :
    M.sqNorm (M.step (M.proj r φ)) = M.sqNorm (M.proj r φ) := by
  refine sqNorm_step_of_orthonormal (M.proj r φ) fun C₁ h₁ C₂ h₂ => ?_
  have hr₁ : C₁.record = r := by
    have h : φ C₁ ≠ 0 ∧ C₁.record = r := by
      simpa [Machine.proj, Finsupp.mem_support_iff] using h₁
    exact h.2
  have hr₂ : C₂.record = r := by
    have h : φ C₂ ≠ 0 ∧ C₂.record = r := by
      simpa [Machine.proj, Finsupp.mem_support_iff] using h₂
    exact h.2
  exact stepBasis_orthonormal_on_record hM r C₁ C₂ hr₁ hr₂

lemma sqNorm_proj_eq_sum_filter (φ : M.Config →₀ ℂ) (r : M.Record) :
    M.sqNorm (M.proj r φ) = ∑ C ∈ φ.support with C.record = r, ‖φ C‖ ^ 2 := by
  unfold Machine.sqNorm Machine.proj Finsupp.sum
  have hsup : (φ.filter fun C => C.record = r).support =
      φ.support.filter (fun C => C.record = r) := by
    ext C
    simp [Finsupp.mem_support_iff]
  rw [hsup]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hr : C.record = r := (Finset.mem_filter.mp hC).2
  simp [hr]

lemma part_ii_step (hM : M.Valid) (φ : M.Config →₀ ℂ) :
    ∑ r ∈ φ.support.image Machine.Config.record, M.sqNorm (M.step (M.proj r φ)) = M.sqNorm φ := by
  calc
    ∑ r ∈ φ.support.image Machine.Config.record, M.sqNorm (M.step (M.proj r φ))
        = ∑ r ∈ φ.support.image Machine.Config.record, M.sqNorm (M.proj r φ) := by
          refine Finset.sum_congr rfl fun r _ => part_i hM φ r
    _ = ∑ r ∈ φ.support.image Machine.Config.record,
          ∑ C ∈ φ.support with C.record = r, ‖φ C‖ ^ 2 := by
          refine Finset.sum_congr rfl fun r _ => sqNorm_proj_eq_sum_filter φ r
    _ = ∑ C ∈ φ.support, ‖φ C‖ ^ 2 := by
          exact Finset.sum_fiberwise_of_maps_to
            (fun C hC => Finset.mem_image_of_mem _ hC) (fun C => ‖φ C‖ ^ 2)
    _ = M.sqNorm φ := rfl

lemma branch_append_singleton (x : List Bool) (ρ : List M.Record) (r : M.Record) :
    M.branch x (ρ ++ [r]) = M.step (M.proj r (M.branch x ρ)) := by
  simp [Machine.branch, List.foldl_append]

lemma part_ii_ext (hM : M.Valid) (x : List Bool) (ρ : List M.Record) (u : ℕ) :
    ∑ ν ∈ M.extSeqs x ρ u, M.sqNorm (M.branch x (ρ ++ ν)) = M.sqNorm (M.branch x ρ) := by
  induction u with
  | zero =>
      simp [Machine.extSeqs]
  | succ u ih =>
      unfold Machine.extSeqs
      rw [Finset.sum_biUnion]
      · calc
          ∑ ν ∈ M.extSeqs x ρ u,
              ∑ μ ∈ (M.nextRecords x (ρ ++ ν)).image (fun r => ν ++ [r]),
                M.sqNorm (M.branch x (ρ ++ μ))
              = ∑ ν ∈ M.extSeqs x ρ u,
                  ∑ r ∈ M.nextRecords x (ρ ++ ν),
                    M.sqNorm (M.branch x (ρ ++ (ν ++ [r]))) := by
                refine Finset.sum_congr rfl fun ν _ => ?_
                rw [Finset.sum_image]
                intro r₁ _ r₂ _ h
                simpa using h
          _ = ∑ ν ∈ M.extSeqs x ρ u, M.sqNorm (M.branch x (ρ ++ ν)) := by
                refine Finset.sum_congr rfl fun ν _ => ?_
                simp_rw [← List.append_assoc, branch_append_singleton]
                exact part_ii_step hM (M.branch x (ρ ++ ν))
          _ = M.sqNorm (M.branch x ρ) := ih
      · intro ν₁ _ ν₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro μ hμ₁ hμ₂
        rcases Finset.mem_image.mp hμ₁ with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hμ₂ with ⟨r₂, _, hEq⟩
        have hν : ν₁ = ν₂ := by
          have := congrArg List.dropLast hEq
          simpa using this.symm
        exact hne hν

lemma part_ii_recSeqs (hM : M.Valid) (x : List Bool) (s : ℕ) :
    ∑ ρ ∈ M.recSeqs x s, M.sqNorm (M.branch x ρ) = 1 := by
  have h := part_ii_ext hM x [] s
  simpa [Machine.recSeqs, Machine.branch, Machine.sqNorm] using h

/-! ### Part (iii): Classical agreement across the support of a branch vector -/

def ClassicalAgree (v : M.Config →₀ ℂ) : Prop :=
  ∀ C ∈ v.support, ∀ C' ∈ v.support,
    C.state = C'.state ∧ C.head = C'.head ∧
      ∀ t, M.kind t = TapeKind.classical → C.cont t = C'.cont t

lemma mem_support_step_exists (v : M.Config →₀ ℂ) {C : M.Config}
    (hC : C ∈ (M.step v).support) :
    ∃ D ∈ v.support, C ∈ D.stepBasis.support := by
  by_contra h
  push Not at h
  have hzero : (M.step v) C = 0 := by
    have hstep : M.step v = ∑ D ∈ v.support, v D • D.stepBasis := by
      simp [Machine.step, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hstep, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun D hD => ?_
    have hDC : D.stepBasis C = 0 := Finsupp.notMem_support_iff.mp (h D hD)
    simp [hDC]
  exact Finsupp.mem_support_iff.mp hC hzero

lemma mem_support_gateImage (hM : M.Valid) {D C : M.Config} (hgp : M.IsGateState D.state)
    (hC : C ∈ D.gateImage.support) :
    C.state = M.gnext D.state ∧
      C.head = (fun t => D.head t + (M.gmove D.state t).toInt) ∧
      ∀ t, M.kind t = TapeKind.classical → C.cont t = D.cont t := by
  dsimp only [Machine.Config.gateImage] at hC
  split_ifs at hC with hb
  · have hne : (∑ ζ' : Fin (M.gate D.state).arity → Bool,
        Finsupp.single
          { state := M.gnext D.state
            cont := D.writeBits (M.gtapes D.state) ζ'
            head := fun t => D.head t + (M.gmove D.state t).toInt }
          ((M.gate D.state).amp ζ' fun i => decide (D.scanned (M.gtapes D.state i) = Sym.b1))) C ≠ 0 :=
      Finsupp.mem_support_iff.mp hC
    rw [Finsupp.finsetSum_apply] at hne
    obtain ⟨ζ', _, hζ'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hEq : C = { state := M.gnext D.state
                     cont := D.writeBits (M.gtapes D.state) ζ'
                     head := fun t => D.head t + (M.gmove D.state t).toInt } := by
      by_contra hneC
      exact hζ' (by simp [Ne.symm hneC])
    rw [hEq]
    refine ⟨rfl, rfl, fun t ht => ?_⟩
    refine writeBits_ne_tape D (M.gtapes D.state) ζ' t fun i hi => ?_
    have hq := hM.gate_qubit D.state hgp i
    rw [hi, ht] at hq
    cases hq
  · have hEq : C = { state := M.gnext D.state
                     cont := D.cont
                     head := fun t => D.head t + (M.gmove D.state t).toInt } := by
      have hne := Finsupp.mem_support_iff.mp hC
      by_contra hneC
      exact hne (by simp [Ne.symm hneC])
    rw [hEq]
    exact ⟨rfl, rfl, fun _ _ => rfl⟩

lemma classicalAgree_step_proj (hM : M.Valid) {v : M.Config →₀ ℂ}
    (hv : ClassicalAgree v) (r : M.Record) :
    ClassicalAgree (M.step (M.proj r v)) := by
  intro C hC C' hC'
  obtain ⟨D, hD, hCD⟩ := mem_support_step_exists (M.proj r v) hC
  obtain ⟨D', hD', hCD'⟩ := mem_support_step_exists (M.proj r v) hC'
  have hDv : D ∈ v.support := by
    have := Finsupp.mem_support_iff.mp hD
    simp only [Machine.proj, Finsupp.filter_apply] at this
    split_ifs at this with h
    · exact Finsupp.mem_support_iff.mpr this
    · exact absurd rfl this
  have hDv' : D' ∈ v.support := by
    have := Finsupp.mem_support_iff.mp hD'
    simp only [Machine.proj, Finsupp.filter_apply] at this
    split_ifs at this with h
    · exact Finsupp.mem_support_iff.mpr this
    · exact absurd rfl this
  have hDr : D.record = r := by
    have := Finsupp.mem_support_iff.mp hD
    simp only [Machine.proj, Finsupp.filter_apply] at this
    by_contra hne
    simp [hne] at this
  have hDr' : D'.record = r := by
    have := Finsupp.mem_support_iff.mp hD'
    simp only [Machine.proj, Finsupp.filter_apply] at this
    by_contra hne
    simp [hne] at this
  rcases hv D hDv D' hDv' with ⟨hDs, hDh, hDc⟩
  cases r with
  | fn p =>
      rcases (record_fn_iff D p).mp hDr with ⟨hf, _⟩
      rcases (record_fn_iff D' p).mp hDr' with ⟨hf', _⟩
      simp only [Machine.Config.stepBasis, hf, ↓reduceIte, Finsupp.mem_support_iff,
        Finsupp.single_apply] at hCD
      simp only [Machine.Config.stepBasis, hf', ↓reduceIte, Finsupp.mem_support_iff,
        Finsupp.single_apply] at hCD'
      have hCeq : C = D := by by_contra hne; exact hCD (by simp [Ne.symm hne])
      have hCeq' : C' = D' := by by_contra hne; exact hCD' (by simp [Ne.symm hne])
      subst hCeq; subst hCeq'
      exact ⟨hDs, hDh, hDc⟩
  | cl p σ =>
      rcases (record_cl_iff D p σ).mp hDr with ⟨hf, hg, hs, hm⟩
      rcases (record_cl_iff D' p σ).mp hDr' with ⟨hf', hg', hs', hm'⟩
      simp only [Machine.Config.stepBasis, hf, hg, Bool.false_eq_true, ↓reduceIte,
        Finsupp.mem_support_iff, Finsupp.single_apply] at hCD
      simp only [Machine.Config.stepBasis, hf', hg', Bool.false_eq_true, ↓reduceIte,
        Finsupp.mem_support_iff, Finsupp.single_apply] at hCD'
      have hCeq : C = D.classicalNext := by by_contra hne; exact hCD (by simp [Ne.symm hne])
      have hCeq' : C' = D'.classicalNext := by by_contra hne; exact hCD' (by simp [Ne.symm hne])
      subst hCeq; subst hCeq'
      refine ⟨?_, ?_, ?_⟩
      · simp [Machine.Config.classicalNext, hs, hs', hm, hm']
      · funext t
        simp [Machine.Config.classicalNext, hs, hs', hm, hm', hDh]
      · intro t ht
        simp [Machine.Config.classicalNext, hs, hs', hm, hm', hDh, hDc t ht]
  | gt p =>
      rcases (record_gt_iff D p).mp hDr with ⟨hf, hg, hs⟩
      rcases (record_gt_iff D' p).mp hDr' with ⟨hf', hg', hs'⟩
      simp only [Machine.Config.stepBasis, hf, hg, Bool.false_eq_true, ↓reduceIte] at hCD
      simp only [Machine.Config.stepBasis, hf', hg', Bool.false_eq_true, ↓reduceIte] at hCD'
      rcases mem_support_gateImage hM ⟨hf, hg⟩ hCD with ⟨hCs, hCh, hCc⟩
      rcases mem_support_gateImage hM ⟨hf', hg'⟩ hCD' with ⟨hCs', hCh', hCc'⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hCs, hCs', hDs]
      · rw [hCh, hCh', hDs, hDh]
      · intro t ht
        rw [hCc t ht, hCc' t ht, hDc t ht]

lemma part_iii (hM : M.Valid) (x : List Bool) (ρ : List M.Record) :
    ClassicalAgree (M.branch x ρ) := by
  induction ρ using List.reverseRecOn with
  | nil =>
      intro C hC C' hC'
      have hCeq : C = M.initConfig x := by
        have h := Finsupp.mem_support_iff.mp hC
        simp only [Machine.branch, List.foldl_nil, Finsupp.single_apply] at h
        by_contra hne
        exact h (by simp [Ne.symm hne])
      have hCeq' : C' = M.initConfig x := by
        have h := Finsupp.mem_support_iff.mp hC'
        simp only [Machine.branch, List.foldl_nil, Finsupp.single_apply] at h
        by_contra hne
        exact h (by simp [Ne.symm hne])
      subst hCeq; subst hCeq'
      exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | append_singleton ρ r ih =>
      rw [branch_append_singleton]
      exact classicalAgree_step_proj hM ih r

end QuantumKtSoI_Lemma33_Aux

theorem solution (M : Machine) (hM : M.Valid) (x : List Bool) :
    (∀ φ : M.Config →₀ ℂ, ∀ r : M.Record,
        M.sqNorm (M.step (M.proj r φ)) = M.sqNorm (M.proj r φ)) ∧
      (∀ φ : M.Config →₀ ℂ,
        ∑ r ∈ φ.support.image Machine.Config.record, M.sqNorm (M.step (M.proj r φ)) =
          M.sqNorm φ) ∧
      (∀ s : ℕ, ∑ ρ ∈ M.recSeqs x s, M.sqNorm (M.branch x ρ) = 1) ∧
      (∀ (ρ : List M.Record) (u : ℕ),
        ∑ ν ∈ M.extSeqs x ρ u, M.sqNorm (M.branch x (ρ ++ ν)) = M.sqNorm (M.branch x ρ)) ∧
      ∀ ρ : List M.Record, M.branch x ρ ≠ 0 →
        ∀ C ∈ (M.branch x ρ).support, ∀ C' ∈ (M.branch x ρ).support,
          C.state = C'.state ∧ C.head = C'.head ∧
            ∀ t, M.kind t = TapeKind.classical → C.cont t = C'.cont t :=
  ⟨QuantumKtSoI_Lemma33_Aux.part_i hM,
   QuantumKtSoI_Lemma33_Aux.part_ii_step hM,
   QuantumKtSoI_Lemma33_Aux.part_ii_recSeqs hM x,
   QuantumKtSoI_Lemma33_Aux.part_ii_ext hM x,
   fun ρ _ => QuantumKtSoI_Lemma33_Aux.part_iii hM x ρ⟩
