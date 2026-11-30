-- Prove2me | Definitions.hex_19.hex_bd.Def_ZLIPPadding_Padding_Red_A
-- name    : ZLIPPadding_Padding_Red_A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:26:57.536703+00:00
-- url     : https://prove2.me/theorems/19bde558-4cc8-4df2-afab-1e964dd8fb93
-- title:
--   Dimension padding (Thm 7.1): bit-machine semantics, structured code and TM2 compilation
-- statement:
--   Execution infrastructure for the reduction programs of Theorem 7.1. For the bit machine of the statement (stack registers, instructions push/pop/coin/query/halt, structural bit cost $(|P|+1)$ per step plus $(|w|+1)^3+|\mathrm{enc}(q)|$ per oracle call) it develops:
--
--   1. iteration of a stopped Markov kernel and the reduction of configurations to *views* (program counter, registers, output, requests and query cost), with the identity $\mathrm{bitCost}=(|P|+1)\,\mathrm{ticks}+\mathrm{qcost}$ and the trace bound;
--   2. a compiler from structured statements (branches, loops, jumps) to instructions with exact step counts;
--   3. a compiler from Mathlib's finite multi-stack Turing machines (TM2) into bit-stack code, simulating $m$ machine steps in $O(m+|w|+|\mathrm{out}|)$ instructions;
--   4. inlining of a query-free foreign program with renamed registers;
--   5. the abstract event-loop semantics (controller outputs: halt, oracle query, randomizer call, dimension call, coin, unary conversion).
--
--   **Formalization Note** Supporting library module (definitions together with their proofs), one of five units whose union proves Theorem 7.1 (`ZLIPPadding.Padding.dimension_padding_reduction`) in the platform's bit-machine model.
-- source:
--   S. Jiang, On ZLIP: Combinatorial Structures and Reduction to sqrt(n)-ZSVP, Section 7 (dimension padding), Theorem 7.1 and its proof (Sections 7.1-7.6); this unit is part of the machine-checked proof of the platform theorem ZLIPPadding.Padding.dimension_padding_reduction.

import Definitions.hex_76.hex_ec.Def_ZLIPPadding_Padding_BitMachine
section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ZLIPPadding.Padding.ZL
open ZLIPPadding.Padding
noncomputable section
open Classical
theorem pmf_bind_congr {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]
theorem pmf_bind_eq_self {α : Type} (p : PMF α) (f : α → PMF α)
    (h : ∀ a ∈ p.support, f a = PMF.pure a) : p.bind f = p := by
  rw [pmf_bind_congr p f PMF.pure h, PMF.bind_pure]
section Kernel
variable {α : Type} (K : α → PMF α)
def kstep (S : Set α) (a : α) : PMF α := if a ∈ S then PMF.pure a else K a
def kexec (S : Set α) : ℕ → α → PMF α
  | 0, a => PMF.pure a
  | t + 1, a => (kstep K S a).bind (kexec S t)
def KStopped (S : Set α) (a : α) : Prop := a ∈ S ∨ K a = PMF.pure a
variable {K}
theorem kstep_of_stopped {S : Set α} {a : α} (h : KStopped K S a) : kstep K S a = PMF.pure a := by
  unfold kstep
  rcases h with h | h
  · simp [h]
  · split_ifs <;> simp [h]
theorem kstep_of_not_mem {S : Set α} {a : α} (h : a ∉ S) : kstep K S a = K a := by
  unfold kstep; simp [h]
theorem kexec_zero (S : Set α) (a : α) : kexec K S 0 a = PMF.pure a := rfl
theorem kexec_succ (S : Set α) (t : ℕ) (a : α) :
    kexec K S (t + 1) a = (kstep K S a).bind (kexec K S t) := rfl
theorem kexec_of_stopped {S : Set α} {a : α} (h : KStopped K S a) (t : ℕ) :
    kexec K S t a = PMF.pure a := by
  induction t with
  | zero => rfl
  | succ t ih => rw [kexec_succ, kstep_of_stopped h, PMF.pure_bind, ih]
theorem kexec_add (S : Set α) (t₁ t₂ : ℕ) (a : α) :
    kexec K S (t₁ + t₂) a = (kexec K S t₁ a).bind (kexec K S t₂) := by
  induction t₁ generalizing a with
  | zero => simp [kexec_zero]
  | succ t ih =>
    rw [show t + 1 + t₂ = (t + t₂) + 1 by omega, kexec_succ, kexec_succ, PMF.bind_bind]
    congr 1; funext c1; exact ih c1
def KAllStopped (K : α → PMF α) (S : Set α) (t : ℕ) (a : α) : Prop :=
  ∀ a' ∈ (kexec K S t a).support, KStopped K S a'
theorem kexec_stable {S : Set α} {t : ℕ} {a : α}
    (h : KAllStopped K S t a) {t' : ℕ} (ht : t ≤ t') :
    kexec K S t' a = kexec K S t a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [kexec_add]
  exact pmf_bind_eq_self _ _ fun c' hc' => kexec_of_stopped (h c' hc') d
theorem support_kexec_mono {S : Set α} {t : ℕ} {a a1 : α}
    (hc : a ∉ S) (hc1 : a1 ∈ (K a).support) :
    (kexec K S t a1).support ⊆ (kexec K S (t + 1) a).support := by
  intro x hx
  rw [kexec_succ, kstep_of_not_mem hc, PMF.mem_support_bind_iff]
  exact ⟨a1, hc1, hx⟩
theorem kexec_split {S S' : Set α} (hSS : S' ⊆ S) (t₁ t₂ : ℕ) (a : α)
    (h₁ : KAllStopped K S t₁ a)
    (h₂ : ∀ a' ∈ (kexec K S t₁ a).support, KAllStopped K S' t₂ a') :
    kexec K S' (t₁ + t₂) a = (kexec K S t₁ a).bind (kexec K S' t₂) := by
  induction t₁ generalizing a with
  | zero => simp [kexec_zero]
  | succ t ih =>
    by_cases hc : a ∈ S
    · have hcst : KStopped K S a := Or.inl hc
      rw [kexec_of_stopped hcst, PMF.pure_bind]
      have hcs : a ∈ (kexec K S (t + 1) a).support := by
        rw [kexec_of_stopped hcst]; simp
      have hst := h₂ a hcs
      rw [Nat.add_comm, kexec_add]
      exact pmf_bind_eq_self _ _ fun c' hc' => kexec_of_stopped (hst c' hc') _
    · have hcS' : a ∉ S' := fun h => hc (hSS h)
      rw [show t + 1 + t₂ = (t + t₂) + 1 by omega, kexec_succ, kexec_succ, PMF.bind_bind,
        kstep_of_not_mem hc, kstep_of_not_mem hcS']
      refine pmf_bind_congr _ _ _ fun c1 hc1 => ?_
      exact ih c1 (fun x hx => h₁ x (support_kexec_mono hc hc1 hx))
        (fun x hx => h₂ x (support_kexec_mono hc hc1 hx))
theorem kexec_shrink {S S' : Set α} (hSS : S' ⊆ S) (t : ℕ) (a : α)
    (h : ∀ a' ∈ (kexec K S t a).support, KStopped K S' a') :
    kexec K S' t a = kexec K S t a := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    by_cases hc : a ∈ S
    · have hcst : KStopped K S a := Or.inl hc
      have hcs : a ∈ (kexec K S (t + 1) a).support := by
        rw [kexec_of_stopped hcst]; simp
      have h' := h a hcs
      rw [kexec_of_stopped hcst, kexec_of_stopped h']
    · have hcS' : a ∉ S' := fun h => hc (hSS h)
      rw [kexec_succ, kexec_succ, kstep_of_not_mem hc, kstep_of_not_mem hcS']
      refine pmf_bind_congr _ _ _ fun c1 hc1 => ?_
      exact ih c1 (fun x hx => h x (support_kexec_mono hc hc1 hx))
theorem kexec_map {β : Type} {L : β → PMF β} (f : α → β) (S : Set α) (LS : Set β)
    (I : α → Prop) (hI : ∀ a, I a → ∀ a' ∈ (K a).support, I a')
    (hS : ∀ a, a ∈ S ↔ f a ∈ LS) (hK : ∀ a, I a → a ∉ S → (K a).map f = L (f a))
    (t : ℕ) (a : α) (ha : I a) : (kexec K S t a).map f = kexec L LS t (f a) := by
  induction t generalizing a with
  | zero => simp [kexec_zero, PMF.pure_map]
  | succ t ih =>
    rw [kexec_succ, PMF.map_bind, kexec_succ]
    unfold kstep
    by_cases hc : a ∈ S
    · have hc' : f a ∈ LS := (hS a).1 hc
      simp only [hc, hc', ↓reduceIte, PMF.pure_bind]
      exact ih a ha
    · have hc' : f a ∉ LS := fun h => hc ((hS a).2 h)
      simp only [hc, hc', ↓reduceIte]
      rw [← hK a ha hc, PMF.bind_map]
      exact pmf_bind_congr _ _ _ fun c1 hc1 => ih c1 (hI a ha c1 hc1)
theorem kexec_inv (S : Set α) (I : α → Prop) (hI : ∀ a, I a → ∀ a' ∈ (K a).support, I a')
    (t : ℕ) (a : α) (ha : I a) : ∀ a' ∈ (kexec K S t a).support, I a' := by
  induction t generalizing a with
  | zero => intro a' h; simp [kexec_zero] at h; subst h; exact ha
  | succ t ih =>
    intro a' h
    rw [kexec_succ, PMF.mem_support_bind_iff] at h
    obtain ⟨a1, h1, h2⟩ := h
    unfold kstep at h1
    split_ifs at h1
    · obtain rfl : a1 = a := by simpa using h1
      exact ih a1 ha a' h2
    · exact ih a1 (hI a ha a1 h1) a' h2
end Kernel
variable (P : Program) (A : Oracle)
abbrev execS (S : Set Configuration) := kexec (step P A) S
variable {P A}
theorem step_of_not_running {c : Configuration} (h : c.running = false) :
    step P A c = PMF.pure c := by
  unfold step; simp [h]
theorem executeFrom_eq_execS (t : ℕ) (c : Configuration) :
    executeFrom P A t c = execS P A ∅ t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    show (step P A c).bind (executeFrom P A t) = _
    rw [execS, kexec_succ, kstep_of_not_mem (by simp)]
    congr 1; funext c1; exact ih c1
theorem mul_succ_eq (L t : ℕ) : (L + 1) * (t + 1) = (L + 1) * t + (L + 1) := by ring
structure StatInv (P : Program) (c0 : ℕ) (c : Configuration) : Prop where
  rb : c.randomBits ≤ c.ticks
  tk : (P.length + 1) * c.ticks ≤ c.bitCost
  cellsum : ∀ F : Finset ℕ, ∑ r ∈ F, (c.tapes r).length ≤ c.cells
  cellsB : c.cells ≤ c0 + c.bitCost
  peakB : c.peakCells ≤ c0 + c.bitCost
theorem statInv_initial (P : Program) (input : Bits) :
    StatInv P input.length (initial input) := by
  refine ⟨by simp [initial], by simp [initial], fun F => ?_, by simp [initial], by simp [initial]⟩
  simp only [initial]
  by_cases h0 : 0 ∈ F
  · rw [← Finset.add_sum_erase F _ h0]
    simp only [if_pos rfl, if_true]
    have : ∑ x ∈ F.erase 0, (if x = 0 then input else ([] : Bits)).length = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      simp [Finset.ne_of_mem_erase hx]
    omega
  · have : ∑ x ∈ F, (if x = 0 then input else ([] : Bits)).length = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have : x ≠ 0 := fun h => h0 (h ▸ hx)
      simp [this]
    omega
theorem sum_update_le {c : Configuration} (hc : ∀ F : Finset ℕ, ∑ r ∈ F, (c.tapes r).length ≤ c.cells)
    (r : ℕ) (w : Bits) (F : Finset ℕ) :
    ∑ x ∈ F, (Function.update c.tapes r w x).length ≤ c.cells - (c.tapes r).length + w.length := by
  have hr := hc {r}
  simp only [Finset.sum_singleton] at hr
  by_cases hrF : r ∈ F
  · rw [← Finset.add_sum_erase F _ hrF]
    simp only [Function.update_self]
    have h1 : ∑ x ∈ F.erase r, (Function.update c.tapes r w x).length
        = ∑ x ∈ F.erase r, (c.tapes x).length := by
      apply Finset.sum_congr rfl; intro x hx
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [h1]
    have h2 := hc F
    rw [← Finset.add_sum_erase F _ hrF] at h2
    omega
  · have h1 : ∑ x ∈ F, (Function.update c.tapes r w x).length = ∑ x ∈ F, (c.tapes x).length := by
      apply Finset.sum_congr rfl; intro x hx
      rw [Function.update_of_ne (by rintro rfl; exact hrF hx)]
    rw [h1]
    have h2 := hc (insert r F)
    rw [Finset.sum_insert hrF] at h2
    omega
theorem statInv_store {P : Program} {c0 : ℕ} {c : Configuration} (h : StatInv P c0 c)
    (r : ℕ) (w : Bits) (extra : ℕ) (hw : w.length ≤ (c.tapes r).length + extra) :
    ∀ F : Finset ℕ, ∑ x ∈ F, ((store c r w).tapes x).length ≤ (store c r w).cells := by
  intro F; exact sum_update_le h.cellsum r w F
theorem store_cells_le {c : Configuration} (hc : ∀ F : Finset ℕ, ∑ r ∈ F, (c.tapes r).length ≤ c.cells)
    (r : ℕ) (w : Bits) : (store c r w).cells ≤ c.cells + w.length := by
  simp only [store]; omega
theorem store_cells_le' {c : Configuration} (hc : ∀ F : Finset ℕ, ∑ r ∈ F, (c.tapes r).length ≤ c.cells)
    (r : ℕ) (w : Bits) (hw : w.length ≤ (c.tapes r).length) : (store c r w).cells ≤ c.cells := by
  have := hc {r}; simp only [Finset.sum_singleton] at this
  simp only [store]; omega
theorem statInv_step {P : Program} {A : Oracle} {c0 : ℕ} {c : Configuration}
    (h : StatInv P c0 c) : ∀ c' ∈ (step P A c).support, StatInv P c0 c' := by
  intro c' hc'
  unfold step at hc'
  by_cases hr : c.running = false
  · simp [hr] at hc'; subst hc'; exact h
  · have hr' : c.running = true := by simpa using hr
    simp only [hr', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc'
    have hL : 1 ≤ P.length + 1 := by omega
    rcases hP : (P[c.pc]? : Option Instruction) with _ | ⟨ins⟩
    · rw [hP] at hc'; simp at hc'; subst hc'
      exact ⟨by have := h.rb; simp; omega, by have := h.tk; have e := mul_succ_eq P.length c.ticks; simp; omega, h.cellsum,
        by have := h.cellsB; simp; omega, by have := h.peakB; simp; omega⟩
    · rw [hP] at hc'
      cases ins with
      | halt r =>
        simp at hc'; subst hc'
        exact ⟨by have := h.rb; simp; omega, by have := h.tk; have e := mul_succ_eq P.length c.ticks; simp; omega, h.cellsum,
          by have := h.cellsB; simp; omega, by have := h.peakB; simp; omega⟩
      | push r b j =>
        simp at hc'; subst hc'
        have hcs := h.cellsum
        have h1 := store_cells_le hcs r (b :: c.tapes r)
        have h3 : (c.tapes r).length ≤ c.cells := by
          have := hcs {r}; simpa using this
        refine ⟨by have := h.rb; simp [store]; omega, by have := h.tk; have e := mul_succ_eq P.length c.ticks; simp [store]; omega,
          fun F => sum_update_le hcs r _ F, ?_, ?_⟩
        · have := h.cellsB; simp only [store, List.length_cons] at h1 ⊢; omega
        · have := h.peakB; have := h.cellsB; simp only [store, List.length_cons] at h1 ⊢; omega
      | pop r e z o =>
        simp only at hc'
        rcases ht : c.tapes r with _ | ⟨b, w⟩
        · rw [ht] at hc'; simp at hc'; subst hc'
          exact ⟨by have := h.rb; simp; omega, by have := h.tk; have e := mul_succ_eq P.length c.ticks; simp; omega, h.cellsum,
            by have := h.cellsB; simp; omega, by have := h.peakB; simp; omega⟩
        · rw [ht] at hc'; simp at hc'; subst hc'
          have hcs := h.cellsum
          have h1 := store_cells_le' hcs r w (by rw [ht]; simp)
          refine ⟨by have := h.rb; simp [store]; omega, by have := h.tk; have e := mul_succ_eq P.length c.ticks; simp [store]; omega,
            fun F => sum_update_le hcs r _ F, ?_, ?_⟩
          · have := h.cellsB; simp only [store] at h1 ⊢; omega
          · have := h.peakB; have := h.cellsB; simp only [store] at h1 ⊢; omega
      | coin r j =>
        simp only [PMF.mem_support_map_iff] at hc'
        obtain ⟨b, -, rfl⟩ := hc'
        have hcs := h.cellsum
        have h1 := store_cells_le hcs r (b :: c.tapes r)
        have h3 : (c.tapes r).length ≤ c.cells := by
          have := hcs {r}; simpa using this
        refine ⟨by have := h.rb; simp [store]; omega, by have := h.tk; have e := mul_succ_eq P.length c.ticks; simp [store]; omega,
          fun F => sum_update_le hcs r _ F, ?_, ?_⟩
        · have := h.cellsB; simp only [store, List.length_cons] at h1 ⊢; omega
        · have := h.peakB; have := h.cellsB; simp only [store, List.length_cons] at h1 ⊢; omega
      | query src dst j =>
        simp only at hc'
        rcases hd : decGram (c.tapes src) with _ | ⟨H⟩
        · rw [hd] at hc'; simp at hc'; subst hc'
          have hcs := h.cellsum
          have h1 := store_cells_le' hcs dst [] (by simp)
          refine ⟨by have := h.rb; simp [store]; omega, by have := h.tk; have e := mul_succ_eq P.length c.ticks; simp [store]; omega,
            fun F => sum_update_le hcs dst _ F, ?_, ?_⟩
          · have := h.cellsB; simp only [store] at h1 ⊢; omega
          · have := h.peakB; have := h.cellsB; simp only [store] at h1 ⊢; omega
        · rw [hd] at hc'
          simp only [PMF.mem_support_map_iff] at hc'
          obtain ⟨q, -, rfl⟩ := hc'
          have hcs := h.cellsum
          have h1 := store_cells_le hcs dst (encVec q)
          refine ⟨by have := h.rb; simp [store]; omega, by have := h.tk; have e := mul_succ_eq P.length c.ticks; simp [store]; omega,
            fun F => sum_update_le hcs dst _ F, ?_, ?_⟩
          · have := h.cellsB; simp only [store] at h1 ⊢; omega
          · have := h.peakB; have := h.cellsB; simp only [store] at h1 ⊢; omega
theorem statInv_executeFrom {P : Program} {A : Oracle} {c0 : ℕ} (t : ℕ) (c : Configuration)
    (h : StatInv P c0 c) : ∀ c' ∈ (executeFrom P A t c).support, StatInv P c0 c' := by
  induction t generalizing c with
  | zero => intro c' hc'; simp [executeFrom] at hc'; subst hc'; exact h
  | succ t ih =>
    intro c' hc'
    simp only [executeFrom, PMF.mem_support_bind_iff] at hc'
    obtain ⟨c1, hc1, hc'⟩ := hc'
    exact ih c1 (statInv_step h c1 hc1) c' hc'
theorem traceBound_of_statInv {P : Program} {c0 : ℕ} {c : Configuration} (h : StatInv P c0 c)
    (hr : c.running = false) (B : ℕ) (hB : 3 * c.bitCost + c0 ≤ B) : TraceBound B c := by
  refine ⟨hr, ?_⟩
  have := h.rb; have := h.tk; have := h.peakB
  have : c.ticks ≤ (P.length + 1) * c.ticks := Nat.le_mul_of_pos_left _ (by omega)
  omega
structure LV where
  pc : ℕ
  tapes : ℕ → Bits
  running : Bool
  output : Bits
  requests : List (Σ n : ℕ, ZMat n)
  qcost : ℕ
def lv (P : Program) (c : Configuration) : LV :=
  ⟨c.pc, c.tapes, c.running, c.output, c.requests, c.bitCost - (P.length + 1) * c.ticks⟩
def LV.upd (v : LV) (r : ℕ) (w : Bits) : LV := { v with tapes := Function.update v.tapes r w }
variable (P A)
def lstep (v : LV) : PMF LV :=
  if !v.running then PMF.pure v else
    match (P[v.pc]? : Option Instruction) with
    | none => PMF.pure { v with running := false, output := [] }
    | some (Instruction.halt r) => PMF.pure { v with running := false, output := v.tapes r }
    | some (Instruction.push r b j) => PMF.pure { v.upd r (b :: v.tapes r) with pc := j }
    | some (Instruction.pop r e z o) =>
        match v.tapes r with
        | [] => PMF.pure { v with pc := e }
        | b :: w => PMF.pure { v.upd r w with pc := if b then o else z }
    | some (Instruction.coin r j) =>
        (PMF.bernoulli (1/2) (by norm_num)).map fun b => { v.upd r (b :: v.tapes r) with pc := j }
    | some (Instruction.query src dst j) =>
        match decGram (v.tapes src) with
        | none => PMF.pure { v.upd dst [] with pc := j, qcost := v.qcost + ((v.tapes src).length + 1) ^ 3 }
        | some H => (A H.1 H.2).map fun q =>
            { v.upd dst (encVec q) with pc := j, requests := H :: v.requests, qcost := v.qcost + ((v.tapes src).length + 1) ^ 3 + (encVec q).length }
variable {P A}
theorem qc_aux (L t b x : ℕ) (h : L * t ≤ b) : b + L + x - L * (t + 1) = b - L * t + x := by
  have : L * (t + 1) = L * t + L := by ring
  omega
theorem step_map_lv (c : Configuration) (hc : (P.length + 1) * c.ticks ≤ c.bitCost) :
    (step P A c).map (lv P) = lstep P A (lv P c) := by
  unfold step lstep
  have e := mul_succ_eq P.length c.ticks
  have q0 : c.bitCost + P.length + 1 - (P.length + 1) * (c.ticks + 1)
      = c.bitCost - (P.length + 1) * c.ticks := by omega
  by_cases hr : c.running = false
  · simp [hr, lv, PMF.pure_map]
  · have hr' : c.running = true := by simpa using hr
    simp only [lv, hr', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hP : (P[c.pc]? : Option Instruction) with _ | ⟨ins⟩
    · simp [PMF.pure_map, lv, hr', hP, q0]
    · cases ins with
      | push r b j => simp [PMF.pure_map, store, LV.upd, lv, hr', hP, q0]
      | pop r e z o =>
        rcases ht : c.tapes r with _ | ⟨b, w⟩
        · simp [PMF.pure_map, lv, hr', ht, hP, q0]
        · simp [PMF.pure_map, store, LV.upd, lv, hr', ht, hP, q0]
      | coin r j =>
        simp only [hP, PMF.map_comp]
        apply congrArg (fun f => PMF.map f _)
        funext q; simp [lv, store, LV.upd, hr', q0]
      | query src dst j =>
        rcases hd : decGram (c.tapes src) with _ | ⟨H⟩
        · have q1 : c.bitCost + P.length + 1 + ((c.tapes src).length + 1) ^ 3
              - (P.length + 1) * (c.ticks + 1)
              = c.bitCost - (P.length + 1) * c.ticks + ((c.tapes src).length + 1) ^ 3 := by omega
          simp [PMF.pure_map, store, LV.upd, lv, hr', hd, hP, q1]
        · simp only [hP, hd, PMF.map_comp]
          apply congrArg (fun f => PMF.map f (A H.fst H.snd))
          funext q
          have q1 : c.bitCost + P.length + 1 + ((c.tapes src).length + 1) ^ 3 + (encVec q).length
              - (P.length + 1) * (c.ticks + 1)
              = c.bitCost - (P.length + 1) * c.ticks + ((c.tapes src).length + 1) ^ 3
                + (encVec q).length := by omega
          simp [lv, store, LV.upd, hr', q1]
      | halt r => simp [PMF.pure_map, lv, hr', hP, q0]
def StopOf (P : Program) (LS : Set LV) : Set Configuration := lv P ⁻¹' LS
variable (P A)
abbrev lexecS (LS : Set LV) := kexec (lstep P A) LS
variable {P A}
theorem execS_map_lv (LS : Set LV) (t : ℕ) (c : Configuration) {c0 : ℕ} (hc : StatInv P c0 c) :
    (execS P A (StopOf P LS) t c).map (lv P) = lexecS P A LS t (lv P c) :=
  kexec_map (lv P) (StopOf P LS) LS (StatInv P c0) (fun a ha => statInv_step ha)
    (fun _ => Iff.rfl) (fun a ha _ => step_map_lv a ha.tk) t c hc
end
end ZLIPPadding.Padding.ZL
end
section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ZLIPPadding.Padding.ZL
open ZLIPPadding.Padding
noncomputable section
open Classical
def Zr : ℕ := 3
def jmp (j : ℕ) : Instruction := Instruction.pop Zr j j j
def Placed (P : Program) (a : ℕ) (code : List Instruction) : Prop :=
  ∀ i, i < code.length → P[a + i]? = code[i]?
theorem Placed.append {P : Program} {a : ℕ} {c₁ c₂ : List Instruction} :
    Placed P a (c₁ ++ c₂) ↔ Placed P a c₁ ∧ Placed P (a + c₁.length) c₂ := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [h i (by simp; omega), List.getElem?_append_left hi]
    · rw [show a + c₁.length + i = a + (c₁.length + i) by omega, h _ (by simp; omega),
        List.getElem?_append_right (by omega)]
      simp
  · rintro ⟨h1, h2⟩ i hi
    by_cases hi1 : i < c₁.length
    · rw [h1 i hi1, List.getElem?_append_left hi1]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi1)
      rw [show a + (c₁.length + d) = a + c₁.length + d by omega, h2 d (by simp at hi; omega),
        List.getElem?_append_right (by omega)]
      simp
theorem Placed.single {P : Program} {a : ℕ} {ins : Instruction} :
    Placed P a [ins] ↔ P[a]? = some ins := by
  constructor
  · intro h; simpa using h 0 (by simp)
  · intro h i hi; simp at hi; subst hi; simpa using h
inductive Stmt where
  | skip
  | push (r : ℕ) (b : Bool)
  | br (r : ℕ) (se s0 s1 : Stmt)
  | seq (s t : Stmt)
  | loop (r : ℕ) (x0 x1 : Bool) (s0 s1 : Stmt)
  | goto (j : ℕ)
  | halt (r : ℕ)
namespace Stmt
def len : Stmt → ℕ
  | skip => 0
  | push _ _ => 1
  | br _ se s0 s1 => 3 + se.len + s0.len + s1.len
  | seq s t => s.len + t.len
  | loop _ _ _ s0 s1 => 3 + s0.len + s1.len
  | goto _ => 1
  | halt _ => 1
def comp : Stmt → ℕ → List Instruction
  | skip, _ => []
  | push r b, a => [Instruction.push r b (a + 1)]
  | br r se s0 s1, a =>
      [Instruction.pop r (a + 1) (a + 2 + se.len) (a + 3 + se.len + s0.len)] ++ se.comp (a + 1) ++
        [jmp (a + 3 + se.len + s0.len + s1.len)] ++ s0.comp (a + 2 + se.len) ++
        [jmp (a + 3 + se.len + s0.len + s1.len)] ++ s1.comp (a + 3 + se.len + s0.len)
  | seq s t, a => s.comp a ++ t.comp (a + s.len)
  | loop r x0 x1 s0 s1, a =>
      [Instruction.pop r (a + 3 + s0.len + s1.len) (if x0 then a + 3 + s0.len + s1.len else a + 1)
          (if x1 then a + 3 + s0.len + s1.len else a + 2 + s0.len)] ++
        s0.comp (a + 1) ++ [jmp a] ++ s1.comp (a + 2 + s0.len) ++ [jmp a]
  | goto j, _ => [jmp j]
  | halt r, _ => [Instruction.halt r]
theorem length_comp (s : Stmt) (a : ℕ) : (s.comp a).length = s.len := by
  induction s generalizing a with
  | skip => rfl
  | push => rfl
  | br r se s0 s1 ih1 ih2 ih3 => simp [comp, len, ih1, ih2, ih3]; omega
  | seq s t ih1 ih2 => simp [comp, len, ih1, ih2]
  | loop r x0 x1 s0 s1 ih1 ih2 => simp [comp, len, ih1, ih2]; omega
  | goto => rfl
  | halt => rfl
def NoZ : Stmt → Prop
  | skip => True
  | push r _ => r ≠ Zr
  | br _ se s0 s1 => se.NoZ ∧ s0.NoZ ∧ s1.NoZ
  | seq s t => s.NoZ ∧ t.NoZ
  | loop _ _ _ s0 s1 => s0.NoZ ∧ s1.NoZ
  | goto _ => True
  | halt _ => True
end Stmt
abbrev Tapes := ℕ → Bits
inductive Out where
  | next (T : Tapes)
  | jump (j : ℕ) (T : Tapes)
  | halted (r off : ℕ) (T : Tapes)
def Out.shift (d : ℕ) : Out → Out
  | .next T => .next T
  | .jump j T => .jump j T
  | .halted r off T => .halted r (off + d) T
def Out.tapes : Out → Tapes
  | .next T => T
  | .jump _ T => T
  | .halted _ _ T => T
namespace Stmt
def eval : ℕ → Stmt → Tapes → Option (Out × ℕ)
  | _, skip, T => some (.next T, 0)
  | _, push r b, T => some (.next (Function.update T r (b :: T r)), 1)
  | f, br r se s0 s1, T =>
      match T r with
      | [] => (se.eval f T).map fun ok =>
          match ok.1 with
          | .next T' => (.next T', ok.2 + 2)
          | o => (o.shift 1, ok.2 + 1)
      | false :: w => (s0.eval f (Function.update T r w)).map fun ok =>
          match ok.1 with
          | .next T' => (.next T', ok.2 + 2)
          | o => (o.shift (2 + se.len), ok.2 + 1)
      | true :: w => (s1.eval f (Function.update T r w)).map fun ok =>
          (ok.1.shift (3 + se.len + s0.len), ok.2 + 1)
  | f, seq s t, T =>
      match s.eval f T with
      | none => none
      | some (.next T', k) => (t.eval f T').map fun ok => (ok.1.shift s.len, ok.2 + k)
      | some (o, k) => some (o, k)
  | 0, loop _ _ _ _ _, _ => none
  | f + 1, loop r x0 x1 s0 s1, T =>
      match T r with
      | [] => some (.next T, 1)
      | b :: w =>
          if (if b then x1 else x0) then some (.next (Function.update T r w), 1) else
          match (if b then s1 else s0).eval f (Function.update T r w) with
          | none => none
          | some (.next T', k) =>
              ((loop r x0 x1 s0 s1).eval f T').map fun ok => (ok.1, ok.2 + k + 2)
          | some (o, k) => some (o.shift (if b then 2 + s0.len else 1), k + 1)
  | _, goto j, T => some (.jump j T, 1)
  | _, halt r, T => some (.halted r 0 T, 1)
end Stmt
def region (a l : ℕ) : Set LV := {v | ¬ (a ≤ v.pc ∧ v.pc < a + l)}
def outView (v : LV) (a l : ℕ) : Out → LV
  | .next T => { v with pc := a + l, tapes := T }
  | .jump j T => { v with pc := j, tapes := T }
  | .halted r off T => { v with pc := a + off, tapes := T, running := false, output := T r }
variable {P : Program} {A : Oracle}
def Reaches (P : Program) (A : Oracle) (R : Set LV) (v : LV) (t : ℕ) (v' : LV) : Prop :=
  (∀ t', t ≤ t' → kexec (lstep P A) R t' v = PMF.pure v') ∧ KStopped (lstep P A) R v'
theorem lstep_not_running {v : LV} (h : v.running = false) : lstep P A v = PMF.pure v := by
  unfold lstep; simp [h]
theorem Reaches.stop {R : Set LV} {v : LV} (h : KStopped (lstep P A) R v) : Reaches P A R v 0 v :=
  ⟨fun t' _ => kexec_of_stopped h t', h⟩
theorem Reaches.mono {R : Set LV} {v v' : LV} {t t' : ℕ} (h : Reaches P A R v t v') (ht : t ≤ t') :
    Reaches P A R v t' v' := ⟨fun s hs => h.1 s (le_trans ht hs), h.2⟩
theorem Reaches.step {R : Set LV} {v v1 v2 : LV} {t : ℕ} (hv : v ∉ R)
    (h1 : lstep P A v = PMF.pure v1) (h : Reaches P A R v1 t v2) : Reaches P A R v (t + 1) v2 := by
  refine ⟨fun t' ht' => ?_, h.2⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht'
  rw [show t + 1 + d = (t + d) + 1 by omega, kexec_succ, kstep_of_not_mem hv, h1, PMF.pure_bind]
  exact h.1 _ (by omega)
theorem Reaches.seq {R R1 : Set LV} {v v1 v2 : LV} {t1 t2 : ℕ} (hR : R ⊆ R1)
    (h1 : Reaches P A R1 v t1 v1) (h2 : Reaches P A R v1 t2 v2) :
    Reaches P A R v (t1 + t2) v2 := by
  refine ⟨fun t' ht' => ?_, h2.2⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht'
  rw [Nat.add_assoc, kexec_split hR t1 (t2 + d) v]
  · rw [h1.1 t1 le_rfl, PMF.pure_bind]; exact h2.1 _ (by omega)
  · intro a ha; rw [h1.1 t1 le_rfl] at ha; simp at ha; subst ha
    exact h1.2
  · intro a ha; rw [h1.1 t1 le_rfl] at ha; simp at ha; subst ha
    intro b hb; rw [h2.1 _ (by omega)] at hb; simp at hb; subst hb; exact h2.2
theorem Reaches.widen {R R1 : Set LV} {v v' : LV} {t : ℕ} (hR : R ⊆ R1)
    (h : Reaches P A R1 v t v') (hv' : KStopped (lstep P A) R v') : Reaches P A R v t v' := by
  refine ⟨fun t' ht' => ?_, hv'⟩
  rw [kexec_shrink hR t' v]
  · exact h.1 t' ht'
  · intro b hb; rw [h.1 t' ht'] at hb; simp at hb; subst hb; exact hv'
theorem lstep_push {v : LV} {r : ℕ} {b : Bool} {j : ℕ} (hr : v.running = true)
    (hP : P[v.pc]? = some (Instruction.push r b j)) :
    lstep P A v = PMF.pure { v with pc := j, tapes := Function.update v.tapes r (b :: v.tapes r) } := by
  unfold lstep; simp [hr, hP, LV.upd]
theorem lstep_pop_nil {v : LV} {r e z o : ℕ} (hr : v.running = true)
    (hP : P[v.pc]? = some (Instruction.pop r e z o)) (ht : v.tapes r = []) :
    lstep P A v = PMF.pure { v with pc := e } := by
  unfold lstep; simp [hr, hP, ht]
theorem lstep_pop_cons {v : LV} {r e z o : ℕ} {b : Bool} {w : Bits} (hr : v.running = true)
    (hP : P[v.pc]? = some (Instruction.pop r e z o)) (ht : v.tapes r = b :: w) :
    lstep P A v = PMF.pure { v with pc := if b then o else z, tapes := Function.update v.tapes r w } := by
  unfold lstep; simp [hr, hP, ht, LV.upd]
theorem lstep_jmp {v : LV} {j : ℕ} (hr : v.running = true)
    (hP : P[v.pc]? = some (jmp j)) (hZ : v.tapes Zr = []) :
    lstep P A v = PMF.pure { v with pc := j } := by
  rw [lstep_pop_nil hr hP hZ]
theorem lstep_halt {v : LV} {r : ℕ} (hr : v.running = true)
    (hP : P[v.pc]? = some (Instruction.halt r)) :
    lstep P A v = PMF.pure { v with running := false, output := v.tapes r } := by
  unfold lstep; simp [hr, hP]
theorem region_sub {a l a' l' : ℕ} (h1 : a ≤ a') (h2 : a' + l' ≤ a + l) :
    region a l ⊆ region a' l' := by
  intro v hv hv'; exact hv ⟨by omega, by omega⟩
theorem not_mem_region {a l : ℕ} {v : LV} (h1 : a ≤ v.pc) (h2 : v.pc < a + l) : v ∉ region a l :=
  fun h => h ⟨h1, h2⟩
theorem stopped_end {a l : ℕ} {v : LV} (h : v.pc = a + l) : KStopped (lstep P A) (region a l) v :=
  Or.inl (fun h' => by omega)
theorem stopped_halted {R : Set LV} {v : LV} (h : v.running = false) : KStopped (lstep P A) R v :=
  Or.inr (lstep_not_running h)
theorem placed_br {P : Program} {a r : ℕ} {se s0 s1 : Stmt}
    (h : Placed P a ((Stmt.br r se s0 s1).comp a)) :
    P[a]? = some (Instruction.pop r (a + 1) (a + 2 + se.len) (a + 3 + se.len + s0.len)) ∧
    Placed P (a + 1) (se.comp (a + 1)) ∧
    P[a + 1 + se.len]? = some (jmp (a + 3 + se.len + s0.len + s1.len)) ∧
    Placed P (a + 2 + se.len) (s0.comp (a + 2 + se.len)) ∧
    P[a + 2 + se.len + s0.len]? = some (jmp (a + 3 + se.len + s0.len + s1.len)) ∧
    Placed P (a + 3 + se.len + s0.len) (s1.comp (a + 3 + se.len + s0.len)) := by
  simp only [Stmt.comp, Placed.append, Placed.single, List.length_append, Stmt.length_comp,
    List.length_singleton] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · rwa [show a + 1 + se.len = a + (1 + se.len) by omega]
  · rw [show a + (1 + se.len + 1) = a + 2 + se.len by omega] at h4; exact h4
  · rwa [show a + 2 + se.len + s0.len = a + (1 + se.len + 1 + s0.len) by omega]
  · rw [show a + (1 + se.len + 1 + s0.len + 1) = a + 3 + se.len + s0.len by omega] at h6; exact h6
theorem placed_seq {P : Program} {a : ℕ} {s t : Stmt}
    (h : Placed P a ((Stmt.seq s t).comp a)) :
    Placed P a (s.comp a) ∧ Placed P (a + s.len) (t.comp (a + s.len)) := by
  simp only [Stmt.comp, Placed.append, Stmt.length_comp] at h
  exact h
theorem placed_loop {P : Program} {a r : ℕ} {x0 x1 : Bool} {s0 s1 : Stmt}
    (h : Placed P a ((Stmt.loop r x0 x1 s0 s1).comp a)) :
    P[a]? = some (Instruction.pop r (a + 3 + s0.len + s1.len)
        (if x0 then a + 3 + s0.len + s1.len else a + 1)
        (if x1 then a + 3 + s0.len + s1.len else a + 2 + s0.len)) ∧
    Placed P (a + 1) (s0.comp (a + 1)) ∧
    P[a + 1 + s0.len]? = some (jmp a) ∧
    Placed P (a + 2 + s0.len) (s1.comp (a + 2 + s0.len)) ∧
    P[a + 2 + s0.len + s1.len]? = some (jmp a) := by
  simp only [Stmt.comp, Placed.append, Placed.single, List.length_append, Stmt.length_comp,
    List.length_singleton] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rwa [show a + 1 + s0.len = a + (1 + s0.len) by omega]
  · rw [show a + (1 + s0.len + 1) = a + 2 + s0.len by omega] at h4; exact h4
  · rwa [show a + 2 + s0.len + s1.len = a + (1 + s0.len + 1 + s1.len) by omega]
theorem outView_eta (v : LV) (a : ℕ) (T : Tapes) (hpc : v.pc = a) (hT : v.tapes = T) :
    outView v a 0 (.next T) = v := by
  cases v; simp_all [outView]
theorem update_Zr {T : Tapes} {r : ℕ} {w : Bits} (hr : r ≠ Zr) (hZ : T Zr = []) :
    Function.update T r w Zr = [] := by
  rw [Function.update_of_ne (Ne.symm hr)]; exact hZ
theorem ne_Zr_of_cons {T : Tapes} {r : ℕ} {b : Bool} {w : Bits} (ht : T r = b :: w)
    (hZ : T Zr = []) : r ≠ Zr := by
  rintro rfl; rw [hZ] at ht; cases ht
theorem lv_with_eq {v : LV} {p p' : ℕ} {T T' : Tapes} (hp : p = p') (hT : T = T') :
    ({ v with pc := p, tapes := T } : LV) = { v with pc := p', tapes := T' } := by
  subst hp; subst hT; rfl
theorem comp_correct (P : Program) (A : Oracle) : ∀ (f : ℕ) (s : Stmt) (a : ℕ) (T : Tapes)
    (o : Out) (k : ℕ), s.eval f T = some (o, k) → s.NoZ → Placed P a (s.comp a) → T Zr = [] →
    (∀ j T', o = .jump j T' → ¬ (a ≤ j ∧ j < a + s.len)) →
    ∀ v : LV, v.pc = a → v.running = true → v.tapes = T →
      Reaches P A (region a s.len) v k (outView v a s.len o) ∧ o.tapes Zr = [] := by
  intro f
  induction f using Nat.strong_induction_on with
  | _ f IHf =>
  intro s
  induction s with
  | skip =>
    intro a T o k he _ _ hZ _ v hpc hr hT
    simp [Stmt.eval] at he; obtain ⟨rfl, rfl⟩ := he
    refine ⟨?_, hZ⟩
    simp only [Stmt.len]
    rw [outView_eta v a T hpc hT]
    exact Reaches.stop (stopped_end (by simp [hpc]))
  | push r b =>
    intro a T o k he hNZ hP hZ _ v hpc hr hT
    simp [Stmt.eval] at he; obtain ⟨rfl, rfl⟩ := he
    simp only [Stmt.NoZ] at hNZ
    refine ⟨?_, update_Zr hNZ hZ⟩
    have hP' : P[v.pc]? = some (Instruction.push r b (a + 1)) := by
      rw [hpc]; exact Placed.single.1 hP
    refine Reaches.step (not_mem_region (by omega) (by simp [Stmt.len]; omega))
      (lstep_push hr hP') ?_
    rw [hT]
    exact Reaches.stop (stopped_end (by simp [outView, Stmt.len]))
  | goto j =>
    intro a T o k he _ hP hZ hj v hpc hr hT
    simp [Stmt.eval] at he; obtain ⟨rfl, rfl⟩ := he
    refine ⟨?_, hZ⟩
    have hP' : P[v.pc]? = some (jmp j) := by rw [hpc]; exact Placed.single.1 hP
    refine Reaches.step (not_mem_region (by omega) (by simp [Stmt.len]; omega))
      (lstep_jmp hr hP' (hT ▸ hZ)) ?_
    have := hj j T rfl
    rw [show outView v a (Stmt.goto j).len (Out.jump j T) = { v with pc := j } by
      cases v; simp_all [outView]]
    exact Reaches.stop (Or.inl this)
  | halt r =>
    intro a T o k he _ hP hZ _ v hpc hr hT
    simp [Stmt.eval] at he; obtain ⟨rfl, rfl⟩ := he
    refine ⟨?_, hZ⟩
    have hP' : P[v.pc]? = some (Instruction.halt r) := by rw [hpc]; exact Placed.single.1 hP
    refine Reaches.step (not_mem_region (by omega) (by simp [Stmt.len]; omega))
      (lstep_halt hr hP') ?_
    rw [show outView v a (Stmt.halt r).len (Out.halted r 0 T)
        = { v with running := false, output := v.tapes r } by cases v; simp_all [outView]]
    exact Reaches.stop (stopped_halted rfl)
  | seq s t ihs iht =>
    intro a T o k he hNZ hP hZ hj v hpc hr hT
    obtain ⟨hPs, hPt⟩ := placed_seq hP
    simp only [Stmt.NoZ] at hNZ
    simp only [Stmt.eval] at he
    rcases hs : s.eval f T with _ | ⟨o1, k1⟩
    · rw [hs] at he; simp at he
    rw [hs] at he
    have hlen : (Stmt.seq s t).len = s.len + t.len := rfl
    cases o1 with
    | next T' =>
      simp only [Option.map_eq_some_iff] at he
      obtain ⟨⟨o2, k2⟩, ht, he⟩ := he
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      obtain ⟨Rs, hZ1⟩ := ihs a T (.next T') k1 hs hNZ.1 hPs hZ
        (fun j T'' h => by cases h) v hpc hr hT
      set v1 := outView v a s.len (.next T') with hv1
      obtain ⟨Rt, hZ2⟩ := iht (a + s.len) T' o2 k2 ht hNZ.2 hPt hZ1
        (fun j T'' h => by
          have := hj j T'' (by subst h; rfl); rw [hlen] at this; omega)
        v1 (by simp [hv1, outView]) hr (by simp [hv1, outView])
      have hfin : outView v1 (a + s.len) t.len o2 = outView v a (Stmt.seq s t).len (o2.shift s.len) := by
        cases o2 <;> simp [hv1, outView, Out.shift, hlen] <;> omega
      refine ⟨?_, by cases o2 <;> simpa [Out.shift, Out.tapes] using hZ2⟩
      rw [Nat.add_comm, ← hfin]
      refine Reaches.seq (region_sub le_rfl (by rw [hlen]; omega)) Rs
        (Reaches.widen (region_sub (by omega) (by rw [hlen]; omega)) Rt ?_)
      rw [hfin]
      rcases o2 with T2 | ⟨j, T2⟩ | ⟨r, off, T2⟩
      · exact stopped_end (by simp [outView, Out.shift])
      · exact Or.inl (hj j T2 rfl)
      · exact stopped_halted (by simp [outView, Out.shift])
    | jump j T' =>
      simp at he; obtain ⟨rfl, rfl⟩ := he
      obtain ⟨Rs, hZ1⟩ := ihs a T (.jump j T') k1 hs hNZ.1 hPs hZ
        (fun j' T'' h => by
          have := hj j' T'' h; rw [hlen] at this; omega) v hpc hr hT
      refine ⟨?_, hZ1⟩
      rw [show outView v a (Stmt.seq s t).len (.jump j T') = outView v a s.len (.jump j T') by
        simp [outView]]
      exact Reaches.widen (region_sub le_rfl (by rw [hlen]; omega)) Rs
        (by simp only [outView]; exact Or.inl (hj j T' rfl))
    | halted r off T' =>
      simp at he; obtain ⟨rfl, rfl⟩ := he
      obtain ⟨Rs, hZ1⟩ := ihs a T (.halted r off T') k1 hs hNZ.1 hPs hZ
        (fun j' T'' h => by cases h) v hpc hr hT
      refine ⟨?_, hZ1⟩
      rw [show outView v a (Stmt.seq s t).len (.halted r off T') = outView v a s.len (.halted r off T') by
        simp [outView]]
      exact Reaches.widen (region_sub le_rfl (by rw [hlen]; omega)) Rs
        (stopped_halted (by simp [outView]))
  | br r se s0 s1 ihe ih0 ih1 =>
    intro a T o k he hNZ hP hZ hj v hpc hr hT
    obtain ⟨hP0, hPe, hJ1, hP0', hJ2, hP1⟩ := placed_br hP
    simp only [Stmt.NoZ] at hNZ
    have hlen : (Stmt.br r se s0 s1).len = 3 + se.len + s0.len + s1.len := rfl
    have hPv : P[v.pc]? = some (Instruction.pop r (a + 1) (a + 2 + se.len) (a + 3 + se.len + s0.len)) := by
      rw [hpc]; exact hP0
    have hvR : v ∉ region a (Stmt.br r se s0 s1).len := not_mem_region (by omega) (by rw [hlen]; omega)
    have hRsub : ∀ a' l', a ≤ a' → a' + l' ≤ a + (3 + se.len + s0.len + s1.len) →
        region a (Stmt.br r se s0 s1).len ⊆ region a' l' := fun a' l' h1 h2 =>
      region_sub h1 (by rw [hlen]; omega)
    simp only [Stmt.eval] at he
    rcases htr : T r with _ | ⟨b, w⟩
    · 
      rw [htr] at he
      simp only [Option.map_eq_some_iff] at he
      obtain ⟨⟨o1, k1⟩, h1, he⟩ := he
      have hpop := lstep_pop_nil (A := A) hr hPv (by rw [hT]; exact htr)
      set v1 : LV := { v with pc := a + 1 } with hv1
      cases o1 with
      | next T' =>
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨R1, hZ1⟩ := ihe (a + 1) T (.next T') k1 h1 hNZ.1 hPe hZ (fun _ _ h => by cases h)
          v1 rfl hr (by simp [hv1, hT])
        refine ⟨?_, hZ1⟩
        refine (Reaches.step hvR hpop (Reaches.seq (hRsub _ _ (by omega) (by omega)) R1 ?_)).mono
          (by omega : k1 + 1 + 1 ≤ k1 + 2)
        have hJ : P[(outView v1 (a + 1) se.len (.next T')).pc]? = some (jmp (a + 3 + se.len + s0.len + s1.len)) := by
          simp only [outView]; exact hJ1
        refine Reaches.step (not_mem_region (by simp [outView]; omega) (by simp [outView]; omega))
          (lstep_jmp (by simp [outView, hv1, hr]) hJ (by simpa [outView, Out.tapes] using hZ1)) ?_
        rw [show { outView v1 (a + 1) se.len (.next T') with pc := a + 3 + se.len + s0.len + s1.len }
            = outView v a (Stmt.br r se s0 s1).len (.next T') by simp [outView, hv1, hlen]; omega]
        exact Reaches.stop (stopped_end rfl)
      | jump j T' =>
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        have hjo := hj j T' rfl
        obtain ⟨R1, hZ1⟩ := ihe (a + 1) T (.jump j T') k1 h1 hNZ.1 hPe hZ
          (fun j' T'' h => by cases h; rw [hlen] at hjo; omega) v1 rfl hr (by simp [hv1, hT])
        refine ⟨?_, hZ1⟩
        rw [show outView v a (Stmt.br r se s0 s1).len ((Out.jump j T').shift 1)
            = outView v1 (a + 1) se.len (.jump j T') by simp [outView, Out.shift, hv1]]
        exact Reaches.step hvR hpop (Reaches.widen (hRsub _ _ (by omega) (by omega)) R1
          (Or.inl (by simp only [outView, region, Set.mem_setOf_eq]; exact hjo)))
      | halted r' off T' =>
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        obtain ⟨R1, hZ1⟩ := ihe (a + 1) T (.halted r' off T') k1 h1 hNZ.1 hPe hZ
          (fun _ _ h => by cases h) v1 rfl hr (by simp [hv1, hT])
        refine ⟨?_, hZ1⟩
        rw [show outView v a (Stmt.br r se s0 s1).len ((Out.halted r' off T').shift 1)
            = outView v1 (a + 1) se.len (.halted r' off T') by simp [outView, Out.shift, hv1]; omega]
        exact Reaches.step hvR hpop (Reaches.widen (hRsub _ _ (by omega) (by omega)) R1
          (stopped_halted (by simp [outView])))
    · have hrZ := ne_Zr_of_cons htr hZ
      have hZw : Function.update T r w Zr = [] := update_Zr hrZ hZ
      have hpop := lstep_pop_cons (A := A) hr hPv (by rw [hT]; exact htr)
      cases b with
      | false =>
        rw [htr] at he
        simp only [Option.map_eq_some_iff] at he
        obtain ⟨⟨o1, k1⟩, h1, he⟩ := he
        simp only [Bool.false_eq_true, ↓reduceIte] at hpop
        set v1 : LV := { v with pc := a + 2 + se.len, tapes := Function.update v.tapes r w } with hv1
        have hv1T : v1.tapes = Function.update T r w := by simp [hv1, hT]
        cases o1 with
        | next T' =>
          simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
          obtain ⟨R1, hZ1⟩ := ih0 (a + 2 + se.len) _ (.next T') k1 h1 hNZ.2.1 hP0' hZw
            (fun _ _ h => by cases h) v1 rfl hr hv1T
          refine ⟨?_, hZ1⟩
          refine (Reaches.step hvR hpop (Reaches.seq (hRsub _ _ (by omega) (by omega)) R1 ?_)).mono
            (by omega : k1 + 1 + 1 ≤ k1 + 2)
          have hJ : P[(outView v1 (a + 2 + se.len) s0.len (.next T')).pc]? =
              some (jmp (a + 3 + se.len + s0.len + s1.len)) := by
            simp only [outView]; exact hJ2
          refine Reaches.step (not_mem_region (by simp [outView]; omega) (by simp [outView]; omega))
            (lstep_jmp (by simp [outView, hv1, hr]) hJ (by simpa [outView, Out.tapes] using hZ1)) ?_
          rw [show { outView v1 (a + 2 + se.len) s0.len (.next T') with pc := a + 3 + se.len + s0.len + s1.len }
              = outView v a (Stmt.br r se s0 s1).len (.next T') by simp [outView, hv1, hlen]; omega]
          exact Reaches.stop (stopped_end rfl)
        | jump j T' =>
          simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
          have hjo := hj j T' rfl
          obtain ⟨R1, hZ1⟩ := ih0 (a + 2 + se.len) _ (.jump j T') k1 h1 hNZ.2.1 hP0' hZw
            (fun j' T'' h => by cases h; rw [hlen] at hjo; omega) v1 rfl hr hv1T
          refine ⟨?_, hZ1⟩
          rw [show outView v a (Stmt.br r se s0 s1).len ((Out.jump j T').shift (2 + se.len))
              = outView v1 (a + 2 + se.len) s0.len (.jump j T') by simp [outView, Out.shift, hv1]]
          exact Reaches.step hvR hpop (Reaches.widen (hRsub _ _ (by omega) (by omega)) R1
            (Or.inl (by simp only [outView, region, Set.mem_setOf_eq]; exact hjo)))
        | halted r' off T' =>
          simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
          obtain ⟨R1, hZ1⟩ := ih0 (a + 2 + se.len) _ (.halted r' off T') k1 h1 hNZ.2.1 hP0' hZw
            (fun _ _ h => by cases h) v1 rfl hr hv1T
          refine ⟨?_, hZ1⟩
          rw [show outView v a (Stmt.br r se s0 s1).len ((Out.halted r' off T').shift (2 + se.len))
              = outView v1 (a + 2 + se.len) s0.len (.halted r' off T') by
                simp [outView, Out.shift, hv1]; omega]
          exact Reaches.step hvR hpop (Reaches.widen (hRsub _ _ (by omega) (by omega)) R1
            (stopped_halted (by simp [outView])))
      | true =>
        rw [htr] at he
        simp only [Option.map_eq_some_iff] at he
        obtain ⟨⟨o1, k1⟩, h1, he⟩ := he
        simp only [↓reduceIte] at hpop
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        set v1 : LV := { v with pc := a + 3 + se.len + s0.len, tapes := Function.update v.tapes r w }
          with hv1
        have hv1T : v1.tapes = Function.update T r w := by simp [hv1, hT]
        obtain ⟨R1, hZ1⟩ := ih1 (a + 3 + se.len + s0.len) _ o1 k1 h1 hNZ.2.2 hP1 hZw
          (fun j T' h => by
            have := hj j T' (by subst h; rfl); rw [hlen] at this; omega) v1 rfl hr hv1T
        refine ⟨?_, by cases o1 <;> simpa [Out.shift, Out.tapes] using hZ1⟩
        have hfin : outView v1 (a + 3 + se.len + s0.len) s1.len o1
            = outView v a (Stmt.br r se s0 s1).len (o1.shift (3 + se.len + s0.len)) := by
          cases o1 <;> simp [outView, Out.shift, hv1, hlen] <;> omega
        rw [← hfin]
        refine Reaches.step hvR hpop (Reaches.widen (hRsub _ _ (by omega) (by omega)) R1 ?_)
        rw [hfin]
        rcases o1 with T2 | ⟨j, T2⟩ | ⟨r', off, T2⟩
        · exact stopped_end (by simp [outView, Out.shift])
        · exact Or.inl (hj j T2 rfl)
        · exact stopped_halted (by simp [outView, Out.shift])
  | loop r x0 x1 s0 s1 ih0 ih1 =>
    intro a T o k he hNZ hP hZ hj v hpc hr hT
    obtain ⟨hP0, hPb0, hJ0, hPb1, hJ1⟩ := placed_loop hP
    have hNZ' := hNZ
    simp only [Stmt.NoZ] at hNZ'
    have hlen : (Stmt.loop r x0 x1 s0 s1).len = 3 + s0.len + s1.len := rfl
    have hPv : P[v.pc]? = some (Instruction.pop r (a + 3 + s0.len + s1.len)
        (if x0 then a + 3 + s0.len + s1.len else a + 1)
        (if x1 then a + 3 + s0.len + s1.len else a + 2 + s0.len)) := by rw [hpc]; exact hP0
    have hvR : v ∉ region a (Stmt.loop r x0 x1 s0 s1).len := not_mem_region (by omega) (by rw [hlen]; omega)
    have hRsub : ∀ a' l', a ≤ a' → a' + l' ≤ a + (3 + s0.len + s1.len) →
        region a (Stmt.loop r x0 x1 s0 s1).len ⊆ region a' l' := fun a' l' h1 h2 =>
      region_sub h1 (by rw [hlen]; omega)
    cases f with
    | zero => simp [Stmt.eval] at he
    | succ f =>
    simp only [Stmt.eval] at he
    rcases htr : T r with _ | ⟨b, w⟩
    · rw [htr] at he
      simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      refine ⟨?_, hZ⟩
      refine Reaches.step hvR (lstep_pop_nil (A := A) hr hPv (by rw [hT]; exact htr)) ?_
      rw [show { v with pc := a + 3 + s0.len + s1.len } = outView v a (Stmt.loop r x0 x1 s0 s1).len (.next T) by
        cases v; simp_all [outView, hlen]; omega]
      exact Reaches.stop (stopped_end rfl)
    · have hrZ := ne_Zr_of_cons htr hZ
      have hZw : Function.update T r w Zr = [] := update_Zr hrZ hZ
      rw [htr] at he
      by_cases hxx : (if b then x1 else x0) = true
      · simp only [hxx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        refine ⟨?_, hZw⟩
        have hpop := lstep_pop_cons (A := A) hr hPv (by rw [hT]; exact htr)
        refine Reaches.step hvR hpop ?_
        rw [show { v with pc := if b then (if x1 then a + 3 + s0.len + s1.len else a + 2 + s0.len)
              else (if x0 then a + 3 + s0.len + s1.len else a + 1), tapes := Function.update v.tapes r w }
            = outView v a (Stmt.loop r x0 x1 s0 s1).len (.next (Function.update T r w)) by
          simp only [outView]
          refine lv_with_eq ?_ (by rw [hT])
          rw [hlen]; cases b <;> cases x0 <;> cases x1 <;> simp at hxx ⊢ <;> omega]
        exact Reaches.stop (stopped_end rfl)
      · simp only [hxx, Bool.false_eq_true, ↓reduceIte] at he
        cases b with
        | false =>
          have hx : x0 = false := by simpa using hxx
          have hpop := lstep_pop_cons (A := A) hr hPv (by rw [hT]; exact htr)
          simp only [Bool.false_eq_true, ↓reduceIte, hx] at hpop
          simp only [Bool.false_eq_true, ↓reduceIte, hx] at he
          set v1 : LV := { v with pc := a + 1, tapes := Function.update v.tapes r w } with hv1
          have hv1T : v1.tapes = Function.update T r w := by simp [hv1, hT]
          rcases h1 : s0.eval f (Function.update T r w) with _ | ⟨o1, k1⟩
          · rw [h1] at he; simp at he
          rw [h1] at he
          cases o1 with
          | next T' =>
            simp only [Option.map_eq_some_iff] at he
            obtain ⟨⟨o2, k2⟩, h2, he⟩ := he
            simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
            obtain ⟨R1, hZ1⟩ := IHf f (Nat.lt_succ_self f) s0 (a + 1) _ (.next T') k1 h1 hNZ'.1 hPb0 hZw
              (fun _ _ h => by cases h) v1 rfl hr hv1T
            set v2 : LV := { v with pc := a, tapes := T' } with hv2
            obtain ⟨R2, hZ2⟩ := IHf f (Nat.lt_succ_self f) (.loop r x0 x1 s0 s1) a T' o2 k2 (by rw [hx]; exact h2) hNZ hP
              (by simpa [Out.tapes] using hZ1) hj v2 rfl (by simp [hv2, hr]) rfl
            refine ⟨?_, hZ2⟩
            have hfin : outView v2 a (Stmt.loop r x0 x1 s0 s1).len o2 = outView v a (Stmt.loop r x0 x1 s0 s1).len o2 := by
              cases o2 <;> simp [outView, hv2]
            rw [← hfin]
            have hJ : P[(outView v1 (a + 1) s0.len (.next T')).pc]? = some (jmp a) := by
              simp only [outView]; exact hJ0
            refine (Reaches.step hvR hpop (Reaches.seq (hRsub _ _ (by omega) (by omega)) R1
              (Reaches.step (not_mem_region (by simp [outView]; omega) (by simp [outView]; omega))
                (lstep_jmp (by simp [outView, hv1, hr]) hJ (by simpa [outView, Out.tapes] using hZ1)) ?_))).mono
              (by omega : k1 + (k2 + 1) + 1 ≤ k2 + k1 + 2)
            rw [show { outView v1 (a + 1) s0.len (.next T') with pc := a } = v2 by simp [outView, hv1, hv2]]
            exact R2
          | jump j T' =>
            simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
            have hjo := hj j T' rfl
            obtain ⟨R1, hZ1⟩ := IHf f (Nat.lt_succ_self f) s0 (a + 1) _ (.jump j T') k1 h1 hNZ'.1 hPb0 hZw
              (fun j' T'' h => by cases h; rw [hlen] at hjo; omega) v1 rfl hr hv1T
            refine ⟨?_, hZ1⟩
            rw [show outView v a (Stmt.loop r x0 x1 s0 s1).len ((Out.jump j T').shift 1)
                = outView v1 (a + 1) s0.len (.jump j T') by simp [outView, Out.shift, hv1]]
            exact Reaches.step hvR hpop (Reaches.widen (hRsub _ _ (by omega) (by omega)) R1
              (Or.inl (by simp only [outView, region, Set.mem_setOf_eq]; exact hjo)))
          | halted r' off T' =>
            simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
            obtain ⟨R1, hZ1⟩ := IHf f (Nat.lt_succ_self f) s0 (a + 1) _ (.halted r' off T') k1 h1 hNZ'.1 hPb0 hZw
              (fun _ _ h => by cases h) v1 rfl hr hv1T
            refine ⟨?_, hZ1⟩
            rw [show outView v a (Stmt.loop r x0 x1 s0 s1).len ((Out.halted r' off T').shift 1)
                = outView v1 (a + 1) s0.len (.halted r' off T') by simp [outView, Out.shift, hv1]; omega]
            exact Reaches.step hvR hpop (Reaches.widen (hRsub _ _ (by omega) (by omega)) R1
              (stopped_halted (by simp [outView])))
        | true =>
          have hx : x1 = false := by simpa using hxx
          have hpop := lstep_pop_cons (A := A) hr hPv (by rw [hT]; exact htr)
          simp only [↓reduceIte, hx] at hpop
          simp only [↓reduceIte, hx] at he
          set v1 : LV := { v with pc := a + 2 + s0.len, tapes := Function.update v.tapes r w } with hv1
          have hv1T : v1.tapes = Function.update T r w := by simp [hv1, hT]
          rcases h1 : s1.eval f (Function.update T r w) with _ | ⟨o1, k1⟩
          · rw [h1] at he; simp at he
          rw [h1] at he
          cases o1 with
          | next T' =>
            simp only [Option.map_eq_some_iff] at he
            obtain ⟨⟨o2, k2⟩, h2, he⟩ := he
            simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
            obtain ⟨R1, hZ1⟩ := IHf f (Nat.lt_succ_self f) s1 (a + 2 + s0.len) _ (.next T') k1 h1 hNZ'.2 hPb1 hZw
              (fun _ _ h => by cases h) v1 rfl hr hv1T
            set v2 : LV := { v with pc := a, tapes := T' } with hv2
            obtain ⟨R2, hZ2⟩ := IHf f (Nat.lt_succ_self f) (.loop r x0 x1 s0 s1) a T' o2 k2 (by rw [hx]; exact h2) hNZ hP
              (by simpa [Out.tapes] using hZ1) hj v2 rfl (by simp [hv2, hr]) rfl
            refine ⟨?_, hZ2⟩
            have hfin : outView v2 a (Stmt.loop r x0 x1 s0 s1).len o2 = outView v a (Stmt.loop r x0 x1 s0 s1).len o2 := by
              cases o2 <;> simp [outView, hv2]
            rw [← hfin]
            have hJ : P[(outView v1 (a + 2 + s0.len) s1.len (.next T')).pc]? = some (jmp a) := by
              simp only [outView]; rw [show a + 2 + s0.len + s1.len = a + 2 + s0.len + s1.len from rfl]; exact hJ1
            refine (Reaches.step hvR hpop (Reaches.seq (hRsub _ _ (by omega) (by omega)) R1
              (Reaches.step (not_mem_region (by simp [outView]; omega) (by simp [outView]; omega))
                (lstep_jmp (by simp [outView, hv1, hr]) hJ (by simpa [outView, Out.tapes] using hZ1)) ?_))).mono
              (by omega : k1 + (k2 + 1) + 1 ≤ k2 + k1 + 2)
            rw [show { outView v1 (a + 2 + s0.len) s1.len (.next T') with pc := a } = v2 by simp [outView, hv1, hv2]]
            exact R2
          | jump j T' =>
            simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
            have hjo := hj j T' rfl
            obtain ⟨R1, hZ1⟩ := IHf f (Nat.lt_succ_self f) s1 (a + 2 + s0.len) _ (.jump j T') k1 h1 hNZ'.2 hPb1 hZw
              (fun j' T'' h => by cases h; rw [hlen] at hjo; omega) v1 rfl hr hv1T
            refine ⟨?_, hZ1⟩
            rw [show outView v a (Stmt.loop r x0 x1 s0 s1).len ((Out.jump j T').shift (2 + s0.len))
                = outView v1 (a + 2 + s0.len) s1.len (.jump j T') by simp [outView, Out.shift, hv1]]
            exact Reaches.step hvR hpop (Reaches.widen (hRsub _ _ (by omega) (by omega)) R1
              (Or.inl (by simp only [outView, region, Set.mem_setOf_eq]; exact hjo)))
          | halted r' off T' =>
            simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
            obtain ⟨R1, hZ1⟩ := IHf f (Nat.lt_succ_self f) s1 (a + 2 + s0.len) _ (.halted r' off T') k1 h1 hNZ'.2 hPb1 hZw
              (fun _ _ h => by cases h) v1 rfl hr hv1T
            refine ⟨?_, hZ1⟩
            rw [show outView v a (Stmt.loop r x0 x1 s0 s1).len ((Out.halted r' off T').shift (2 + s0.len))
                = outView v1 (a + 2 + s0.len) s1.len (.halted r' off T') by simp [outView, Out.shift, hv1]; omega]
            exact Reaches.step hvR hpop (Reaches.widen (hRsub _ _ (by omega) (by omega)) R1
              (stopped_halted (by simp [outView])))
end
end ZLIPPadding.Padding.ZL
end
section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ZLIPPadding.Padding.ZL
open ZLIPPadding.Padding
noncomputable section
open Classical
namespace T2
def code (i : ℕ) : Bits := List.replicate i false ++ [true]
def pushList (r : ℕ) : List Bool → Stmt
  | [] => .skip
  | b :: l => .seq (.push r b) (pushList r l)
def pushCode (r i : ℕ) : Stmt := pushList r (code i).reverse
def popRest (r : ℕ) (cont : ℕ → Stmt) : ℕ → ℕ → Stmt
  | 0, _ => .skip
  | d + 1, j => .br r .skip (popRest r cont d (j + 1)) (cont j)
def popTree (r : ℕ) (cont : ℕ → Stmt) (none_ : Stmt) (d : ℕ) : Stmt :=
  .br r none_ (popRest r cont d 1) (cont 0)
def NoLoop : Stmt → Prop
  | .skip => True
  | .push _ _ => True
  | .br _ se s0 s1 => NoLoop se ∧ NoLoop s0 ∧ NoLoop s1
  | .seq s t => NoLoop s ∧ NoLoop t
  | .loop _ _ _ _ _ => False
  | .goto _ => True
  | .halt _ => True
theorem eval_le_len : ∀ (s : Stmt), NoLoop s → ∀ f T o k, s.eval f T = some (o, k) → k ≤ s.len := by
  intro s
  induction s with
  | skip => intro _ f T o k h; simp [Stmt.eval] at h; omega
  | push r b => intro _ f T o k h; simp [Stmt.eval] at h; simp [Stmt.len]; omega
  | goto j => intro _ f T o k h; simp [Stmt.eval] at h; simp [Stmt.len]; omega
  | halt r => intro _ f T o k h; simp [Stmt.eval] at h; simp [Stmt.len]; omega
  | loop => intro h; exact h.elim
  | seq s t ihs iht =>
    intro hn f T o k h
    simp only [Stmt.eval] at h
    rcases hs : s.eval f T with _ | ⟨o1, k1⟩
    · rw [hs] at h; simp at h
    rw [hs] at h
    have h1 := ihs hn.1 f T o1 k1 hs
    simp only [Stmt.len]
    cases o1 with
    | next T' =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨o2, k2⟩, h2, he⟩ := h
      simp only [Prod.mk.injEq] at he
      have := iht hn.2 f T' o2 k2 h2
      omega
    | jump j T' => simp at h; omega
    | halted r off T' => simp at h; omega
  | br r se s0 s1 ihe ih0 ih1 =>
    intro hn f T o k h
    simp only [Stmt.eval] at h
    simp only [Stmt.len]
    rcases htr : T r with _ | ⟨b, w⟩
    · rw [htr] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨o1, k1⟩, h1, he⟩ := h
      have := ihe hn.1 f T o1 k1 h1
      cases o1 <;> simp at he <;> omega
    · cases b
      · rw [htr] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨o1, k1⟩, h1, he⟩ := h
        have := ih0 hn.2.1 f _ o1 k1 h1
        cases o1 <;> simp at he <;> omega
      · rw [htr] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨o1, k1⟩, h1, he⟩ := h
        have := ih1 hn.2.2 f _ o1 k1 h1
        simp at he; omega
theorem pushList_eval (r : ℕ) (f : ℕ) : ∀ (l : List Bool) (T : Tapes),
    (pushList r l).eval f T = some (.next (Function.update T r (l.reverse ++ T r)), l.length) := by
  intro l
  induction l with
  | nil => intro T; simp [pushList, Stmt.eval]
  | cons b l ih =>
    intro T
    simp only [pushList, Stmt.eval, ih, Option.map_some, Out.shift, Function.update_self,
      Function.update_idem, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, List.length_cons]
theorem pushCode_eval (r i f : ℕ) (T : Tapes) :
    (pushCode r i).eval f T = some (.next (Function.update T r (code i ++ T r)), i + 1) := by
  rw [pushCode, pushList_eval]; simp [code]
theorem pushList_noLoop (r : ℕ) : ∀ l, NoLoop (pushList r l) := by
  intro l; induction l with
  | nil => trivial
  | cons b l ih => exact ⟨trivial, ih⟩
theorem pushList_noZ (r : ℕ) (hr : r ≠ Zr) : ∀ l, (pushList r l).NoZ := by
  intro l; induction l with
  | nil => trivial
  | cons b l ih => exact ⟨hr, ih⟩
def NotHalt (o : Out) : Prop := ∀ r off T, o ≠ .halted r off T
theorem shift_of_notHalt {o : Out} (h : NotHalt o) (d : ℕ) : o.shift d = o := by
  cases o with
  | next T => rfl
  | jump j T => rfl
  | halted r off T => exact absurd rfl (h r off T)
theorem br_false_eval {f r : ℕ} {se s0 s1 : Stmt} {T : Tapes} {w : Bits} {o : Out} {k : ℕ}
    (ht : T r = false :: w) (ho : NotHalt o) (h : s0.eval f (Function.update T r w) = some (o, k)) :
    ∃ k', k' ≤ k + 2 ∧ (Stmt.br r se s0 s1).eval f T = some (o, k') := by
  simp only [Stmt.eval, ht, h, Option.map_some]
  cases o with
  | next T' => exact ⟨k + 2, le_rfl, rfl⟩
  | jump j T' => exact ⟨k + 1, by omega, rfl⟩
  | halted r off T' => exact absurd rfl (ho r off T')
theorem br_true_eval {f r : ℕ} {se s0 s1 : Stmt} {T : Tapes} {w : Bits} {o : Out} {k : ℕ}
    (ht : T r = true :: w) (ho : NotHalt o) (h : s1.eval f (Function.update T r w) = some (o, k)) :
    ∃ k', k' ≤ k + 2 ∧ (Stmt.br r se s0 s1).eval f T = some (o, k') := by
  simp only [Stmt.eval, ht, h, Option.map_some, shift_of_notHalt ho]
  exact ⟨k + 1, by omega, rfl⟩
theorem br_nil_eval {f r : ℕ} {se s0 s1 : Stmt} {T : Tapes} {o : Out} {k : ℕ}
    (ht : T r = []) (ho : NotHalt o) (h : se.eval f T = some (o, k)) :
    ∃ k', k' ≤ k + 2 ∧ (Stmt.br r se s0 s1).eval f T = some (o, k') := by
  simp only [Stmt.eval, ht, h, Option.map_some]
  cases o with
  | next T' => exact ⟨k + 2, le_rfl, rfl⟩
  | jump j T' => exact ⟨k + 1, by omega, rfl⟩
  | halted r off T' => exact absurd rfl (ho r off T')
theorem popRest_eval (r f : ℕ) (cont : ℕ → Stmt) (o : Out) (ho : NotHalt o) (k : ℕ) (rest : Bits) :
    ∀ (m d j : ℕ) (T : Tapes), T r = List.replicate m false ++ true :: rest → m < d →
      (cont (j + m)).eval f (Function.update T r rest) = some (o, k) →
      ∃ k', k' ≤ k + 2 * (m + 1) ∧ (popRest r cont d j).eval f T = some (o, k') := by
  intro m
  induction m with
  | zero =>
    intro d j T ht hd hc
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simp at ht hc
    obtain ⟨k', hk, he⟩ := br_true_eval (se := .skip) (s0 := popRest r cont d (j + 1)) ht ho hc
    exact ⟨k', by omega, he⟩
  | succ m ih =>
    intro d j T ht hd hc
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [List.replicate_succ, List.cons_append] at ht
    obtain ⟨k1, hk1, he1⟩ := ih d (j + 1) (Function.update T r (List.replicate m false ++ true :: rest))
      (by simp) (by omega) (by rw [Function.update_idem]; rw [show j + 1 + m = j + (m + 1) by omega]; exact hc)
    obtain ⟨k', hk, he⟩ := br_false_eval (se := .skip) (s1 := cont j) ht ho he1
    exact ⟨k', by omega, he⟩
theorem popTree_eval_nil (r f d : ℕ) (cont : ℕ → Stmt) (none_ : Stmt) (T : Tapes) (o : Out)
    (ho : NotHalt o) (k : ℕ) (ht : T r = []) (h : none_.eval f T = some (o, k)) :
    ∃ k', k' ≤ k + 2 ∧ (popTree r cont none_ d).eval f T = some (o, k') :=
  br_nil_eval ht ho h
theorem popTree_eval_code (r f d : ℕ) (cont : ℕ → Stmt) (none_ : Stmt) (T : Tapes) (o : Out)
    (ho : NotHalt o) (k i : ℕ) (rest : Bits) (ht : T r = code i ++ rest) (hi : i < d + 1)
    (h : (cont i).eval f (Function.update T r rest) = some (o, k)) :
    ∃ k', k' ≤ k + 2 * (i + 1) ∧ (popTree r cont none_ d).eval f T = some (o, k') := by
  rcases i with _ | m
  · simp [code] at ht
    obtain ⟨k', hk, he⟩ := br_true_eval (se := none_) (s0 := popRest r cont d 1) ht ho h
    exact ⟨k', by omega, he⟩
  · simp only [code, List.replicate_succ, List.cons_append, List.append_assoc, List.singleton_append] at ht
    obtain ⟨k1, hk1, he1⟩ := popRest_eval r f cont o ho k rest m d 1
      (Function.update T r (List.replicate m false ++ true :: rest)) (by simp) (by omega)
      (by rw [Function.update_idem, show 1 + m = m + 1 by omega]; exact h)
    obtain ⟨k', hk, he⟩ := br_false_eval (se := none_) (s1 := cont 0) ht ho he1
    exact ⟨k', by omega, he⟩
theorem popRest_noLoop (r : ℕ) (cont : ℕ → Stmt) (hc : ∀ i, NoLoop (cont i)) :
    ∀ d j, NoLoop (popRest r cont d j) := by
  intro d; induction d with
  | zero => intro j; trivial
  | succ d ih => intro j; exact ⟨trivial, ih _, hc _⟩
theorem popRest_noZ (r : ℕ) (cont : ℕ → Stmt) (hc : ∀ i, (cont i).NoZ) :
    ∀ d j, (popRest r cont d j).NoZ := by
  intro d; induction d with
  | zero => intro j; trivial
  | succ d ih => intro j; exact ⟨trivial, ih _, hc _⟩
theorem popRest_len_congr (r : ℕ) (c c' : ℕ → Stmt) (hc : ∀ i, (c i).len = (c' i).len) :
    ∀ d j, (popRest r c d j).len = (popRest r c' d j).len := by
  intro d; induction d with
  | zero => intro j; rfl
  | succ d ih => intro j; simp only [popRest, Stmt.len, ih, hc]
def runL (r : ℕ) (g : Bool → Tapes → Tapes) : List Bool → Tapes → Tapes
  | [], T => T
  | b :: w, T => runL r g w (g b (Function.update T r w))
theorem loop_xfer (r : ℕ) (s0 s1 : Stmt) (g : Bool → Tapes → Tapes) (c : ℕ)
    (hs : ∀ (b : Bool) (T : Tapes) (f : ℕ), ∃ k, k ≤ c ∧ (if b then s1 else s0).eval f T = some (.next (g b T), k))
    (hr : ∀ b T, g b T r = T r) :
    ∀ (w : Bits) (T : Tapes) (f : ℕ), T r = w → w.length < f →
      ∃ k, k ≤ (c + 2) * w.length + 1 ∧
        (Stmt.loop r false false s0 s1).eval f T = some (.next (runL r g w T), k) := by
  intro w
  induction w with
  | nil =>
    intro T f ht hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    exact ⟨1, by simp, by simp [Stmt.eval, ht, runL]⟩
  | cons b w ih =>
    intro T f ht hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    obtain ⟨k1, hk1, he1⟩ := hs b (Function.update T r w) f
    obtain ⟨k2, hk2, he2⟩ := ih (g b (Function.update T r w)) f (by rw [hr]; simp)
      (by simp at hf; omega)
    refine ⟨k2 + k1 + 2, ?_, ?_⟩
    · simp only [List.length_cons]; nlinarith
    · have hb : (if b = true then false else false) = false := by cases b <;> rfl
      simp only [Stmt.eval, ht, hb, Bool.false_eq_true, ↓reduceIte, he1, he2, Option.map_some, runL]
theorem runL_push (r d : ℕ) (hrd : r ≠ d) (cd : Bool → Bits) :
    ∀ (l : List Bool) (T : Tapes), T r = l →
      runL r (fun b T => Function.update T d (cd b ++ T d)) l T =
        Function.update (Function.update T r []) d (l.reverse.flatMap cd ++ T d) := by
  intro l
  induction l with
  | nil => intro T ht; simp [runL]; rw [← ht]; simp
  | cons b l ih =>
    intro T ht
    simp only [runL]
    rw [ih _ (by rw [Function.update_of_ne hrd]; simp)]
    funext i
    by_cases hi : i = d
    · subst hi; simp [Function.update_of_ne (Ne.symm hrd)]
    · by_cases hi2 : i = r
      · subst hi2; simp [Function.update_of_ne hrd]
      · simp [Function.update_of_ne hi, Function.update_of_ne hi2]
section TM
variable (M : Turing.TM2ComputableAux Bool Bool)
instance instK (M : Turing.TM2ComputableAux Bool Bool) : Fintype M.tm.K := M.tm.kFin
instance instL (M : Turing.TM2ComputableAux Bool Bool) : Fintype M.tm.Λ := M.tm.ΛFin
instance instS (M : Turing.TM2ComputableAux Bool Bool) : Fintype M.tm.σ := M.tm.σFin
def idx (k : M.tm.K) (g : M.tm.Γ k) : ℕ :=
  if h : Finite (M.tm.Γ k) then (@Finite.equivFin _ h g).val else 0
def nk (k : M.tm.K) : ℕ := Nat.card (M.tm.Γ k)
def symOf (k : M.tm.K) (i : ℕ) : Option (M.tm.Γ k) :=
  if h : ∃ g, idx M k g = i then some h.choose else none
def enc (k : M.tm.K) (L : List (M.tm.Γ k)) : Bits := L.flatMap (fun g => code (idx M k g))
def kIdx (k : M.tm.K) : ℕ := (Fintype.equivFin M.tm.K k).val
def reg (base : ℕ) (k : M.tm.K) : ℕ := 4 * (base + 1 + kIdx M k)
def stkT (base : ℕ) (B : Tapes) (S : ∀ k, List (M.tm.Γ k)) : Tapes :=
  fun i => if h : ∃ k, reg M base k = i then enc M h.choose (S h.choose) else B i
variable {M}
theorem idx_lt (hfin : ∀ k, Finite (M.tm.Γ k)) (k : M.tm.K) (g : M.tm.Γ k) : idx M k g < nk M k := by
  simp only [idx, dif_pos (hfin k), nk]; exact Fin.isLt _
theorem idx_inj (hfin : ∀ k, Finite (M.tm.Γ k)) (k : M.tm.K) {g g' : M.tm.Γ k}
    (h : idx M k g = idx M k g') : g = g' := by
  simp only [idx, dif_pos (hfin k)] at h
  exact (@Finite.equivFin _ (hfin k)).injective (Fin.ext h)
theorem symOf_idx (hfin : ∀ k, Finite (M.tm.Γ k)) (k : M.tm.K) (g : M.tm.Γ k) :
    symOf M k (idx M k g) = some g := by
  have h : ∃ g', idx M k g' = idx M k g := ⟨g, rfl⟩
  simp only [symOf, dif_pos h]
  exact congrArg some (idx_inj hfin k h.choose_spec)
theorem reg_inj {base : ℕ} {k k' : M.tm.K} (h : reg M base k = reg M base k') : k = k' := by
  simp only [reg, kIdx] at h
  exact (Fintype.equivFin M.tm.K).injective (Fin.ext (by omega))
theorem reg_mod (base : ℕ) (k : M.tm.K) : reg M base k % 4 = 0 := by simp [reg]
theorem reg_ne_Zr (base : ℕ) (k : M.tm.K) : reg M base k ≠ Zr := by
  intro h; have := reg_mod (M := M) base k; rw [h] at this; simp [Zr] at this
theorem reg_gt (base : ℕ) (k : M.tm.K) : 4 * base < reg M base k := by simp [reg]; omega
theorem stkT_reg (base : ℕ) (B : Tapes) (S : ∀ k, List (M.tm.Γ k)) (k : M.tm.K) :
    stkT M base B S (reg M base k) = enc M k (S k) := by
  have h : ∃ k', reg M base k' = reg M base k := ⟨k, rfl⟩
  simp only [stkT, dif_pos h]
  have e : h.choose = k := reg_inj h.choose_spec
  rw [e]
theorem stkT_of_ne (base : ℕ) (B : Tapes) (S : ∀ k, List (M.tm.Γ k)) (i : ℕ)
    (hi : ∀ k, reg M base k ≠ i) : stkT M base B S i = B i := by
  have h : ¬ ∃ k, reg M base k = i := fun ⟨k, hk⟩ => hi k hk
  simp only [stkT, dif_neg h]
theorem stkT_update (base : ℕ) (B : Tapes) (S : ∀ k, List (M.tm.Γ k)) (k : M.tm.K)
    (L : List (M.tm.Γ k)) [DecidableEq M.tm.K] :
    Function.update (stkT M base B S) (reg M base k) (enc M k L) =
      stkT M base B (Function.update S k L) := by
  funext i
  by_cases hi : i = reg M base k
  · subst hi; rw [Function.update_self, stkT_reg, Function.update_self]
  · rw [Function.update_of_ne hi]
    by_cases h : ∃ k', reg M base k' = i
    · simp only [stkT, dif_pos h]
      have hne : h.choose ≠ k := fun e => hi (by rw [← h.choose_spec, e])
      rw [Function.update_of_ne hne]
    · simp only [stkT, dif_neg h]
theorem stkT_self (base : ℕ) (B : Tapes) (S : ∀ k, List (M.tm.Γ k)) (k : M.tm.K) [DecidableEq M.tm.K] :
    stkT M base B (Function.update S k (S k)) = stkT M base B S := by
  rw [Function.update_eq_self]
theorem enc_cons (k : M.tm.K) (g : M.tm.Γ k) (L : List (M.tm.Γ k)) :
    enc M k (g :: L) = code (idx M k g) ++ enc M k L := by simp [enc]
variable (M)
def cmp (base : ℕ) (tg : M.tm.Λ → M.tm.σ → ℕ) (hA : ℕ) :
    Turing.TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → M.tm.σ → Stmt
  | .push k f q, v => .seq (pushCode (reg M base k) (idx M k (f v))) (cmp base tg hA q v)
  | .peek k f q, v => popTree (reg M base k)
      (fun i => .seq (pushCode (reg M base k) i) (cmp base tg hA q (f v (symOf M k i))))
      (cmp base tg hA q (f v none)) (nk M k)
  | .pop k f q, v => popTree (reg M base k)
      (fun i => cmp base tg hA q (f v (symOf M k i)))
      (cmp base tg hA q (f v none)) (nk M k)
  | .load a q, v => cmp base tg hA q (a v)
  | .branch p q₁ q₂, v => if p v then cmp base tg hA q₁ v else cmp base tg hA q₂ v
  | .goto l, v => .goto (tg (l v) v)
  | .halt, _ => .goto hA
def tgtOf (tg : M.tm.Λ → M.tm.σ → ℕ) (hA : ℕ) (c : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) : ℕ :=
  match c.l with
  | some l => tg l c.var
  | none => hA
variable {M}
theorem cmp_len (base : ℕ) (tg tg' : M.tm.Λ → M.tm.σ → ℕ) (hA hA' : ℕ) :
    ∀ q v, (cmp M base tg hA q v).len = (cmp M base tg' hA' q v).len := by
  intro q
  induction q with
  | push k f q ih => intro v; simp only [cmp, Stmt.len, ih]
  | peek k f q ih =>
    intro v; simp only [cmp, popTree, Stmt.len, ih]
    rw [popRest_len_congr _ _ (fun i => (Stmt.seq (pushCode (reg M base k) i)
      (cmp M base tg' hA' q (f v (symOf M k i))))) (fun i => by simp only [Stmt.len, ih])]
  | pop k f q ih =>
    intro v; simp only [cmp, popTree, Stmt.len, ih]
    rw [popRest_len_congr _ _ (fun i => cmp M base tg' hA' q (f v (symOf M k i))) (fun i => by
      simp only [ih])]
  | load a q ih => intro v; simp only [cmp, ih]
  | branch p q₁ q₂ ih₁ ih₂ => intro v; simp only [cmp]; split <;> simp only [ih₁, ih₂]
  | goto l => intro v; rfl
  | halt => intro v; rfl
theorem cmp_noLoop (base : ℕ) (tg : M.tm.Λ → M.tm.σ → ℕ) (hA : ℕ) :
    ∀ q v, NoLoop (cmp M base tg hA q v) := by
  intro q
  induction q with
  | push k f q ih => intro v; exact ⟨pushList_noLoop _ _, ih v⟩
  | peek k f q ih =>
    intro v; exact ⟨ih _, popRest_noLoop _ (fun i => Stmt.seq (pushCode (reg M base k) i)
      (cmp M base tg hA q (f v (symOf M k i)))) (fun i => ⟨pushList_noLoop _ _, ih _⟩) _ _,
      ⟨pushList_noLoop _ _, ih _⟩⟩
  | pop k f q ih => intro v; exact ⟨ih _, popRest_noLoop _ _ (fun i => ih _) _ _, ih _⟩
  | load a q ih => intro v; exact ih _
  | branch p q₁ q₂ ih₁ ih₂ => intro v; simp only [cmp]; split; exact ih₁ v; exact ih₂ v
  | goto l => intro v; trivial
  | halt => intro v; trivial
theorem cmp_noZ (base : ℕ) (tg : M.tm.Λ → M.tm.σ → ℕ) (hA : ℕ) :
    ∀ q v, (cmp M base tg hA q v).NoZ := by
  intro q
  induction q with
  | push k f q ih => intro v; exact ⟨pushList_noZ _ (reg_ne_Zr _ _) _, ih v⟩
  | peek k f q ih =>
    intro v; exact ⟨ih _, popRest_noZ _ (fun i => Stmt.seq (pushCode (reg M base k) i)
      (cmp M base tg hA q (f v (symOf M k i)))) (fun i => ⟨pushList_noZ _ (reg_ne_Zr _ _) _, ih _⟩) _ _,
      ⟨pushList_noZ _ (reg_ne_Zr _ _) _, ih _⟩⟩
  | pop k f q ih => intro v; exact ⟨ih _, popRest_noZ _ _ (fun i => ih _) _ _, ih _⟩
  | load a q ih => intro v; exact ih _
  | branch p q₁ q₂ ih₁ ih₂ => intro v; simp only [cmp]; split; exact ih₁ v; exact ih₂ v
  | goto l => intro v; trivial
  | halt => intro v; trivial
theorem notHalt_jump (j : ℕ) (T : Tapes) : NotHalt (.jump j T) := fun _ _ _ h => by cases h
theorem cmp_eval (hfin : ∀ k, Finite (M.tm.Γ k)) (base : ℕ) (tg : M.tm.Λ → M.tm.σ → ℕ) (hA : ℕ)
    (B : Tapes) : ∀ (q : Turing.TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)),
    ∃ k, (cmp M base tg hA q v).eval 0 (stkT M base B S) =
      some (.jump (tgtOf M tg hA (Turing.TM2.stepAux q v S))
        (stkT M base B (Turing.TM2.stepAux q v S).stk), k) := by
  intro q
  induction q with
  | push k f q ih =>
    intro v S
    obtain ⟨k1, h1⟩ := ih v (Function.update S k (f v :: S k))
    refine ⟨k1 + (idx M k (f v) + 1), ?_⟩
    simp only [cmp, Stmt.eval, pushCode_eval, stkT_reg]
    rw [← enc_cons, stkT_update, h1]
    simp [Out.shift]
  | peek k f q ih =>
    intro v S
    rcases hS : S k with _ | ⟨g, L⟩
    · obtain ⟨k1, h1⟩ := ih (f v none) S
      obtain ⟨k', _, he⟩ := popTree_eval_nil (reg M base k) 0 (nk M k) _ _ _ _ (notHalt_jump _ _) k1
        (by rw [stkT_reg, hS]; rfl) h1
      refine ⟨k', ?_⟩
      simp only [cmp, Turing.TM2.stepAux, hS, List.head?_nil]
      exact he
    · obtain ⟨k1, h1⟩ := ih (f v (some g)) S
      have ht : stkT M base B S (reg M base k) = code (idx M k g) ++ enc M k L := by
        rw [stkT_reg, hS, enc_cons]
      have hc : (Stmt.seq (pushCode (reg M base k) (idx M k g))
          (cmp M base tg hA q (f v (symOf M k (idx M k g))))).eval 0
            (Function.update (stkT M base B S) (reg M base k) (enc M k L)) =
          some (.jump (tgtOf M tg hA (Turing.TM2.stepAux q (f v (some g)) S))
            (stkT M base B (Turing.TM2.stepAux q (f v (some g)) S).stk), k1 + (idx M k g + 1)) := by
        simp only [Stmt.eval, pushCode_eval, Function.update_self, Function.update_idem]
        rw [← ht, Function.update_eq_self, symOf_idx hfin, h1]
        simp [Out.shift]
      obtain ⟨k', _, he⟩ := popTree_eval_code (reg M base k) 0 (nk M k)
        (fun i => Stmt.seq (pushCode (reg M base k) i) (cmp M base tg hA q (f v (symOf M k i))))
        (cmp M base tg hA q (f v none)) _ _ (notHalt_jump _ _) _ (idx M k g) (enc M k L) ht
        (by have := idx_lt hfin k g; omega) hc
      refine ⟨k', ?_⟩
      simp only [cmp, Turing.TM2.stepAux, hS, List.head?_cons]
      exact he
  | pop k f q ih =>
    intro v S
    rcases hS : S k with _ | ⟨g, L⟩
    · obtain ⟨k1, h1⟩ := ih (f v none) S
      obtain ⟨k', _, he⟩ := popTree_eval_nil (reg M base k) 0 (nk M k) _ _ _ _ (notHalt_jump _ _) k1
        (by rw [stkT_reg, hS]; rfl) h1
      refine ⟨k', ?_⟩
      simp only [cmp, Turing.TM2.stepAux, hS, List.head?_nil, List.tail_nil]
      rw [← hS, Function.update_eq_self]
      exact he
    · obtain ⟨k1, h1⟩ := ih (f v (some g)) (Function.update S k L)
      have ht : stkT M base B S (reg M base k) = code (idx M k g) ++ enc M k L := by
        rw [stkT_reg, hS, enc_cons]
      have hc : (cmp M base tg hA q (f v (symOf M k (idx M k g)))).eval 0
            (Function.update (stkT M base B S) (reg M base k) (enc M k L)) =
          some (.jump (tgtOf M tg hA (Turing.TM2.stepAux q (f v (some g)) (Function.update S k L)))
            (stkT M base B (Turing.TM2.stepAux q (f v (some g)) (Function.update S k L)).stk), k1) := by
        rw [stkT_update, symOf_idx hfin, h1]
      obtain ⟨k', _, he⟩ := popTree_eval_code (reg M base k) 0 (nk M k)
        (fun i => cmp M base tg hA q (f v (symOf M k i)))
        (cmp M base tg hA q (f v none)) _ _ (notHalt_jump _ _) _ (idx M k g) (enc M k L) ht
        (by have := idx_lt hfin k g; omega) hc
      refine ⟨k', ?_⟩
      simp only [cmp, Turing.TM2.stepAux, hS, List.head?_cons, List.tail_cons]
      exact he
  | load a q ih =>
    intro v S
    obtain ⟨k1, h1⟩ := ih (a v) S
    exact ⟨k1, by simpa [cmp, Turing.TM2.stepAux] using h1⟩
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S
    cases hp : p v
    · obtain ⟨k1, h1⟩ := ih₂ v S
      exact ⟨k1, by simpa [cmp, Turing.TM2.stepAux, hp] using h1⟩
    · obtain ⟨k1, h1⟩ := ih₁ v S
      exact ⟨k1, by simpa [cmp, Turing.TM2.stepAux, hp] using h1⟩
  | goto l =>
    intro v S
    exact ⟨1, by simp [cmp, Stmt.eval, Turing.TM2.stepAux, tgtOf]⟩
  | halt =>
    intro v S
    exact ⟨1, by simp [cmp, Stmt.eval, Turing.TM2.stepAux, tgtOf]⟩
end TM
section Layout
variable (M : Turing.TM2ComputableAux Bool Bool)
def Tmp (base : ℕ) : ℕ := 4 * base
def pairs : List (M.tm.Λ × M.tm.σ) := (Finset.univ : Finset (M.tm.Λ × M.tm.σ)).toList
def blen (base : ℕ) (p : M.tm.Λ × M.tm.σ) : ℕ := (cmp M base (fun _ _ => 0) 0 (M.tm.m p.1) p.2).len
def inS (X base tr0 : ℕ) : Stmt :=
  .seq (.loop X false false (.push (Tmp base) false) (.push (Tmp base) true))
    (.seq (.loop (Tmp base) false false
        (pushCode (reg M base M.tm.k₀) (idx M M.tm.k₀ (M.inputAlphabet.invFun false)))
        (pushCode (reg M base M.tm.k₀) (idx M M.tm.k₀ (M.inputAlphabet.invFun true))))
      (.goto tr0))
def ob (i : ℕ) : Bool :=
  match symOf M M.tm.k₁ i with
  | some g => M.outputAlphabet g
  | none => false
def outS (Y base : ℕ) : Stmt :=
  .seq (.loop (reg M base M.tm.k₁) false false
      (popRest (reg M base M.tm.k₁) (fun i => .push (Tmp base) (ob M i)) (nk M M.tm.k₁) 1)
      (.push (Tmp base) (ob M 0)))
    (.loop (Tmp base) false false (.push Y false) (.push Y true))
def lenIn (X base : ℕ) : ℕ := (inS M X base 0).len
def sumB (base : ℕ) : ℕ := ((pairs M).map (blen M base)).sum
def aT (a X base : ℕ) : ℕ := a + lenIn M X base
def tramp (a X base : ℕ) (p : M.tm.Λ × M.tm.σ) : ℕ := aT M a X base + (pairs M).idxOf p
def aB (a X base : ℕ) : ℕ := aT M a X base + (pairs M).length
def baddr (a X base : ℕ) (p : M.tm.Λ × M.tm.σ) : ℕ :=
  aB M a X base + (((pairs M).take ((pairs M).idxOf p)).map (blen M base)).sum
def hAd (a X base : ℕ) : ℕ := aB M a X base + sumB M base
def tgf (a X base : ℕ) : M.tm.Λ → M.tm.σ → ℕ := fun l v => tramp M a X base (l, v)
def blk (a X base : ℕ) (p : M.tm.Λ × M.tm.σ) : Stmt :=
  cmp M base (tgf M a X base) (hAd M a X base) (M.tm.m p.1) p.2
def blocksCode (bk : M.tm.Λ × M.tm.σ → Stmt) (ln : M.tm.Λ × M.tm.σ → ℕ) :
    ℕ → List (M.tm.Λ × M.tm.σ) → List Instruction
  | _, [] => []
  | addr, p :: ps => (bk p).comp addr ++ blocksCode bk ln (addr + ln p) ps
def code0 (a X Y base : ℕ) : List Instruction :=
  (inS M X base (tramp M a X base (M.tm.main, M.tm.initialState))).comp a ++
    (pairs M).map (fun p => jmp (baddr M a X base p)) ++
    blocksCode M (blk M a X base) (blen M base) (aB M a X base) (pairs M) ++
    (outS M Y base).comp (hAd M a X base)
variable {M}
theorem blk_len (a X base : ℕ) (p : M.tm.Λ × M.tm.σ) : (blk M a X base p).len = blen M base p :=
  cmp_len _ _ _ _ _ _ _
theorem inS_len (X base tr0 : ℕ) : (inS M X base tr0).len = lenIn M X base := rfl
theorem blocksCode_length (bk : M.tm.Λ × M.tm.σ → Stmt) (ln : M.tm.Λ × M.tm.σ → ℕ)
    (h : ∀ p, (bk p).len = ln p) : ∀ ps addr, (blocksCode M bk ln addr ps).length = (ps.map ln).sum := by
  intro ps; induction ps with
  | nil => intro addr; rfl
  | cons p ps ih => intro addr; simp [blocksCode, ih, Stmt.length_comp, h]
theorem placed_blocks (P : Program) (bk : M.tm.Λ × M.tm.σ → Stmt) (ln : M.tm.Λ × M.tm.σ → ℕ)
    (h : ∀ p, (bk p).len = ln p) : ∀ ps addr, Placed P addr (blocksCode M bk ln addr ps) →
      ∀ i (hi : i < ps.length), Placed P (addr + ((ps.take i).map ln).sum)
        ((bk ps[i]).comp (addr + ((ps.take i).map ln).sum)) := by
  intro ps; induction ps with
  | nil => intro addr _ i hi; simp at hi
  | cons p ps ih =>
    intro addr hP i hi
    simp only [blocksCode, Placed.append, Stmt.length_comp, h] at hP
    rcases i with _ | i
    · simpa using hP.1
    · have := ih (addr + ln p) hP.2 i (by simpa using hi)
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      rw [show addr + (ln p + (List.map ln (List.take i ps)).sum) =
        addr + ln p + (List.map ln (List.take i ps)).sum by omega]
      exact this
theorem code0_length (a X Y base : ℕ) :
    (code0 M a X Y base).length = lenIn M X base + (pairs M).length + sumB M base + (outS M Y base).len := by
  simp only [code0, List.length_append, Stmt.length_comp, List.length_map, inS_len]
  rw [blocksCode_length _ _ (blk_len a X base)]
  rfl
theorem mem_pairs (p : M.tm.Λ × M.tm.σ) : p ∈ pairs M := by simp [pairs]
theorem idxOf_lt (p : M.tm.Λ × M.tm.σ) : (pairs M).idxOf p < (pairs M).length :=
  List.idxOf_lt_length_iff.2 (mem_pairs p)
theorem sum_take_le (l : List ℕ) (i : ℕ) : (l.take i).sum ≤ l.sum := by
  have := List.sum_take_add_sum_drop l i; omega
theorem baddr_bounds (a X base : ℕ) (p : M.tm.Λ × M.tm.σ) :
    aB M a X base ≤ baddr M a X base p ∧
      baddr M a X base p + blen M base p ≤ hAd M a X base := by
  refine ⟨by simp [baddr], ?_⟩
  have hi := idxOf_lt (M := M) p
  have e : ((pairs M).take ((pairs M).idxOf p + 1)).map (blen M base) =
      ((pairs M).take ((pairs M).idxOf p)).map (blen M base) ++ [blen M base p] := by
    rw [List.take_succ, List.getElem?_eq_getElem hi, List.getElem_idxOf hi]; simp
  have h2 := sum_take_le ((pairs M).map (blen M base)) ((pairs M).idxOf p + 1)
  rw [← List.map_take, e, List.sum_append] at h2
  simp only [List.sum_cons, List.sum_nil] at h2
  simp only [baddr, hAd, sumB]; omega
end Layout
section Phases
variable {M : Turing.TM2ComputableAux Bool Bool}
theorem flatMap_single (l : List Bool) : (l.flatMap fun b => [b]) = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih]
theorem tmp_ne_reg (base : ℕ) (k : M.tm.K) : Tmp base ≠ reg M base k := by
  have := reg_gt (M := M) base k; simp [Tmp]; omega
theorem inS_eval (hfin : ∀ k, Finite (M.tm.Γ k)) (X base tr0 : ℕ) (hXT : X ≠ Tmp base)
    (hXR : X ≠ reg M base M.tm.k₀)
    (T : Tapes) (w : Bits) (hTX : T X = w) (hTmp : T (Tmp base) = []) :
    ∃ k, k ≤ (nk M M.tm.k₀ + 6) * (w.length + 1) ∧
      (inS M X base tr0).eval (w.length + 1) T = some (.jump tr0
        (Function.update (Function.update (Function.update (Function.update T X []) (Tmp base)
          w.reverse) (Tmp base) []) (reg M base M.tm.k₀)
          (w.flatMap (fun b => code (idx M M.tm.k₀ (M.inputAlphabet.invFun b))) ++
            T (reg M base M.tm.k₀))), k) := by
  have hR0T := tmp_ne_reg (M := M) base M.tm.k₀
  obtain ⟨k1, hk1, he1⟩ := loop_xfer X (.push (Tmp base) false) (.push (Tmp base) true)
    (fun b T => Function.update T (Tmp base) ([b] ++ T (Tmp base))) 1
    (fun b T f => ⟨1, le_rfl, by cases b <;> simp [Stmt.eval]⟩)
    (fun b T => by simp [Function.update_of_ne hXT]) w T (w.length + 1) hTX (by omega)
  rw [runL_push X (Tmp base) hXT (fun b => [b]) w T hTX, flatMap_single, hTmp,
    List.append_nil] at he1
  set T1 := Function.update (Function.update T X []) (Tmp base) w.reverse with hT1
  have hT1t : T1 (Tmp base) = w.reverse := by simp [hT1]
  obtain ⟨k2, hk2, he2⟩ := loop_xfer (Tmp base)
    (pushCode (reg M base M.tm.k₀) (idx M M.tm.k₀ (M.inputAlphabet.invFun false)))
    (pushCode (reg M base M.tm.k₀) (idx M M.tm.k₀ (M.inputAlphabet.invFun true)))
    (fun b T => Function.update T (reg M base M.tm.k₀)
      (code (idx M M.tm.k₀ (M.inputAlphabet.invFun b)) ++ T (reg M base M.tm.k₀)))
    (nk M M.tm.k₀ + 1)
    (fun b T f => by
      refine ⟨idx M M.tm.k₀ (M.inputAlphabet.invFun b) + 1, ?_, ?_⟩
      · have := idx_lt hfin M.tm.k₀ (M.inputAlphabet.invFun b); omega
      · cases b <;> simp [pushCode_eval])
    (fun b T => by simp [Function.update_of_ne hR0T])
    w.reverse T1 (w.length + 1) hT1t (by simp)
  rw [runL_push (Tmp base) (reg M base M.tm.k₀) hR0T _ w.reverse T1 hT1t, List.reverse_reverse] at he2
  have hT1R : T1 (reg M base M.tm.k₀) = T (reg M base M.tm.k₀) := by
    simp [hT1, Function.update_of_ne (Ne.symm hR0T), Function.update_of_ne (Ne.symm hXR)]
  rw [hT1R] at he2
  refine ⟨1 + k2 + k1, ?_, ?_⟩
  · simp only [List.length_reverse] at hk2
    nlinarith
  · simp only [inS, Stmt.eval, he1, he2, Option.map_some, Out.shift]
theorem outLoop_eval (hfin : ∀ k, Finite (M.tm.Γ k)) (base : ℕ) :
    ∀ (L : List (M.tm.Γ M.tm.k₁)) (T : Tapes) (f : ℕ),
      T (reg M base M.tm.k₁) = enc M M.tm.k₁ L → L.length < f →
      ∃ k, k ≤ (2 * nk M M.tm.k₁ + 6) * L.length + 1 ∧
        (Stmt.loop (reg M base M.tm.k₁) false false
          (popRest (reg M base M.tm.k₁) (fun i => .push (Tmp base) (ob M i)) (nk M M.tm.k₁) 1)
          (.push (Tmp base) (ob M 0))).eval f T =
        some (.next (Function.update (Function.update T (reg M base M.tm.k₁) []) (Tmp base)
          ((L.map M.outputAlphabet).reverse ++ T (Tmp base))), k) := by
  have hRT := tmp_ne_reg (M := M) base M.tm.k₁
  intro L
  induction L with
  | nil =>
    intro T f hT hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    refine ⟨1, by simp, ?_⟩
    have hT' : T (reg M base M.tm.k₁) = [] := by simpa [enc] using hT
    simp only [Stmt.eval, hT']
    congr
    funext i
    by_cases h1 : i = Tmp base
    · subst h1; simp
    · by_cases h2 : i = reg M base M.tm.k₁
      · subst h2; simp [Function.update_of_ne (Ne.symm hRT), hT']
      · simp [Function.update_of_ne h1, Function.update_of_ne h2]
  | cons g L ih =>
    intro T f hT hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    rw [enc_cons] at hT
    have hob : ob M (idx M M.tm.k₁ g) = M.outputAlphabet g := by
      simp [ob, symOf_idx hfin]
    set T2 := Function.update (Function.update T (reg M base M.tm.k₁) (enc M M.tm.k₁ L)) (Tmp base)
      (M.outputAlphabet g :: T (Tmp base)) with hT2
    have hT2R : T2 (reg M base M.tm.k₁) = enc M M.tm.k₁ L := by
      simp [hT2, Function.update_of_ne (Ne.symm hRT)]
    obtain ⟨k2, hk2, he2⟩ := ih T2 f hT2R (by simp at hf; omega)
    have hfin2 : Function.update (Function.update T2 (reg M base M.tm.k₁) []) (Tmp base)
        ((L.map M.outputAlphabet).reverse ++ T2 (Tmp base)) =
        Function.update (Function.update T (reg M base M.tm.k₁) []) (Tmp base)
          (((g :: L).map M.outputAlphabet).reverse ++ T (Tmp base)) := by
      funext i
      by_cases h1 : i = Tmp base
      · subst h1; simp [hT2]
      · by_cases h2 : i = reg M base M.tm.k₁
        · subst h2; simp [Function.update_of_ne (Ne.symm hRT)]
        · simp [hT2, Function.update_of_ne h1, Function.update_of_ne h2]
    rw [hfin2] at he2
    have hidx := idx_lt hfin M.tm.k₁ g
    rcases hi : idx M M.tm.k₁ g with _ | m
    · rw [hi] at hT hob
      simp only [code, List.replicate_zero, List.nil_append, List.singleton_append] at hT
      refine ⟨k2 + 1 + 2, by simp only [List.length_cons]; nlinarith, ?_⟩
      have hs : (Stmt.push (Tmp base) (ob M 0)).eval f
          (Function.update T (reg M base M.tm.k₁) (enc M M.tm.k₁ L)) = some (.next T2, 1) := by
        simp only [Stmt.eval, hob, hT2]
        rw [Function.update_of_ne hRT]
      simp only [Stmt.eval, hT, Bool.false_eq_true, ↓reduceIte, hs, he2, Option.map_some]
    · rw [hi] at hT hob hidx
      simp only [code, List.replicate_succ, List.cons_append, List.append_assoc,
        List.singleton_append, List.nil_append] at hT
      obtain ⟨k1, hk1, he1⟩ := popRest_eval (reg M base M.tm.k₁) f
        (fun i => .push (Tmp base) (ob M i)) (.next T2) (fun _ _ _ h => by cases h) 1
        (enc M M.tm.k₁ L) m (nk M M.tm.k₁) 1
        (Function.update T (reg M base M.tm.k₁) (List.replicate m false ++ true :: enc M M.tm.k₁ L))
        (by simp) (by omega)
        (by
          rw [Function.update_idem, show 1 + m = m + 1 by omega]
          simp only [Stmt.eval, hob, hT2]
          rw [Function.update_of_ne hRT])
      refine ⟨k2 + k1 + 2, by simp only [List.length_cons]; nlinarith, ?_⟩
      simp only [Stmt.eval, hT, Bool.false_eq_true, ↓reduceIte, he1, he2, Option.map_some]
theorem outS_eval (hfin : ∀ k, Finite (M.tm.Γ k)) (Y base : ℕ) (hYT : Y ≠ Tmp base)
    (hYR : Y ≠ reg M base M.tm.k₁) (T : Tapes) (L : List (M.tm.Γ M.tm.k₁))
    (hT : T (reg M base M.tm.k₁) = enc M M.tm.k₁ L) (hTmp : T (Tmp base) = []) (hY : T Y = []) :
    ∃ k, k ≤ (2 * nk M M.tm.k₁ + 10) * (L.length + 1) ∧
      (outS M Y base).eval (L.length + 1) T = some (.next
        (Function.update (Function.update (Function.update (Function.update T (reg M base M.tm.k₁) [])
          (Tmp base) (L.map M.outputAlphabet).reverse) (Tmp base) []) Y (L.map M.outputAlphabet)), k) := by
  obtain ⟨k1, hk1, he1⟩ := outLoop_eval hfin base L T (L.length + 1) hT (by omega)
  rw [hTmp, List.append_nil] at he1
  set T1 := Function.update (Function.update T (reg M base M.tm.k₁) []) (Tmp base)
    (L.map M.outputAlphabet).reverse with hT1
  have hT1t : T1 (Tmp base) = (L.map M.outputAlphabet).reverse := by simp [hT1]
  obtain ⟨k2, hk2, he2⟩ := loop_xfer (Tmp base) (.push Y false) (.push Y true)
    (fun b T => Function.update T Y ([b] ++ T Y)) 1
    (fun b T f => ⟨1, le_rfl, by cases b <;> simp [Stmt.eval]⟩)
    (fun b T => by simp [Function.update_of_ne (Ne.symm hYT)]) _ T1 (L.length + 1) hT1t (by simp)
  rw [runL_push (Tmp base) Y (Ne.symm hYT) (fun b => [b]) _ T1 hT1t, flatMap_single,
    List.reverse_reverse] at he2
  have hT1Y : T1 Y = [] := by
    simp [hT1, Function.update_of_ne hYT, Function.update_of_ne hYR, hY]
  rw [hT1Y, List.append_nil] at he2
  refine ⟨k2 + k1, ?_, ?_⟩
  · simp only [List.length_reverse, List.length_map] at hk2
    nlinarith
  · simp only [outS, Stmt.eval, he1, he2, Option.map_some, Out.shift]
end Phases
section Sim
variable {M : Turing.TM2ComputableAux Bool Bool}
theorem iter_none {α : Type} (f : α → Option α) : ∀ n, (flip bind f)^[n] none = none := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih
theorem placed_tramp {P : Program} {a X Y base : ℕ} (hP : Placed P a (code0 M a X Y base))
    (p : M.tm.Λ × M.tm.σ) :
    P[tramp M a X base p]? = some (jmp (baddr M a X base p)) := by
  simp only [code0, Placed.append] at hP
  have h := hP.1.1.2 ((pairs M).idxOf p) (by simpa using idxOf_lt p)
  rw [Stmt.length_comp, inS_len] at h
  rw [tramp, aT, h, List.getElem?_map, List.getElem?_eq_getElem (idxOf_lt p),
    List.getElem_idxOf (idxOf_lt p)]
  rfl
theorem placed_blk {P : Program} {a X Y base : ℕ} (hP : Placed P a (code0 M a X Y base))
    (p : M.tm.Λ × M.tm.σ) :
    Placed P (baddr M a X base p) ((blk M a X base p).comp (baddr M a X base p)) := by
  simp only [code0, Placed.append] at hP
  have h := placed_blocks P (blk M a X base) (blen M base) (blk_len a X base) (pairs M)
    (aB M a X base) (by
      have := hP.1.2
      rw [List.length_append, Stmt.length_comp, inS_len, List.length_map,
        show a + (lenIn M X base + (pairs M).length) = aB M a X base by simp [aB, aT]; omega] at this
      exact this) ((pairs M).idxOf p) (idxOf_lt p)
  rw [List.getElem_idxOf (idxOf_lt p)] at h
  exact h
theorem sim (hfin : ∀ k, Finite (M.tm.Γ k)) (P : Program) (A : Oracle) (a X Y base : ℕ)
    (hP : Placed P a (code0 M a X Y base)) (Bb : Tapes) (hBZ : Bb Zr = [])
    (out : List (M.tm.Γ M.tm.k₁)) :
    ∀ (n : ℕ) (l : M.tm.Λ) (var : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)),
      (flip bind M.tm.step)^[n] (some (⟨some l, var, S⟩ : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ)) =
        some (Turing.haltList M.tm out) →
      ∀ u : LV, u.pc = tramp M a X base (l, var) → u.running = true → u.tapes = stkT M base Bb S →
        Reaches P A (region a (lenIn M X base + (pairs M).length + sumB M base)) u
          ((1 + sumB M base) * n)
          { u with pc := hAd M a X base, tapes := stkT M base Bb (Turing.haltList M.tm out).stk } := by
  have hZ : ∀ S, stkT M base Bb S Zr = [] := fun S => by
    rw [stkT_of_ne _ _ _ _ (fun k => reg_ne_Zr base k)]; exact hBZ
  intro n
  induction n with
  | zero =>
    intro l var S h
    simp only [Function.iterate_zero, id] at h
    have := congrArg Turing.TM2.Cfg.l (Option.some.inj h)
    simp [Turing.haltList] at this
  | succ n ih =>
    intro l var S h u hpc hr hT
    rw [Function.iterate_succ_apply] at h
    change (flip bind M.tm.step)^[n] (some (Turing.TM2.stepAux (M.tm.m l) var S)) = _ at h
    obtain ⟨kb, hkb⟩ := cmp_eval hfin base (tgf M a X base) (hAd M a X base) Bb (M.tm.m l) var S
    have hbb := baddr_bounds (M := M) a X base (l, var)
    have hlenb : (blk M a X base (l, var)).len = blen M base (l, var) := blk_len _ _ _ _
    have hkle : kb ≤ blen M base (l, var) := by
      rw [← hlenb]; exact eval_le_len _ (cmp_noLoop _ _ _ _ _) _ _ _ _ hkb
    have hti := idxOf_lt (M := M) (l, var)
    have hhAd : hAd M a X base = a + (lenIn M X base + (pairs M).length + sumB M base) := by
      simp [hAd, aB, aT]; omega
    have htr : ∀ p, a ≤ tramp M a X base p ∧ tramp M a X base p < aB M a X base := by
      intro p; have := idxOf_lt (M := M) p; simp [tramp, aB, aT]; omega
    have haB : aB M a X base = a + lenIn M X base + (pairs M).length := rfl
    have hu1 : u ∉ region a (lenIn M X base + (pairs M).length + sumB M base) :=
      not_mem_region (by rw [hpc]; exact (htr _).1) (by rw [hpc]; have := (htr (l, var)).2; omega)
    have hjmp := lstep_jmp (A := A) hr (by rw [hpc]; exact placed_tramp hP (l, var))
      (by rw [hT]; exact hZ S)
    set u1 : LV := { u with pc := baddr M a X base (l, var) } with hu1def
    rcases hc : Turing.TM2.stepAux (M.tm.m l) var S with ⟨l', var', S'⟩
    rw [hc] at hkb h
    have hRsub : region a (lenIn M X base + (pairs M).length + sumB M base) ⊆
        region (baddr M a X base (l, var)) (blk M a X base (l, var)).len :=
      region_sub (by omega) (by rw [hlenb]; omega)
    cases l' with
    | none =>
      rcases n with _ | n
      · simp only [Function.iterate_zero, id] at h
        have hS' : S' = (Turing.haltList M.tm out).stk := by rw [← Option.some.inj h]
        obtain ⟨hR, -⟩ := comp_correct P A 0 (blk M a X base (l, var)) (baddr M a X base (l, var))
          (stkT M base Bb S) _ kb hkb (cmp_noZ _ _ _ _ _) (placed_blk hP (l, var)) (hZ S)
          (fun j T' he => by
            simp only [Out.jump.injEq] at he; obtain ⟨rfl, rfl⟩ := he
            simp only [tgtOf]; rw [hlenb]; omega)
          u1 rfl hr (by simp [hu1def, hT])
        have hv : outView u1 (baddr M a X base (l, var)) (blk M a X base (l, var)).len
            (.jump (tgtOf M (tgf M a X base) (hAd M a X base) ⟨none, var', S'⟩)
              (stkT M base Bb (⟨none, var', S'⟩ : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ).stk)) =
            { u with pc := hAd M a X base, tapes := stkT M base Bb (Turing.haltList M.tm out).stk } := by
          simp [outView, tgtOf, hu1def, hS']
        rw [hv] at hR
        refine (Reaches.step hu1 hjmp (Reaches.widen hRsub hR (stopped_end ?_))).mono ?_
        · simp [hhAd]
        · nlinarith
      · rw [Function.iterate_succ_apply] at h
        change (flip bind M.tm.step)^[n] none = _ at h
        rw [iter_none] at h; cases h
    | some l' =>
      obtain ⟨hR, -⟩ := comp_correct P A 0 (blk M a X base (l, var)) (baddr M a X base (l, var))
        (stkT M base Bb S) _ kb hkb (cmp_noZ _ _ _ _ _) (placed_blk hP (l, var)) (hZ S)
        (fun j T' he => by
          simp only [Out.jump.injEq] at he; obtain ⟨rfl, rfl⟩ := he
          simp only [tgtOf, tgf]; have := htr (l', var'); omega)
        u1 rfl hr (by simp [hu1def, hT])
      have hIH := ih l' var' S' h (outView u1 (baddr M a X base (l, var))
        (blk M a X base (l, var)).len (.jump (tgtOf M (tgf M a X base) (hAd M a X base) ⟨some l', var', S'⟩)
          (stkT M base Bb S'))) (by simp [outView, tgtOf, tgf]) (by simp [outView, hu1def, hr])
        (by simp [outView])
      have hv : ∀ w : LV, w.running = u.running → w.output = u.output → w.requests = u.requests →
          w.qcost = u.qcost → ({ w with pc := hAd M a X base, tapes := stkT M base Bb (Turing.haltList M.tm out).stk } : LV) = { u with pc := hAd M a X base, tapes := stkT M base Bb (Turing.haltList M.tm out).stk } := by
        intro w h1 h2 h3 h4; cases w; cases u; simp_all
      rw [hv _ (by simp [outView, hu1def]) (by simp [outView, hu1def]) (by simp [outView, hu1def])
        (by simp [outView, hu1def])] at hIH
      rw [hv] at hIH
      refine (Reaches.step hu1 hjmp (Reaches.seq hRsub hR hIH)).mono ?_
      nlinarith
      all_goals rfl
end Sim
section Main
variable {M : Turing.TM2ComputableAux Bool Bool}
theorem stkT_char (base : ℕ) (B T' : Tapes) (S : ∀ k, List (M.tm.Γ k))
    (h1 : ∀ k, T' (reg M base k) = enc M k (S k)) (h2 : ∀ i, (∀ k, reg M base k ≠ i) → T' i = B i) :
    T' = stkT M base B S := by
  funext i
  by_cases h : ∃ k, reg M base k = i
  · obtain ⟨k, rfl⟩ := h; rw [stkT_reg, h1]
  · push Not at h; rw [stkT_of_ne _ _ _ _ h, h2 _ h]
theorem initList_stk (l : List (M.tm.Γ M.tm.k₀)) (k : M.tm.K) [DecidableEq M.tm.K] :
    (Turing.initList M.tm l).stk k = if h : k = M.tm.k₀ then h ▸ l else [] := by
  simp only [Turing.initList]
  split <;> rename_i h
  · subst h; rfl
  · rfl
theorem haltList_stk (l : List (M.tm.Γ M.tm.k₁)) (k : M.tm.K) :
    (Turing.haltList M.tm l).stk k = if h : k = M.tm.k₁ then h ▸ l else [] := by
  simp only [Turing.haltList]
  split <;> rename_i h
  · subst h; rfl
  · rfl
end Main
end T2
open T2 in
def tm2Code (M : Turing.TM2ComputableAux Bool Bool) (a X Y base : ℕ) : List Instruction :=
  T2.code0 M a X Y base
theorem tm2Code_length (M : Turing.TM2ComputableAux Bool Bool) (a X Y base : ℕ) :
    (tm2Code M a X Y base).length = (tm2Code M 0 X Y base).length := by
  simp only [tm2Code, T2.code0_length]
open T2 in
theorem tm2_correct (M : Turing.TM2ComputableAux Bool Bool) (hfin : ∀ k, Finite (M.tm.Γ k))
    (X Y base : ℕ) (hX : X % 4 = 0) (hY : Y % 4 = 0) (hXY : X ≠ Y) (hXb : X < 4 * base)
    (hYb : Y < 4 * base) :
    ∃ C : ℕ, ∀ (P : Program) (A : Oracle) (a : ℕ), Placed P a (tm2Code M a X Y base) →
      ∀ (w out : Bits) (m : ℕ),
        Turing.TM2OutputsInTime M.tm (w.map M.inputAlphabet.invFun)
          (some (out.map M.outputAlphabet.invFun)) m →
        ∀ v : LV, v.pc = a → v.running = true → v.tapes X = w → v.tapes Y = [] →
          v.tapes Zr = [] → (∀ j, base ≤ j → v.tapes (4 * j) = []) →
          Reaches P A (region a (tm2Code M a X Y base).length) v
            (C * (m + w.length + out.length + 1))
            { v with pc := a + (tm2Code M a X Y base).length,
                     tapes := Function.update (Function.update v.tapes X []) Y out } := by
  refine ⟨nk M M.tm.k₀ + 6 + (1 + sumB M base) + (2 * nk M M.tm.k₁ + 10), ?_⟩
  intro P A a hP w out m hTM v hpc hr hvX hvY hvZ hscr
  obtain ⟨⟨n, hn⟩, hnm⟩ := hTM
  simp only [Option.map_some] at hn
  have hXT : X ≠ Tmp base := by simp [Tmp]; omega
  have hYT : Y ≠ Tmp base := by simp [Tmp]; omega
  have hXR : ∀ k, X ≠ reg M base k := fun k => by have := reg_gt (M := M) base k; omega
  have hYR : ∀ k, Y ≠ reg M base k := fun k => by have := reg_gt (M := M) base k; omega
  have hZX : Zr ≠ X := by intro h; rw [← h] at hX; simp [Zr] at hX
  have hTmpv : v.tapes (Tmp base) = [] := hscr base le_rfl
  have hregv : ∀ k, v.tapes (reg M base k) = [] := fun k => by
    simp only [reg]; exact hscr _ (by omega)
  set Bb : Tapes := Function.update v.tapes X [] with hBb
  have hBZ : Bb Zr = [] := by simp [hBb, Function.update_of_ne hZX, hvZ]
  have hlen : (tm2Code M a X Y base).length =
      lenIn M X base + (pairs M).length + sumB M base + (outS M Y base).len := code0_length a X Y base
  simp only [tm2Code] at hP
  have hP' := hP
  simp only [code0, Placed.append] at hP'
  set tr0 := tramp M a X base (M.tm.main, M.tm.initialState) with htr0
  obtain ⟨k1, hk1, he1⟩ := inS_eval hfin X base tr0 hXT (hXR _) v.tapes w hvX hTmpv
  set S0 := (Turing.initList M.tm (w.map M.inputAlphabet.invFun)).stk with hS0
  have hT1 : Function.update (Function.update (Function.update (Function.update v.tapes X [])
      (Tmp base) w.reverse) (Tmp base) []) (reg M base M.tm.k₀)
      (w.flatMap (fun b => code (idx M M.tm.k₀ (M.inputAlphabet.invFun b))) ++
        v.tapes (reg M base M.tm.k₀)) = stkT M base Bb S0 := by
    apply stkT_char
    · intro k
      by_cases hk : k = M.tm.k₀
      · subst hk
        rw [Function.update_self, hregv, List.append_nil, hS0, initList_stk, dif_pos rfl]
        simp [enc, List.flatMap_map]
      · rw [Function.update_of_ne (fun e => hk (reg_inj e)), Function.update_of_ne (Ne.symm (tmp_ne_reg _ _)),
          Function.update_of_ne (Ne.symm (tmp_ne_reg _ _)), Function.update_of_ne (Ne.symm (hXR k)),
          hregv, hS0, initList_stk, dif_neg hk]
        rfl
    · intro i hi
      rw [Function.update_of_ne (Ne.symm (hi _))]
      by_cases h1 : i = Tmp base
      · subst h1; simp [hBb, Function.update_of_ne (Ne.symm hXT), hTmpv]
      · rw [Function.update_of_ne h1, Function.update_of_ne h1]
  rw [hT1] at he1
  have hinPlaced : Placed P a ((inS M X base tr0).comp a) := hP'.1.1.1
  have htrb : a + lenIn M X base ≤ tr0 := by simp [htr0, tramp, aT]
  have htrb2 : tr0 < a + lenIn M X base + (pairs M).length := by
    have := idxOf_lt (M := M) (M.tm.main, M.tm.initialState); simp [htr0, tramp, aT]; omega
  obtain ⟨hIn, -⟩ := comp_correct P A (w.length + 1) (inS M X base tr0) a v.tapes _ k1 he1
    ⟨⟨by simp [Stmt.NoZ, Tmp, Zr]; omega, by simp [Stmt.NoZ, Tmp, Zr]; omega⟩,
      ⟨pushList_noZ _ (reg_ne_Zr _ _) _, pushList_noZ _ (reg_ne_Zr _ _) _⟩, trivial⟩
    hinPlaced hvZ
    (fun j T' he => by
      simp only [Out.jump.injEq] at he; obtain ⟨rfl, -⟩ := he
      rw [inS_len]; omega)
    v hpc hr rfl
  simp only [outView] at hIn
  have hhalt : (flip bind M.tm.step)^[n]
      (some (⟨some M.tm.main, M.tm.initialState, S0⟩ : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ)) =
      some (Turing.haltList M.tm (out.map M.outputAlphabet.invFun)) := hn
  have hSim := sim hfin P A a X Y base hP Bb hBZ (out.map M.outputAlphabet.invFun) n M.tm.main
    M.tm.initialState S0 hhalt { v with pc := tr0, tapes := stkT M base Bb S0 } rfl hr rfl
  set Sh := (Turing.haltList M.tm (out.map M.outputAlphabet.invFun)).stk with hSh
  have hShk : ∀ k, k ≠ M.tm.k₁ → Sh k = [] := fun k hk => by
    rw [hSh, haltList_stk, dif_neg hk]
  have hSh1 : Sh M.tm.k₁ = out.map M.outputAlphabet.invFun := by rw [hSh, haltList_stk, dif_pos rfl]
  obtain ⟨k3, hk3, he3⟩ := outS_eval hfin Y base hYT (hYR _) (stkT M base Bb Sh)
    (out.map M.outputAlphabet.invFun) (by rw [stkT_reg, hSh1])
    (by rw [stkT_of_ne _ _ _ _ (fun k => Ne.symm (tmp_ne_reg _ _))]; simp [hBb, Function.update_of_ne (Ne.symm hXT), hTmpv])
    (by rw [stkT_of_ne _ _ _ _ (fun k => Ne.symm (hYR k))]; simp [hBb, Function.update_of_ne (Ne.symm hXY), hvY])
  have hmap : (out.map M.outputAlphabet.invFun).map M.outputAlphabet = out := by
    simp [List.map_map]
  rw [hmap] at he3
  have hT3 : Function.update (Function.update (Function.update (Function.update (stkT M base Bb Sh)
      (reg M base M.tm.k₁) []) (Tmp base) out.reverse) (Tmp base) []) Y out =
      Function.update (Function.update v.tapes X []) Y out := by
    funext i
    by_cases hiY : i = Y
    · subst hiY; simp
    · rw [Function.update_of_ne hiY, Function.update_of_ne hiY]
      by_cases hiT : i = Tmp base
      · subst hiT; simp [Function.update_of_ne (Ne.symm hXT), hTmpv]
      · rw [Function.update_of_ne hiT, Function.update_of_ne hiT]
        by_cases hreg : ∃ k, reg M base k = i
        · obtain ⟨k, rfl⟩ := hreg
          rw [Function.update_of_ne (Ne.symm (hXR k)), hregv]
          by_cases hk : k = M.tm.k₁
          · subst hk; simp
          · rw [Function.update_of_ne (fun e => hk (reg_inj e)), stkT_reg, hShk k hk]; rfl
        · push Not at hreg
          have hne : i ≠ reg M base M.tm.k₁ := fun e => hreg _ e.symm
          rw [Function.update_of_ne hne, stkT_of_ne _ _ _ _ hreg]
  rw [List.length_map, hT3] at he3
  have hhAd : hAd M a X base = a + (lenIn M X base + (pairs M).length + sumB M base) := by
    simp [hAd, aB, aT]; omega
  have houtPlaced : Placed P (hAd M a X base) ((outS M Y base).comp (hAd M a X base)) := by
    have := hP'.2
    simp only [List.length_append, Stmt.length_comp, inS_len, List.length_map,
      blocksCode_length _ _ (blk_len a X base)] at this
    rw [show a + (lenIn M X base + (pairs M).length + (List.map (blen M base) (pairs M)).sum) =
      hAd M a X base by rw [hhAd]; rfl] at this
    exact this
  obtain ⟨hOut, -⟩ := comp_correct P A (out.length + 1) (outS M Y base) (hAd M a X base) _ _ k3 he3
    ⟨⟨popRest_noZ _ _ (fun i => by simp [Stmt.NoZ, Tmp, Zr]; omega) _ _, by simp [Stmt.NoZ, Tmp, Zr]; omega⟩,
      ⟨by simp [Stmt.NoZ]; intro h; rw [h] at hY; simp [Zr] at hY,
       by simp [Stmt.NoZ]; intro h; rw [h] at hY; simp [Zr] at hY⟩⟩
    houtPlaced (by rw [stkT_of_ne _ _ _ _ (fun k => reg_ne_Zr base k)]; exact hBZ)
    (fun j T' he => by cases he)
    { { v with pc := tr0, tapes := stkT M base Bb S0 } with pc := hAd M a X base, tapes := stkT M base Bb Sh }
    rfl hr rfl
  simp only [outView] at hOut
  have hR1 : region a (tm2Code M a X Y base).length ⊆ region a (lenIn M X base) :=
    region_sub le_rfl (by rw [hlen]; omega)
  have hR2 : region a (tm2Code M a X Y base).length ⊆
      region a (lenIn M X base + (pairs M).length + sumB M base) :=
    region_sub le_rfl (by rw [hlen]; omega)
  have hR3 : region a (tm2Code M a X Y base).length ⊆ region (hAd M a X base) (outS M Y base).len :=
    region_sub (by omega) (by rw [hlen, hhAd]; omega)
  have hfinal := Reaches.seq hR1 hIn (Reaches.seq hR2 hSim (Reaches.widen hR3 hOut (stopped_end (by
    simp only []; rw [hlen, hhAd]; omega))))
  have hpcEq : hAd M a X base + (outS M Y base).len = a + (tm2Code M a X Y base).length := by
    rw [hlen, hhAd]; omega
  rw [hpcEq] at hfinal
  refine hfinal.mono ?_
  simp only [List.length_map] at hk3
  have h1 := Nat.mul_le_mul_left (1 + sumB M base) hnm
  have h2 : (nk M M.tm.k₀ + 6) * (w.length + 1) ≤
      (nk M M.tm.k₀ + 6) * (m + w.length + out.length + 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : (2 * nk M M.tm.k₁ + 10) * (out.length + 1) ≤
      (2 * nk M M.tm.k₁ + 10) * (m + w.length + out.length + 1) := Nat.mul_le_mul_left _ (by omega)
  have h4 : (1 + sumB M base) * m ≤ (1 + sumB M base) * (m + w.length + out.length + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  simp only [] at hnm h1
  nlinarith
end
end ZLIPPadding.Padding.ZL
end
section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ZLIPPadding.Padding.ZL
open ZLIPPadding.Padding
noncomputable section
open Classical
def startView (p : Bits) : LV := ⟨0, fun i => if i = 0 then p else [], true, [], [], 0⟩
def relocate (Q : Program) (ρ : ℕ → ℕ) (a : ℕ) (hAddr : ℕ → ℕ) (fall : ℕ) :
    Instruction → Instruction
  | .push r b j => .push (ρ r) b (if j < Q.length then a + j else fall)
  | .pop r e z o => .pop (ρ r) (if e < Q.length then a + e else fall)
      (if z < Q.length then a + z else fall) (if o < Q.length then a + o else fall)
  | .coin r j => .coin (ρ r) (if j < Q.length then a + j else fall)
  | .query _ _ _ => jmp fall
  | .halt r => jmp (hAddr r)
def inlineCode (Q : Program) (ρ : ℕ → ℕ) (a : ℕ) (hAddr : ℕ → ℕ) (fall : ℕ) : List Instruction :=
  Q.map (relocate Q ρ a hAddr fall)
def embedTapes (ρ : ℕ → ℕ) (T U : ℕ → Bits) : ℕ → Bits :=
  fun i => if h : ∃ r, ρ r = i then U (Classical.choose h) else T i
def inlineView (Q : Program) (ρ : ℕ → ℕ) (a : ℕ) (hAddr : ℕ → ℕ) (fall : ℕ) (v u : LV) : LV :=
  { v with
    pc := if u.pc < Q.length then
        (if u.running then a + u.pc else
          match Q[u.pc]? with
          | some (.halt r) => hAddr r
          | _ => fall)
      else fall,
    tapes := embedTapes ρ v.tapes u.tapes }
namespace IN
theorem embed_update {ρ : ℕ → ℕ} (hρ : Function.Injective ρ) (T U : ℕ → Bits) (r : ℕ) (w : Bits) :
    embedTapes ρ T (Function.update U r w) = Function.update (embedTapes ρ T U) (ρ r) w := by
  funext i
  unfold embedTapes
  by_cases h : ∃ r', ρ r' = i
  · rw [dif_pos h]
    have hc := Classical.choose_spec h
    by_cases hi : i = ρ r
    · subst hi
      have : Classical.choose h = r := hρ hc
      rw [this]; simp
    · have hne : Classical.choose h ≠ r := by
        intro he; apply hi; rw [← hc, he]
      rw [Function.update_of_ne hne, Function.update_of_ne hi, dif_pos h]
  · rw [dif_neg h]
    have hi : i ≠ ρ r := fun he => h ⟨r, he.symm⟩
    rw [Function.update_of_ne hi, dif_neg h]
theorem embed_apply {ρ : ℕ → ℕ} (hρ : Function.Injective ρ) (T U : ℕ → Bits) (r : ℕ) :
    embedTapes ρ T U (ρ r) = U r := by
  unfold embedTapes
  have h : ∃ r', ρ r' = ρ r := ⟨r, rfl⟩
  rw [dif_pos h]
  have : Classical.choose h = r := hρ (Classical.choose_spec h)
  rw [this]
theorem embed_out {ρ : ℕ → ℕ} (T U : ℕ → Bits) (i : ℕ) (h : ∀ r, ρ r ≠ i) :
    embedTapes ρ T U i = T i := by
  unfold embedTapes
  rw [dif_neg (fun ⟨r, hr⟩ => h r hr)]
theorem lstep_coin {P : Program} {A : Oracle} {v : LV} {r j : ℕ} (hr : v.running = true)
    (hP : P[v.pc]? = some (Instruction.coin r j)) :
    lstep P A v = (PMF.bernoulli (1/2) (by norm_num)).map
      (fun b => { v with pc := j, tapes := Function.update v.tapes r (b :: v.tapes r) }) := by
  unfold lstep; simp [hr, hP, LV.upd]
theorem lstep_none {P : Program} {A : Oracle} {v : LV} (hr : v.running = true)
    (hP : P[v.pc]? = none) :
    lstep P A v = PMF.pure { v with running := false, output := [] } := by
  unfold lstep; simp [hr, hP]
end IN
open IN in
theorem inline_correct (Q : Program) (hQ : NoQueries Q) (hQ0 : 0 < Q.length) (ρ : ℕ → ℕ)
    (hρ : Function.Injective ρ) (hρZ : ∀ r, ρ r ≠ Zr)
    (P : Program) (A : Oracle) (a : ℕ) (hAddr : ℕ → ℕ) (fall : ℕ)
    (hP : Placed P a (inlineCode Q ρ a hAddr fall))
    (hout : ∀ r, ¬ (a ≤ hAddr r ∧ hAddr r < a + Q.length))
    (hfall : ¬ (a ≤ fall ∧ fall < a + Q.length))
    (v : LV) (p : Bits) (hv : v.pc = a) (hr : v.running = true)
    (hT : ∀ r, v.tapes (ρ r) = (startView p).tapes r) (hZr : v.tapes Zr = []) (t : ℕ) :
    kexec (lstep P A) (region a Q.length) t v =
      (kexec (lstep Q A) ∅ t (startView p)).map (inlineView Q ρ a hAddr fall v) := by
  set f := inlineView Q ρ a hAddr fall v with hf
  have hZf : ∀ u : LV, (f u).tapes Zr = [] := fun u => by
    simp only [hf, inlineView]; rw [embed_out _ _ _ (fun r => hρZ r)]; exact hZr
  have hPl : ∀ i (h : i < Q.length), P[a + i]? = some (relocate Q ρ a hAddr fall Q[i]) := by
    intro i h
    rw [hP i (by simp [inlineCode]; exact h)]
    simp [inlineCode, h]
  have hstep : ∀ u : LV, u.running = true → u.pc < Q.length →
      lstep P A (f u) = (lstep Q A u).map f := by
    intro u hur hlt
    have hfpc : (f u).pc = a + u.pc := by simp [hf, inlineView, hlt, hur]
    have hfr : (f u).running = true := by simp [hf, inlineView, hr]
    have hfT : (f u).tapes = embedTapes ρ v.tapes u.tapes := by simp [hf, inlineView]
    have hins : Q[u.pc]? = some Q[u.pc] := List.getElem?_eq_getElem hlt
    have hPu : P[(f u).pc]? = some (relocate Q ρ a hAddr fall Q[u.pc]) := by
      rw [hfpc]; exact hPl u.pc hlt
    generalize hI : Q[u.pc] = ins at hins hPu
    cases ins with
    | push r b j =>
      rw [lstep_push (P := Q) hur hins]
      simp only [relocate] at hPu
      rw [lstep_push hfr hPu, PMF.pure_map]
      congr 1
      simp only [hf, inlineView, hfT]
      by_cases hj : j < Q.length <;> simp [hj, hur, embed_update hρ, embed_apply hρ]
    | pop r e z o =>
      simp only [relocate] at hPu
      rcases hu : u.tapes r with _ | ⟨b, w⟩
      · rw [lstep_pop_nil (P := Q) hur hins hu]
        rw [lstep_pop_nil hfr hPu (by rw [hfT, embed_apply hρ, hu]), PMF.pure_map]
        congr 1
        simp only [hf, inlineView]
        by_cases he : e < Q.length <;> simp [he, hur]
      · rw [lstep_pop_cons (P := Q) hur hins hu]
        rw [lstep_pop_cons hfr hPu (by rw [hfT, embed_apply hρ, hu]), PMF.pure_map]
        congr 1
        simp only [hf, inlineView, hfT]
        cases b
        · by_cases hz : z < Q.length <;> simp [hz, hur, embed_update hρ]
        · by_cases ho : o < Q.length <;> simp [ho, hur, embed_update hρ]
    | coin r j =>
      simp only [relocate] at hPu
      rw [lstep_coin (P := Q) hur hins, lstep_coin hfr hPu, PMF.map_comp]
      congr 1
      funext b
      simp only [Function.comp, hf, inlineView, hfT]
      by_cases hj : j < Q.length <;> simp [hj, hur, embed_update hρ, embed_apply hρ]
    | query s d j =>
      exact absurd (List.mem_of_getElem? hins) (hQ s d j)
    | halt r =>
      simp only [relocate] at hPu
      rw [lstep_halt (P := Q) hur hins, lstep_jmp hfr hPu (hZf u), PMF.pure_map]
      congr 1
      simp [hf, inlineView, hlt, hins, hI]
  have hstop : ∀ u : LV, ¬ (u.running = true ∧ u.pc < Q.length) →
      ∀ t, (kexec (lstep Q A) ∅ t u).map f = PMF.pure (f u) := by
    intro u hu t
    by_cases hur : u.running = true
    · have hge : Q.length ≤ u.pc := by
        by_contra h; exact hu ⟨hur, by omega⟩
      have hn : Q[u.pc]? = none := List.getElem?_eq_none hge
      cases t with
      | zero => rw [kexec_zero, PMF.pure_map]
      | succ t =>
        rw [kexec_succ, kstep_of_not_mem (Set.notMem_empty _), lstep_none hur hn, PMF.pure_bind,
          kexec_of_stopped (Or.inr (lstep_not_running rfl)), PMF.pure_map]
        congr 1
        simp [hf, inlineView, Nat.not_lt.mpr hge]
    · have hfalse : u.running = false := by simpa using hur
      rw [kexec_of_stopped (Or.inr (lstep_not_running hfalse)), PMF.pure_map]
  have hreg : ∀ u : LV, ¬ (u.running = true ∧ u.pc < Q.length) → f u ∈ region a Q.length := by
    intro u hu
    simp only [region, Set.mem_setOf_eq, hf, inlineView]
    by_cases hlt : u.pc < Q.length
    · have hur : u.running = false := by
        by_contra h; exact hu ⟨by simpa using h, hlt⟩
      simp only [hlt, hur, ↓reduceIte, Bool.false_eq_true]
      split
      · exact hout _
      · exact hfall
    · simp only [hlt, ↓reduceIte]; exact hfall
  have hnreg : ∀ u : LV, u.running = true → u.pc < Q.length → f u ∉ region a Q.length := by
    intro u hur hlt
    apply not_mem_region <;> simp [hf, inlineView, hlt, hur]
  have main : ∀ t u, kexec (lstep P A) (region a Q.length) t (f u) =
      (kexec (lstep Q A) ∅ t u).map f := by
    intro t
    induction t with
    | zero => intro u; rw [kexec_zero, kexec_zero, PMF.pure_map]
    | succ t ih =>
      intro u
      by_cases hu : u.running = true ∧ u.pc < Q.length
      · rw [kexec_succ, kstep_of_not_mem (hnreg u hu.1 hu.2), hstep u hu.1 hu.2, PMF.bind_map,
          kexec_succ, kstep_of_not_mem (Set.notMem_empty _), PMF.map_bind]
        congr 1
        funext u'
        exact ih u'
      · rw [kexec_of_stopped (Or.inl (hreg u hu)), hstop u hu]
  have hf0 : f (startView p) = v := by
    have hT' : embedTapes ρ v.tapes (startView p).tapes = v.tapes := by
      funext i
      unfold embedTapes
      split
      · rename_i h
        rw [← hT, Classical.choose_spec h]
      · rfl
    simp only [hf, inlineView, hT']
    have h0 : (startView p).pc = 0 := rfl
    have h1 : (startView p).running = true := rfl
    simp only [h0, hQ0, h1, ↓reduceIte, Nat.add_zero, ← hv]
  rw [← main t (startView p), hf0]
end
end ZLIPPadding.Padding.ZL
end
section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ZLIPPadding.Padding.ZL
open ZLIPPadding.Padding
noncomputable section
open Classical
abbrev Req := List (Σ n : ℕ, ZMat n)
def frame (w : Bits) : Bits := w.flatMap (fun b => [true, b]) ++ [false]
def unframe : Bits → Option (Bits × Bits)
  | [] => none
  | false :: r => some ([], r)
  | [true] => none
  | true :: b :: r => (unframe r).map (fun sp => (b :: sp.1, sp.2))
inductive Ev where
  | halt | query | callR | callD | coin | unary | bad
  deriving DecidableEq
def evOf : Bool → Bool → Bool → Ev
  | false, false, false => .halt
  | false, false, true => .query
  | false, true, false => .callR
  | false, true, true => .callD
  | true, false, false => .coin
  | true, false, true => .unary
  | true, true, _ => .bad
def parseOut (y : Bits) : Ev × Bits × Bits :=
  match y with
  | b1 :: b2 :: b3 :: rest =>
      match unframe rest with
      | some sp => (evOf b1 b2 b3, sp.1, sp.2)
      | none => (.bad, [], [])
  | _ => (.bad, [], [])
def binVal (p : Bits) : ℕ := p.foldr (fun b a => 2 * a + if b then 1 else 0) 0
def lawOf (Q : Program) (F : ℕ) (p : Bits) : PMF (Option Bits) :=
  (kexec (lstep Q noOracle) ∅ F (startView p)).map
    (fun u => if u.running then none else some u.output)
def absRun (ctrl : Bits → Bits) (R D : Program) (fR fD : Bits → ℕ) (A : Oracle) :
    ℕ → Bits → Req → ℕ → PMF (Option (Bits × Req × ℕ))
  | 0, _, _, _ => PMF.pure none
  | e + 1, x, req, qc =>
    match parseOut (ctrl x) with
    | (.halt, _, p) => PMF.pure (some (p, req, qc))
    | (.bad, _, _) => PMF.pure (some ([], req, qc))
    | (.query, st, p) =>
        match decGram p with
        | none => absRun ctrl R D fR fD A e (frame st) req (qc + (p.length + 1) ^ 3)
        | some H => (A H.1 H.2).bind fun q =>
            absRun ctrl R D fR fD A e (frame st ++ encVec q) (H :: req)
              (qc + (p.length + 1) ^ 3 + (encVec q).length)
    | (.callR, st, p) => (lawOf R (fR p) p).bind fun o =>
        match o with
        | none => PMF.pure none
        | some w => absRun ctrl R D fR fD A e (frame st ++ w) req qc
    | (.callD, st, p) => (lawOf D (fD p) p).bind fun o =>
        match o with
        | none => PMF.pure none
        | some w => absRun ctrl R D fR fD A e (frame st ++ w) req qc
    | (.coin, st, _) => (PMF.bernoulli (1/2) (by norm_num)).bind fun b =>
        absRun ctrl R D fR fD A e (frame st ++ [b]) req qc
    | (.unary, st, p) =>
        absRun ctrl R D fR fD A e (frame st ++ List.replicate (binVal p) true) req qc
def ElOK (ctrl : Bits → Bits) (R D : Program) (fR fD : Bits → ℕ) (A : Oracle) (S F : ℕ) :
    ℕ → Bits → Prop
  | 0, _ => False
  | e + 1, x => x.length ≤ S ∧ (ctrl x).length ≤ S ∧
    match parseOut (ctrl x) with
    | (.halt, _, _) => True
    | (.bad, _, _) => True
    | (.query, st, p) =>
        (decGram p = none → ElOK ctrl R D fR fD A S F e (frame st)) ∧
        ∀ H, decGram p = some H → ∀ q, A H.1 H.2 q ≠ 0 →
          ElOK ctrl R D fR fD A S F e (frame st ++ encVec q)
    | (.callR, st, p) => fR p ≤ F ∧ ∀ o ∈ (lawOf R (fR p) p).support,
        ∃ w, o = some w ∧ ElOK ctrl R D fR fD A S F e (frame st ++ w)
    | (.callD, st, p) => fD p ≤ F ∧ ∀ o ∈ (lawOf D (fD p) p).support,
        ∃ w, o = some w ∧ ElOK ctrl R D fR fD A S F e (frame st ++ w)
    | (.coin, st, _) => ∀ b, ElOK ctrl R D fR fD A S F e (frame st ++ [b])
    | (.unary, st, p) => binVal p ≤ S ∧
        ElOK ctrl R D fR fD A S F e (frame st ++ List.replicate (binVal p) true)
end
end ZLIPPadding.Padding.ZL
end


