-- Prove2me | solution 1 for QuantumKtSoI.desc_runSafe
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T17:44:05.309578+00:00
-- url     : https://prove2.me/submissions/5629c491-882c-423e-a5a9-0545672114ab

import Mathlib
import Definitions.hex_1e.hex_e3.Def_QuantumKtSoI_Desc
import Definitions.hex_1c.hex_fc.Def_QuantumKtSoI_RunSafe
import Theorems.hex_3e.hex_40.Thm_QuantumKtSoI_gateSafe_record_law
import Theorems.hex_29.hex_db.Thm_QuantumKtSoI_ampMachine_runSafe

open Classical
open QuantumKtSoI

namespace QuantumKtSoI_DescRunSafe_Aux

/-! ## Section 1: Basic Helpers & Output-Tape Invariants -/

section Helpers

variable {M : Machine}

lemma branch_classicalAgree (hM : GateSafe M) (x : List Bool) (ρ : List M.Record) :
    ClassicalAgree (M.branch x ρ) :=
  (gateSafe_record_law hM).2.2.2.2.2 x ρ

lemma classicalAgree_step_proj (hM : GateSafe M) {v : M.Config →₀ ℂ}
    (hv : ClassicalAgree v) (r : M.Record) :
    ClassicalAgree (M.step (M.proj r v)) :=
  (gateSafe_record_law hM).2.2.2.2.1 v hv r

lemma branch_append_singleton (x : List Bool) (ρ : List M.Record) (r : M.Record) :
    M.branch x (ρ ++ [r]) = M.step (M.proj r (M.branch x ρ)) := by
  simp [Machine.branch, List.foldl_append]

lemma mem_support_step_exists (v : M.Config →₀ ℂ) {C : M.Config}
    (hC : C ∈ (M.step v).support) :
    ∃ D ∈ v.support, C ∈ D.stepBasis.support := by
  by_contra h; push Not at h
  have hzero : (M.step v) C = 0 := by
    have hstep : M.step v = ∑ D ∈ v.support, v D • D.stepBasis := by
      simp [Machine.step, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hstep, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun D hD => ?_
    simp [Finsupp.notMem_support_iff.mp (h D hD)]
  exact Finsupp.mem_support_iff.mp hC hzero

lemma mem_support_proj {v : M.Config →₀ ℂ} {r : M.Record} {D : M.Config}
    (hD : D ∈ (M.proj r v).support) : D ∈ v.support ∧ D.record = r := by
  have h := Finsupp.mem_support_iff.mp hD
  simp only [Machine.proj, Finsupp.filter_apply] at h
  split_ifs at h with hr
  · exact ⟨Finsupp.mem_support_iff.mpr h, hr⟩
  · exact absurd rfl h

lemma config_ext {C₁ C₂ : M.Config}
    (hs : C₁.state = C₂.state) (hc : ∀ t j, C₁.cont t j = C₂.cont t j)
    (hh : ∀ t, C₁.head t = C₂.head t) : C₁ = C₂ := by
  cases C₁; cases C₂; simp only at hs hc hh; subst hs
  congr 1
  · funext t j; exact hc t j
  · funext t; exact hh t

lemma rstep_none_iterate {n : ℕ} (ρ : Routine n) (c : RTape n ρ.nWork → ℤ → Sym)
    (h : RTape n ρ.nWork → ℤ) (m : ℕ) :
    ρ.rstep^[m] (none, c, h) = (none, c, h) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Routine.rstep, ih]

lemma rstep_eq_of_none {n : ℕ} (ρ : Routine n) (init : ρ.Conf) {j N : ℕ}
    (hj : (ρ.rstep^[j] init).1 = none) (hle : j ≤ N) :
    ρ.rstep^[N] init = ρ.rstep^[j] init := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm, Function.iterate_add_apply]
  rcases hcfg : ρ.rstep^[j] init with ⟨st, c, h⟩
  simp only [hcfg] at hj; subst hj
  exact rstep_none_iterate ρ c h k

lemma rstep_eq_of_both_none {n : ℕ} (ρ : Routine n) (init : ρ.Conf) {j N : ℕ}
    (hj : (ρ.rstep^[j] init).1 = none) (hN : (ρ.rstep^[N] init).1 = none) :
    ρ.rstep^[j] init = ρ.rstep^[N] init := by
  rcases le_total j N with h | h
  · exact (rstep_eq_of_none ρ init hj h).symm
  · exact rstep_eq_of_none ρ init hN h

lemma outTapeOK_mono {s₁ s₂ : ℕ} {c : ℤ → Sym} (hle : s₁ ≤ s₂) (hc : OutTapeOK s₁ c) :
    OutTapeOK s₂ c :=
  ⟨hc.1, hc.2.1, fun j hj => hc.2.2 j (hj.imp id (fun h => by omega))⟩

lemma outTapeOK_blank (s : ℕ) :
    OutTapeOK s (fun j => if j = 0 then Sym.mark else Sym.blank) := by
  refine ⟨by simp, fun j hj => Or.inr (Or.inr (if_neg hj)), fun j hj => ?_⟩
  have hne : j ≠ 0 := by omega
  exact if_neg hne

lemma outTapeOK_output_props {s : ℕ} (C : M.Config) (hc : OutTapeOK s (C.cont M.outT)) :
    C.output.length ≤ s ∧ OutputShaped C.output (C.cont M.outT) := by
  set S : Set ℕ :=
    {k : ℕ | ∀ i < k, C.cont M.outT ((i : ℤ) + 1) = Sym.b0 ∨ C.cont M.outT ((i : ℤ) + 1) = Sym.b1}
  have hS0 : 0 ∈ S := fun i hi => absurd hi (Nat.not_lt_zero _)
  have hSbdd : ∀ k ∈ S, k ≤ s := by
    intro k hk
    by_contra hgt; push Not at hgt
    have hs := hk s hgt
    have hbl : C.cont M.outT ((s : ℤ) + 1) = Sym.blank := hc.2.2 _ (Or.inr (by omega))
    rw [hbl] at hs; rcases hs with h' | h' <;> cases h'
  have hBdd : BddAbove S := ⟨s, fun k hk => hSbdd k hk⟩
  have hmem : C.outLen ∈ S := by
    change sSup S ∈ S; exact Nat.sSup_mem ⟨0, hS0⟩ hBdd
  have hle : C.outLen ≤ s := hSbdd C.outLen hmem
  have hnot : ¬(C.cont M.outT ((C.outLen : ℤ) + 1) = Sym.b0 ∨
      C.cont M.outT ((C.outLen : ℤ) + 1) = Sym.b1) := by
    intro hbit
    have hsucc : C.outLen + 1 ∈ S := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hmem i hlt
      · exact hbit
    have hle' : C.outLen + 1 ≤ C.outLen := le_csSup hBdd hsucc
    omega
  have hlen : C.output.length = C.outLen := by simp [Machine.Config.output]
  refine ⟨by rw [hlen]; exact hle, hc.1, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    have hget : C.output.getD i false = decide (C.cont M.outT ((i : ℤ) + 1) = Sym.b1) := by
      simp [Machine.Config.output, List.getD_eq_getElem?_getD, hi]
    rw [hget]
    rcases hmem i hi with h0 | h1
    · simp [h0, Sym.ofBit]
    · simp [h1, Sym.ofBit]
  · rw [hlen]
    rcases hc.2.1 ((C.outLen : ℤ) + 1) (by omega) with h0 | h1 | hb
    · exact absurd (Or.inl h0) hnot
    · exact absurd (Or.inr h1) hnot
    · exact hb
  · intro j hj; exact hc.2.1 j (by omega)
  · intro j hj; exact hc.2.2 j (Or.inl hj)

lemma stringTape_zero (w : List Bool) : stringTape w 0 = Sym.mark := by
  simp [stringTape]

lemma stringTape_mem_ioAlph_ne_mark (w : List Bool) {j : ℤ} (hj : j ≠ 0) :
    stringTape w j ∈ ioAlph ∧ stringTape w j ≠ Sym.mark := by
  simp only [stringTape, if_neg hj]
  split_ifs
  · cases w.getD (j - 1).toNat false <;> simp [Sym.ofBit, ioAlph]
  · simp [ioAlph]

lemma outTapeOK_mem_ioAlph_ne_mark {s : ℕ} {c : ℤ → Sym} (hc : OutTapeOK s c)
    {j : ℤ} (hj : j ≠ 0) : c j ∈ ioAlph ∧ c j ≠ Sym.mark := by
  rcases hc.2.1 j hj with h | h | h <;> rw [h] <;> simp [ioAlph]

lemma outputShaped_mem_ioAlph_ne_mark {u : List Bool} {c : ℤ → Sym} (hc : OutputShaped u c)
    {j : ℤ} (hj : j ≠ 0) : c j ∈ ioAlph ∧ c j ≠ Sym.mark := by
  by_cases hneg : j < 0
  · rw [hc.2.2.2.2 j hneg]; simp [ioAlph]
  · by_cases hlt : j ≤ (u.length : ℤ)
    · have hi : (j - 1).toNat < u.length := by omega
      have hj' : ((j - 1).toNat : ℤ) + 1 = j := by omega
      have hc' := hc.2.1 (j - 1).toNat hi
      rw [hj'] at hc'
      rw [hc']
      cases u.getD (j - 1).toNat false <;> simp [Sym.ofBit, ioAlph]
    · by_cases heq : j = (u.length : ℤ) + 1
      · rw [heq, hc.2.2.1]; simp [ioAlph]
      · rcases hc.2.2.2.1 j (by omega) with h | h | h <;> rw [h] <;> simp [ioAlph]

end Helpers

/-! ## Section 2: `seqMachine` Embeddings & Structural Safety -/

section SeqBasic

variable {M₁ M₂ : Machine} {α : Routine 2} {β : Routine 3}

lemma preOf_apply {A T : Type} {e : A → T} (he : Function.Injective e) (a : A) :
    preOf e (e a) = some a := by
  unfold preOf
  have hex : ∃ x, e x = e a := ⟨a, rfl⟩
  rw [dif_pos hex]
  exact congrArg some (he hex.choose_spec)

lemma preOf_eq_none_iff {A T : Type} {e : A → T} (t : T) :
    preOf e t = none ↔ ∀ a, e a ≠ t := by
  unfold preOf
  split_ifs with hex
  · simp only [false_iff, not_forall, not_not]; exact hex
  · simp only [true_iff]; push Not at hex; exact hex

lemma seqE₁_inj : Function.Injective (seqE₁ M₁ M₂ α β) := by
  intro s₁ s₂ h
  unfold seqE₁ SeqT.inp at h
  by_cases h1 : s₁ = M₁.inT <;> by_cases h2 : s₂ = M₁.inT
  · rw [h1, h2]
  · rw [dif_pos h1, dif_neg h2] at h; cases h
  · rw [dif_neg h1, dif_pos h2] at h; cases h
  · rw [dif_neg h1, dif_neg h2] at h
    injection h with h1'; injection h1' with h2'; injection h2' with h3'
    exact congrArg Subtype.val h3'

lemma seqE₂_inj : Function.Injective (seqE₂ M₁ M₂ α β) := by
  intro s₁ s₂ h
  unfold seqE₂ at h
  injection h with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4

lemma seqP₁_seqE₁ (s : M₁.T) : seqP₁ M₁ M₂ α β (seqE₁ M₁ M₂ α β s) = some s := by
  unfold seqE₁ SeqT.inp
  split_ifs with h
  · subst h; rfl
  · rfl

lemma seqP₁_eq_some_iff (t : SeqT M₁ M₂ α β) (s : M₁.T) :
    seqP₁ M₁ M₂ α β t = some s ↔ t = seqE₁ M₁ M₂ α β s := by
  constructor
  · intro h
    rcases t with u | u | ⟨s', hs'⟩ | s₂ | i | i
    · simp only [seqP₁, Option.some.injEq] at h; subst h; simp [seqE₁, SeqT.inp]
    · cases h
    · simp only [seqP₁, Option.some.injEq] at h; subst h; simp [seqE₁, hs']
    · cases h
    · cases h
    · cases h
  · rintro rfl; exact seqP₁_seqE₁ s

lemma seqP₂_seqE₂ (s : M₂.T) : seqP₂ M₁ M₂ α β (seqE₂ M₁ M₂ α β s) = some s := rfl

lemma seqP₂_eq_some_iff (t : SeqT M₁ M₂ α β) (s : M₂.T) :
    seqP₂ M₁ M₂ α β t = some s ↔ t = seqE₂ M₁ M₂ α β s := by
  constructor
  · intro h
    rcases t with u | u | s₁ | s₂ | i | i <;> simp only [seqP₂] at h
    · cases h
    · cases h
    · cases h
    · injection h with hs; subst hs; rfl
    · cases h
    · cases h
  · rintro rfl; rfl

lemma seqP₂_seqE₁ (s : M₁.T) : seqP₂ M₁ M₂ α β (seqE₁ M₁ M₂ α β s) = none := by
  unfold seqE₁ SeqT.inp; split_ifs <;> rfl

lemma seqEα_inj (hio₁ : M₁.inT ≠ M₁.outT) : Function.Injective (seqEα M₁ M₂ α β) := by
  intro a b h
  cases a with
  | src i =>
      cases b with
      | src j => fin_cases i <;> fin_cases j <;> simp [seqEα, seqE₁, SeqT.inp, hio₁.symm] at h ⊢
      | tgt => fin_cases i <;> simp [seqEα, seqE₁, seqE₂, SeqT.inp, hio₁.symm] at h
      | wk j => fin_cases i <;> simp [seqEα, seqE₁, SeqT.inp, hio₁.symm] at h
  | tgt =>
      cases b with
      | src j => fin_cases j <;> simp [seqEα, seqE₁, seqE₂, SeqT.inp, hio₁.symm] at h
      | tgt => rfl
      | wk j => simp [seqEα, seqE₂] at h
  | wk i =>
      cases b with
      | src j => fin_cases j <;> simp [seqEα, seqE₁, SeqT.inp, hio₁.symm] at h
      | tgt => simp [seqEα, seqE₂] at h
      | wk j =>
          simp only [seqEα] at h
          injection h with h1; injection h1 with h2; injection h2 with h3
          injection h3 with h4; injection h4 with h5; rw [h5]

lemma seqEβ_inj (hio₁ : M₁.inT ≠ M₁.outT) : Function.Injective (seqEβ M₁ M₂ α β) := by
  intro a b h
  cases a with
  | src i =>
      cases b with
      | src j => fin_cases i <;> fin_cases j <;> simp [seqEβ, seqE₁, seqE₂, SeqT.inp, hio₁.symm] at h ⊢
      | tgt => fin_cases i <;> simp [seqEβ, seqE₁, seqE₂, SeqT.inp, SeqT.out, hio₁.symm] at h
      | wk j => fin_cases i <;> simp [seqEβ, seqE₁, seqE₂, SeqT.inp, hio₁.symm] at h
  | tgt =>
      cases b with
      | src j => fin_cases j <;> simp [seqEβ, seqE₁, seqE₂, SeqT.inp, SeqT.out, hio₁.symm] at h
      | tgt => rfl
      | wk j => simp [seqEβ, SeqT.out] at h
  | wk i =>
      cases b with
      | src j => fin_cases j <;> simp [seqEβ, seqE₁, seqE₂, SeqT.inp, hio₁.symm] at h
      | tgt => simp [seqEβ, SeqT.out] at h
      | wk j =>
          simp only [seqEβ] at h
          injection h with h1; injection h1 with h2; injection h2 with h3
          injection h3 with h4; injection h4 with h5; rw [h5]

lemma seqKind_seqE₁ (hin₁ : M₁.kind M₁.inT = TapeKind.classical) (s : M₁.T) :
    seqKind M₁ M₂ α β (seqE₁ M₁ M₂ α β s) = M₁.kind s := by
  unfold seqE₁ SeqT.inp
  split_ifs with h
  · subst h; exact hin₁.symm
  · rfl

lemma seqKind_seqE₂ (s : M₂.T) :
    seqKind M₁ M₂ α β (seqE₂ M₁ M₂ α β s) = M₂.kind s := rfl

lemma seqKind_seqEα (h₁ : RunSafe M₁) (h₂ : RunSafe M₂) (t : RTape 2 α.nWork) :
    seqKind M₁ M₂ α β (seqEα M₁ M₂ α β t) = TapeKind.classical := by
  cases t with
  | src i =>
      fin_cases i
      · rfl
      · change seqKind M₁ M₂ α β (seqE₁ M₁ M₂ α β M₁.outT) = TapeKind.classical
        rw [seqKind_seqE₁ h₁.in_kind, h₁.out_kind]
  | tgt =>
      change seqKind M₁ M₂ α β (seqE₂ M₁ M₂ α β M₂.inT) = TapeKind.classical
      rw [seqKind_seqE₂, h₂.in_kind]
  | wk _ => rfl

lemma seqKind_seqEβ (h₁ : RunSafe M₁) (h₂ : RunSafe M₂) (t : RTape 3 β.nWork) :
    seqKind M₁ M₂ α β (seqEβ M₁ M₂ α β t) = TapeKind.classical := by
  cases t with
  | src i =>
      fin_cases i
      · rfl
      · change seqKind M₁ M₂ α β (seqE₁ M₁ M₂ α β M₁.outT) = TapeKind.classical
        rw [seqKind_seqE₁ h₁.in_kind, h₁.out_kind]
      · change seqKind M₁ M₂ α β (seqE₂ M₁ M₂ α β M₂.outT) = TapeKind.classical
        rw [seqKind_seqE₂, h₂.out_kind]
  | tgt => rfl
  | wk _ => rfl

lemma seqEα_ne_out (hio₁ : M₁.inT ≠ M₁.outT) (t : RTape 2 α.nWork) :
    seqEα M₁ M₂ α β t ≠ SeqT.out := by
  cases t with
  | src i => fin_cases i <;> simp [seqEα, seqE₁, SeqT.inp, SeqT.out, hio₁.symm]
  | tgt => simp [seqEα, seqE₂, SeqT.out]
  | wk i => simp [seqEα, SeqT.out]

lemma seqEα_ne_seqEβ_wk (hio₁ : M₁.inT ≠ M₁.outT) (i : Fin β.nWork) (t : RTape 2 α.nWork) :
    seqEα M₁ M₂ α β t ≠ seqEβ M₁ M₂ α β (RTape.wk i) := by
  cases t with
  | src j => fin_cases j <;> simp [seqEα, seqEβ, seqE₁, SeqT.inp, hio₁.symm]
  | tgt => simp [seqEα, seqEβ, seqE₂]
  | wk j => simp [seqEα, seqEβ]

lemma seqEα_ne_seqE₂_of_ne (hio₁ : M₁.inT ≠ M₁.outT) {s : M₂.T} (hs : s ≠ M₂.inT)
    (t : RTape 2 α.nWork) : seqEα M₁ M₂ α β t ≠ seqE₂ M₁ M₂ α β s := by
  cases t with
  | src j => fin_cases j <;> simp [seqEα, seqE₁, seqE₂, SeqT.inp, hio₁.symm]
  | tgt => intro h; exact hs (seqE₂_inj h).symm
  | wk j => simp [seqEα, seqE₂]

lemma seqMachine_gateSafe (h₁ : RunSafe M₁) (h₂ : RunSafe M₂) :
    GateSafe (seqMachine M₁ M₂ α β) where
  gate_inj := fun p hp => by
    rcases p with q₁ | rα | q₂ | rβ | u
    · exact seqE₁_inj.comp (h₁.gate_inj q₁.1 ⟨q₁.2, hp.2⟩)
    · simp [Machine.IsGateState, seqMachine] at hp
    · exact seqE₂_inj.comp (h₂.gate_inj q₂.1 ⟨q₂.2, hp.2⟩)
    · simp [Machine.IsGateState, seqMachine] at hp
    · simp [Machine.IsGateState, seqMachine] at hp
  gate_qubit := fun p hp i => by
    rcases p with q₁ | rα | q₂ | rβ | u
    · change seqKind M₁ M₂ α β (seqE₁ M₁ M₂ α β (M₁.gtapes q₁.1 i)) = TapeKind.qubit
      rw [seqKind_seqE₁ h₁.in_kind, h₁.gate_qubit q₁.1 ⟨q₁.2, hp.2⟩ i]
    · simp [Machine.IsGateState, seqMachine] at hp
    · exact h₂.gate_qubit q₂.1 ⟨q₂.2, hp.2⟩ i
    · simp [Machine.IsGateState, seqMachine] at hp
    · simp [Machine.IsGateState, seqMachine] at hp

end SeqBasic

/-! ## Section 3: Routine Local-Rules Invariant -/

section RoutineLocal

def RoutineTapeOK {n : ℕ} (ρ : Routine (n + 1)) (k : ℕ) (x : List Bool)
    (c : RTape (n + 1) ρ.nWork → ℤ → Sym) (h : RTape (n + 1) ρ.nWork → ℤ) : Prop :=
  c (RTape.src 0) = stringTape x ∧
  (∀ t, c t 0 = Sym.mark) ∧
  (∀ t j, j ≠ 0 → c t j ∈ ρ.alphOf t ∧ c t j ≠ Sym.mark) ∧
  (∀ t, 0 ≤ h t ∧ h t ≤ k) ∧
  OutTapeOK k (c RTape.tgt)

lemma routine_local_step {n : ℕ} {ρ : Routine (n + 1)} (hloc : ρ.LocalRules)
    {k : ℕ} {x : List Bool} {c : RTape (n + 1) ρ.nWork → ℤ → Sym}
    {h : RTape (n + 1) ρ.nWork → ℤ} (hok : RoutineTapeOK ρ k x c h) (r : ρ.R) :
    let nxt := ρ.rstep (some r, c, h)
    RoutineTapeOK ρ (k + 1) x nxt.2.1 nxt.2.2 := by
  rcases hok with ⟨hsrc0, hmark0, hnz, hh_bdd, htgt⟩
  have hmark_mem : ∀ t : RTape (n + 1) ρ.nWork, Sym.mark ∈ ρ.alphOf t := by
    intro t; cases t with
    | src _ => simp [Routine.alphOf, ioAlph]
    | tgt => simp [Routine.alphOf, ioAlph]
    | wk i => exact (hloc.1 i).1
  have hscan_mem : ∀ t ∈ ρ.act r, c t (h t) ∈ ρ.alphOf t := by
    intro t _
    by_cases h0 : h t = 0
    · rw [h0, hmark0 t]; exact hmark_mem t
    · exact (hnz t (h t) h0).1
  have hscan_mark_iff : ∀ t, c t (h t) = Sym.mark ↔ h t = 0 := by
    intro t; constructor
    · intro hm; by_contra h0; exact (hnz t (h t) h0).2 hm
    · intro h0; rw [h0, hmark0 t]
  have hlr := hloc.2 r (fun t => c t (h t)) hscan_mem
  rcases hlr with ⟨halph_w, hmark_w, hsrc0_w, hleft_w⟩
  set out := ρ.δ r (ρ.mask r fun t => c t (h t))
  dsimp only [Routine.rstep]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- src 0 unchanged
    dsimp only
    split_ifs with hact
    · funext j
      rw [hsrc0_w hact]
      by_cases hj : j = h (RTape.src 0)
      · subst hj; rw [Function.update_self, hsrc0]
      · rw [Function.update_of_ne hj, hsrc0]
    · exact hsrc0
  · -- cell 0 stays Sym.mark
    intro t; dsimp only
    split_ifs with hact
    · by_cases h0 : 0 = h t
      · rw [h0, Function.update_self]; exact (hmark_w t hact).mpr ((hscan_mark_iff t).mpr h0.symm)
      · rw [Function.update_of_ne h0, hmark0 t]
    · exact hmark0 t
  · -- nonzero cells in alphOf and ≠ Sym.mark
    intro t j hj; dsimp only
    split_ifs with hact
    · by_cases hEq : j = h t
      · subst hEq; rw [Function.update_self]
        exact ⟨halph_w t hact, fun hm => hj ((hscan_mark_iff t).mp ((hmark_w t hact).mp hm))⟩
      · rw [Function.update_of_ne hEq]; exact hnz t j hj
    · exact hnz t j hj
  · -- heads in [0, k + 1]
    intro t; dsimp only
    have ⟨hlo, hhi⟩ := hh_bdd t
    change 0 ≤ h t + (out.2.2 t).toInt ∧ h t + (out.2.2 t).toInt ≤ ↑(k + 1)
    cases hm : out.2.2 t with
    | L =>
        have hne_mark : c t (h t) ≠ Sym.mark := (hleft_w t hm).2
        have hne0 : h t ≠ 0 := fun h0 => hne_mark ((hscan_mark_iff t).mpr h0)
        simp only [Move.toInt]; omega
    | N => simp only [Move.toInt]; omega
    | R => simp only [Move.toInt]; omega
  · -- OutTapeOK (k + 1) on tgt
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      split_ifs with hact
      · by_cases h0 : 0 = h RTape.tgt
        · rw [h0, Function.update_self]
          exact (hmark_w RTape.tgt hact).mpr ((hscan_mark_iff RTape.tgt).mpr h0.symm)
        · rw [Function.update_of_ne h0, hmark0 RTape.tgt]
      · exact hmark0 RTape.tgt
    · intro j hj; dsimp only
      have hmem : (if RTape.tgt ∈ ρ.act r then Function.update (c RTape.tgt) (h RTape.tgt) (out.2.1 RTape.tgt) else c RTape.tgt) j ∈ ioAlph ∧
          (if RTape.tgt ∈ ρ.act r then Function.update (c RTape.tgt) (h RTape.tgt) (out.2.1 RTape.tgt) else c RTape.tgt) j ≠ Sym.mark := by
        split_ifs with hact
        · by_cases hEq : j = h RTape.tgt
          · subst hEq; rw [Function.update_self]
            exact ⟨halph_w RTape.tgt hact,
              fun hm => hj ((hscan_mark_iff RTape.tgt).mp ((hmark_w RTape.tgt hact).mp hm))⟩
          · rw [Function.update_of_ne hEq]; exact hnz RTape.tgt j hj
        · exact hnz RTape.tgt j hj
      have hmem1 := hmem.1
      simp only [ioAlph, Finset.mem_insert, Finset.mem_singleton] at hmem1
      rcases hmem1 with h | h | h | h
      · exact absurd h hmem.2
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · intro j hj; dsimp only
      have ⟨hlo, hhi⟩ := hh_bdd RTape.tgt
      have hne : j ≠ h RTape.tgt := by omega
      split_ifs with hact
      · rw [Function.update_of_ne hne]; exact htgt.2.2 j (by omega)
      · exact htgt.2.2 j (by omega)

lemma routine_local_iterate {n : ℕ} {ρ : Routine (n + 1)} (hloc : ρ.LocalRules)
    {k : ℕ} {x : List Bool} {c₀ : RTape (n + 1) ρ.nWork → ℤ → Sym}
    {h₀ : RTape (n + 1) ρ.nWork → ℤ} (hok : RoutineTapeOK ρ k x c₀ h₀) (j : ℕ) :
    let cfg := ρ.rstep^[j] (some ρ.start, c₀, h₀)
    RoutineTapeOK ρ (k + j) x cfg.2.1 cfg.2.2 := by
  induction j with
  | zero => simpa using hok
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases hcfg : ρ.rstep^[j] (some ρ.start, c₀, h₀) with ⟨st, c, h⟩
      rw [hcfg] at ih
      cases st with
      | none =>
          dsimp only [Routine.rstep] at ih ⊢
          rcases ih with ⟨h1, h2, h3, h4, h5⟩
          exact ⟨h1, h2, h3, fun t => ⟨(h4 t).1, by have := (h4 t).2; omega⟩,
            outTapeOK_mono (by omega) h5⟩
      | some r =>
          have hst := routine_local_step hloc ih r
          simpa [Nat.add_assoc] using hst

end RoutineLocal

/-! ## Section 4: Phase 1 Lifting (`lift₁`) -/

section Phase1

variable (M₁ M₂ : Machine) (α : Routine 2) (β : Routine 3)

noncomputable def lift₁ (C₁ : M₁.Config) : (seqMachine M₁ M₂ α β).Config where
  state := seqν₁ M₁ M₂ α β C₁.state
  cont := fun t =>
    match seqP₁ M₁ M₂ α β t with
    | some s => C₁.cont s
    | none => fun j => if j = 0 then Sym.mark else (seqMachine M₁ M₂ α β).blankOf t
  head := fun t =>
    match seqP₁ M₁ M₂ α β t with
    | some s => C₁.head s
    | none => 0

noncomputable def liftRec₁ (r : M₁.Record) : (seqMachine M₁ M₂ α β).Record :=
  match r with
  | .cl p σ =>
      if h : M₁.isFinal p = false then
        Machine.Record.cl (Sum.inl ⟨p, h⟩)
          (fun t => match seqP₁ M₁ M₂ α β t with
            | some s => if s ∈ M₁.act p then σ s else Sym.blank
            | none => Sym.blank)
      else Machine.Record.fn (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  | .gt p =>
      if h : M₁.isFinal p = false then Machine.Record.gt (Sum.inl ⟨p, h⟩)
      else Machine.Record.fn (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  | .fn _ => Machine.Record.fn (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))

variable {M₁ M₂ α β}

lemma lift₁_cont_seqE₁ (C₁ : M₁.Config) (s : M₁.T) :
    (lift₁ M₁ M₂ α β C₁).cont (seqE₁ M₁ M₂ α β s) = C₁.cont s := by
  simp [lift₁, seqP₁_seqE₁]

lemma lift₁_head_seqE₁ (C₁ : M₁.Config) (s : M₁.T) :
    (lift₁ M₁ M₂ α β C₁).head (seqE₁ M₁ M₂ α β s) = C₁.head s := by
  simp [lift₁, seqP₁_seqE₁]

lemma lift₁_initConfig (h₁ : RunSafe M₁) (x : List Bool) :
    lift₁ M₁ M₂ α β (M₁.initConfig x) = (seqMachine M₁ M₂ α β).initConfig x := by
  apply config_ext
  · rfl
  · intro t j
    dsimp only [lift₁, Machine.initConfig]
    rcases hp : seqP₁ M₁ M₂ α β t with _ | s
    · have hne : t ≠ (seqMachine M₁ M₂ α β).inT := by intro h; rw [h] at hp; cases hp
      simp [hne]
    · have ht : t = seqE₁ M₁ M₂ α β s := (seqP₁_eq_some_iff t s).mp hp
      have hbl : (seqMachine M₁ M₂ α β).blankOf t = M₁.blankOf s := by
        rw [ht]; unfold Machine.blankOf
        change (if seqKind M₁ M₂ α β (seqE₁ M₁ M₂ α β s) = TapeKind.qubit then Sym.b0 else Sym.blank) = _
        rw [seqKind_seqE₁ h₁.in_kind]
      have hin_iff : (t = (seqMachine M₁ M₂ α β).inT) ↔ (s = M₁.inT) := by
        rw [ht]
        have : (seqMachine M₁ M₂ α β).inT = seqE₁ M₁ M₂ α β M₁.inT := by simp [seqMachine, seqE₁]
        rw [this]; exact seqE₁_inj.eq_iff
      simp only [hbl, hin_iff]
  · intro t
    dsimp only [lift₁, Machine.initConfig]
    cases seqP₁ M₁ M₂ α β t <;> rfl

lemma lift₁_inj_of_state_eq {C₁ C₁' : M₁.Config} (hs : C₁.state = C₁'.state)
    (h : lift₁ M₁ M₂ α β C₁ = lift₁ M₁ M₂ α β C₁') : C₁ = C₁' := by
  have hc : C₁.cont = C₁'.cont := by
    funext s
    simpa [lift₁_cont_seqE₁] using congr_fun (congrArg Machine.Config.cont h) (seqE₁ M₁ M₂ α β s)
  have hh : C₁.head = C₁'.head := by
    funext s
    simpa [lift₁_head_seqE₁] using congr_fun (congrArg Machine.Config.head h) (seqE₁ M₁ M₂ α β s)
  cases C₁; cases C₁'; simp only at hs hc hh; subst hs hc hh; rfl

lemma lift₁_mem_act_seqE₁ {q₁ : M₁.Q} (hq : M₁.isFinal q₁ = false) (s : M₁.T) :
    seqE₁ M₁ M₂ α β s ∈ (seqMachine M₁ M₂ α β).act (Sum.inl ⟨q₁, hq⟩) ↔ s ∈ M₁.act q₁ := by
  change seqE₁ M₁ M₂ α β s ∈ (M₁.act q₁).image (seqE₁ M₁ M₂ α β) ↔ s ∈ M₁.act q₁
  exact Finset.mem_image.trans ⟨fun ⟨s', hs', he⟩ => seqE₁_inj he ▸ hs', fun hs => ⟨s, hs, rfl⟩⟩

lemma lift₁_mask_eq {C₁ : M₁.Config} (hq : M₁.isFinal C₁.state = false) :
    (seqMachine M₁ M₂ α β).mask (Sum.inl ⟨C₁.state, hq⟩ : (seqMachine M₁ M₂ α β).Q)
        (lift₁ M₁ M₂ α β C₁).scanned =
      fun t => match seqP₁ M₁ M₂ α β t with
        | some s => if s ∈ M₁.act C₁.state then M₁.mask C₁.state C₁.scanned s else Sym.blank
        | none => Sym.blank := by
  funext t
  unfold Machine.mask
  rcases hp : seqP₁ M₁ M₂ α β t with _ | s
  · split_ifs with hmem
    · exfalso
      rcases Finset.mem_image.mp hmem with ⟨s, _, heq⟩
      rw [← heq, seqP₁_seqE₁] at hp; cases hp
    · rfl
  · have ht : t = seqE₁ M₁ M₂ α β s := (seqP₁_eq_some_iff t s).mp hp
    subst ht
    dsimp only
    by_cases hs : s ∈ M₁.act C₁.state
    · simp only [if_pos hs]
      split_ifs with hmem
      · change (lift₁ M₁ M₂ α β C₁).cont (seqE₁ M₁ M₂ α β s) ((lift₁ M₁ M₂ α β C₁).head (seqE₁ M₁ M₂ α β s)) = _
        rw [lift₁_cont_seqE₁, lift₁_head_seqE₁]; rfl
      · exact absurd ((lift₁_mem_act_seqE₁ hq s).mpr hs) hmem
    · simp only [if_neg hs]
      split_ifs with hmem
      · exact absurd ((lift₁_mem_act_seqE₁ hq s).mp hmem) hs
      · rfl

lemma lift₁_record {C₁ : M₁.Config} (hq : M₁.isFinal C₁.state = false) :
    (lift₁ M₁ M₂ α β C₁).record = liftRec₁ M₁ M₂ α β C₁.record := by
  have hst : (lift₁ M₁ M₂ α β C₁).state = (Sum.inl ⟨C₁.state, hq⟩ : (seqMachine M₁ M₂ α β).Q) := dif_pos hq
  have hsf : (seqMachine M₁ M₂ α β).isFinal (lift₁ M₁ M₂ α β C₁).state = false := by rw [hst]; rfl
  have hsg : (seqMachine M₁ M₂ α β).isGate (lift₁ M₁ M₂ α β C₁).state = M₁.isGate C₁.state := by rw [hst]; rfl
  have hsf' : ¬((seqMachine M₁ M₂ α β).isFinal (lift₁ M₁ M₂ α β C₁).state = true) := by simp [hsf]
  have hq' : ¬(M₁.isFinal C₁.state = true) := by simp [hq]
  unfold Machine.Config.record
  rw [if_neg hsf', if_neg hq', hsg]
  by_cases hg : M₁.isGate C₁.state = true
  · rw [if_pos hg, if_pos hg, hst]; simp [liftRec₁, hq]
  · rw [if_neg hg, if_neg hg, hst]
    simp only [liftRec₁, dif_pos hq]
    congr 1; exact lift₁_mask_eq hq

lemma lift₁_classicalNext {C₁ : M₁.Config} (hq : M₁.isFinal C₁.state = false) :
    (lift₁ M₁ M₂ α β C₁).classicalNext = lift₁ M₁ M₂ α β C₁.classicalNext := by
  set q : (seqMachine M₁ M₂ α β).Q := Sum.inl ⟨C₁.state, hq⟩
  have hst : (lift₁ M₁ M₂ α β C₁).state = q := dif_pos hq
  have hcomp_mask : M₁.mask C₁.state
      (((seqMachine M₁ M₂ α β).mask q (lift₁ M₁ M₂ α β C₁).scanned) ∘ seqE₁ M₁ M₂ α β) =
      M₁.mask C₁.state C₁.scanned := by
    funext s
    have hms := congr_fun (lift₁_mask_eq hq) (seqE₁ M₁ M₂ α β s)
    rw [seqP₁_seqE₁] at hms
    change (if s ∈ M₁.act C₁.state then
      (seqMachine M₁ M₂ α β).mask q (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β s) else Sym.blank) =
      (if s ∈ M₁.act C₁.state then C₁.scanned s else Sym.blank)
    rw [hms]; unfold Machine.mask; dsimp only; split_ifs <;> rfl
  let out := M₁.δ C₁.state (M₁.mask C₁.state C₁.scanned)
  have hδ_eq : (seqMachine M₁ M₂ α β).δ (lift₁ M₁ M₂ α β C₁).state
      ((seqMachine M₁ M₂ α β).mask (lift₁ M₁ M₂ α β C₁).state (lift₁ M₁ M₂ α β C₁).scanned) =
      (seqν₁ M₁ M₂ α β out.1,
        fun t => match seqP₁ M₁ M₂ α β t with
          | some s => out.2.1 s
          | none => (seqMachine M₁ M₂ α β).mask q (lift₁ M₁ M₂ α β C₁).scanned t,
        fun t => match seqP₁ M₁ M₂ α β t with
          | some s => out.2.2 s
          | none => Move.N) := by
    rw [hst]
    change (seqν₁ M₁ M₂ α β (M₁.δ C₁.state (M₁.mask C₁.state
        ((seqMachine M₁ M₂ α β).mask q (lift₁ M₁ M₂ α β C₁).scanned ∘ seqE₁ M₁ M₂ α β))).1,
      fun t => match seqP₁ M₁ M₂ α β t with
        | some s => (M₁.δ C₁.state (M₁.mask C₁.state
            ((seqMachine M₁ M₂ α β).mask q (lift₁ M₁ M₂ α β C₁).scanned ∘ seqE₁ M₁ M₂ α β))).2.1 s
        | none => (seqMachine M₁ M₂ α β).mask q (lift₁ M₁ M₂ α β C₁).scanned t,
      fun t => match seqP₁ M₁ M₂ α β t with
        | some s => (M₁.δ C₁.state (M₁.mask C₁.state
            ((seqMachine M₁ M₂ α β).mask q (lift₁ M₁ M₂ α β C₁).scanned ∘ seqE₁ M₁ M₂ α β))).2.2 s
        | none => Move.N) = _
    rw [hcomp_mask]
  apply config_ext
  · dsimp only [Machine.Config.classicalNext]; rw [hδ_eq]; rfl
  · intro t j
    dsimp only [Machine.Config.classicalNext]
    rcases hp : seqP₁ M₁ M₂ α β t with _ | s
    · split_ifs with hmem
      · exfalso
        rw [hst] at hmem
        rcases Finset.mem_image.mp hmem with ⟨s, _, heq⟩
        rw [← heq, seqP₁_seqE₁] at hp; cases hp
      · simp [lift₁, hp]
    · have ht : t = seqE₁ M₁ M₂ α β s := (seqP₁_eq_some_iff t s).mp hp
      subst ht
      split_ifs with hmem
      · have hs : s ∈ M₁.act C₁.state := (lift₁_mem_act_seqE₁ hq s).mp (hst ▸ hmem)
        rw [hδ_eq]; dsimp only [lift₁]; simp only [seqP₁_seqE₁, if_pos hs]; rfl
      · have hs : s ∉ M₁.act C₁.state := fun h => hmem (hst ▸ (lift₁_mem_act_seqE₁ hq s).mpr h)
        dsimp only [lift₁]; simp only [seqP₁_seqE₁, if_neg hs]
  · intro t
    dsimp only [Machine.Config.classicalNext]
    rw [hδ_eq]; dsimp only [lift₁]
    rcases hp : seqP₁ M₁ M₂ α β t with _ | s
    · simp only [Move.toInt, add_zero]
    · rfl

lemma lift₁_writeBits (C₁ : M₁.Config) {a : ℕ} (tp : Fin a → M₁.T) (ζ' : Fin a → Bool) :
    (lift₁ M₁ M₂ α β C₁).writeBits (seqE₁ M₁ M₂ α β ∘ tp) ζ' =
      (lift₁ M₁ M₂ α β { C₁ with cont := C₁.writeBits tp ζ' }).cont := by
  have hfold : ∀ (l : List (Fin a)) (acc : M₁.T → ℤ → Sym),
      l.foldl (fun f i => Function.update f (seqE₁ M₁ M₂ α β (tp i))
          (Function.update (f (seqE₁ M₁ M₂ α β (tp i)))
            ((lift₁ M₁ M₂ α β C₁).head (seqE₁ M₁ M₂ α β (tp i))) (Sym.ofBit (ζ' i))))
        (lift₁ M₁ M₂ α β { C₁ with cont := acc }).cont =
      (lift₁ M₁ M₂ α β { C₁ with
        cont := l.foldl (fun f i => Function.update f (tp i)
          (Function.update (f (tp i)) (C₁.head (tp i)) (Sym.ofBit (ζ' i)))) acc }).cont := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons i l ih =>
        intro acc
        let acc' := Function.update acc (tp i) (Function.update (acc (tp i)) (C₁.head (tp i)) (Sym.ofBit (ζ' i)))
        have hstep :
            Function.update (lift₁ M₁ M₂ α β { C₁ with cont := acc }).cont (seqE₁ M₁ M₂ α β (tp i))
              (Function.update ((lift₁ M₁ M₂ α β { C₁ with cont := acc }).cont (seqE₁ M₁ M₂ α β (tp i)))
                ((lift₁ M₁ M₂ α β C₁).head (seqE₁ M₁ M₂ α β (tp i))) (Sym.ofBit (ζ' i))) =
            (lift₁ M₁ M₂ α β { C₁ with cont := acc' }).cont := by
          funext t z
          by_cases ht : t = seqE₁ M₁ M₂ α β (tp i)
          · subst ht
            refine (congr_fun (Function.update_self (seqE₁ M₁ M₂ α β (tp i) : (seqMachine M₁ M₂ α β).T) _ _) z).trans ?_
            simp [lift₁, seqP₁_seqE₁, acc']
          · rw [Function.update_of_ne ht]; dsimp only [lift₁, acc']
            rcases hp : seqP₁ M₁ M₂ α β t with _ | s
            · rfl
            · have hs : s ≠ tp i := fun h => ht (by rw [(seqP₁_eq_some_iff t s).mp hp, h])
              simp [Function.update_of_ne hs]
        exact (congrArg (fun g => l.foldl (fun f i => Function.update f (seqE₁ M₁ M₂ α β (tp i))
          (Function.update (f (seqE₁ M₁ M₂ α β (tp i)))
            ((lift₁ M₁ M₂ α β C₁).head (seqE₁ M₁ M₂ α β (tp i))) (Sym.ofBit (ζ' i)))) g) hstep).trans (ih acc')
  exact hfold (List.finRange a) C₁.cont

lemma lift₁_stepBasis {C₁ : M₁.Config} (hq : M₁.isFinal C₁.state = false) :
    (lift₁ M₁ M₂ α β C₁).stepBasis = C₁.stepBasis.mapDomain (lift₁ M₁ M₂ α β) := by
  have hst : (lift₁ M₁ M₂ α β C₁).state = Sum.inl ⟨C₁.state, hq⟩ := dif_pos hq
  have hsf : (seqMachine M₁ M₂ α β).isFinal (lift₁ M₁ M₂ α β C₁).state = false := by rw [hst]; rfl
  have hsg : (seqMachine M₁ M₂ α β).isGate (lift₁ M₁ M₂ α β C₁).state = M₁.isGate C₁.state := by rw [hst]; rfl
  have hsf' : ¬((seqMachine M₁ M₂ α β).isFinal (lift₁ M₁ M₂ α β C₁).state = true) := by simp [hsf]
  have hq' : ¬(M₁.isFinal C₁.state = true) := by simp [hq]
  unfold Machine.Config.stepBasis
  rw [if_neg hsf', if_neg hq', hsg]
  by_cases hg : M₁.isGate C₁.state = true
  · rw [if_pos hg, if_pos hg]; dsimp only [Machine.Config.gateImage]; rw [hst]
    have hsc : ∀ i : Fin (M₁.gate C₁.state).arity,
        (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) =
        C₁.scanned (M₁.gtapes C₁.state i) := by
      intro i
      change (lift₁ M₁ M₂ α β C₁).cont (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i))
        ((lift₁ M₁ M₂ α β C₁).head (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i))) = _
      rw [lift₁_cont_seqE₁, lift₁_head_seqE₁]; rfl
    have hmv_eq : ∀ (c : M₁.T → ℤ → Sym),
        ({ state := (seqMachine M₁ M₂ α β).gnext (Sum.inl ⟨C₁.state, hq⟩),
           cont := (lift₁ M₁ M₂ α β { C₁ with cont := c }).cont,
           head := fun t => (lift₁ M₁ M₂ α β C₁).head t +
             ((seqMachine M₁ M₂ α β).gmove (Sum.inl ⟨C₁.state, hq⟩) t).toInt } :
          (seqMachine M₁ M₂ α β).Config) =
        lift₁ M₁ M₂ α β ({ state := M₁.gnext C₁.state, cont := c, head := fun s => C₁.head s + (M₁.gmove C₁.state s).toInt } : M₁.Config) := by
      intro c; apply config_ext
      · rfl
      · intro _ _; rfl
      · intro t; dsimp only [lift₁, seqMachine]; cases seqP₁ M₁ M₂ α β t <;> simp [Move.toInt]
    by_cases hb : ∀ i, C₁.scanned (M₁.gtapes C₁.state i) = Sym.b0 ∨
        C₁.scanned (M₁.gtapes C₁.state i) = Sym.b1
    · have hb' : ∀ i : Fin (M₁.gate C₁.state).arity,
          (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) = Sym.b0 ∨
          (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) = Sym.b1 := by
        intro i; rw [hsc]; exact hb i
      change (if ∀ i, (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) = Sym.b0 ∨
          (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) = Sym.b1 then _ else _) = _
      rw [if_pos hb', if_pos hb, Finsupp.mapDomain_finsetSum]
      refine Finset.sum_congr rfl fun ζ' _ => ?_
      rw [Finsupp.mapDomain_single]; congr 1
      · rw [← hmv_eq (C₁.writeBits (M₁.gtapes C₁.state) ζ')]
        apply config_ext
        · rfl
        · intro t j; exact congr_fun (congr_fun (lift₁_writeBits C₁ (M₁.gtapes C₁.state) ζ') t) j
        · intro _; rfl
      · congr 1; funext i; exact congrArg (fun a => decide (a = Sym.b1)) (hsc i)
    · have hb' : ¬(∀ i : Fin (M₁.gate C₁.state).arity,
          (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) = Sym.b0 ∨
          (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) = Sym.b1) := by
        intro h; apply hb; intro i; rw [← hsc]; exact h i
      change (if ∀ i, (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) = Sym.b0 ∨
          (lift₁ M₁ M₂ α β C₁).scanned (seqE₁ M₁ M₂ α β (M₁.gtapes C₁.state i)) = Sym.b1 then _ else _) = _
      rw [if_neg hb', if_neg hb, Finsupp.mapDomain_single]; congr 1; exact hmv_eq C₁.cont
  · rw [if_neg hg, if_neg hg, Finsupp.mapDomain_single, lift₁_classicalNext hq]

lemma liftRec₁_inj_on_nonfinal {r₁ r₂ : M₁.Record} {C₁ C₂ : M₁.Config}
    (hf₁ : M₁.isFinal C₁.state = false) (hf₂ : M₁.isFinal C₂.state = false)
    (hr₁ : C₁.record = r₁) (hr₂ : C₂.record = r₂)
    (heq : liftRec₁ M₁ M₂ α β r₁ = liftRec₁ M₁ M₂ α β r₂) : r₁ = r₂ := by
  have hf₁' : ¬(M₁.isFinal C₁.state = true) := by simp [hf₁]
  have hf₂' : ¬(M₁.isFinal C₂.state = true) := by simp [hf₂]
  rw [← hr₁, ← hr₂] at heq ⊢
  unfold Machine.Config.record at heq ⊢
  rw [if_neg hf₁', if_neg hf₂'] at heq ⊢
  by_cases hg₁ : M₁.isGate C₁.state = true <;> by_cases hg₂ : M₁.isGate C₂.state = true
  · rw [if_pos hg₁, if_pos hg₂] at heq ⊢
    simp only [liftRec₁, dif_pos hf₁, dif_pos hf₂] at heq
    injection heq with h1; injection h1 with h2
    exact congrArg Machine.Record.gt (congrArg Subtype.val h2)
  · rw [if_pos hg₁, if_neg hg₂] at heq; simp only [liftRec₁, dif_pos hf₁, dif_pos hf₂] at heq; cases heq
  · rw [if_neg hg₁, if_pos hg₂] at heq; simp only [liftRec₁, dif_pos hf₁, dif_pos hf₂] at heq; cases heq
  · rw [if_neg hg₁, if_neg hg₂] at heq ⊢
    simp only [liftRec₁, dif_pos hf₁, dif_pos hf₂] at heq
    injection heq with hq hσ; injection hq with hq'
    have hst : C₁.state = C₂.state := congrArg Subtype.val hq'
    congr 1; funext s
    have hs := congr_fun hσ (seqE₁ M₁ M₂ α β s); simp only [seqP₁_seqE₁] at hs
    by_cases hact : s ∈ M₁.act C₁.state
    · have hact₂ : s ∈ M₁.act C₂.state := hst ▸ hact; simpa [hact, hact₂] using hs
    · have hact₂ : s ∉ M₁.act C₂.state := hst ▸ hact; simp [Machine.mask, hact, hact₂]

lemma seq_step_proj_lift₁ {v₁ : M₁.Config →₀ ℂ}
    (hnonfin : ∀ C₁ ∈ v₁.support, M₁.isFinal C₁.state = false)
    (hagree : ∀ C₁ ∈ v₁.support, ∀ C₁' ∈ v₁.support, C₁.state = C₁'.state)
    {r₁ : M₁.Record}
    (hr₁_nf : ∀ C₁ ∈ v₁.support, liftRec₁ M₁ M₂ α β C₁.record = liftRec₁ M₁ M₂ α β r₁ → C₁.record = r₁) :
    (seqMachine M₁ M₂ α β).step
      ((seqMachine M₁ M₂ α β).proj (liftRec₁ M₁ M₂ α β r₁) (v₁.mapDomain (lift₁ M₁ M₂ α β))) =
    (M₁.step (M₁.proj r₁ v₁)).mapDomain (lift₁ M₁ M₂ α β) := by
  have hinj : Set.InjOn (lift₁ M₁ M₂ α β) (v₁.support : Set M₁.Config) := fun C₁ hC₁ C₁' hC₁' h =>
    lift₁_inj_of_state_eq (hagree C₁ hC₁ C₁' hC₁') h
  have hproj : (seqMachine M₁ M₂ α β).proj (liftRec₁ M₁ M₂ α β r₁) (v₁.mapDomain (lift₁ M₁ M₂ α β)) =
      (M₁.proj r₁ v₁).mapDomain (lift₁ M₁ M₂ α β) := by
    have hmap_proj : (M₁.proj r₁ v₁).mapDomain (lift₁ M₁ M₂ α β) =
        ∑ C₁ ∈ v₁.support with C₁.record = r₁, Finsupp.single (lift₁ M₁ M₂ α β C₁) (v₁ C₁) := by
      unfold Finsupp.mapDomain Finsupp.sum
      have hsup : (M₁.proj r₁ v₁).support = v₁.support.filter (fun C₁ => C₁.record = r₁) := by
        ext C₁; simp [Machine.proj, Finsupp.mem_support_iff]
      rw [hsup]
      refine Finset.sum_congr rfl fun C₁ hC₁ => ?_
      simp [Machine.proj, (Finset.mem_filter.mp hC₁).2]
    rw [hmap_proj]
    ext C
    simp only [Machine.proj, Finsupp.filter_apply, Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
    by_cases hC : ∃ C₁ ∈ v₁.support, lift₁ M₁ M₂ α β C₁ = C
    · rcases hC with ⟨C₁, hC₁, rfl⟩
      have hsum_all : (∑ D ∈ v₁.support, (Finsupp.single (lift₁ M₁ M₂ α β D) (v₁ D)) (lift₁ M₁ M₂ α β C₁)) = v₁ C₁ := by
        rw [Finset.sum_eq_single C₁]
        · simp
        · intro D hD hne; rw [Finsupp.single_apply, if_neg (fun h => hne (hinj hD hC₁ h))]
        · intro h; exact absurd hC₁ h
      rw [hsum_all, lift₁_record (hnonfin C₁ hC₁)]
      by_cases hrec : C₁.record = r₁
      · rw [if_pos (congrArg (liftRec₁ M₁ M₂ α β) hrec), Finset.sum_eq_single C₁]
        · simp
        · intro D hD hne; rw [Finsupp.single_apply, if_neg (fun h => hne (hinj (Finset.mem_filter.mp hD).1 hC₁ h))]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨hC₁, hrec⟩) h
      · rw [if_neg (fun heq => hrec (hr₁_nf C₁ hC₁ heq))]
        symm
        refine Finset.sum_eq_zero fun D hD => ?_
        have hDf := Finset.mem_filter.mp hD
        have hne : D ≠ C₁ := fun h => hrec (h ▸ hDf.2)
        rw [Finsupp.single_apply, if_neg (fun h => hne (hinj hDf.1 hC₁ h))]
    · push Not at hC
      have h1 : (∑ D ∈ v₁.support, (Finsupp.single (lift₁ M₁ M₂ α β D) (v₁ D)) C) = 0 :=
        Finset.sum_eq_zero fun D hD => by rw [Finsupp.single_apply, if_neg (hC D hD)]
      have h2 : (∑ D ∈ v₁.support with D.record = r₁, (Finsupp.single (lift₁ M₁ M₂ α β D) (v₁ D)) C) = 0 :=
        Finset.sum_eq_zero fun D hD => by rw [Finsupp.single_apply, if_neg (hC D (Finset.mem_filter.mp hD).1)]
      rw [h1, h2, ite_self]
  rw [hproj]
  have hlin : (seqMachine M₁ M₂ α β).step ((M₁.proj r₁ v₁).mapDomain (lift₁ M₁ M₂ α β)) =
      (M₁.proj r₁ v₁).sum fun C₁ a => a • (lift₁ M₁ M₂ α β C₁).stepBasis := by
    unfold Finsupp.mapDomain Finsupp.sum; rw [map_sum]
    refine Finset.sum_congr rfl fun C₁ _ => by simp [Machine.step, Finsupp.linearCombination_single]
  have hlin2 : (M₁.step (M₁.proj r₁ v₁)).mapDomain (lift₁ M₁ M₂ α β) =
      (M₁.proj r₁ v₁).sum fun C₁ a => a • C₁.stepBasis.mapDomain (lift₁ M₁ M₂ α β) := by
    have hstep : M₁.step (M₁.proj r₁ v₁) =
        ∑ C₁ ∈ (M₁.proj r₁ v₁).support, (M₁.proj r₁ v₁) C₁ • C₁.stepBasis := by
      simp [Machine.step, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hstep, Finsupp.mapDomain_finsetSum]; unfold Finsupp.sum
    exact Finset.sum_congr rfl fun C₁ _ => Finsupp.mapDomain_smul ..
  rw [hlin, hlin2]; unfold Finsupp.sum
  refine Finset.sum_congr rfl fun C₁ hC₁ => ?_
  dsimp only
  rw [lift₁_stepBasis (hnonfin C₁ (mem_support_proj hC₁).1)]

lemma phase1_any_step (h₁ : RunSafe M₁) (x : List Bool) (ρ₁ : List M₁.Record)
    (hnonfin : ∀ C₁ ∈ (M₁.branch x ρ₁).support, M₁.isFinal C₁.state = false)
    (rec : (seqMachine M₁ M₂ α β).Record)
    (hne : (seqMachine M₁ M₂ α β).step
      ((seqMachine M₁ M₂ α β).proj rec ((M₁.branch x ρ₁).mapDomain (lift₁ M₁ M₂ α β))) ≠ 0) :
    ∃ r₁ : M₁.Record,
      (seqMachine M₁ M₂ α β).step
        ((seqMachine M₁ M₂ α β).proj rec ((M₁.branch x ρ₁).mapDomain (lift₁ M₁ M₂ α β))) =
      (M₁.branch x (ρ₁ ++ [r₁])).mapDomain (lift₁ M₁ M₂ α β) := by
  have hproj_ne : (seqMachine M₁ M₂ α β).proj rec ((M₁.branch x ρ₁).mapDomain (lift₁ M₁ M₂ α β)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hne; exact hne rfl
  obtain ⟨D, hD⟩ := Finsupp.support_nonempty_iff.mpr hproj_ne
  obtain ⟨hDv, hDr⟩ := mem_support_proj hD
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hDv) with ⟨D₁, hD₁, rfl⟩
  have hrec_eq : rec = liftRec₁ M₁ M₂ α β D₁.record := hDr.symm.trans (lift₁_record (hnonfin D₁ hD₁))
  refine ⟨D₁.record, ?_⟩
  rw [hrec_eq, branch_append_singleton]
  refine seq_step_proj_lift₁ hnonfin
    (fun C₁ hC₁ C₁' hC₁' => (branch_classicalAgree h₁.toGateSafe x ρ₁ C₁ hC₁ C₁' hC₁').1) ?_
  intro C₁ hC₁ heq
  exact liftRec₁_inj_on_nonfinal (hnonfin C₁ hC₁) (hnonfin D₁ hD₁) rfl rfl heq

end Phase1

/-! ## Section 5: Phase 3 Splicing (`splice₂` & `tensor₂`) -/

section Phase3

variable (M₁ M₂ : Machine) (α : Routine 2) (β : Routine 3)

noncomputable def splice₂ (C_bg : (seqMachine M₁ M₂ α β).Config) (C₂ : M₂.Config) :
    (seqMachine M₁ M₂ α β).Config where
  state := seqν₂ M₁ M₂ α β C₂.state
  cont := fun t =>
    match seqP₂ M₁ M₂ α β t with
    | some s => C₂.cont s
    | none => C_bg.cont t
  head := fun t =>
    match seqP₂ M₁ M₂ α β t with
    | some s => C₂.head s
    | none => C_bg.head t

noncomputable def tensor₂ (v_bg : (seqMachine M₁ M₂ α β).Config →₀ ℂ) (v₂ : M₂.Config →₀ ℂ) :
    (seqMachine M₁ M₂ α β).Config →₀ ℂ :=
  v_bg.sum fun C_bg a => v₂.sum fun C₂ b => Finsupp.single (splice₂ M₁ M₂ α β C_bg C₂) (a * b)

noncomputable def liftRec₂ (r : M₂.Record) : (seqMachine M₁ M₂ α β).Record :=
  match r with
  | .cl p σ =>
      if h : M₂.isFinal p = false then
        Machine.Record.cl (Sum.inr (Sum.inr (Sum.inl ⟨p, h⟩)))
          (fun t => match seqP₂ M₁ M₂ α β t with
            | some s => if s ∈ M₂.act p then σ s else Sym.blank
            | none => Sym.blank)
      else Machine.Record.fn (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  | .gt p =>
      if h : M₂.isFinal p = false then Machine.Record.gt (Sum.inr (Sum.inr (Sum.inl ⟨p, h⟩)))
      else Machine.Record.fn (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  | .fn _ => Machine.Record.fn (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))

variable {M₁ M₂ α β}

lemma splice₂_cont_seqE₂ (C_bg : (seqMachine M₁ M₂ α β).Config) (C₂ : M₂.Config) (s : M₂.T) :
    (splice₂ M₁ M₂ α β C_bg C₂).cont (seqE₂ M₁ M₂ α β s) = C₂.cont s := rfl

lemma splice₂_head_seqE₂ (C_bg : (seqMachine M₁ M₂ α β).Config) (C₂ : M₂.Config) (s : M₂.T) :
    (splice₂ M₁ M₂ α β C_bg C₂).head (seqE₂ M₁ M₂ α β s) = C₂.head s := rfl

lemma splice₂_cont_of_none (C_bg : (seqMachine M₁ M₂ α β).Config) (C₂ : M₂.Config)
    {t : SeqT M₁ M₂ α β} (ht : seqP₂ M₁ M₂ α β t = none) :
    (splice₂ M₁ M₂ α β C_bg C₂).cont t = C_bg.cont t := by
  simp [splice₂, ht]

lemma splice₂_head_of_none (C_bg : (seqMachine M₁ M₂ α β).Config) (C₂ : M₂.Config)
    {t : SeqT M₁ M₂ α β} (ht : seqP₂ M₁ M₂ α β t = none) :
    (splice₂ M₁ M₂ α β C_bg C₂).head t = C_bg.head t := by
  simp [splice₂, ht]

lemma splice₂_inj {C_bg C_bg' : (seqMachine M₁ M₂ α β).Config} {C₂ C₂' : M₂.Config}
    (hbg_s : C_bg.state = C_bg'.state)
    (hbg_t : ∀ s, C_bg.cont (seqE₂ M₁ M₂ α β s) = C_bg'.cont (seqE₂ M₁ M₂ α β s) ∧
      C_bg.head (seqE₂ M₁ M₂ α β s) = C_bg'.head (seqE₂ M₁ M₂ α β s))
    (h2_s : C₂.state = C₂'.state)
    (heq : splice₂ M₁ M₂ α β C_bg C₂ = splice₂ M₁ M₂ α β C_bg' C₂') :
    C_bg = C_bg' ∧ C₂ = C₂' := by
  constructor
  · apply config_ext hbg_s
    · intro t j
      rcases hp : seqP₂ M₁ M₂ α β t with _ | s
      · have h := congr_fun (congr_fun (congrArg Machine.Config.cont heq) t) j
        simpa [splice₂, hp] using h
      · rw [(seqP₂_eq_some_iff t s).mp hp]; exact congr_fun (hbg_t s).1 j
    · intro t
      rcases hp : seqP₂ M₁ M₂ α β t with _ | s
      · have h := congr_fun (congrArg Machine.Config.head heq) t
        simpa [splice₂, hp] using h
      · rw [(seqP₂_eq_some_iff t s).mp hp]; exact (hbg_t s).2
  · apply config_ext h2_s
    · intro s j
      simpa [splice₂_cont_seqE₂] using
        congr_fun (congr_fun (congrArg Machine.Config.cont heq) (seqE₂ M₁ M₂ α β s)) j
    · intro s
      simpa [splice₂_head_seqE₂] using
        congr_fun (congrArg Machine.Config.head heq) (seqE₂ M₁ M₂ α β s)

lemma tensor₂_single_right {v_bg : (seqMachine M₁ M₂ α β).Config →₀ ℂ} {C₂ : M₂.Config}
    (hbg : ∀ C ∈ v_bg.support, C.state = seqν₂ M₁ M₂ α β C₂.state ∧
      ∀ s, C.cont (seqE₂ M₁ M₂ α β s) = C₂.cont s ∧ C.head (seqE₂ M₁ M₂ α β s) = C₂.head s) :
    tensor₂ M₁ M₂ α β v_bg (Finsupp.single C₂ 1) = v_bg := by
  unfold tensor₂
  have hterm : ∀ C_bg ∈ v_bg.support,
      ((Finsupp.single C₂ (1 : ℂ)).sum fun D₂ b =>
        Finsupp.single (splice₂ M₁ M₂ α β C_bg D₂) (v_bg C_bg * b)) =
      Finsupp.single C_bg (v_bg C_bg) := by
    intro C_bg hC
    rw [Finsupp.sum_single_index (by simp), mul_one]; congr 1
    rcases hbg C_bg hC with ⟨hst, ht2⟩
    apply config_ext
    · exact hst.symm
    · intro t j; dsimp only [splice₂]
      rcases hp : seqP₂ M₁ M₂ α β t with _ | s
      · rfl
      · rw [(seqP₂_eq_some_iff t s).mp hp]; exact congr_fun (ht2 s).1.symm j
    · intro t; dsimp only [splice₂]
      rcases hp : seqP₂ M₁ M₂ α β t with _ | s
      · rfl
      · rw [(seqP₂_eq_some_iff t s).mp hp]; exact (ht2 s).2.symm
  calc
    (v_bg.sum fun C_bg a => (Finsupp.single C₂ (1 : ℂ)).sum fun D₂ b =>
        Finsupp.single (splice₂ M₁ M₂ α β C_bg D₂) (a * b))
      = ∑ C_bg ∈ v_bg.support, Finsupp.single C_bg (v_bg C_bg) := Finset.sum_congr rfl hterm
    _ = v_bg := Finsupp.sum_single v_bg

lemma tensor₂_apply_splice₂ {v_bg : (seqMachine M₁ M₂ α β).Config →₀ ℂ} {v₂ : M₂.Config →₀ ℂ}
    (hbg_agree : ∀ C ∈ v_bg.support, ∀ C' ∈ v_bg.support,
      C.state = C'.state ∧
      ∀ s, C.cont (seqE₂ M₁ M₂ α β s) = C'.cont (seqE₂ M₁ M₂ α β s) ∧
        C.head (seqE₂ M₁ M₂ α β s) = C'.head (seqE₂ M₁ M₂ α β s))
    (h2_agree : ∀ C₂ ∈ v₂.support, ∀ C₂' ∈ v₂.support, C₂.state = C₂'.state)
    {C_bg : (seqMachine M₁ M₂ α β).Config} {C₂ : M₂.Config}
    (hbg : C_bg ∈ v_bg.support) (h2 : C₂ ∈ v₂.support) :
    tensor₂ M₁ M₂ α β v_bg v₂ (splice₂ M₁ M₂ α β C_bg C₂) = v_bg C_bg * v₂ C₂ := by
  unfold tensor₂ Finsupp.sum
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single C_bg]
  · rw [Finsupp.finsetSum_apply, Finset.sum_eq_single C₂]
    · simp
    · intro D₂ hD₂ hne; simp only [Finsupp.single_apply]; rw [if_neg]
      intro heq; exact hne (splice₂_inj rfl (fun _ => ⟨rfl, rfl⟩) (h2_agree D₂ hD₂ C₂ h2) heq).2
    · intro h; exact absurd h2 h
  · intro D_bg hDbg hne
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun D₂ hD₂ => ?_
    simp only [Finsupp.single_apply]; rw [if_neg]
    intro heq
    have hbg' := hbg_agree D_bg hDbg C_bg hbg
    exact hne (splice₂_inj hbg'.1 hbg'.2 (h2_agree D₂ hD₂ C₂ h2) heq).1
  · intro h; exact absurd hbg h

lemma mem_support_tensor₂_exists {v_bg : (seqMachine M₁ M₂ α β).Config →₀ ℂ} {v₂ : M₂.Config →₀ ℂ}
    {C : (seqMachine M₁ M₂ α β).Config} (hC : C ∈ (tensor₂ M₁ M₂ α β v_bg v₂).support) :
    ∃ C_bg ∈ v_bg.support, ∃ C₂ ∈ v₂.support, C = splice₂ M₁ M₂ α β C_bg C₂ := by
  have hne := Finsupp.mem_support_iff.mp hC
  unfold tensor₂ Finsupp.sum at hne
  rw [Finsupp.finsetSum_apply] at hne
  obtain ⟨C_bg, hbg, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finsupp.finsetSum_apply] at hne1
  obtain ⟨C₂, h2, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
  refine ⟨C_bg, hbg, C₂, h2, ?_⟩
  by_contra hneC; exact hne2 (by simp [Ne.symm hneC])

lemma splice₂_mem_act_seqE₂ {q₂ : M₂.Q} (hq : M₂.isFinal q₂ = false) (s : M₂.T) :
    seqE₂ M₁ M₂ α β s ∈ (seqMachine M₁ M₂ α β).act (Sum.inr (Sum.inr (Sum.inl ⟨q₂, hq⟩))) ↔
    s ∈ M₂.act q₂ := by
  change seqE₂ M₁ M₂ α β s ∈ (M₂.act q₂).image (seqE₂ M₁ M₂ α β) ↔ s ∈ M₂.act q₂
  exact Finset.mem_image.trans ⟨fun ⟨s', hs', he⟩ => seqE₂_inj he ▸ hs', fun hs => ⟨s, hs, rfl⟩⟩

lemma splice₂_mask_eq (C_bg : (seqMachine M₁ M₂ α β).Config) {C₂ : M₂.Config}
    (hq : M₂.isFinal C₂.state = false) :
    (seqMachine M₁ M₂ α β).mask (Sum.inr (Sum.inr (Sum.inl ⟨C₂.state, hq⟩)) : (seqMachine M₁ M₂ α β).Q)
        (splice₂ M₁ M₂ α β C_bg C₂).scanned =
      fun t => match seqP₂ M₁ M₂ α β t with
        | some s => if s ∈ M₂.act C₂.state then M₂.mask C₂.state C₂.scanned s else Sym.blank
        | none => Sym.blank := by
  funext t; unfold Machine.mask
  rcases hp : seqP₂ M₁ M₂ α β t with _ | s
  · split_ifs with hmem
    · exfalso
      rcases Finset.mem_image.mp hmem with ⟨s, _, heq⟩
      rw [← heq, seqP₂_seqE₂] at hp; cases hp
    · rfl
  · have ht : t = seqE₂ M₁ M₂ α β s := (seqP₂_eq_some_iff t s).mp hp
    subst ht
    dsimp only
    by_cases hs : s ∈ M₂.act C₂.state
    · simp only [if_pos hs]
      split_ifs with hmem
      · rfl
      · exact absurd ((splice₂_mem_act_seqE₂ hq s).mpr hs) hmem
    · simp only [if_neg hs]
      split_ifs with hmem
      · exact absurd ((splice₂_mem_act_seqE₂ hq s).mp hmem) hs
      · rfl

lemma splice₂_record (C_bg : (seqMachine M₁ M₂ α β).Config) {C₂ : M₂.Config}
    (hq : M₂.isFinal C₂.state = false) :
    (splice₂ M₁ M₂ α β C_bg C₂).record = liftRec₂ M₁ M₂ α β C₂.record := by
  have hst : (splice₂ M₁ M₂ α β C_bg C₂).state = (Sum.inr (Sum.inr (Sum.inl ⟨C₂.state, hq⟩)) : (seqMachine M₁ M₂ α β).Q) := dif_pos hq
  have hsf : (seqMachine M₁ M₂ α β).isFinal (splice₂ M₁ M₂ α β C_bg C₂).state = false := by rw [hst]; rfl
  have hsg : (seqMachine M₁ M₂ α β).isGate (splice₂ M₁ M₂ α β C_bg C₂).state = M₂.isGate C₂.state := by rw [hst]; rfl
  have hsf' : ¬((seqMachine M₁ M₂ α β).isFinal (splice₂ M₁ M₂ α β C_bg C₂).state = true) := by simp [hsf]
  have hq' : ¬(M₂.isFinal C₂.state = true) := by simp [hq]
  unfold Machine.Config.record
  rw [if_neg hsf', if_neg hq', hsg]
  by_cases hg : M₂.isGate C₂.state = true
  · rw [if_pos hg, if_pos hg, hst]; simp [liftRec₂, hq]
  · rw [if_neg hg, if_neg hg, hst]; simp only [liftRec₂, dif_pos hq]; congr 1; exact splice₂_mask_eq C_bg hq

lemma splice₂_classicalNext (C_bg : (seqMachine M₁ M₂ α β).Config) {C₂ : M₂.Config}
    (hq : M₂.isFinal C₂.state = false) :
    (splice₂ M₁ M₂ α β C_bg C₂).classicalNext = splice₂ M₁ M₂ α β C_bg C₂.classicalNext := by
  set q : (seqMachine M₁ M₂ α β).Q := Sum.inr (Sum.inr (Sum.inl ⟨C₂.state, hq⟩))
  have hst : (splice₂ M₁ M₂ α β C_bg C₂).state = q := dif_pos hq
  have hcomp_mask : M₂.mask C₂.state
      (((seqMachine M₁ M₂ α β).mask q (splice₂ M₁ M₂ α β C_bg C₂).scanned) ∘ seqE₂ M₁ M₂ α β) =
      M₂.mask C₂.state C₂.scanned := by
    funext s
    have hms := congr_fun (splice₂_mask_eq C_bg hq) (seqE₂ M₁ M₂ α β s)
    rw [seqP₂_seqE₂] at hms
    change (if s ∈ M₂.act C₂.state then
      (seqMachine M₁ M₂ α β).mask q (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β s) else Sym.blank) =
      (if s ∈ M₂.act C₂.state then C₂.scanned s else Sym.blank)
    rw [hms]; unfold Machine.mask; dsimp only; split_ifs <;> rfl
  let out := M₂.δ C₂.state (M₂.mask C₂.state C₂.scanned)
  have hδ_eq : (seqMachine M₁ M₂ α β).δ (splice₂ M₁ M₂ α β C_bg C₂).state
      ((seqMachine M₁ M₂ α β).mask (splice₂ M₁ M₂ α β C_bg C₂).state (splice₂ M₁ M₂ α β C_bg C₂).scanned) =
      (seqν₂ M₁ M₂ α β out.1,
        fun t => match seqP₂ M₁ M₂ α β t with
          | some s => out.2.1 s
          | none => (seqMachine M₁ M₂ α β).mask q (splice₂ M₁ M₂ α β C_bg C₂).scanned t,
        fun t => match seqP₂ M₁ M₂ α β t with
          | some s => out.2.2 s
          | none => Move.N) := by
    rw [hst]
    change (seqν₂ M₁ M₂ α β (M₂.δ C₂.state (M₂.mask C₂.state
        ((seqMachine M₁ M₂ α β).mask q (splice₂ M₁ M₂ α β C_bg C₂).scanned ∘ seqE₂ M₁ M₂ α β))).1,
      fun t => match seqP₂ M₁ M₂ α β t with
        | some s => (M₂.δ C₂.state (M₂.mask C₂.state
            ((seqMachine M₁ M₂ α β).mask q (splice₂ M₁ M₂ α β C_bg C₂).scanned ∘ seqE₂ M₁ M₂ α β))).2.1 s
        | none => (seqMachine M₁ M₂ α β).mask q (splice₂ M₁ M₂ α β C_bg C₂).scanned t,
      fun t => match seqP₂ M₁ M₂ α β t with
        | some s => (M₂.δ C₂.state (M₂.mask C₂.state
            ((seqMachine M₁ M₂ α β).mask q (splice₂ M₁ M₂ α β C_bg C₂).scanned ∘ seqE₂ M₁ M₂ α β))).2.2 s
        | none => Move.N) = _
    rw [hcomp_mask]
  apply config_ext
  · dsimp only [Machine.Config.classicalNext]; rw [hδ_eq]; rfl
  · intro t j
    dsimp only [Machine.Config.classicalNext]
    rcases hp : seqP₂ M₁ M₂ α β t with _ | s
    · split_ifs with hmem
      · exfalso
        rw [hst] at hmem
        rcases Finset.mem_image.mp hmem with ⟨s, _, heq⟩
        rw [← heq, seqP₂_seqE₂] at hp; cases hp
      · simp [splice₂, hp]
    · have ht : t = seqE₂ M₁ M₂ α β s := (seqP₂_eq_some_iff t s).mp hp
      subst ht
      split_ifs with hmem
      · have hs : s ∈ M₂.act C₂.state := (splice₂_mem_act_seqE₂ hq s).mp (hst ▸ hmem)
        rw [hδ_eq]; dsimp only [splice₂]; simp only [seqP₂_seqE₂, if_pos hs]; rfl
      · have hs : s ∉ M₂.act C₂.state := fun h => hmem (hst ▸ (splice₂_mem_act_seqE₂ hq s).mpr h)
        dsimp only [splice₂]; simp only [seqP₂_seqE₂, if_neg hs]
  · intro t
    dsimp only [Machine.Config.classicalNext]
    rw [hδ_eq]; dsimp only [splice₂]
    rcases hp : seqP₂ M₁ M₂ α β t with _ | s
    · simp only [Move.toInt, add_zero]
    · rfl

lemma splice₂_writeBits (C_bg : (seqMachine M₁ M₂ α β).Config) (C₂ : M₂.Config)
    {a : ℕ} (tp : Fin a → M₂.T) (ζ' : Fin a → Bool) :
    (splice₂ M₁ M₂ α β C_bg C₂).writeBits (seqE₂ M₁ M₂ α β ∘ tp) ζ' =
      (splice₂ M₁ M₂ α β C_bg { C₂ with cont := C₂.writeBits tp ζ' }).cont := by
  have hfold : ∀ (l : List (Fin a)) (acc : M₂.T → ℤ → Sym),
      l.foldl (fun f i => Function.update f (seqE₂ M₁ M₂ α β (tp i))
          (Function.update (f (seqE₂ M₁ M₂ α β (tp i)))
            ((splice₂ M₁ M₂ α β C_bg C₂).head (seqE₂ M₁ M₂ α β (tp i))) (Sym.ofBit (ζ' i))))
        (splice₂ M₁ M₂ α β C_bg { C₂ with cont := acc }).cont =
      (splice₂ M₁ M₂ α β C_bg { C₂ with
        cont := l.foldl (fun f i => Function.update f (tp i)
          (Function.update (f (tp i)) (C₂.head (tp i)) (Sym.ofBit (ζ' i)))) acc }).cont := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons i l ih =>
        intro acc
        let acc' := Function.update acc (tp i) (Function.update (acc (tp i)) (C₂.head (tp i)) (Sym.ofBit (ζ' i)))
        have hstep :
            Function.update (splice₂ M₁ M₂ α β C_bg { C₂ with cont := acc }).cont (seqE₂ M₁ M₂ α β (tp i))
              (Function.update ((splice₂ M₁ M₂ α β C_bg { C₂ with cont := acc }).cont (seqE₂ M₁ M₂ α β (tp i)))
                ((splice₂ M₁ M₂ α β C_bg C₂).head (seqE₂ M₁ M₂ α β (tp i))) (Sym.ofBit (ζ' i))) =
            (splice₂ M₁ M₂ α β C_bg { C₂ with cont := acc' }).cont := by
          funext t z
          by_cases ht : t = seqE₂ M₁ M₂ α β (tp i)
          · subst ht
            refine (congr_fun (Function.update_self (seqE₂ M₁ M₂ α β (tp i) : (seqMachine M₁ M₂ α β).T) _ _) z).trans ?_
            simp [splice₂, seqP₂_seqE₂, acc']
          · rw [Function.update_of_ne ht]; dsimp only [splice₂, acc']
            rcases hp : seqP₂ M₁ M₂ α β t with _ | s
            · rfl
            · have hs : s ≠ tp i := fun h => ht (by rw [(seqP₂_eq_some_iff t s).mp hp, h])
              simp [Function.update_of_ne hs]
        exact (congrArg (fun g => l.foldl (fun f i => Function.update f (seqE₂ M₁ M₂ α β (tp i))
          (Function.update (f (seqE₂ M₁ M₂ α β (tp i)))
            ((splice₂ M₁ M₂ α β C_bg C₂).head (seqE₂ M₁ M₂ α β (tp i))) (Sym.ofBit (ζ' i)))) g) hstep).trans (ih acc')
  exact hfold (List.finRange a) C₂.cont

lemma splice₂_stepBasis (C_bg : (seqMachine M₁ M₂ α β).Config) {C₂ : M₂.Config}
    (hq : M₂.isFinal C₂.state = false) :
    (splice₂ M₁ M₂ α β C_bg C₂).stepBasis = C₂.stepBasis.mapDomain (splice₂ M₁ M₂ α β C_bg) := by
  have hst : (splice₂ M₁ M₂ α β C_bg C₂).state = Sum.inr (Sum.inr (Sum.inl ⟨C₂.state, hq⟩)) := dif_pos hq
  have hsf : (seqMachine M₁ M₂ α β).isFinal (splice₂ M₁ M₂ α β C_bg C₂).state = false := by rw [hst]; rfl
  have hsg : (seqMachine M₁ M₂ α β).isGate (splice₂ M₁ M₂ α β C_bg C₂).state = M₂.isGate C₂.state := by rw [hst]; rfl
  have hsf' : ¬((seqMachine M₁ M₂ α β).isFinal (splice₂ M₁ M₂ α β C_bg C₂).state = true) := by simp [hsf]
  have hq' : ¬(M₂.isFinal C₂.state = true) := by simp [hq]
  unfold Machine.Config.stepBasis
  rw [if_neg hsf', if_neg hq', hsg]
  by_cases hg : M₂.isGate C₂.state = true
  · rw [if_pos hg, if_pos hg]; dsimp only [Machine.Config.gateImage]; rw [hst]
    have hsc : ∀ i : Fin (M₂.gate C₂.state).arity,
        (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) =
        C₂.scanned (M₂.gtapes C₂.state i) := by
      intro i
      change (splice₂ M₁ M₂ α β C_bg C₂).cont (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i))
        ((splice₂ M₁ M₂ α β C_bg C₂).head (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i))) = _
      rw [splice₂_cont_seqE₂, splice₂_head_seqE₂]; rfl
    have hmv_eq : ∀ (c : M₂.T → ℤ → Sym),
        ({ state := (seqMachine M₁ M₂ α β).gnext (Sum.inr (Sum.inr (Sum.inl ⟨C₂.state, hq⟩))),
           cont := (splice₂ M₁ M₂ α β C_bg ({ C₂ with cont := c })).cont,
           head := fun t => (splice₂ M₁ M₂ α β C_bg C₂).head t +
             ((seqMachine M₁ M₂ α β).gmove (Sum.inr (Sum.inr (Sum.inl ⟨C₂.state, hq⟩))) t).toInt } :
          (seqMachine M₁ M₂ α β).Config) =
        splice₂ M₁ M₂ α β C_bg ({ state := M₂.gnext C₂.state, cont := c, head := fun s => C₂.head s + (M₂.gmove C₂.state s).toInt } : M₂.Config) := by
      intro c; apply config_ext
      · rfl
      · intro _ _; rfl
      · intro t; dsimp only [splice₂, seqMachine]; cases seqP₂ M₁ M₂ α β t <;> simp [Move.toInt]
    by_cases hb : ∀ i, C₂.scanned (M₂.gtapes C₂.state i) = Sym.b0 ∨
        C₂.scanned (M₂.gtapes C₂.state i) = Sym.b1
    · have hb' : ∀ i : Fin (M₂.gate C₂.state).arity,
          (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) = Sym.b0 ∨
          (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) = Sym.b1 := by
        intro i; rw [hsc]; exact hb i
      change (if ∀ i, (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) = Sym.b0 ∨
          (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) = Sym.b1 then _ else _) = _
      rw [if_pos hb', if_pos hb, Finsupp.mapDomain_finsetSum]
      refine Finset.sum_congr rfl fun ζ' _ => ?_
      rw [Finsupp.mapDomain_single]; congr 1
      rw [← hmv_eq (C₂.writeBits (M₂.gtapes C₂.state) ζ')]
      apply config_ext
      · rfl
      · intro t j; exact congr_fun (congr_fun (splice₂_writeBits C_bg C₂ (M₂.gtapes C₂.state) ζ') t) j
      · intro _; rfl
    · have hb' : ¬(∀ i : Fin (M₂.gate C₂.state).arity,
          (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) = Sym.b0 ∨
          (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) = Sym.b1) := by
        intro h; apply hb; intro i; rw [← hsc]; exact h i
      change (if ∀ i, (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) = Sym.b0 ∨
          (splice₂ M₁ M₂ α β C_bg C₂).scanned (seqE₂ M₁ M₂ α β (M₂.gtapes C₂.state i)) = Sym.b1 then _ else _) = _
      rw [if_neg hb', if_neg hb, Finsupp.mapDomain_single]; congr 1; exact hmv_eq C₂.cont
  · rw [if_neg hg, if_neg hg, Finsupp.mapDomain_single, splice₂_classicalNext C_bg hq]

lemma liftRec₂_inj_on_nonfinal {r₁ r₂ : M₂.Record} {C₁ C₂ : M₂.Config}
    (hf₁ : M₂.isFinal C₁.state = false) (hf₂ : M₂.isFinal C₂.state = false)
    (hr₁ : C₁.record = r₁) (hr₂ : C₂.record = r₂)
    (heq : liftRec₂ M₁ M₂ α β r₁ = liftRec₂ M₁ M₂ α β r₂) : r₁ = r₂ := by
  have hf₁' : ¬(M₂.isFinal C₁.state = true) := by simp [hf₁]
  have hf₂' : ¬(M₂.isFinal C₂.state = true) := by simp [hf₂]
  rw [← hr₁, ← hr₂] at heq ⊢
  unfold Machine.Config.record at heq ⊢
  rw [if_neg hf₁', if_neg hf₂'] at heq ⊢
  by_cases hg₁ : M₂.isGate C₁.state = true <;> by_cases hg₂ : M₂.isGate C₂.state = true
  · rw [if_pos hg₁, if_pos hg₂] at heq ⊢
    simp only [liftRec₂, dif_pos hf₁, dif_pos hf₂] at heq
    injection heq with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4
    exact congrArg Machine.Record.gt (congrArg Subtype.val h4)
  · rw [if_pos hg₁, if_neg hg₂] at heq; simp only [liftRec₂, dif_pos hf₁, dif_pos hf₂] at heq; cases heq
  · rw [if_neg hg₁, if_pos hg₂] at heq; simp only [liftRec₂, dif_pos hf₁, dif_pos hf₂] at heq; cases heq
  · rw [if_neg hg₁, if_neg hg₂] at heq ⊢
    simp only [liftRec₂, dif_pos hf₁, dif_pos hf₂] at heq
    injection heq with hq hσ; injection hq with hq1; injection hq1 with hq2; injection hq2 with hq3
    have hst : C₁.state = C₂.state := congrArg Subtype.val hq3
    congr 1; funext s
    have hs := congr_fun hσ (seqE₂ M₁ M₂ α β s); simp only [seqP₂_seqE₂] at hs
    by_cases hact : s ∈ M₂.act C₁.state
    · have hact₂ : s ∈ M₂.act C₂.state := hst ▸ hact; simpa [hact, hact₂] using hs
    · have hact₂ : s ∉ M₂.act C₂.state := hst ▸ hact; simp [Machine.mask, hact, hact₂]

lemma seq_step_proj_tensor₂ {v_bg : (seqMachine M₁ M₂ α β).Config →₀ ℂ} {v₂ : M₂.Config →₀ ℂ}
    (hbg_agree : ∀ C ∈ v_bg.support, ∀ C' ∈ v_bg.support,
      C.state = C'.state ∧
      ∀ s, C.cont (seqE₂ M₁ M₂ α β s) = C'.cont (seqE₂ M₁ M₂ α β s) ∧
        C.head (seqE₂ M₁ M₂ α β s) = C'.head (seqE₂ M₁ M₂ α β s))
    (hnonfin : ∀ C₂ ∈ v₂.support, M₂.isFinal C₂.state = false)
    (h2_agree : ∀ C₂ ∈ v₂.support, ∀ C₂' ∈ v₂.support, C₂.state = C₂'.state)
    {r₂ : M₂.Record}
    (hr₂_nf : ∀ C₂ ∈ v₂.support, liftRec₂ M₁ M₂ α β C₂.record = liftRec₂ M₁ M₂ α β r₂ → C₂.record = r₂) :
    (seqMachine M₁ M₂ α β).step
      ((seqMachine M₁ M₂ α β).proj (liftRec₂ M₁ M₂ α β r₂) (tensor₂ M₁ M₂ α β v_bg v₂)) =
    tensor₂ M₁ M₂ α β v_bg (M₂.step (M₂.proj r₂ v₂)) := by
  have hproj : (seqMachine M₁ M₂ α β).proj (liftRec₂ M₁ M₂ α β r₂) (tensor₂ M₁ M₂ α β v_bg v₂) =
      tensor₂ M₁ M₂ α β v_bg (M₂.proj r₂ v₂) := by
    have h2_proj_agree : ∀ C₂ ∈ (M₂.proj r₂ v₂).support, ∀ C₂' ∈ (M₂.proj r₂ v₂).support,
        C₂.state = C₂'.state :=
      fun C₂ hC₂ C₂' hC₂' => h2_agree C₂ (mem_support_proj hC₂).1 C₂' (mem_support_proj hC₂').1
    ext C
    change (if C.record = liftRec₂ M₁ M₂ α β r₂ then tensor₂ M₁ M₂ α β v_bg v₂ C else 0) =
      tensor₂ M₁ M₂ α β v_bg (M₂.proj r₂ v₂) C
    by_cases hC : ∃ C_bg ∈ v_bg.support, ∃ C₂ ∈ v₂.support, splice₂ M₁ M₂ α β C_bg C₂ = C
    · rcases hC with ⟨C_bg, hbg, C₂, h2, rfl⟩
      rw [tensor₂_apply_splice₂ hbg_agree h2_agree hbg h2, splice₂_record C_bg (hnonfin C₂ h2)]
      by_cases hrec : C₂.record = r₂
      · rw [if_pos (congrArg (liftRec₂ M₁ M₂ α β) hrec)]
        have h2p : C₂ ∈ (M₂.proj r₂ v₂).support := by
          simp [Machine.proj, Finsupp.mem_support_iff, hrec, Finsupp.mem_support_iff.mp h2]
        rw [tensor₂_apply_splice₂ hbg_agree h2_proj_agree hbg h2p]; simp [Machine.proj, hrec]
      · rw [if_neg (fun heq => hrec (hr₂_nf C₂ h2 heq))]
        symm; by_contra hne
        obtain ⟨D_bg, hDbg, D₂, hD2, heq⟩ := mem_support_tensor₂_exists (Finsupp.mem_support_iff.mpr hne)
        have hD2v := mem_support_proj hD2
        have hbg' := hbg_agree C_bg hbg D_bg hDbg
        exact hrec ((splice₂_inj hbg'.1 hbg'.2 (h2_agree C₂ h2 D₂ hD2v.1) heq).2 ▸ hD2v.2)
    · push Not at hC
      have h1 : tensor₂ M₁ M₂ α β v_bg v₂ C = 0 := by
        by_contra hne
        obtain ⟨C_bg, hbg, C₂, h2, heq⟩ := mem_support_tensor₂_exists (Finsupp.mem_support_iff.mpr hne)
        exact hC C_bg hbg C₂ h2 heq.symm
      have h2 : tensor₂ M₁ M₂ α β v_bg (M₂.proj r₂ v₂) C = 0 := by
        by_contra hne
        obtain ⟨C_bg, hbg, C₂, h2, heq⟩ := mem_support_tensor₂_exists (Finsupp.mem_support_iff.mpr hne)
        exact hC C_bg hbg C₂ (mem_support_proj h2).1 heq.symm
      rw [h1, h2, ite_self]
  rw [hproj]; unfold tensor₂; rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun C_bg _ => ?_
  dsimp only; rw [Finsupp.sum, map_sum]
  have hstep2 : M₂.step (M₂.proj r₂ v₂) =
      ∑ C₂ ∈ (M₂.proj r₂ v₂).support, (M₂.proj r₂ v₂) C₂ • C₂.stepBasis := by
    simp [Machine.step, Finsupp.linearCombination_apply, Finsupp.sum]
  have hsum_step : ∀ (w : M₂.Config →₀ ℂ),
      (w.sum fun C₂ b => Finsupp.single (splice₂ M₁ M₂ α β C_bg C₂) (v_bg C_bg * b)) =
      v_bg C_bg • w.mapDomain (splice₂ M₁ M₂ α β C_bg) := by
    intro w; unfold Finsupp.mapDomain Finsupp.sum; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun C₂ _ => by rw [Finsupp.smul_single, smul_eq_mul]
  rw [hsum_step (M₂.step (M₂.proj r₂ v₂)), hstep2, Finsupp.mapDomain_finsetSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun C₂ hC₂ => ?_
  rw [Finsupp.mapDomain_smul, smul_smul, Machine.step, Finsupp.linearCombination_single]
  rw [splice₂_stepBasis C_bg (hnonfin C₂ (mem_support_proj hC₂).1)]

lemma phase3_any_step (h₂ : RunSafe M₂) (y : List Bool)
    {v_bg : (seqMachine M₁ M₂ α β).Config →₀ ℂ}
    (hbg_agree : ∀ C ∈ v_bg.support, ∀ C' ∈ v_bg.support,
      C.state = C'.state ∧
      ∀ s, C.cont (seqE₂ M₁ M₂ α β s) = C'.cont (seqE₂ M₁ M₂ α β s) ∧
        C.head (seqE₂ M₁ M₂ α β s) = C'.head (seqE₂ M₁ M₂ α β s))
    (ρ₂ : List M₂.Record)
    (hnonfin : ∀ C₂ ∈ (M₂.branch y ρ₂).support, M₂.isFinal C₂.state = false)
    (rec : (seqMachine M₁ M₂ α β).Record)
    (hne : (seqMachine M₁ M₂ α β).step
      ((seqMachine M₁ M₂ α β).proj rec (tensor₂ M₁ M₂ α β v_bg (M₂.branch y ρ₂))) ≠ 0) :
    ∃ r₂ : M₂.Record,
      (seqMachine M₁ M₂ α β).step
        ((seqMachine M₁ M₂ α β).proj rec (tensor₂ M₁ M₂ α β v_bg (M₂.branch y ρ₂))) =
      tensor₂ M₁ M₂ α β v_bg (M₂.branch y (ρ₂ ++ [r₂])) := by
  have hproj_ne : (seqMachine M₁ M₂ α β).proj rec (tensor₂ M₁ M₂ α β v_bg (M₂.branch y ρ₂)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hne; exact hne rfl
  obtain ⟨D, hD⟩ := Finsupp.support_nonempty_iff.mpr hproj_ne
  obtain ⟨hDv, hDr⟩ := mem_support_proj hD
  obtain ⟨D_bg, _, D₂, hD₂, rfl⟩ := mem_support_tensor₂_exists hDv
  have hrec_eq : rec = liftRec₂ M₁ M₂ α β D₂.record :=
    hDr.symm.trans (splice₂_record D_bg (hnonfin D₂ hD₂))
  refine ⟨D₂.record, ?_⟩
  rw [hrec_eq, branch_append_singleton]
  refine seq_step_proj_tensor₂ hbg_agree hnonfin
    (fun C₂ hC₂ C₂' hC₂' => (branch_classicalAgree h₂.toGateSafe y ρ₂ C₂ hC₂ C₂' hC₂').1) ?_
  intro C₂ hC₂ heq
  exact liftRec₂_inj_on_nonfinal (hnonfin C₂ hC₂) (hnonfin D₂ hD₂) rfl rfl heq

end Phase3

/-! ## Section 6: Single-Step Routine Execution Inside `seqMachine` -/

section RoutineStep

lemma routine_exec_one_step {S : Machine}
    {n : ℕ} (ρ : Routine (n + 1)) (e : RTape (n + 1) ρ.nWork → S.T)
    (he : Function.Injective e) (wrap : ρ.R → S.Q) (exit : S.Q)
    (hfin : ∀ r, S.isFinal (wrap r) = false)
    (hgt : ∀ r, S.isGate (wrap r) = false)
    (hact : ∀ r, S.act (wrap r) = (ρ.act r).image e)
    (hδ : ∀ r σ, S.δ (wrap r) σ =
      routineδ ρ e (preOf e) (fun t => decide (S.kind t = TapeKind.qubit)) S.companion wrap exit r σ)
    {v : S.Config →₀ ℂ}
    {r : ρ.R} {c : RTape (n + 1) ρ.nWork → ℤ → Sym} {h : RTape (n + 1) ρ.nWork → ℤ}
    (hv_match : ∀ C ∈ v.support, C.state = wrap r ∧ ∀ t, C.cont (e t) = c t ∧ C.head (e t) = h t)
    (rec : S.Record) {C' : S.Config}
    (hC' : C' ∈ (S.step (S.proj rec v)).support) :
    let nxt := ρ.rstep (some r, c, h)
    C'.state = (match nxt.1 with | some r' => wrap r' | none => exit) ∧
    (∀ t, C'.cont (e t) = nxt.2.1 t ∧ C'.head (e t) = nxt.2.2 t) ∧
    (∀ u, (∀ t, e t ≠ u) →
      ∃ C ∈ v.support,
        C'.cont u = C.cont u ∧
        (S.kind u = TapeKind.classical → C'.head u = C.head u) ∧
        (S.kind u = TapeKind.qubit →
          (∀ t, e t = S.companion u → C'.head u - C'.head (e t) = C.head u - C.head (e t)) ∧
          ((∀ t, e t ≠ S.companion u) → C'.head u = C.head u))) := by
  obtain ⟨D, hD, hCD⟩ := mem_support_step_exists (S.proj rec v) hC'
  obtain ⟨hDv, _⟩ := mem_support_proj hD
  rcases hv_match D hDv with ⟨hDs, hDt⟩
  have hstep_cl : D.stepBasis = Finsupp.single D.classicalNext 1 := by
    unfold Machine.Config.stepBasis; rw [hDs, if_neg (by simp [hfin]), if_neg (by simp [hgt])]
  rw [hstep_cl] at hCD
  have hEq : C' = D.classicalNext := by
    have hne := Finsupp.mem_support_iff.mp hCD
    by_contra hneC; exact hne (by simp [Ne.symm hneC])
  subst hEq
  have hmask_comp : ρ.mask r ((S.mask (wrap r) D.scanned) ∘ e) = ρ.mask r (fun t => c t (h t)) := by
    funext t; unfold Routine.mask Machine.mask; simp only [Function.comp_apply]
    by_cases ht : t ∈ ρ.act r
    · have het : e t ∈ S.act (wrap r) := by rw [hact]; exact Finset.mem_image_of_mem e ht
      rw [if_pos ht, if_pos het, if_pos ht]; simp only [Machine.Config.scanned, (hDt t).1, (hDt t).2]
    · rw [if_neg ht, if_neg ht]
  have hδD : S.δ D.state (S.mask D.state D.scanned) =
      routineδ ρ e (preOf e) (fun t => decide (S.kind t = TapeKind.qubit)) S.companion wrap exit r
        (S.mask (wrap r) D.scanned) := by rw [hDs]; exact hδ r _
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [Machine.Config.classicalNext]; rw [hδD]; dsimp only [routineδ, Routine.rstep]; rw [hmask_comp]
    cases (ρ.δ r (ρ.mask r fun t => c t (h t))).1 <;> rfl
  · intro t
    constructor
    · dsimp only [Machine.Config.classicalNext, Routine.rstep]
      rw [hδD, hDs, hact]
      have hiff : e t ∈ (ρ.act r).image e ↔ t ∈ ρ.act r :=
        ⟨fun hm => by rcases Finset.mem_image.mp hm with ⟨t', ht', heq⟩; exact he heq ▸ ht',
         fun ht => Finset.mem_image_of_mem e ht⟩
      by_cases ht : t ∈ ρ.act r
      · rw [if_pos (hiff.mpr ht), if_pos ht, (hDt t).1, (hDt t).2]
        dsimp only [routineδ]; rw [preOf_apply he, hmask_comp]
      · rw [if_neg (mt hiff.mp ht), if_neg ht, (hDt t).1]
    · dsimp only [Machine.Config.classicalNext, Routine.rstep]
      rw [hδD, (hDt t).2]; dsimp only [routineδ]; rw [preOf_apply he, hmask_comp]
  · intro u hnot
    refine ⟨D, hDv, ?_, ?_, ?_⟩
    · dsimp only [Machine.Config.classicalNext]
      have hu_not : u ∉ S.act D.state := by
        rw [hDs, hact]; intro hm; rcases Finset.mem_image.mp hm with ⟨t, _, heq⟩; exact hnot t heq
      exact if_neg hu_not
    · intro hu
      dsimp only [Machine.Config.classicalNext]; rw [hδD]; dsimp only [routineδ]
      simp only [(preOf_eq_none_iff u).mpr hnot, hu, reduceCtorEq, decide_false,
        Bool.false_eq_true, ↓reduceIte, Move.toInt, add_zero]
    · intro hu
      constructor
      · intro t ht
        dsimp only [Machine.Config.classicalNext]; rw [hδD]; dsimp only [routineδ]
        simp only [(preOf_eq_none_iff u).mpr hnot, hu, decide_true, ↓reduceIte, ← ht,
          preOf_apply he]
        ring
      · intro hnotc
        dsimp only [Machine.Config.classicalNext]; rw [hδD]; dsimp only [routineδ]
        simp only [(preOf_eq_none_iff u).mpr hnot, hu, decide_true, ↓reduceIte,
          (preOf_eq_none_iff (S.companion u)).mpr hnotc, Move.toInt, add_zero]

end RoutineStep

/-! ## Section 7: Five-Phase Vector Invariant & `seqMachine_runSafe` -/

section SeqRunSafe

variable (G : GlueRoutines) (g : Glue) (M₁ M₂ : Machine)

/-- Five-phase vector-level invariant for `S = seqMachine M₁ M₂ (G.α g) (G.β g)` at step `k`. -/
private def SeqVecState (x : List Bool) (k : ℕ)
    (v : (seqMachine M₁ M₂ (G.α g) (G.β g)).Config →₀ ℂ) : Prop :=
  let α := G.α g
  let β := G.β g
  -- Phase 1: M₁ running in non-final state
  (∃ ρ₁ : List M₁.Record, ρ₁.length = k ∧
    v = (M₁.branch x ρ₁).mapDomain (lift₁ M₁ M₂ α β) ∧
    ∀ C₁ ∈ (M₁.branch x ρ₁).support, M₁.isFinal C₁.state = false) ∨
  -- Phase 2: α running at step j (started at step k₁ with k₁ + j = k)
  (∃ (k₁ j : ℕ) (u : List Bool) (csα : Fin 2 → ℤ → Sym) (hsα : Fin 2 → ℤ) (r : α.R),
    k₁ + j = k ∧
    csα 0 = stringTape x ∧
    OutputShaped u (csα 1) ∧
    (0 ≤ hsα 0 ∧ hsα 0 ≤ k₁) ∧ (0 ≤ hsα 1 ∧ hsα 1 ≤ k₁) ∧
    let c₀α : RTape 2 α.nWork → ℤ → Sym := fun t =>
      match t with | .src i => csα i | _ => fun z => if z = 0 then Sym.mark else Sym.blank
    let h₀α : RTape 2 α.nWork → ℤ := fun t => match t with | .src i => hsα i | _ => 0
    let cfg := α.rstep^[j] (some α.start, c₀α, h₀α)
    cfg.1 = some r ∧
    ∀ C ∈ v.support,
      C.state = Sum.inr (Sum.inl r) ∧
      (∀ t, C.cont (seqEα M₁ M₂ α β t) = cfg.2.1 t ∧ C.head (seqEα M₁ M₂ α β t) = cfg.2.2 t) ∧
      (∀ s : M₂.T, s ≠ M₂.inT →
        C.cont (seqE₂ M₁ M₂ α β s) = (fun z => if z = 0 then Sym.mark else M₂.blankOf s) ∧
        (M₂.kind s = TapeKind.qubit ∧ M₂.companion s = M₂.inT →
          C.head (seqE₂ M₁ M₂ α β s) = cfg.2.2 RTape.tgt) ∧
        (¬(M₂.kind s = TapeKind.qubit ∧ M₂.companion s = M₂.inT) →
          C.head (seqE₂ M₁ M₂ α β s) = 0)) ∧
      (C.cont SeqT.out = (fun z => if z = 0 then Sym.mark else Sym.blank) ∧ C.head SeqT.out = 0) ∧
      (∀ i : Fin β.nWork,
        C.cont (seqEβ M₁ M₂ α β (RTape.wk i)) = (fun z => if z = 0 then Sym.mark else Sym.blank) ∧
        C.head (seqEβ M₁ M₂ α β (RTape.wk i)) = 0)) ∨
  -- Phase 3: M₂ running in non-final state on y = g.alpha x u
  (∃ (k₂ : ℕ) (u : List Bool) (c_u : ℤ → Sym)
      (v_bg : (seqMachine M₁ M₂ α β).Config →₀ ℂ) (ρ₂ : List M₂.Record),
    k₂ + ρ₂.length = k ∧
    OutputShaped u c_u ∧
    (∀ C_bg ∈ v_bg.support,
      C_bg.state = seqν₂ M₁ M₂ α β M₂.init ∧
      C_bg.cont SeqT.inp = stringTape x ∧ C_bg.head SeqT.inp = 0 ∧
      C_bg.cont (seqE₁ M₁ M₂ α β M₁.outT) = c_u ∧ C_bg.head (seqE₁ M₁ M₂ α β M₁.outT) = 0 ∧
      C_bg.cont SeqT.out = (fun z => if z = 0 then Sym.mark else Sym.blank) ∧ C_bg.head SeqT.out = 0 ∧
      (∀ i : Fin β.nWork,
        C_bg.cont (seqEβ M₁ M₂ α β (RTape.wk i)) = (fun z => if z = 0 then Sym.mark else Sym.blank) ∧
        C_bg.head (seqEβ M₁ M₂ α β (RTape.wk i)) = 0) ∧
      (∀ s : M₂.T, C_bg.cont (seqE₂ M₁ M₂ α β s) = (M₂.initConfig (g.alpha x u)).cont s ∧
        C_bg.head (seqE₂ M₁ M₂ α β s) = 0)) ∧
    v = tensor₂ M₁ M₂ α β v_bg (M₂.branch (g.alpha x u) ρ₂) ∧
    ∀ C₂ ∈ (M₂.branch (g.alpha x u) ρ₂).support, M₂.isFinal C₂.state = false) ∨
  -- Phase 4: β running with RoutineTapeOK on all β tapes
  (∃ (r : β.R) (c : RTape 3 β.nWork → ℤ → Sym) (h : RTape 3 β.nWork → ℤ),
    RoutineTapeOK β k x c h ∧
    ∀ C ∈ v.support,
      C.state = Sum.inr (Sum.inr (Sum.inr (Sum.inl r))) ∧
      ∀ t, C.cont (seqEβ M₁ M₂ α β t) = c t ∧ C.head (seqEβ M₁ M₂ α β t) = h t) ∨
  -- Phase 5: final state with reach_ok
  (∀ C ∈ v.support,
    C.state = Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) ∧
    C.cont SeqT.inp = stringTape x ∧ 0 ≤ C.head SeqT.inp ∧ C.head SeqT.inp ≤ k ∧
    OutTapeOK k (C.cont SeqT.out) ∧ 0 ≤ C.head SeqT.out ∧ C.head SeqT.out ≤ k)

private lemma phase1_enter_phase2 {G : GlueRoutines} {g : Glue} {M₁ M₂ : Machine}
    (h₁ : RunSafe M₁) (h₂ : RunSafe M₂) (x : List Bool) (ρ₁ : List M₁.Record)
    (hne : (M₁.branch x ρ₁).mapDomain (lift₁ M₁ M₂ (G.α g) (G.β g)) ≠ 0)
    (hfin : ∀ C₁ ∈ (M₁.branch x ρ₁).support, M₁.isFinal C₁.state = true) :
    SeqVecState G g M₁ M₂ x ρ₁.length ((M₁.branch x ρ₁).mapDomain (lift₁ M₁ M₂ (G.α g) (G.β g))) := by
  let α := G.α g
  let β := G.β g
  have hne1 : M₁.branch x ρ₁ ≠ 0 := by
    intro h0; rw [h0, Finsupp.mapDomain_zero] at hne; exact hne rfl
  obtain ⟨C₁₀, hC₁₀⟩ := Finsupp.support_nonempty_iff.mpr hne1
  have hC₁₀_reach := h₁.reach_ok x ρ₁ C₁₀ hC₁₀
  have hC₁₀_out := outTapeOK_output_props C₁₀ hC₁₀_reach.2.2.2.1
  set u := C₁₀.output
  set csα : Fin 2 → ℤ → Sym := ![stringTape x, C₁₀.cont M₁.outT]
  set hsα : Fin 2 → ℤ := ![C₁₀.head M₁.inT, C₁₀.head M₁.outT]
  right; left
  refine ⟨ρ₁.length, 0, u, csα, hsα, α.start, Nat.add_zero _, rfl, hC₁₀_out.2,
    ⟨hC₁₀_reach.2.1, hC₁₀_reach.2.2.1⟩, ⟨hC₁₀_reach.2.2.2.2.1, hC₁₀_reach.2.2.2.2.2⟩, rfl, ?_⟩
  intro C hC
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hC) with ⟨C₁, hC₁, rfl⟩
  have hfin1 := hfin C₁ hC₁
  have hagree1 := branch_classicalAgree h₁.toGateSafe x ρ₁ C₁ hC₁ C₁₀ hC₁₀
  have hC₁_reach := h₁.reach_ok x ρ₁ C₁ hC₁
  refine ⟨by change seqν₁ M₁ M₂ α β C₁.state = _; exact dif_neg (by simp [hfin1]), ?_, ?_, ?_, ?_⟩
  · intro t
    cases t with
    | src i =>
        fin_cases i
        · dsimp only [seqEα, csα, hsα]
          change (lift₁ M₁ M₂ α β C₁).cont SeqT.inp = stringTape x ∧
                 (lift₁ M₁ M₂ α β C₁).head SeqT.inp = C₁₀.head M₁.inT
          have hin : seqE₁ M₁ M₂ α β M₁.inT = SeqT.inp := dif_pos rfl
          rw [← hin, lift₁_cont_seqE₁, lift₁_head_seqE₁]
          exact ⟨hC₁_reach.1, congr_fun hagree1.2.1 M₁.inT⟩
        · dsimp only [seqEα, csα, hsα]
          change (lift₁ M₁ M₂ α β C₁).cont (seqE₁ M₁ M₂ α β M₁.outT) = C₁₀.cont M₁.outT ∧
                 (lift₁ M₁ M₂ α β C₁).head (seqE₁ M₁ M₂ α β M₁.outT) = C₁₀.head M₁.outT
          rw [lift₁_cont_seqE₁, lift₁_head_seqE₁]
          exact ⟨hagree1.2.2 M₁.outT h₁.out_kind, congr_fun hagree1.2.1 M₁.outT⟩
    | tgt =>
        have hbl : (seqMachine M₁ M₂ (G.α g) (G.β g)).blankOf (seqEα M₁ M₂ (G.α g) (G.β g) RTape.tgt) = Sym.blank := by
          unfold Machine.blankOf
          change (if seqKind M₁ M₂ (G.α g) (G.β g) (seqE₂ M₁ M₂ (G.α g) (G.β g) M₂.inT) = TapeKind.qubit then Sym.b0 else Sym.blank) = Sym.blank
          rw [seqKind_seqE₂, h₂.in_kind]; simp
        change (fun j => if j = 0 then Sym.mark else (seqMachine M₁ M₂ (G.α g) (G.β g)).blankOf (seqEα M₁ M₂ (G.α g) (G.β g) RTape.tgt)) = _ ∧ 0 = 0
        rw [hbl]; exact ⟨rfl, rfl⟩
    | wk i =>
        exact ⟨rfl, rfl⟩
  · intro s _
    exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro i
    exact ⟨rfl, rfl⟩

private lemma phase3_enter_phase4 {G : GlueRoutines} {hG : G.Admissible} {g : Glue}
    {M₁ M₂ : Machine} (h₂ : RunSafe M₂) (x : List Bool) (k₂ : ℕ)
    (u : List Bool) (c_u : ℤ → Sym) (hcu : OutputShaped u c_u)
    {v_bg : (seqMachine M₁ M₂ (G.α g) (G.β g)).Config →₀ ℂ}
    (hbg : ∀ C_bg ∈ v_bg.support,
      C_bg.state = seqν₂ M₁ M₂ (G.α g) (G.β g) M₂.init ∧
      C_bg.cont SeqT.inp = stringTape x ∧ C_bg.head SeqT.inp = 0 ∧
      C_bg.cont (seqE₁ M₁ M₂ (G.α g) (G.β g) M₁.outT) = c_u ∧
        C_bg.head (seqE₁ M₁ M₂ (G.α g) (G.β g) M₁.outT) = 0 ∧
      C_bg.cont SeqT.out = (fun z => if z = 0 then Sym.mark else Sym.blank) ∧ C_bg.head SeqT.out = 0 ∧
      (∀ i : Fin (G.β g).nWork,
        C_bg.cont (seqEβ M₁ M₂ (G.α g) (G.β g) (RTape.wk i)) =
          (fun z => if z = 0 then Sym.mark else Sym.blank) ∧
        C_bg.head (seqEβ M₁ M₂ (G.α g) (G.β g) (RTape.wk i)) = 0) ∧
      (∀ s : M₂.T, C_bg.cont (seqE₂ M₁ M₂ (G.α g) (G.β g) s) = (M₂.initConfig (g.alpha x u)).cont s ∧
        C_bg.head (seqE₂ M₁ M₂ (G.α g) (G.β g) s) = 0))
    (ρ₂ : List M₂.Record)
    (hne : tensor₂ M₁ M₂ (G.α g) (G.β g) v_bg (M₂.branch (g.alpha x u) ρ₂) ≠ 0)
    (hfin : ∀ C₂ ∈ (M₂.branch (g.alpha x u) ρ₂).support, M₂.isFinal C₂.state = true) :
    SeqVecState G g M₁ M₂ x (k₂ + ρ₂.length)
      (tensor₂ M₁ M₂ (G.α g) (G.β g) v_bg (M₂.branch (g.alpha x u) ρ₂)) := by
  let α := G.α g
  let β := G.β g
  set y := g.alpha x u
  obtain ⟨C₀, hC₀⟩ := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨_, _, C₂₀, hC₂₀, _⟩ := mem_support_tensor₂_exists hC₀
  have hC₂₀_reach := h₂.reach_ok y ρ₂ C₂₀ hC₂₀
  set cβ : RTape 3 β.nWork → ℤ → Sym := fun t =>
    match t with
    | .src i => ![stringTape x, c_u, C₂₀.cont M₂.outT] i
    | _ => fun z => if z = 0 then Sym.mark else Sym.blank
  set hβ : RTape 3 β.nWork → ℤ := fun t =>
    match t with
    | .src i => ![0, 0, C₂₀.head M₂.outT] i
    | _ => 0
  have hβ_loc := (hG.2 g).2.1
  right; right; right; left
  refine ⟨β.start, cβ, hβ, ?_, ?_⟩
  · refine ⟨rfl, ?_, ?_, ?_, outTapeOK_blank _⟩
    · intro t; cases t with
      | src i =>
          fin_cases i
          · exact stringTape_zero x
          · exact hcu.1
          · exact hC₂₀_reach.2.2.2.1.1
      | tgt => simp [cβ]
      | wk _ => simp [cβ]
    · intro t j hj; cases t with
      | src i =>
          fin_cases i
          · exact stringTape_mem_ioAlph_ne_mark x hj
          · exact outputShaped_mem_ioAlph_ne_mark hcu hj
          · exact outTapeOK_mem_ioAlph_ne_mark hC₂₀_reach.2.2.2.1 hj
      | tgt => simp [cβ, Routine.alphOf, ioAlph, if_neg hj]
      | wk i =>
          simp only [cβ, if_neg hj, Routine.alphOf]
          exact ⟨(hβ_loc.1 i).2, by decide⟩
    · intro t; cases t with
      | src i =>
          fin_cases i
          · exact ⟨le_rfl, Int.natCast_nonneg _⟩
          · exact ⟨le_rfl, Int.natCast_nonneg _⟩
          · exact ⟨hC₂₀_reach.2.2.2.2.1, le_trans hC₂₀_reach.2.2.2.2.2 (by omega)⟩
      | tgt => exact ⟨le_rfl, Int.natCast_nonneg _⟩
      | wk _ => exact ⟨le_rfl, Int.natCast_nonneg _⟩
  · intro C hC
    obtain ⟨C_bg, hC_bg, C₂, hC₂, rfl⟩ := mem_support_tensor₂_exists hC
    have hfin2 := hfin C₂ hC₂
    have hagree2 := branch_classicalAgree h₂.toGateSafe y ρ₂ C₂ hC₂ C₂₀ hC₂₀
    rcases hbg C_bg hC_bg with ⟨_, hin_c, hin_h, hu_c, hu_h, hout_c, hout_h, hwk, _⟩
    refine ⟨by change seqν₂ M₁ M₂ α β C₂.state = _; exact dif_neg (by simp [hfin2]), fun t => ?_⟩
    cases t with
    | src i =>
        fin_cases i
        · have hp : seqP₂ M₁ M₂ α β (seqEβ M₁ M₂ α β (RTape.src 0)) = none := rfl
          change (splice₂ M₁ M₂ α β C_bg C₂).cont (seqEβ M₁ M₂ α β (RTape.src 0)) = stringTape x ∧
                 (splice₂ M₁ M₂ α β C_bg C₂).head (seqEβ M₁ M₂ α β (RTape.src 0)) = 0
          rw [splice₂_cont_of_none _ _ hp, splice₂_head_of_none _ _ hp]
          exact ⟨hin_c, hin_h⟩
        · have hp : seqP₂ M₁ M₂ α β (seqEβ M₁ M₂ α β (RTape.src 1)) = none := seqP₂_seqE₁ M₁.outT
          change (splice₂ M₁ M₂ α β C_bg C₂).cont (seqEβ M₁ M₂ α β (RTape.src 1)) = c_u ∧
                 (splice₂ M₁ M₂ α β C_bg C₂).head (seqEβ M₁ M₂ α β (RTape.src 1)) = 0
          rw [splice₂_cont_of_none _ _ hp, splice₂_head_of_none _ _ hp]
          exact ⟨hu_c, hu_h⟩
        · change (splice₂ M₁ M₂ α β C_bg C₂).cont (seqE₂ M₁ M₂ α β M₂.outT) = C₂₀.cont M₂.outT ∧
                 (splice₂ M₁ M₂ α β C_bg C₂).head (seqE₂ M₁ M₂ α β M₂.outT) = C₂₀.head M₂.outT
          rw [splice₂_cont_seqE₂, splice₂_head_seqE₂]
          exact ⟨hagree2.2.2 M₂.outT h₂.out_kind, congr_fun hagree2.2.1 M₂.outT⟩
    | tgt =>
        have hp : seqP₂ M₁ M₂ α β (seqEβ M₁ M₂ α β RTape.tgt) = none := rfl
        rw [splice₂_cont_of_none _ _ hp, splice₂_head_of_none _ _ hp]
        exact ⟨hout_c, hout_h⟩
    | wk i =>
        have hp : seqP₂ M₁ M₂ α β (seqEβ M₁ M₂ α β (RTape.wk i)) = none := rfl
        rw [splice₂_cont_of_none _ _ hp, splice₂_head_of_none _ _ hp]
        exact hwk i

private lemma seqVecState_init {G : GlueRoutines} {g : Glue} {M₁ M₂ : Machine}
    (h₁ : RunSafe M₁) (h₂ : RunSafe M₂) (x : List Bool) :
    SeqVecState G g M₁ M₂ x 0 ((seqMachine M₁ M₂ (G.α g) (G.β g)).branch x []) := by
  let α := G.α g
  let β := G.β g
  have hbr : (seqMachine M₁ M₂ α β).branch x [] =
      (M₁.branch x []).mapDomain (lift₁ M₁ M₂ α β) := by
    simp [Machine.branch, lift₁_initConfig h₁ x]
  rw [hbr]
  by_cases hfin : M₁.isFinal M₁.init = true
  · have hne : (M₁.branch x []).mapDomain (lift₁ M₁ M₂ α β) ≠ 0 := by
      rw [← hbr]; simp [Machine.branch]
    have hall : ∀ C₁ ∈ (M₁.branch x []).support, M₁.isFinal C₁.state = true := by
      intro C₁ hC₁
      simp [Machine.branch] at hC₁; rw [hC₁]; exact hfin
    exact phase1_enter_phase2 h₁ h₂ x [] hne hall
  · left
    refine ⟨[], rfl, rfl, ?_⟩
    intro C₁ hC₁
    simp [Machine.branch] at hC₁; rw [hC₁]
    cases h : M₁.isFinal M₁.init
    · exact h
    · exact absurd h hfin

private lemma seqVecState_step {G : GlueRoutines} (hG : G.Admissible) {g : Glue}
    {M₁ M₂ : Machine} (h₁ : RunSafe M₁) (h₂ : RunSafe M₂) (x : List Bool) (k : ℕ)
    {v : (seqMachine M₁ M₂ (G.α g) (G.β g)).Config →₀ ℂ}
    (hv : SeqVecState G g M₁ M₂ x k v)
    (rec : (seqMachine M₁ M₂ (G.α g) (G.β g)).Record)
    (hne : (seqMachine M₁ M₂ (G.α g) (G.β g)).step ((seqMachine M₁ M₂ (G.α g) (G.β g)).proj rec v) ≠ 0) :
    SeqVecState G g M₁ M₂ x (k + 1)
      ((seqMachine M₁ M₂ (G.α g) (G.β g)).step ((seqMachine M₁ M₂ (G.α g) (G.β g)).proj rec v)) := by
  let α := G.α g
  let β := G.β g
  let S := seqMachine M₁ M₂ α β
  let v' := S.step (S.proj rec v)
  rcases hv with hP1 | hP2 | hP3 | hP4 | hP5
  · -- Phase 1 step
    rcases hP1 with ⟨ρ₁, hlen, rfl, hnonfin⟩
    obtain ⟨r₁, hv'⟩ := phase1_any_step h₁ x ρ₁ hnonfin rec hne
    change v' = (M₁.branch x (ρ₁ ++ [r₁])).mapDomain (lift₁ M₁ M₂ α β) at hv'
    have hne1' : M₁.branch x (ρ₁ ++ [r₁]) ≠ 0 := by
      intro h0; change v' ≠ 0 at hne; rw [hv', h0, Finsupp.mapDomain_zero] at hne; exact hne rfl
    obtain ⟨C₁₀, hC₁₀⟩ := Finsupp.support_nonempty_iff.mpr hne1'
    have hagree := branch_classicalAgree h₁.toGateSafe x (ρ₁ ++ [r₁])
    by_cases hfin : M₁.isFinal C₁₀.state = true
    · have hall : ∀ C₁ ∈ (M₁.branch x (ρ₁ ++ [r₁])).support, M₁.isFinal C₁.state = true :=
        fun C₁ hC₁ => (hagree C₁ hC₁ C₁₀ hC₁₀).1 ▸ hfin
      have hlen' : (ρ₁ ++ [r₁]).length = k + 1 := by simp [hlen]
      change SeqVecState G g M₁ M₂ x (k + 1) v'
      rw [hv', ← hlen']
      exact phase1_enter_phase2 h₁ h₂ x (ρ₁ ++ [r₁]) (hv' ▸ hne) hall
    · left
      refine ⟨ρ₁ ++ [r₁], by simp [hlen], hv', ?_⟩
      intro C₁ hC₁
      rw [(hagree C₁ hC₁ C₁₀ hC₁₀).1]
      cases h : M₁.isFinal C₁₀.state
      · rfl
      · exact absurd h hfin
  · -- Phase 2 step
    rcases hP2 with ⟨k₁, j, u, csα, hsα, r, hkj, hcs0, hcs1, hhs0, hhs1, hcfg_r, hv_match⟩
    set c₀α : RTape 2 α.nWork → ℤ → Sym := fun t =>
      match t with | .src i => csα i | _ => fun z => if z = 0 then Sym.mark else Sym.blank
    set h₀α : RTape 2 α.nWork → ℤ := fun t => match t with | .src i => hsα i | _ => 0
    set cfg := α.rstep^[j] (some α.start, c₀α, h₀α)
    set cfg' := α.rstep^[j + 1] (some α.start, c₀α, h₀α)
    have hcfg_eq : cfg' = α.rstep (some r, cfg.2.1, cfg.2.2) := by
      rw [show cfg' = α.rstep cfg from Function.iterate_succ_apply' ..]
      congr 1; rcases cfg with ⟨st, c, h⟩; dsimp only at hcfg_r ⊢; rw [hcfg_r]
    have hv_step : ∀ C' ∈ v'.support,
        C'.state = (match cfg'.1 with | some r' => Sum.inr (Sum.inl r') | none => seqν₂ M₁ M₂ α β M₂.init) ∧
        (∀ t, C'.cont (seqEα M₁ M₂ α β t) = cfg'.2.1 t ∧ C'.head (seqEα M₁ M₂ α β t) = cfg'.2.2 t) ∧
        (∀ s : M₂.T, s ≠ M₂.inT →
          C'.cont (seqE₂ M₁ M₂ α β s) = (fun z => if z = 0 then Sym.mark else M₂.blankOf s) ∧
          (M₂.kind s = TapeKind.qubit ∧ M₂.companion s = M₂.inT →
            C'.head (seqE₂ M₁ M₂ α β s) = cfg'.2.2 RTape.tgt) ∧
          (¬(M₂.kind s = TapeKind.qubit ∧ M₂.companion s = M₂.inT) →
            C'.head (seqE₂ M₁ M₂ α β s) = 0)) ∧
        (C'.cont SeqT.out = (fun z => if z = 0 then Sym.mark else Sym.blank) ∧ C'.head SeqT.out = 0) ∧
        (∀ i : Fin β.nWork,
          C'.cont (seqEβ M₁ M₂ α β (RTape.wk i)) = (fun z => if z = 0 then Sym.mark else Sym.blank) ∧
          C'.head (seqEβ M₁ M₂ α β (RTape.wk i)) = 0) := by
      intro C' hC'
      have h1 := routine_exec_one_step α (seqEα M₁ M₂ α β) (seqEα_inj h₁.io_ne)
        (fun r' => Sum.inr (Sum.inl r')) (seqν₂ M₁ M₂ α β M₂.init)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
        (fun C hC => ⟨(hv_match C hC).1, (hv_match C hC).2.1⟩) rec hC'
      rw [← hcfg_eq] at h1
      rcases h1 with ⟨hC's, hC't, hC'u⟩
      refine ⟨by cases hst : cfg'.1 <;> simpa [hst] using hC's, hC't, ?_, ?_, ?_⟩
      · intro s hs
        obtain ⟨C, hC, huc, hucl, huq⟩ := hC'u (seqE₂ M₁ M₂ α β s) (seqEα_ne_seqE₂_of_ne h₁.io_ne hs)
        rcases (hv_match C hC).2.2.1 s hs with ⟨hCc, hCq, hCnq⟩
        refine ⟨huc.trans hCc, ?_, ?_⟩
        · rintro ⟨hkq, hcmp⟩
          have hsq : S.kind (seqE₂ M₁ M₂ α β s) = TapeKind.qubit := hkq
          have hscmp : seqEα M₁ M₂ α β RTape.tgt = S.companion (seqE₂ M₁ M₂ α β s) := by
            change seqE₂ M₁ M₂ α β M₂.inT = seqE₂ M₁ M₂ α β (M₂.companion s); rw [hcmp]
          have hdiff := (huq hsq).1 RTape.tgt hscmp
          have hC_tgt : C.head (seqEα M₁ M₂ α β RTape.tgt) = cfg.2.2 RTape.tgt := ((hv_match C hC).2.1 RTape.tgt).2
          have hC'_tgt := (hC't RTape.tgt).2
          have hC_s : C.head (seqE₂ M₁ M₂ α β s) = cfg.2.2 RTape.tgt := hCq ⟨hkq, hcmp⟩
          omega
        · intro hnot
          cases hk : M₂.kind s with
          | classical => exact (hucl hk).trans (hCnq hnot)
          | qubit =>
              have hcmp_ne : M₂.companion s ≠ M₂.inT := fun h => hnot ⟨hk, h⟩
              have hnotc : ∀ t, seqEα M₁ M₂ α β t ≠ S.companion (seqE₂ M₁ M₂ α β s) := by
                intro t; exact seqEα_ne_seqE₂_of_ne h₁.io_ne hcmp_ne t
              exact ((huq hk).2 hnotc).trans (hCnq hnot)
      · obtain ⟨C, hC, huc, hucl, _⟩ := hC'u SeqT.out (seqEα_ne_out h₁.io_ne)
        rcases (hv_match C hC).2.2.2.1 with ⟨hCc, hCh⟩
        exact ⟨huc.trans hCc, (hucl rfl).trans hCh⟩
      · intro i
        obtain ⟨C, hC, huc, hucl, _⟩ := hC'u (seqEβ M₁ M₂ α β (RTape.wk i)) (seqEα_ne_seqEβ_wk h₁.io_ne i)
        rcases (hv_match C hC).2.2.2.2 i with ⟨hCc, hCh⟩
        exact ⟨huc.trans hCc, (hucl rfl).trans hCh⟩
    rcases hst' : cfg'.1 with _ | r'
    · -- α exited! Apply α.Correct + rstep_eq_of_both_none unconditionally
      have hα_corr := (hG.2 g).2.2.1 x u k₁ csα hcs0
        (fun i hi => by fin_cases i; exact absurd rfl hi; exact hcs1)
        hsα (fun i => by fin_cases i; exact hhs0; exact hhs1)
      set N_α := G.c0 * ((∑ i : Fin 2, (![x, u] i).length) + k₁ + 1)
      have hα_c1 : (α.rstep^[N_α] (some α.start, c₀α, h₀α)).1 = none := by
        convert hα_corr.1
        · cases ‹RTape 2 α.nWork› <;> simp [c₀α]
        · cases ‹RTape 2 α.nWork› <;> simp [h₀α]
      have hα_c2 : (α.rstep^[N_α] (some α.start, c₀α, h₀α)).2.1 RTape.tgt = stringTape (g.alpha x u) := by
        convert hα_corr.2.1
        · cases ‹RTape 2 α.nWork› <;> simp [c₀α]
        · cases ‹RTape 2 α.nWork› <;> simp [h₀α]
      have hα_c3 : ∀ t, (α.rstep^[N_α] (some α.start, c₀α, h₀α)).2.2 t = 0 := by
        intro t; convert hα_corr.2.2.1 t
        · cases ‹RTape 2 α.nWork› <;> simp [c₀α]
        · cases ‹RTape 2 α.nWork› <;> simp [h₀α]
      have hα_c4 : ∀ i, (α.rstep^[N_α] (some α.start, c₀α, h₀α)).2.1 (RTape.src i) = csα i := by
        intro i; convert hα_corr.2.2.2 i
        · cases ‹RTape 2 α.nWork› <;> simp [c₀α]
        · cases ‹RTape 2 α.nWork› <;> simp [h₀α]
      have hcfg'_eq : cfg' = α.rstep^[N_α] (some α.start, c₀α, h₀α) :=
        rstep_eq_of_both_none α (some α.start, c₀α, h₀α) hst' hα_c1
      have hv'_bg : ∀ C_bg ∈ v'.support,
          C_bg.state = seqν₂ M₁ M₂ α β M₂.init ∧
          C_bg.cont SeqT.inp = stringTape x ∧ C_bg.head SeqT.inp = 0 ∧
          C_bg.cont (seqE₁ M₁ M₂ α β M₁.outT) = csα 1 ∧ C_bg.head (seqE₁ M₁ M₂ α β M₁.outT) = 0 ∧
          C_bg.cont SeqT.out = (fun z => if z = 0 then Sym.mark else Sym.blank) ∧ C_bg.head SeqT.out = 0 ∧
          (∀ i : Fin β.nWork,
            C_bg.cont (seqEβ M₁ M₂ α β (RTape.wk i)) = (fun z => if z = 0 then Sym.mark else Sym.blank) ∧
            C_bg.head (seqEβ M₁ M₂ α β (RTape.wk i)) = 0) ∧
          (∀ s : M₂.T, C_bg.cont (seqE₂ M₁ M₂ α β s) = (M₂.initConfig (g.alpha x u)).cont s ∧
            C_bg.head (seqE₂ M₁ M₂ α β s) = 0) := by
        intro C_bg hC_bg
        rcases hv_step C_bg hC_bg with ⟨hCs, hCt, hCm2, hCout, hCwk⟩
        rw [hst'] at hCs
        refine ⟨hCs, ?_, ?_, ?_, ?_, hCout.1, hCout.2, hCwk, ?_⟩
        · have h0 := (hCt (RTape.src 0)).1
          rw [hcfg'_eq, hα_c4 0, hcs0] at h0; exact h0
        · have h0 := (hCt (RTape.src 0)).2
          rw [hcfg'_eq, hα_c3] at h0; exact h0
        · have h1 := (hCt (RTape.src 1)).1
          rw [hcfg'_eq, hα_c4 1] at h1; exact h1
        · have h1 := (hCt (RTape.src 1)).2
          rw [hcfg'_eq, hα_c3] at h1; exact h1
        · intro s
          by_cases hs : s = M₂.inT
          · subst hs
            have ht := hCt RTape.tgt
            rw [hcfg'_eq, hα_c2, hα_c3] at ht
            have hbl : M₂.blankOf M₂.inT = Sym.blank := by simp [Machine.blankOf, h₂.in_kind]
            have hinit : (M₂.initConfig (g.alpha x u)).cont M₂.inT = stringTape (g.alpha x u) := by
              funext j; simp only [Machine.initConfig, stringTape, hbl]
              by_cases h0 : j = 0
              · simp [h0]
              · by_cases h1 : 1 ≤ j ∧ j ≤ (g.alpha x u).length
                · simp only [h0, h1, ↓reduceIte, true_and]
                · simp [h0, h1]
            exact ⟨ht.1.trans hinit.symm, ht.2⟩
          · rcases hCm2 s hs with ⟨hSc, hSq, hSnq⟩
            refine ⟨by simpa [Machine.initConfig, hs] using hSc, ?_⟩
            by_cases hq : M₂.kind s = TapeKind.qubit ∧ M₂.companion s = M₂.inT
            · have hh := hSq hq; rw [hcfg'_eq, hα_c3] at hh; exact hh
            · exact hSnq hq
      have hten_eq : v' = tensor₂ M₁ M₂ α β v' (M₂.branch (g.alpha x u) []) := by
        simp only [Machine.branch, List.foldl_nil]
        exact (tensor₂_single_right (fun C hC => ⟨(hv'_bg C hC).1, (hv'_bg C hC).2.2.2.2.2.2.2.2⟩)).symm
      by_cases hfin2 : M₂.isFinal M₂.init = true
      · have hall2 : ∀ C₂ ∈ (M₂.branch (g.alpha x u) []).support, M₂.isFinal C₂.state = true := by
          intro C₂ hC₂; simp [Machine.branch] at hC₂; rw [hC₂]; exact hfin2
        have hres := phase3_enter_phase4 (hG := hG) h₂ x (k + 1) u (csα 1) hcs1 hv'_bg []
          (hten_eq ▸ hne) hall2
        change SeqVecState G g M₁ M₂ x (k + 1) v'
        rw [hten_eq]; exact hres
      · right; right; left
        refine ⟨k + 1, u, csα 1, v', [], Nat.add_zero _, hcs1, hv'_bg, hten_eq, ?_⟩
        intro C₂ hC₂
        simp [Machine.branch] at hC₂; rw [hC₂]
        cases h : M₂.isFinal M₂.init
        · exact h
        · exact absurd h hfin2
    · -- α still running in state r'
      right; left
      refine ⟨k₁, j + 1, u, csα, hsα, r', by omega, hcs0, hcs1, hhs0, hhs1, hst', ?_⟩
      intro C' hC'
      rcases hv_step C' hC' with ⟨hCs, hCt, hCm2, hCout, hCwk⟩
      rw [hst'] at hCs
      exact ⟨hCs, hCt, hCm2, hCout, hCwk⟩
  · -- Phase 3 step
    rcases hP3 with ⟨k₂, u, c_u, v_bg, ρ₂, hk2, hcu, hbg, rfl, hnonfin⟩
    have hbg_agree : ∀ C ∈ v_bg.support, ∀ C' ∈ v_bg.support,
        C.state = C'.state ∧
        ∀ s, C.cont (seqE₂ M₁ M₂ α β s) = C'.cont (seqE₂ M₁ M₂ α β s) ∧
          C.head (seqE₂ M₁ M₂ α β s) = C'.head (seqE₂ M₁ M₂ α β s) := by
      intro C hC C' hC'
      exact ⟨(hbg C hC).1.trans (hbg C' hC').1.symm, fun s =>
        ⟨((hbg C hC).2.2.2.2.2.2.2.2 s).1.trans ((hbg C' hC').2.2.2.2.2.2.2.2 s).1.symm,
         ((hbg C hC).2.2.2.2.2.2.2.2 s).2.trans ((hbg C' hC').2.2.2.2.2.2.2.2 s).2.symm⟩⟩
    obtain ⟨r₂, hv'⟩ := phase3_any_step h₂ (g.alpha x u) hbg_agree ρ₂ hnonfin rec hne
    change v' = tensor₂ M₁ M₂ α β v_bg (M₂.branch (g.alpha x u) (ρ₂ ++ [r₂])) at hv'
    have hne_ten : tensor₂ M₁ M₂ α β v_bg (M₂.branch (g.alpha x u) (ρ₂ ++ [r₂])) ≠ 0 := hv' ▸ hne
    obtain ⟨C₀, hC₀⟩ := Finsupp.support_nonempty_iff.mpr hne_ten
    obtain ⟨_, _, C₂₀, hC₂₀, _⟩ := mem_support_tensor₂_exists hC₀
    have hagree2 := branch_classicalAgree h₂.toGateSafe (g.alpha x u) (ρ₂ ++ [r₂])
    by_cases hfin2 : M₂.isFinal C₂₀.state = true
    · have hall2 : ∀ C₂ ∈ (M₂.branch (g.alpha x u) (ρ₂ ++ [r₂])).support, M₂.isFinal C₂.state = true :=
        fun C₂ hC₂ => (hagree2 C₂ hC₂ C₂₀ hC₂₀).1 ▸ hfin2
      have hlen' : k₂ + (ρ₂ ++ [r₂]).length = k + 1 := by simp; omega
      change SeqVecState G g M₁ M₂ x (k + 1) v'
      rw [hv', ← hlen']
      exact phase3_enter_phase4 (hG := hG) h₂ x k₂ u c_u hcu hbg (ρ₂ ++ [r₂]) hne_ten hall2
    · right; right; left
      refine ⟨k₂, u, c_u, v_bg, ρ₂ ++ [r₂], by simp; omega, hcu, hbg, hv', ?_⟩
      intro C₂ hC₂
      rw [(hagree2 C₂ hC₂ C₂₀ hC₂₀).1]
      cases h : M₂.isFinal C₂₀.state
      · rfl
      · exact absurd h hfin2
  · -- Phase 4 step
    rcases hP4 with ⟨r, c, h, hok, hv_match⟩
    have hok' := routine_local_step (hG.2 g).2.1 hok r
    let nxt := β.rstep (some r, c, h)
    have hv_step : ∀ C' ∈ v'.support,
        C'.state = (match nxt.1 with
          | some r' => Sum.inr (Sum.inr (Sum.inr (Sum.inl r')))
          | none => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ∧
        ∀ t, C'.cont (seqEβ M₁ M₂ α β t) = nxt.2.1 t ∧ C'.head (seqEβ M₁ M₂ α β t) = nxt.2.2 t := by
      intro C' hC'
      have h1 := routine_exec_one_step β (seqEβ M₁ M₂ α β) (seqEβ_inj h₁.io_ne)
        (fun r' => Sum.inr (Sum.inr (Sum.inr (Sum.inl r'))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
        hv_match rec hC'
      exact ⟨by cases hst : (β.rstep (some r, c, h)).1 <;> simpa [nxt, hst] using h1.1, h1.2.1⟩
    rcases hst' : nxt.1 with _ | r'
    · right; right; right; right
      intro C' hC'
      rcases hv_step C' hC' with ⟨hCs, hCt⟩
      rw [hst'] at hCs
      rcases hok' with ⟨hsrc0, _, _, hh_bdd, htgt⟩
      have h0 := hCt (RTape.src 0)
      have ht := hCt RTape.tgt
      exact ⟨hCs, h0.1.trans hsrc0, h0.2.symm ▸ (hh_bdd (RTape.src 0)).1,
        h0.2.symm ▸ (hh_bdd (RTape.src 0)).2, ht.1.symm ▸ htgt,
        ht.2.symm ▸ (hh_bdd RTape.tgt).1, ht.2.symm ▸ (hh_bdd RTape.tgt).2⟩
    · right; right; right; left
      refine ⟨r', nxt.2.1, nxt.2.2, hok', ?_⟩
      intro C' hC'
      rcases hv_step C' hC' with ⟨hCs, hCt⟩
      rw [hst'] at hCs
      exact ⟨hCs, hCt⟩
  · -- Phase 5 step (final state stays unchanged)
    right; right; right; right
    intro C' hC'
    obtain ⟨D, hD, hCD⟩ := mem_support_step_exists (S.proj rec v) hC'
    obtain ⟨hDv, _⟩ := mem_support_proj hD
    rcases hP5 D hDv with ⟨hDs, hDc_in, hDh_in0, hDh_in1, hDc_out, hDh_out0, hDh_out1⟩
    have hfinD : S.isFinal D.state = true := by rw [hDs]; rfl
    have hstepD : D.stepBasis = Finsupp.single D 1 := by
      unfold Machine.Config.stepBasis; rw [if_pos hfinD]
    rw [hstepD] at hCD
    have hEq : C' = D := by
      have hne' := Finsupp.mem_support_iff.mp hCD
      by_contra hneC; exact hne' (by simp [Ne.symm hneC])
    subst hEq
    exact ⟨hDs, hDc_in, hDh_in0, by omega, outTapeOK_mono (by omega) hDc_out, hDh_out0, by omega⟩

private lemma seqVecState_reach_ok {G : GlueRoutines} (hG : G.Admissible) {g : Glue}
    {M₁ M₂ : Machine} (h₁ : RunSafe M₁) (x : List Bool) (k : ℕ)
    {v : (seqMachine M₁ M₂ (G.α g) (G.β g)).Config →₀ ℂ}
    (hv : SeqVecState G g M₁ M₂ x k v) :
    ∀ C ∈ v.support,
      C.cont SeqT.inp = stringTape x ∧
      0 ≤ C.head SeqT.inp ∧ C.head SeqT.inp ≤ k ∧
      OutTapeOK k (C.cont SeqT.out) ∧
      0 ≤ C.head SeqT.out ∧ C.head SeqT.out ≤ k := by
  let α := G.α g
  let β := G.β g
  rcases hv with hP1 | hP2 | hP3 | hP4 | hP5
  · rcases hP1 with ⟨ρ₁, hlen, rfl, _⟩
    intro C hC
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hC) with ⟨C₁, hC₁, rfl⟩
    have hr1 := h₁.reach_ok x ρ₁ C₁ hC₁
    have hin : seqE₁ M₁ M₂ α β M₁.inT = SeqT.inp := dif_pos rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hin, lift₁_cont_seqE₁]; exact hr1.1
    · rw [← hin, lift₁_head_seqE₁]; exact hr1.2.1
    · rw [← hin, lift₁_head_seqE₁, ← hlen]; exact hr1.2.2.1
    · exact outTapeOK_blank k
    · exact le_rfl
    · exact Int.natCast_nonneg k
  · rcases hP2 with ⟨k₁, j, u, csα, hsα, r, hkj, hcs0, hcs1, hhs0, hhs1, _, hv_match⟩
    let c₀α : RTape 2 α.nWork → ℤ → Sym := fun t =>
      match t with | .src i => csα i | _ => fun z => if z = 0 then Sym.mark else Sym.blank
    let h₀α : RTape 2 α.nWork → ℤ := fun t => match t with | .src i => hsα i | _ => 0
    have hα_loc := (hG.2 g).1
    have hok0 : RoutineTapeOK α k₁ x c₀α h₀α := by
      refine ⟨hcs0, ?_, ?_, ?_, outTapeOK_blank _⟩
      · intro t; cases t with
        | src i =>
            fin_cases i
            · change csα 0 0 = Sym.mark; rw [hcs0]; exact stringTape_zero x
            · exact hcs1.1
        | tgt => simp [c₀α]
        | wk _ => simp [c₀α]
      · intro t z hz; cases t with
        | src i =>
            fin_cases i
            · change csα 0 z ∈ ioAlph ∧ csα 0 z ≠ Sym.mark
              rw [hcs0]; exact stringTape_mem_ioAlph_ne_mark x hz
            · exact outputShaped_mem_ioAlph_ne_mark hcs1 hz
        | tgt => simp [c₀α, Routine.alphOf, ioAlph, if_neg hz]
        | wk i => simp only [c₀α, if_neg hz, Routine.alphOf]; exact ⟨(hα_loc.1 i).2, by decide⟩
      · intro t; cases t with
        | src i => fin_cases i; exact hhs0; exact hhs1
        | tgt => exact ⟨le_rfl, Int.natCast_nonneg _⟩
        | wk _ => exact ⟨le_rfl, Int.natCast_nonneg _⟩
    have hok_j := routine_local_iterate hα_loc hok0 j
    rw [hkj] at hok_j
    intro C hC
    rcases hv_match C hC with ⟨_, hCt, _, hCout, _⟩
    have h0 := hCt (RTape.src 0)
    exact ⟨h0.1.trans hok_j.1, h0.2.symm ▸ (hok_j.2.2.2.1 (RTape.src 0)).1,
      h0.2.symm ▸ (hok_j.2.2.2.1 (RTape.src 0)).2, hCout.1.symm ▸ outTapeOK_blank k,
      hCout.2.symm ▸ le_rfl, hCout.2.symm ▸ Int.natCast_nonneg _⟩
  · rcases hP3 with ⟨_, _, _, v_bg, ρ₂, _, _, hbg, rfl, _⟩
    intro C hC
    obtain ⟨C_bg, hC_bg, C₂, _, rfl⟩ := mem_support_tensor₂_exists hC
    rcases hbg C_bg hC_bg with ⟨_, hin_c, hin_h, _, _, hout_c, hout_h, _, _⟩
    have hpin : seqP₂ M₁ M₂ α β SeqT.inp = none := rfl
    have hpout : seqP₂ M₁ M₂ α β SeqT.out = none := rfl
    rw [splice₂_cont_of_none _ _ hpin, splice₂_head_of_none _ _ hpin,
        splice₂_cont_of_none _ _ hpout, splice₂_head_of_none _ _ hpout]
    exact ⟨hin_c, hin_h.symm ▸ le_rfl, hin_h.symm ▸ Int.natCast_nonneg _,
      hout_c.symm ▸ outTapeOK_blank k, hout_h.symm ▸ le_rfl, hout_h.symm ▸ Int.natCast_nonneg _⟩
  · rcases hP4 with ⟨_, c, h, hok, hv_match⟩
    intro C hC
    have h0 := (hv_match C hC).2 (RTape.src 0)
    have ht := (hv_match C hC).2 RTape.tgt
    exact ⟨h0.1.trans hok.1, h0.2.symm ▸ (hok.2.2.2.1 (RTape.src 0)).1,
      h0.2.symm ▸ (hok.2.2.2.1 (RTape.src 0)).2, ht.1.symm ▸ hok.2.2.2.2,
      ht.2.symm ▸ (hok.2.2.2.1 RTape.tgt).1, ht.2.symm ▸ (hok.2.2.2.1 RTape.tgt).2⟩
  · intro C hC
    exact (hP5 C hC).2

lemma seqMachine_runSafe (G : GlueRoutines) (hG : G.Admissible) (g : Glue)
    {M₁ M₂ : Machine} (h₁ : RunSafe M₁) (h₂ : RunSafe M₂) :
    RunSafe (seqMachine M₁ M₂ (G.α g) (G.β g)) where
  toGateSafe := seqMachine_gateSafe h₁ h₂
  io_ne := by intro h; cases h
  in_kind := rfl
  out_kind := rfl
  reach_ok := fun x ρ C hC => by
    have hinv : ∀ ρ : List (seqMachine M₁ M₂ (G.α g) (G.β g)).Record,
        (seqMachine M₁ M₂ (G.α g) (G.β g)).branch x ρ ≠ 0 →
        SeqVecState G g M₁ M₂ x ρ.length ((seqMachine M₁ M₂ (G.α g) (G.β g)).branch x ρ) := by
      intro ρ
      induction ρ using List.reverseRecOn with
      | nil => intro _; exact seqVecState_init h₁ h₂ x
      | append_singleton ρ r ih =>
          intro hne
          rw [branch_append_singleton] at hne ⊢
          have hprev : (seqMachine M₁ M₂ (G.α g) (G.β g)).branch x ρ ≠ 0 := by
            intro h0; rw [h0] at hne; simp [Machine.proj, Finsupp.filter_zero] at hne
          simpa using seqVecState_step hG h₁ h₂ x ρ.length (ih hprev) r hne
    have hne : (seqMachine M₁ M₂ (G.α g) (G.β g)).branch x ρ ≠ 0 := by
      intro h0; rw [h0] at hC; simp at hC
    exact seqVecState_reach_ok hG h₁ x ρ.length (hinv ρ hne) C hC

end SeqRunSafe

end QuantumKtSoI_DescRunSafe_Aux

theorem solution (G : GlueRoutines) (hG : G.Admissible) (e : Desc) :
    RunSafe (e.machine G) := by
  induction e with
  | base A => exact ampMachine_runSafe.1 A.2.2
  | lit d => exact ampMachine_runSafe.2.1 d
  | seq g e₁ e₂ ih₁ ih₂ =>
      exact QuantumKtSoI_DescRunSafe_Aux.seqMachine_runSafe G hG g ih₁ ih₂
  | amp r e ih => exact ampMachine_runSafe.2.2.2 r ih
