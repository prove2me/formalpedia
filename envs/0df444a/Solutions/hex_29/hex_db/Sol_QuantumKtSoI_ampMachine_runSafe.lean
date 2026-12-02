-- Prove2me | solution 1 for QuantumKtSoI.ampMachine_runSafe
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T16:42:15.108254+00:00
-- url     : https://prove2.me/submissions/eb46d711-a017-4ff3-81fd-5a5ee87ddacf

import Mathlib
import Definitions.hex_1e.hex_e3.Def_QuantumKtSoI_Desc
import Definitions.hex_1c.hex_fc.Def_QuantumKtSoI_RunSafe

open Classical
open QuantumKtSoI

namespace QuantumKtSoI_AmpMachineRunSafe_Aux

section SmallHelpers

variable {M : Machine}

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

lemma record_fn_iff (C : M.Config) (p : M.Q) :
    C.record = Machine.Record.fn p ↔ M.isFinal C.state = true ∧ C.state = p := by
  unfold Machine.Config.record; split_ifs with h1 <;> simp [h1]

lemma record_gt_iff (C : M.Config) (p : M.Q) :
    C.record = Machine.Record.gt p ↔
      M.isFinal C.state = false ∧ M.isGate C.state = true ∧ C.state = p := by
  unfold Machine.Config.record; split_ifs with h1 h2 <;> simp_all

lemma record_cl_iff (C : M.Config) (p : M.Q) (σ : M.T → Sym) :
    C.record = Machine.Record.cl p σ ↔
      M.isFinal C.state = false ∧ M.isGate C.state = false ∧
        C.state = p ∧ M.mask p C.scanned = σ := by
  unfold Machine.Config.record
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1, h2]
  · constructor
    · intro h; injection h with hp hσ; subst hp
      exact ⟨by simp [h1], by simp [h2], rfl, hσ⟩
    · rintro ⟨_, _, rfl, hσ⟩; exact congrArg (Machine.Record.cl C.state) hσ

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

lemma mem_support_gateImage (hM : GateSafe M) {D C : M.Config} (hgp : M.IsGateState D.state)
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
      by_contra hneC; exact hζ' (by simp [Ne.symm hneC])
    rw [hEq]
    refine ⟨rfl, rfl, fun t ht => ?_⟩
    refine writeBits_ne_tape D (M.gtapes D.state) ζ' t fun i hi => ?_
    have hq := hM.gate_qubit D.state hgp i
    rw [hi, ht] at hq; cases hq
  · have hEq : C = { state := M.gnext D.state
                     cont := D.cont
                     head := fun t => D.head t + (M.gmove D.state t).toInt } := by
      have hne := Finsupp.mem_support_iff.mp hC
      by_contra hneC; exact hne (by simp [Ne.symm hneC])
    rw [hEq]; exact ⟨rfl, rfl, fun _ _ => rfl⟩

lemma outTapeOK_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) {c : ℤ → Sym} (hc : OutTapeOK s₁ c) :
    OutTapeOK s₂ c :=
  ⟨hc.1, hc.2.1, fun j hj => hc.2.2 j (hj.imp id (fun h2 => lt_of_le_of_lt (Int.ofNat_le.mpr h) h2))⟩

end SmallHelpers

lemma valid_runSafe {M : Machine} (hM : M.Valid) : RunSafe M := by
  refine ⟨⟨hM.gate_inj, hM.gate_qubit⟩, hM.io_ne, hM.in_kind, hM.out_kind, ?_⟩
  intro x ρ
  suffices hinv : ∀ C ∈ (M.branch x ρ).support,
      C.cont M.inT = stringTape x ∧
      (∀ t, 0 ≤ C.head t ∧ C.head t ≤ ρ.length) ∧
      (∀ t j, C.cont t j ∈ M.alph t) ∧
      (∀ t j, C.cont t j = Sym.mark ↔ j = 0) ∧
      (∀ t j, t ≠ M.inT → (j < 0 ∨ (ρ.length : ℤ) < j) → C.cont t j = M.blankOf t) ∧
      (∀ c t, M.IsCompanion c t → C.head c = C.head t) by
    intro C hC
    rcases hinv C hC with ⟨hin, hhead, halph, hmark, hbl, _⟩
    refine ⟨hin, (hhead M.inT).1, (hhead M.inT).2, ?_, (hhead M.outT).1, (hhead M.outT).2⟩
    refine ⟨(hmark M.outT 0).mpr rfl, fun j hj => ?_, fun j hj => ?_⟩
    · have hmem := halph M.outT j
      rw [hM.out_alph] at hmem
      have hne : C.cont M.outT j ≠ Sym.mark := fun hm => hj ((hmark M.outT j).mp hm)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hm | h0 | h1 | hb
      · exact absurd hm hne
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr hb)
    · have hb := hbl M.outT j hM.io_ne.symm hj
      simpa [Machine.blankOf, hM.out_kind] using hb
  induction ρ using List.reverseRecOn with
  | nil =>
      intro C hC
      have hCeq : C = M.initConfig x := by
        have h := Finsupp.mem_support_iff.mp hC
        simp only [Machine.branch, List.foldl_nil, Finsupp.single_apply] at h
        by_contra hne; exact h (by simp [Ne.symm hne])
      subst hCeq
      have hblank_mem : ∀ t, M.blankOf t ∈ M.alph t := by
        intro t
        unfold Machine.blankOf
        split_ifs with hq
        · rw [hM.qubit_alph t hq]; simp
        · have hc : M.kind t = TapeKind.classical := by cases hk : M.kind t <;> simp_all
          exact hM.classical_blank t hc
      have hblank_ne_mark : ∀ t, M.blankOf t ≠ Sym.mark := by
        intro t; unfold Machine.blankOf; split_ifs <;> decide
      refine ⟨?_, fun _ => ⟨le_rfl, le_rfl⟩, fun t j => ?_, fun t j => ?_, fun t j ht hj => ?_,
        fun _ _ _ => rfl⟩
      · funext j
        simp only [Machine.initConfig, stringTape, Machine.blankOf, hM.in_kind, true_and,
          reduceCtorEq, ↓reduceIte]
      · simp only [Machine.initConfig]
        split_ifs with h0 h1
        · exact hM.mark_mem t
        · rw [h1.1, hM.in_alph]
          cases x.getD (j - 1).toNat false <;> simp [Sym.ofBit]
        · exact hblank_mem t
      · simp only [Machine.initConfig]
        split_ifs with h0 h1
        · simp [h0]
        · constructor
          · intro h; exfalso; cases hb : x.getD (j - 1).toNat false <;> rw [hb] at h <;> cases h
          · intro h; exact absurd h h0
        · exact ⟨fun h => absurd h (hblank_ne_mark t), fun h => absurd h h0⟩
      · simp only [Machine.initConfig]
        have hne0 : j ≠ 0 := by rcases hj with h1 | h2 <;> omega
        simp [hne0, ht]
  | append_singleton ρ r ih =>
      intro C hC
      rw [branch_append_singleton] at hC
      obtain ⟨D, hD, hCD⟩ := mem_support_step_exists (M.proj r (M.branch x ρ)) hC
      obtain ⟨hDv, hDr⟩ := mem_support_proj hD
      rcases ih D hDv with ⟨hin, hhead, halph, hmark, hbl, hcomp⟩
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      cases r with
      | fn p =>
          rcases (record_fn_iff D p).mp hDr with ⟨hf, _⟩
          simp only [Machine.Config.stepBasis, hf, ↓reduceIte, Finsupp.mem_support_iff,
            Finsupp.single_apply] at hCD
          have hEq : C = D := by by_contra hne; exact hCD (by simp [Ne.symm hne])
          subst hEq
          refine ⟨hin, fun t => ⟨(hhead t).1, by linarith [(hhead t).2]⟩, halph, hmark,
            fun t j ht hj => hbl t j ht (hj.imp id (fun h2 => by linarith)), hcomp⟩
      | gt p =>
          rcases (record_gt_iff D p).mp hDr with ⟨hf, hg, hs⟩
          have hgp : M.IsGateState D.state := ⟨hf, hg⟩
          simp only [Machine.Config.stepBasis, hf, hg, Bool.false_eq_true, ↓reduceIte] at hCD
          dsimp only [Machine.Config.gateImage] at hCD
          have hhead_step : ∀ t, 0 ≤ D.head t + (M.gmove D.state t).toInt ∧
              D.head t + (M.gmove D.state t).toInt ≤ (ρ.length : ℤ) + 1 := by
            intro t
            have hneL := hM.gate_moves D.state hgp t
            have hmv : 0 ≤ (M.gmove D.state t).toInt ∧ (M.gmove D.state t).toInt ≤ 1 := by
              cases hm : M.gmove D.state t
              · exact absurd hm hneL
              · simp [Move.toInt]
              · simp [Move.toInt]
            exact ⟨by linarith [(hhead t).1], by linarith [(hhead t).2]⟩
          have hcomp_step : ∀ c t, M.IsCompanion c t →
              D.head c + (M.gmove D.state c).toInt = D.head t + (M.gmove D.state t).toInt := by
            intro c t hct
            rw [hcomp c t hct, hct.2.2 D.state hgp]
          split_ifs at hCD with hb
          · have hne := Finsupp.mem_support_iff.mp hCD
            rw [Finsupp.finsetSum_apply] at hne
            obtain ⟨ζ', _, hζ'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            have hEq : C = { state := M.gnext D.state
                             cont := D.writeBits (M.gtapes D.state) ζ'
                             head := fun t => D.head t + (M.gmove D.state t).toInt } := by
              by_contra hneC; exact hζ' (by simp [Ne.symm hneC])
            rw [hEq]; dsimp only
            have htp_ne_cl : ∀ t, M.kind t = TapeKind.classical → ∀ i, M.gtapes D.state i ≠ t := by
              intro t ht i hi
              have hq := hM.gate_qubit D.state hgp i
              rw [hi, ht] at hq; cases hq
            have htp_ne_in : ∀ i, M.gtapes D.state i ≠ M.inT :=
              htp_ne_cl M.inT hM.in_kind
            refine ⟨?_, hhead_step, ?_, ?_, ?_, hcomp_step⟩
            · rw [writeBits_ne_tape D _ ζ' M.inT htp_ne_in, hin]
            · intro t j
              by_cases hex : ∃ i, M.gtapes D.state i = t ∧ j = D.head (M.gtapes D.state i)
              · rcases hex with ⟨i, rfl, rfl⟩
                rw [writeBits_at D _ (hM.gate_inj D.state hgp) ζ' i,
                    hM.qubit_alph _ (hM.gate_qubit D.state hgp i)]
                cases ζ' i <;> simp [Sym.ofBit]
              · push Not at hex
                rw [writeBits_ne_cell D _ ζ' t j hex]; exact halph t j
            · intro t j
              by_cases hex : ∃ i, M.gtapes D.state i = t ∧ j = D.head (M.gtapes D.state i)
              · rcases hex with ⟨i, rfl, rfl⟩
                rw [writeBits_at D _ (hM.gate_inj D.state hgp) ζ' i]
                have hne_mark : Sym.ofBit (ζ' i) ≠ Sym.mark := by
                  cases ζ' i <;> simp [Sym.ofBit]
                have hhead_ne0 : D.head (M.gtapes D.state i) ≠ 0 := by
                  intro h0
                  have hsc := hb i
                  have hmk : D.scanned (M.gtapes D.state i) = Sym.mark := by
                    change D.cont (M.gtapes D.state i) (D.head (M.gtapes D.state i)) = Sym.mark
                    rw [h0]; exact (hmark _ 0).mpr rfl
                  rw [hmk] at hsc; rcases hsc with h | h <;> simp at h
                simp [hne_mark, hhead_ne0]
              · push Not at hex
                rw [writeBits_ne_cell D _ ζ' t j hex]; exact hmark t j
            · intro t j ht hj
              have hne : ∀ i, M.gtapes D.state i = t → j ≠ D.head (M.gtapes D.state i) := by
                intro i hi
                have hbnd := hhead (M.gtapes D.state i)
                rcases hj with hlt | hgt <;> omega
              rw [writeBits_ne_cell D _ ζ' t j hne]
              exact hbl t j ht (hj.imp id (fun h2 => by omega))
          · have hEq : C = { state := M.gnext D.state
                             cont := D.cont
                             head := fun t => D.head t + (M.gmove D.state t).toInt } := by
              have hne := Finsupp.mem_support_iff.mp hCD
              by_contra hneC; exact hne (by simp [Ne.symm hneC])
            rw [hEq]
            exact ⟨hin, hhead_step, halph, hmark,
              fun t j ht hj => hbl t j ht (hj.imp id (fun h2 => by omega)), hcomp_step⟩
      | cl p σ =>
          rcases (record_cl_iff D p σ).mp hDr with ⟨hf, hg, hs, hm⟩
          have hcl : M.IsClassical D.state := ⟨hf, hg⟩
          have hleg : M.Legal D.state D.scanned := fun t _ => halph t (D.head t)
          simp only [Machine.Config.stepBasis, hf, hg, Bool.false_eq_true, ↓reduceIte,
            Finsupp.mem_support_iff, Finsupp.single_apply] at hCD
          have hEq : C = D.classicalNext := by by_contra hne; exact hCD (by simp [Ne.symm hne])
          subst hEq
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · funext j
            dsimp only [Machine.Config.classicalNext]
            split_ifs with hact
            · by_cases hj : j = D.head M.inT
              · subst hj
                rw [Function.update_self, hM.input_writeback D.state hcl D.scanned hleg hact]
                exact congr_fun hin (D.head M.inT)
              · rw [Function.update_of_ne hj]; exact congr_fun hin j
            · exact congr_fun hin j
          · intro t
            dsimp only [Machine.Config.classicalNext]
            cases hmv : (M.δ D.state (M.mask D.state D.scanned)).2.2 t
            · have hpos : 0 < D.head t := by
                cases hk : M.kind t
                · have hlc := hM.left_classical D.state hcl D.scanned hleg t hk hmv
                  have hne0 : D.head t ≠ 0 := by
                    intro h0
                    apply hlc.2
                    change D.cont t (D.head t) = Sym.mark
                    rw [h0]; exact (hmark t 0).mpr rfl
                  have := (hhead t).1; omega
                · obtain ⟨c, hct, _, hne⟩ := hM.left_qubit D.state hcl D.scanned hleg t hk hmv
                  have hne0 : D.head c ≠ 0 := by
                    intro h0
                    apply hne
                    change D.cont c (D.head c) = Sym.mark
                    rw [h0]; exact (hmark c 0).mpr rfl
                  rw [← hcomp c t hct]
                  have := (hhead c).1; omega
              simp only [Move.toInt]
              exact ⟨by omega, by linarith [(hhead t).2]⟩
            · simp only [Move.toInt]; exact ⟨by linarith [(hhead t).1], by linarith [(hhead t).2]⟩
            · simp only [Move.toInt]; exact ⟨by linarith [(hhead t).1], by linarith [(hhead t).2]⟩
          · intro t j
            dsimp only [Machine.Config.classicalNext]
            split_ifs with hact
            · by_cases hj : j = D.head t
              · subst hj
                rw [Function.update_self]
                exact hM.write_alph D.state hcl D.scanned hleg t hact
              · rw [Function.update_of_ne hj]; exact halph t j
            · exact halph t j
          · intro t j
            dsimp only [Machine.Config.classicalNext]
            split_ifs with hact
            · by_cases hj : j = D.head t
              · subst hj
                rw [Function.update_self, hM.write_mark D.state hcl D.scanned hleg t hact]
                exact hmark t (D.head t)
              · rw [Function.update_of_ne hj]; exact hmark t j
            · exact hmark t j
          · intro t j ht hj
            dsimp only [Machine.Config.classicalNext]
            have hne : j ≠ D.head t := by
              have hbnd := hhead t
              rcases hj with hlt | hgt <;> omega
            split_ifs with hact
            · rw [Function.update_of_ne hne]
              exact hbl t j ht (hj.imp id (fun h2 => by omega))
            · exact hbl t j ht (hj.imp id (fun h2 => by omega))
          · intro c t hct
            dsimp only [Machine.Config.classicalNext]
            rw [hcomp c t hct, hct.2.1 D.state hcl D.scanned hleg]

lemma litMachine_valid (d : List Bool) : (litMachine d).Valid where
  mark_mem := fun _ => by simp [litMachine, ioAlph]
  qubit_alph := fun _ h => by simp [litMachine] at h
  classical_blank := fun _ _ => by simp [litMachine, ioAlph]
  io_ne := by simp [litMachine]
  in_kind := rfl
  out_kind := rfl
  in_alph := rfl
  out_alph := rfl
  companion_ok := fun _ h => by simp [litMachine] at h
  write_alph := fun p hp σ hleg t ht => by
    cases p with
    | none => simp [Machine.IsClassical, litMachine] at hp
    | some i =>
        have ht1 : t = (litMachine d).outT := Finset.mem_singleton.mp ht
        subst ht1
        have hst : σ (litMachine d).outT ∈ ioAlph := hleg (litMachine d).outT ht
        change (if i.val = 0 then (litMachine d).mask (some i) σ true
          else if (litMachine d).mask (some i) σ true = Sym.mark then Sym.mark
          else Sym.ofBit (d.getD (i.val - 1) false)) ∈ ioAlph
        have hm : (litMachine d).mask (some i) σ true = σ (litMachine d).outT := by
          change (if (true : Bool) ∈ ({true} : Finset Bool) then σ (litMachine d).outT else Sym.blank) = _
          simp
        rw [hm]
        split_ifs
        · exact hst
        · simp [ioAlph]
        · cases d.getD (i.val - 1) false <;> simp [Sym.ofBit, ioAlph]
  write_mark := fun p hp σ _ t ht => by
    cases p with
    | none => simp [Machine.IsClassical, litMachine] at hp
    | some i =>
        have ht1 : t = (litMachine d).outT := Finset.mem_singleton.mp ht
        subst ht1
        have hm : (litMachine d).mask (some i) σ true = σ (litMachine d).outT := by
          change (if (true : Bool) ∈ ({true} : Finset Bool) then σ (litMachine d).outT else Sym.blank) = _
          simp
        change ((if i.val = 0 then (litMachine d).mask (some i) σ true
          else if (litMachine d).mask (some i) σ true = Sym.mark then Sym.mark
          else Sym.ofBit (d.getD (i.val - 1) false)) = Sym.mark ↔ σ (litMachine d).outT = Sym.mark)
        rw [hm]
        split_ifs with h0 hmk
        · rfl
        · simp [hmk]
        · constructor
          · intro h; exfalso; cases h' : d.getD (i.val - 1) false <;> rw [h'] at h <;> cases h
          · intro h; exact absurd h hmk
  input_writeback := fun p _ _ _ ht => by
    change false ∈ ({true} : Finset Bool) at ht
    simp at ht
  left_classical := fun p hp _ _ t _ hmv => by
    cases p with
    | none => simp [Machine.IsClassical, litMachine] at hp
    | some i => simp only [litMachine] at hmv; split_ifs at hmv
  left_qubit := fun _ _ _ _ _ h => by simp [litMachine] at h
  gate_inj := fun _ h => by simp [Machine.IsGateState, litMachine] at h
  gate_qubit := fun _ h => by simp [Machine.IsGateState, litMachine] at h
  gate_moves := fun _ h => by simp [Machine.IsGateState, litMachine] at h

lemma haltMachine_valid : haltMachine.Valid where
  mark_mem := fun _ => by simp [haltMachine, ioAlph]
  qubit_alph := fun _ h => by simp [haltMachine] at h
  classical_blank := fun _ _ => by simp [haltMachine, ioAlph]
  io_ne := by decide
  in_kind := rfl
  out_kind := rfl
  in_alph := rfl
  out_alph := rfl
  companion_ok := fun _ h => by simp [haltMachine] at h
  write_alph := fun _ h => by simp [Machine.IsClassical, haltMachine] at h
  write_mark := fun _ h => by simp [Machine.IsClassical, haltMachine] at h
  input_writeback := fun _ h => by simp [Machine.IsClassical, haltMachine] at h
  left_classical := fun _ h => by simp [Machine.IsClassical, haltMachine] at h
  left_qubit := fun _ h => by simp [Machine.IsClassical, haltMachine] at h
  gate_inj := fun _ h => by simp [Machine.IsGateState, haltMachine] at h
  gate_qubit := fun _ h => by simp [Machine.IsGateState, haltMachine] at h
  gate_moves := fun _ h => by simp [Machine.IsGateState, haltMachine] at h

private def AmpIOInv (M : Machine) (r : ℕ+) (x : List Bool) (len : ℕ)
    (C : (ampCore M r).Config) : Prop :=
  C.cont (ampCore M r).inT = stringTape x ∧
  0 ≤ C.head (ampCore M r).inT ∧ C.head (ampCore M r).inT ≤ len ∧
  (C.state = Sum.inl 0 → C.head (ampCore M r).inT = 0) ∧
  (C.state = Sum.inl 1 → 1 ≤ C.head (ampCore M r).inT) ∧
  OutTapeOK len (C.cont (ampCore M r).outT) ∧
  0 ≤ C.head (ampCore M r).outT ∧ C.head (ampCore M r).outT ≤ len ∧
  ((∀ i, C.state ≠ ampCopy i true) ∧ C.state ≠ ampFin → C.head (ampCore M r).outT = 0) ∧
  (∀ i, C.state = ampCopy i true → 1 ≤ C.head (ampCore M r).outT)

private lemma ampCore_in_mem_load (M : Machine) (r : ℕ+) (k : Fin 3) :
    (ampCore M r).inT ∈ (ampCore M r).act (Sum.inl k) :=
  Finset.mem_insert_self _ _

private lemma ampCore_out_notMem_load (M : Machine) (r : ℕ+) (k : Fin 3) :
    (ampCore M r).outT ∉ (ampCore M r).act (Sum.inl k) := by
  intro h
  rcases Finset.mem_insert.mp h with h1 | h2
  · cases h1
  · rcases Finset.mem_image.mp h2 with ⟨_, _, h3⟩; cases h3

private lemma ampCore_in_notMem_run (M : Machine) (r : ℕ+) (i : Fin r) (cs : Fin r → M.Q)
    (H : Finset (Fin r)) :
    (ampCore M r).inT ∉ (ampCore M r).act (ampRun i cs H) := by
  intro h; change (ampIn M r) ∈ (if M.isFinal (cs i) then ∅ else (M.act (cs i)).image (ampCp M r i)) at h
  split_ifs at h
  · exact Finset.notMem_empty _ h
  · rcases Finset.mem_image.mp h with ⟨_, _, h3⟩; cases h3

private lemma ampCore_out_notMem_run (M : Machine) (r : ℕ+) (i : Fin r) (cs : Fin r → M.Q)
    (H : Finset (Fin r)) :
    (ampCore M r).outT ∉ (ampCore M r).act (ampRun i cs H) := by
  intro h; change (ampOut M r) ∈ (if M.isFinal (cs i) then ∅ else (M.act (cs i)).image (ampCp M r i)) at h
  split_ifs at h
  · exact Finset.notMem_empty _ h
  · rcases Finset.mem_image.mp h with ⟨_, _, h3⟩; cases h3

private lemma ampCore_in_notMem_cmp (M : Machine) (r : ℕ+) (i j : Fin r) (cs : Fin r → M.Q)
    (H : Finset (Fin r)) (cnt : Fin (r + 1)) (agree : Bool) (ph : Fin 3) :
    (ampCore M r).inT ∉ (ampCore M r).act (Sum.inr (Sum.inr (Sum.inl (i, cs, H, j, cnt, agree, ph)))) := by
  intro h
  rcases Finset.mem_insert.mp h with h1 | h2
  · cases h1
  · cases Finset.mem_singleton.mp h2

private lemma ampCore_out_notMem_cmp (M : Machine) (r : ℕ+) (i j : Fin r) (cs : Fin r → M.Q)
    (H : Finset (Fin r)) (cnt : Fin (r + 1)) (agree : Bool) (ph : Fin 3) :
    (ampCore M r).outT ∉ (ampCore M r).act (Sum.inr (Sum.inr (Sum.inl (i, cs, H, j, cnt, agree, ph)))) := by
  intro h
  rcases Finset.mem_insert.mp h with h1 | h2
  · cases h1
  · cases Finset.mem_singleton.mp h2

private lemma ampCore_in_notMem_copy (M : Machine) (r : ℕ+) (i : Fin r) (scan : Bool) :
    (ampCore M r).inT ∉ (ampCore M r).act (ampCopy i scan) := by
  intro h
  rcases Finset.mem_insert.mp h with h1 | h2
  · cases h1
  · cases Finset.mem_singleton.mp h2

private lemma ampCore_out_mem_copy (M : Machine) (r : ℕ+) (i : Fin r) (scan : Bool) :
    (ampCore M r).outT ∈ (ampCore M r).act (ampCopy i scan) :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

private lemma ampCore_step_load (M : Machine) (r : ℕ+) (x : List Bool) (len : ℕ)
    (D : (ampCore M r).Config) (k : Fin 3) (hDs : D.state = Sum.inl k)
    (hinv : AmpIOInv M r x len D) :
    AmpIOInv M r x (len + 1) D.classicalNext := by
  rcases hinv with ⟨hin, hi0, hi1, hs0, hs1, hout, ho0, ho1, hcopy0, _⟩
  have hDout0 : D.head (ampCore M r).outT = 0 := by
    apply hcopy0
    refine ⟨fun i h => ?_, fun h => ?_⟩
    · rw [hDs] at h; cases h
    · rw [hDs] at h; cases h
  have hact_in : (ampCore M r).inT ∈ (ampCore M r).act D.state := hDs ▸ ampCore_in_mem_load M r k
  have hout_not_act : (ampCore M r).outT ∉ (ampCore M r).act D.state := hDs ▸ ampCore_out_notMem_load M r k
  have hmask_in : (ampCore M r).mask D.state D.scanned (ampCore M r).inT = D.scanned (ampCore M r).inT := by
    unfold Machine.mask; exact if_pos hact_in
  have hCout : D.classicalNext.cont (ampCore M r).outT = D.cont (ampCore M r).outT := by
    dsimp only [Machine.Config.classicalNext]; exact if_neg hout_not_act
  have hne_out : ¬(ampOut M r = ampIn M r ∨ ∃ i, ampOut M r = ampCp M r i M.inT) := by
    rintro (h | ⟨_, h⟩) <;> cases h
  have heq_in : (ampIn M r = ampIn M r ∨ ∃ i, ampIn M r = ampCp M r i M.inT) := Or.inl rfl
  let σ : (ampCore M r).T → Sym := (ampCore M r).mask D.state D.scanned
  have hCin_of_wb : (((ampCore M r).δ D.state σ).2.1 (ampCore M r).inT = σ (ampCore M r).inT) →
      D.classicalNext.cont (ampCore M r).inT = stringTape x := by
    intro hwb
    funext z
    dsimp only [Machine.Config.classicalNext]
    rw [if_pos hact_in]
    by_cases hz : z = D.head (ampCore M r).inT
    · subst hz; rw [Function.update_self]; exact hwb.trans (hmask_in.trans (congr_fun hin _))
    · rw [Function.update_of_ne hz]; exact congr_fun hin z
  fin_cases k
  · have hδ : (ampCore M r).δ D.state σ =
        (Sum.inl 1, σ,
          ampMoves M r fun t => if t = ampIn M r ∨ ∃ i, t = ampCp M r i M.inT then Move.R else Move.N) := by
      rw [hDs]; rfl
    have hCin : D.classicalNext.cont (ampCore M r).inT = stringTape x := hCin_of_wb (by rw [hδ])
    have hmv_in : ((ampCore M r).δ D.state σ).2.2 (ampCore M r).inT = Move.R := by
      rw [hδ]; change (if ampIn M r = ampIn M r ∨ ∃ i, ampIn M r = ampCp M r i M.inT then Move.R else Move.N) = Move.R
      exact if_pos heq_in
    have hmv_out : ((ampCore M r).δ D.state σ).2.2 (ampCore M r).outT = Move.N := by
      rw [hδ]; change (if ampOut M r = ampIn M r ∨ ∃ i, ampOut M r = ampCp M r i M.inT then Move.R else Move.N) = Move.N
      exact if_neg hne_out
    have hHin : D.classicalNext.head (ampCore M r).inT = D.head (ampCore M r).inT + 1 := by
      dsimp only [Machine.Config.classicalNext]; rw [hmv_in]; rfl
    have hHout : D.classicalNext.head (ampCore M r).outT = 0 := by
      dsimp only [Machine.Config.classicalNext]; rw [hmv_out, hDout0]; rfl
    have hSt : D.classicalNext.state = Sum.inl 1 := by
      dsimp only [Machine.Config.classicalNext]; rw [hδ]
    refine ⟨hCin, by omega, by omega, ?_, ?_,
      by rw [hCout]; exact outTapeOK_mono (Nat.le_succ _) hout,
      by omega, by omega, fun _ => hHout, ?_⟩
    · intro h; rw [hSt] at h; cases h
    · intro _; omega
    · intro i h; rw [hSt] at h; cases h
  · have hge1 : 1 ≤ D.head (ampCore M r).inT := hs1 hDs
    by_cases hbit : Sym.isBit (σ (ampCore M r).inT) = true
    · have hδ : (ampCore M r).δ D.state σ =
          (Sum.inl 1,
            fun t => if t = ampIn M r then σ t else σ (ampIn M r),
            ampMoves M r fun t => if t = ampIn M r ∨ ∃ i, t = ampCp M r i M.inT then Move.R else Move.N) := by
        rw [hDs]; change ampRoutineδ M r (Sum.inl 1) σ = _; simp only [ampRoutineδ, ampCore] at hbit ⊢
        simp [hbit]
      have hCin : D.classicalNext.cont (ampCore M r).inT = stringTape x := hCin_of_wb (by rw [hδ]; simp [ampCore])
      have hmv_in : ((ampCore M r).δ D.state σ).2.2 (ampCore M r).inT = Move.R := by
        rw [hδ]; change (if ampIn M r = ampIn M r ∨ ∃ i, ampIn M r = ampCp M r i M.inT then Move.R else Move.N) = Move.R
        exact if_pos heq_in
      have hmv_out : ((ampCore M r).δ D.state σ).2.2 (ampCore M r).outT = Move.N := by
        rw [hδ]; change (if ampOut M r = ampIn M r ∨ ∃ i, ampOut M r = ampCp M r i M.inT then Move.R else Move.N) = Move.N
        exact if_neg hne_out
      have hHin : D.classicalNext.head (ampCore M r).inT = D.head (ampCore M r).inT + 1 := by
        dsimp only [Machine.Config.classicalNext]; rw [hmv_in]; rfl
      have hHout : D.classicalNext.head (ampCore M r).outT = 0 := by
        dsimp only [Machine.Config.classicalNext]; rw [hmv_out, hDout0]; rfl
      have hSt : D.classicalNext.state = Sum.inl 1 := by
        dsimp only [Machine.Config.classicalNext]; rw [hδ]
      refine ⟨hCin, by omega, by omega, ?_, ?_,
        by rw [hCout]; exact outTapeOK_mono (Nat.le_succ _) hout,
        by omega, by omega, fun _ => hHout, ?_⟩
      · intro h; rw [hSt] at h; cases h
      · intro _; omega
      · intro i h; rw [hSt] at h; cases h
    · have hbitF : Sym.isBit (σ (ampCore M r).inT) = false := by
        cases h : Sym.isBit (σ (ampCore M r).inT) <;> simp_all
      have hδ : (ampCore M r).δ D.state σ =
          (Sum.inl 2, σ,
            ampMoves M r fun t => if t = ampIn M r ∨ ∃ i, t = ampCp M r i M.inT then Move.L else Move.N) := by
        rw [hDs]; change ampRoutineδ M r (Sum.inl 1) σ = _; simp only [ampRoutineδ, ampCore] at hbitF ⊢
        simp [hbitF]
      have hCin : D.classicalNext.cont (ampCore M r).inT = stringTape x := hCin_of_wb (by rw [hδ])
      have hmv_in : ((ampCore M r).δ D.state σ).2.2 (ampCore M r).inT = Move.L := by
        rw [hδ]; change (if ampIn M r = ampIn M r ∨ ∃ i, ampIn M r = ampCp M r i M.inT then Move.L else Move.N) = Move.L
        exact if_pos heq_in
      have hmv_out : ((ampCore M r).δ D.state σ).2.2 (ampCore M r).outT = Move.N := by
        rw [hδ]; change (if ampOut M r = ampIn M r ∨ ∃ i, ampOut M r = ampCp M r i M.inT then Move.L else Move.N) = Move.N
        exact if_neg hne_out
      have hHin : D.classicalNext.head (ampCore M r).inT = D.head (ampCore M r).inT - 1 := by
        dsimp only [Machine.Config.classicalNext]; rw [hmv_in]; simp [Move.toInt, sub_eq_add_neg]
      have hHout : D.classicalNext.head (ampCore M r).outT = 0 := by
        dsimp only [Machine.Config.classicalNext]; rw [hmv_out, hDout0]; rfl
      have hSt : D.classicalNext.state = Sum.inl 2 := by
        dsimp only [Machine.Config.classicalNext]; rw [hδ]
      refine ⟨hCin, by omega, by omega, ?_, ?_,
        by rw [hCout]; exact outTapeOK_mono (Nat.le_succ _) hout,
        by omega, by omega, fun _ => hHout, ?_⟩
      · intro h; rw [hSt] at h; cases h
      · intro h; rw [hSt] at h; cases h
      · intro i h; rw [hSt] at h; cases h
  · by_cases hmk : σ (ampCore M r).inT = Sym.mark
    · have hδ : (ampCore M r).δ D.state σ =
          (ampRun ⟨0, r.pos⟩ (fun _ => M.init) ∅, σ, fun _ => Move.N) := by
        rw [hDs]; change ampRoutineδ M r (Sum.inl 2) σ = _; simp only [ampRoutineδ, ampCore] at hmk ⊢
        simp [hmk]
      have hCin : D.classicalNext.cont (ampCore M r).inT = stringTape x := hCin_of_wb (by rw [hδ])
      have hHin : D.classicalNext.head (ampCore M r).inT = D.head (ampCore M r).inT := by
        dsimp only [Machine.Config.classicalNext]; rw [hδ]; simp [Move.toInt]
      have hHout : D.classicalNext.head (ampCore M r).outT = 0 := by
        dsimp only [Machine.Config.classicalNext]; rw [hδ]; simp [Move.toInt, hDout0]
      have hSt : D.classicalNext.state = ampRun ⟨0, r.pos⟩ (fun _ => M.init) ∅ := by
        dsimp only [Machine.Config.classicalNext]; rw [hδ]
      refine ⟨hCin, by omega, by omega, ?_, ?_,
        by rw [hCout]; exact outTapeOK_mono (Nat.le_succ _) hout,
        by omega, by omega, fun _ => hHout, ?_⟩
      · intro h; rw [hSt] at h; cases h
      · intro h; rw [hSt] at h; cases h
      · intro i h; rw [hSt] at h; exact absurd h (by intro h'; cases h')
    · have hδ : (ampCore M r).δ D.state σ =
          (Sum.inl 2, σ,
            ampMoves M r fun t => if t = ampIn M r ∨ ∃ i, t = ampCp M r i M.inT then Move.L else Move.N) := by
        rw [hDs]; change ampRoutineδ M r (Sum.inl 2) σ = _; simp only [ampRoutineδ, ampCore] at hmk ⊢
        simp [hmk]
      have hne0 : D.head (ampCore M r).inT ≠ 0 := by
        intro hz0; apply hmk
        change (ampCore M r).mask D.state D.scanned (ampCore M r).inT = Sym.mark
        rw [hmask_in]
        change D.cont (ampCore M r).inT (D.head (ampCore M r).inT) = Sym.mark
        rw [hz0, hin]; simp [stringTape]
      have hCin : D.classicalNext.cont (ampCore M r).inT = stringTape x := hCin_of_wb (by rw [hδ])
      have hmv_in : ((ampCore M r).δ D.state σ).2.2 (ampCore M r).inT = Move.L := by
        rw [hδ]; change (if ampIn M r = ampIn M r ∨ ∃ i, ampIn M r = ampCp M r i M.inT then Move.L else Move.N) = Move.L
        exact if_pos heq_in
      have hmv_out : ((ampCore M r).δ D.state σ).2.2 (ampCore M r).outT = Move.N := by
        rw [hδ]; change (if ampOut M r = ampIn M r ∨ ∃ i, ampOut M r = ampCp M r i M.inT then Move.L else Move.N) = Move.N
        exact if_neg hne_out
      have hHin : D.classicalNext.head (ampCore M r).inT = D.head (ampCore M r).inT - 1 := by
        dsimp only [Machine.Config.classicalNext]; rw [hmv_in]; simp [Move.toInt, sub_eq_add_neg]
      have hHout : D.classicalNext.head (ampCore M r).outT = 0 := by
        dsimp only [Machine.Config.classicalNext]; rw [hmv_out, hDout0]; rfl
      have hSt : D.classicalNext.state = Sum.inl 2 := by
        dsimp only [Machine.Config.classicalNext]; rw [hδ]
      refine ⟨hCin, by omega, by omega, ?_, ?_,
        by rw [hCout]; exact outTapeOK_mono (Nat.le_succ _) hout,
        by omega, by omega, fun _ => hHout, ?_⟩
      · intro h; rw [hSt] at h; cases h
      · intro h; rw [hSt] at h; cases h
      · intro i h; rw [hSt] at h; cases h

private lemma ampDecide_ne_load (M : Machine) (r : ℕ+) (i : Fin r) (cs : Fin r → M.Q)
    (H : Finset (Fin r)) (cnt : ℕ) (k : Fin 3) : ampDecide i cs H cnt ≠ Sum.inl k := by
  unfold ampDecide; split_ifs <;> intro h <;> cases h

private lemma ampDecide_ne_copyT (M : Machine) (r : ℕ+) (i m : Fin r) (cs : Fin r → M.Q)
    (H : Finset (Fin r)) (cnt : ℕ) : ampDecide i cs H cnt ≠ ampCopy m true := by
  unfold ampDecide; split_ifs <;> simp [ampCopy, ampFin, ampRun]

private lemma ampNextCmp_ne_load (M : Machine) (r : ℕ+) (i : Fin r) (cs : Fin r → M.Q)
    (H : Finset (Fin r)) (lo : Option (Fin r)) (cnt : ℕ) (k : Fin 3) :
    ampNextCmp i cs H lo cnt ≠ Sum.inl k := by
  dsimp only [ampNextCmp]; split_ifs
  · intro h; cases h
  · exact ampDecide_ne_load M r i cs H cnt k

private lemma ampNextCmp_ne_copyT (M : Machine) (r : ℕ+) (i m : Fin r) (cs : Fin r → M.Q)
    (H : Finset (Fin r)) (lo : Option (Fin r)) (cnt : ℕ) :
    ampNextCmp i cs H lo cnt ≠ ampCopy m true := by
  dsimp only [ampNextCmp]; split_ifs
  · simp [ampCmp, ampCopy]
  · exact ampDecide_ne_copyT M r i m cs H cnt

private lemma ampAfter_ne_load (M : Machine) (r : ℕ+) (i : Fin r) (cs : Fin r → M.Q)
    (H : Finset (Fin r)) (q' : M.Q) (k : Fin 3) : ampAfter i cs H q' ≠ Sum.inl k := by
  unfold ampAfter; split_ifs
  · intro h; cases h
  · exact ampNextCmp_ne_load M r i _ (insert i H) none 1 k

private lemma ampAfter_ne_copyT (M : Machine) (r : ℕ+) (i m : Fin r) (cs : Fin r → M.Q)
    (H : Finset (Fin r)) (q' : M.Q) : ampAfter i cs H q' ≠ ampCopy m true := by
  unfold ampAfter; split_ifs
  · intro h; unfold ampRun ampCopy at h; rcases h with ⟨⟩
  · exact ampNextCmp_ne_copyT M r i m _ (insert i H) none 1

private lemma ampCore_step_run (M : Machine) (r : ℕ+) (x : List Bool) (len : ℕ)
    (D : (ampCore M r).Config) (i : Fin r) (cs : Fin r → M.Q) (H : Finset (Fin r))
    (hDs : D.state = ampRun i cs H) (hinv : AmpIOInv M r x len D) :
    AmpIOInv M r x (len + 1) D.classicalNext := by
  rcases hinv with ⟨hin, hi0, hi1, _, _, hout, ho0, ho1, hcopy0, _⟩
  have hDout0 : D.head (ampCore M r).outT = 0 := by
    apply hcopy0
    refine ⟨fun m h => ?_, fun h => ?_⟩
    · rw [hDs] at h; unfold ampRun ampCopy at h; rcases h with ⟨⟩
    · rw [hDs] at h; unfold ampRun ampFin at h; rcases h with ⟨⟩
  have hin_not_act : (ampCore M r).inT ∉ (ampCore M r).act D.state := hDs ▸ ampCore_in_notMem_run M r i cs H
  have hout_not_act : (ampCore M r).outT ∉ (ampCore M r).act D.state := hDs ▸ ampCore_out_notMem_run M r i cs H
  have hCin : D.classicalNext.cont (ampCore M r).inT = stringTape x := by
    dsimp only [Machine.Config.classicalNext]; rw [if_neg hin_not_act, hin]
  have hCout : D.classicalNext.cont (ampCore M r).outT = D.cont (ampCore M r).outT := by
    dsimp only [Machine.Config.classicalNext]; exact if_neg hout_not_act
  have hmv_in : ((ampCore M r).δ D.state ((ampCore M r).mask D.state D.scanned)).2.2 (ampCore M r).inT = Move.N := by
    rw [hDs]; dsimp only [ampCore, ampRun]; split_ifs <;> rfl
  have hmv_out : ((ampCore M r).δ D.state ((ampCore M r).mask D.state D.scanned)).2.2 (ampCore M r).outT = Move.N := by
    rw [hDs]; dsimp only [ampCore, ampRun]; split_ifs <;> rfl
  have hHin : D.classicalNext.head (ampCore M r).inT = D.head (ampCore M r).inT := by
    dsimp only [Machine.Config.classicalNext]; rw [hmv_in]; simp [Move.toInt]
  have hHout : D.classicalNext.head (ampCore M r).outT = 0 := by
    dsimp only [Machine.Config.classicalNext]; rw [hmv_out, hDout0]; rfl
  have hnot_load : ∀ k : Fin 3, D.classicalNext.state ≠ Sum.inl k := by
    intro k; dsimp only [Machine.Config.classicalNext]; rw [hDs]
    dsimp only [ampCore, ampRun]; split_ifs
    · intro h; cases h
    · exact ampAfter_ne_load M r i cs H _ k
  have hnot_copyT : ∀ m, D.classicalNext.state ≠ ampCopy m true := by
    intro m; dsimp only [Machine.Config.classicalNext]; rw [hDs]
    dsimp only [ampCore, ampRun]; split_ifs
    · intro h; unfold ampFin ampCopy at h; rcases h with ⟨⟩
    · exact ampAfter_ne_copyT M r i m cs H _
  exact ⟨hCin, by omega, by omega, fun h => absurd h (hnot_load 0), fun h => absurd h (hnot_load 1),
    by rw [hCout]; exact outTapeOK_mono (Nat.le_succ _) hout,
    by omega, by omega, fun _ => hHout, fun m hm => absurd hm (hnot_copyT m)⟩

private lemma ampRoutineδ_cmp_state (M : Machine) (r : ℕ+) (i j : Fin r) (cs : Fin r → M.Q)
    (H : Finset (Fin r)) (cnt : Fin (r + 1)) (agree : Bool) (ph : Fin 3) (σ : AmpT M r → Sym) :
    (∀ k, (ampRoutineδ M r (Sum.inr (Sum.inr (Sum.inl (i, cs, H, j, cnt, agree, ph)))) σ).1 ≠ Sum.inl k) ∧
    (∀ m, (ampRoutineδ M r (Sum.inr (Sum.inr (Sum.inl (i, cs, H, j, cnt, agree, ph)))) σ).1 ≠ ampCopy m true) := by
  dsimp only [ampRoutineδ]
  by_cases h0 : ph = 0
  · rw [if_pos h0]
    by_cases hmk : σ (ampCp M r i M.outT) = Sym.mark ∧ σ (ampCp M r j M.outT) = Sym.mark
    · rw [if_pos hmk]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · rw [if_neg hmk]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  · rw [if_neg h0]
    by_cases h1 : ph = 1
    · rw [if_pos h1]
      by_cases hb : (σ (ampCp M r i M.outT)).isBit = true ∧ (σ (ampCp M r j M.outT)).isBit = true
      · rw [if_pos hb]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
      · rw [if_neg hb]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · rw [if_neg h1]
      by_cases hmk : σ (ampCp M r i M.outT) = Sym.mark ∧ σ (ampCp M r j M.outT) = Sym.mark
      · rw [if_pos hmk]
        exact ⟨fun k => ampNextCmp_ne_load M r i cs H (some j) cnt k,
               fun m => ampNextCmp_ne_copyT M r i m cs H (some j) cnt⟩
      · rw [if_neg hmk]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

private lemma ampCore_step_cmp (M : Machine) (r : ℕ+) (x : List Bool) (len : ℕ)
    (D : (ampCore M r).Config) (i j : Fin r) (cs : Fin r → M.Q) (H : Finset (Fin r))
    (cnt : Fin (r + 1)) (agree : Bool) (ph : Fin 3)
    (hDs : D.state = Sum.inr (Sum.inr (Sum.inl (i, cs, H, j, cnt, agree, ph))))
    (hinv : AmpIOInv M r x len D) :
    AmpIOInv M r x (len + 1) D.classicalNext := by
  rcases hinv with ⟨hin, hi0, hi1, _, _, hout, ho0, ho1, hcopy0, _⟩
  have hDout0 : D.head (ampCore M r).outT = 0 := by
    apply hcopy0
    refine ⟨fun m h => ?_, fun h => ?_⟩
    · rw [hDs] at h; unfold ampCopy at h; rcases h with ⟨⟩
    · rw [hDs] at h; unfold ampFin at h; rcases h with ⟨⟩
  have hin_not_act : (ampCore M r).inT ∉ (ampCore M r).act D.state :=
    hDs ▸ ampCore_in_notMem_cmp M r i j cs H cnt agree ph
  have hout_not_act : (ampCore M r).outT ∉ (ampCore M r).act D.state :=
    hDs ▸ ampCore_out_notMem_cmp M r i j cs H cnt agree ph
  have hCin : D.classicalNext.cont (ampCore M r).inT = stringTape x := by
    dsimp only [Machine.Config.classicalNext]; rw [if_neg hin_not_act, hin]
  have hCout : D.classicalNext.cont (ampCore M r).outT = D.cont (ampCore M r).outT := by
    dsimp only [Machine.Config.classicalNext]; exact if_neg hout_not_act
  let σ : (ampCore M r).T → Sym := (ampCore M r).mask D.state D.scanned
  have hmv_in : ((ampCore M r).δ D.state σ).2.2 (ampCore M r).inT = Move.N := by
    rw [hDs]; change (ampRoutineδ M r _ σ).2.2 (ampIn M r) = Move.N
    fin_cases ph <;> dsimp only [ampRoutineδ] <;>
      split_ifs <;> simp [ampMoves, ampIn, ampCp]
  have hmv_out : ((ampCore M r).δ D.state σ).2.2 (ampCore M r).outT = Move.N := by
    rw [hDs]; change (ampRoutineδ M r _ σ).2.2 (ampOut M r) = Move.N
    fin_cases ph <;> dsimp only [ampRoutineδ] <;>
      split_ifs <;> simp [ampMoves, ampOut, ampCp]
  have hHin : D.classicalNext.head (ampCore M r).inT = D.head (ampCore M r).inT := by
    dsimp only [Machine.Config.classicalNext]; rw [hmv_in]; simp [Move.toInt]
  have hHout : D.classicalNext.head (ampCore M r).outT = 0 := by
    dsimp only [Machine.Config.classicalNext]; rw [hmv_out, hDout0]; rfl
  have hst := ampRoutineδ_cmp_state M r i j cs H cnt agree ph σ
  have hnot_load : ∀ k : Fin 3, D.classicalNext.state ≠ Sum.inl k := by
    intro k; change ((ampCore M r).δ D.state σ).1 ≠ Sum.inl k; rw [hDs]; exact hst.1 k
  have hnot_copyT : ∀ m, D.classicalNext.state ≠ ampCopy m true := by
    intro m; change ((ampCore M r).δ D.state σ).1 ≠ ampCopy m true; rw [hDs]; exact hst.2 m
  exact ⟨hCin, by omega, by omega, fun h => absurd h (hnot_load 0), fun h => absurd h (hnot_load 1),
    by rw [hCout]; exact outTapeOK_mono (Nat.le_succ _) hout,
    by omega, by omega, fun _ => hHout, fun m hm => absurd hm (hnot_copyT m)⟩

private lemma ampCore_step_copy (M : Machine) (r : ℕ+) (x : List Bool) (len : ℕ)
    (D : (ampCore M r).Config) (i : Fin r) (scan : Bool)
    (hDs : D.state = ampCopy i scan) (hinv : AmpIOInv M r x len D) :
    AmpIOInv M r x (len + 1) D.classicalNext := by
  rcases hinv with ⟨hin, hi0, hi1, _, _, hout, ho0, ho1, hcopy0, hcopy1⟩
  have hin_not_act : (ampCore M r).inT ∉ (ampCore M r).act D.state :=
    hDs ▸ ampCore_in_notMem_copy M r i scan
  have hact_out : (ampCore M r).outT ∈ (ampCore M r).act D.state :=
    hDs ▸ ampCore_out_mem_copy M r i scan
  have hmask_out : (ampCore M r).mask D.state D.scanned (ampCore M r).outT = D.scanned (ampCore M r).outT := by
    unfold Machine.mask; exact if_pos hact_out
  have hCin : D.classicalNext.cont (ampCore M r).inT = stringTape x := by
    dsimp only [Machine.Config.classicalNext]; rw [if_neg hin_not_act, hin]
  let σ : (ampCore M r).T → Sym := (ampCore M r).mask D.state D.scanned
  have hmv_in : ((ampCore M r).δ D.state σ).2.2 (ampCore M r).inT = Move.N := by
    rw [hDs]; change (ampRoutineδ M r (ampCopy i scan) σ).2.2 (ampIn M r) = Move.N
    cases scan <;> dsimp only [ampCopy, ampRoutineδ] <;>
      split_ifs <;> simp [ampMoves, ampIn, ampOut, ampCp]
  have hHin : D.classicalNext.head (ampCore M r).inT = D.head (ampCore M r).inT := by
    dsimp only [Machine.Config.classicalNext]; rw [hmv_in]; simp [Move.toInt]
  have hCout_of_wb : (((ampCore M r).δ D.state σ).2.1 (ampCore M r).outT = σ (ampCore M r).outT) →
      D.classicalNext.cont (ampCore M r).outT = D.cont (ampCore M r).outT := by
    intro hwb
    funext z
    dsimp only [Machine.Config.classicalNext]
    rw [if_pos hact_out]
    by_cases hz : z = D.head (ampCore M r).outT
    · subst hz; rw [Function.update_self]; exact hwb.trans hmask_out
    · rw [Function.update_of_ne hz]
  let a : Sym := σ (ampCp M r i M.outT)
  cases scan with
  | false =>
      have hDout0 : D.head (ampCore M r).outT = 0 := by
        apply hcopy0
        refine ⟨fun m h => ?_, fun h => ?_⟩
        · rw [hDs] at h; unfold ampCopy at h; rcases h with ⟨⟩
        · rw [hDs] at h; unfold ampCopy ampFin at h; rcases h with ⟨⟩
      by_cases hmk : a = Sym.mark
      · have hδ : (ampCore M r).δ D.state σ =
            (ampCopy i true, σ,
              ampMoves M r fun t => if t = ampCp M r i M.outT ∨ t = ampOut M r then Move.R else Move.N) := by
          rw [hDs]; change ampRoutineδ M r (ampCopy i false) σ = _
          simp only [ampCopy, ampRoutineδ, ↓reduceIte]; exact if_pos hmk
        have hCout : D.classicalNext.cont (ampCore M r).outT = D.cont (ampCore M r).outT := hCout_of_wb (by rw [hδ])
        have hmv_out : ((ampCore M r).δ D.state σ).2.2 (ampCore M r).outT = Move.R := by
          rw [hδ]; change (if ampOut M r = ampCp M r i M.outT ∨ ampOut M r = ampOut M r then Move.R else Move.N) = Move.R
          exact if_pos (Or.inr rfl)
        have hHout : D.classicalNext.head (ampCore M r).outT = 1 := by
          dsimp only [Machine.Config.classicalNext]; rw [hmv_out, hDout0]; rfl
        have hSt : D.classicalNext.state = ampCopy i true := by
          dsimp only [Machine.Config.classicalNext]; rw [hδ]
        refine ⟨hCin, by omega, by omega, ?_, ?_,
          by rw [hCout]; exact outTapeOK_mono (Nat.le_succ _) hout,
          by omega, by omega, fun ⟨hne, _⟩ => absurd hSt (hne i), fun _ _ => by omega⟩
        · intro h; rw [hSt] at h; cases h
        · intro h; rw [hSt] at h; cases h
      · have hδ : (ampCore M r).δ D.state σ =
            (ampCopy i false, σ,
              ampMoves M r fun t => if t = ampCp M r i M.outT then Move.L else Move.N) := by
          rw [hDs]; change ampRoutineδ M r (ampCopy i false) σ = _
          simp only [ampCopy, ampRoutineδ, ↓reduceIte]; exact if_neg hmk
        have hCout : D.classicalNext.cont (ampCore M r).outT = D.cont (ampCore M r).outT := hCout_of_wb (by rw [hδ])
        have hmv_out : ((ampCore M r).δ D.state σ).2.2 (ampCore M r).outT = Move.N := by
          rw [hδ]; change (if ampOut M r = ampCp M r i M.outT then Move.L else Move.N) = Move.N
          exact if_neg (by intro h; cases h)
        have hHout : D.classicalNext.head (ampCore M r).outT = 0 := by
          dsimp only [Machine.Config.classicalNext]; rw [hmv_out, hDout0]; rfl
        have hSt : D.classicalNext.state = ampCopy i false := by
          dsimp only [Machine.Config.classicalNext]; rw [hδ]
        refine ⟨hCin, by omega, by omega, ?_, ?_,
          by rw [hCout]; exact outTapeOK_mono (Nat.le_succ _) hout,
          by omega, by omega, fun _ => hHout, ?_⟩
        · intro h; rw [hSt] at h; cases h
        · intro h; rw [hSt] at h; cases h
        · intro m hm; rw [hSt] at hm; cases hm
  | true =>
      have hDout1 : 1 ≤ D.head (ampCore M r).outT := hcopy1 i hDs
      by_cases hbit : Sym.isBit a = true
      · have ha_bit : a = Sym.b0 ∨ a = Sym.b1 := by simpa [Sym.isBit] using hbit
        have hδ : (ampCore M r).δ D.state σ =
            (ampCopy i true,
              fun t => if t = ampOut M r then a else σ t,
              ampMoves M r fun t => if t = ampCp M r i M.outT ∨ t = ampOut M r then Move.R else Move.N) := by
          rw [hDs]; change ampRoutineδ M r (ampCopy i true) σ = _
          simp only [ampCopy, ampRoutineδ, Bool.true_eq_false, ↓reduceIte]
          exact if_pos hbit
        have hmv_out : ((ampCore M r).δ D.state σ).2.2 (ampCore M r).outT = Move.R := by
          rw [hδ]; change (if ampOut M r = ampCp M r i M.outT ∨ ampOut M r = ampOut M r then Move.R else Move.N) = Move.R
          exact if_pos (Or.inr rfl)
        have hHout : D.classicalNext.head (ampCore M r).outT = D.head (ampCore M r).outT + 1 := by
          dsimp only [Machine.Config.classicalNext]; rw [hmv_out]; rfl
        have hSt : D.classicalNext.state = ampCopy i true := by
          dsimp only [Machine.Config.classicalNext]; rw [hδ]
        have hCout_ok : OutTapeOK (len + 1) (D.classicalNext.cont (ampCore M r).outT) := by
          have hCeq : D.classicalNext.cont (ampCore M r).outT =
              Function.update (D.cont (ampCore M r).outT) (D.head (ampCore M r).outT) a := by
            dsimp only [Machine.Config.classicalNext]; rw [if_pos hact_out, hδ]
            simp [ampCore]
          rw [hCeq]
          refine ⟨?_, ?_, ?_⟩
          · rw [Function.update_of_ne (by omega)]; exact hout.1
          · intro z hz
            by_cases hzh : z = D.head (ampCore M r).outT
            · subst hzh; rw [Function.update_self]
              rcases ha_bit with h0 | h1
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
            · rw [Function.update_of_ne hzh]; exact hout.2.1 z hz
          · intro z hz
            have hzh : z ≠ D.head (ampCore M r).outT := by rcases hz with hlt | hgt <;> omega
            rw [Function.update_of_ne hzh]
            exact hout.2.2 z (hz.imp id (fun hgt => by omega))
        refine ⟨hCin, by omega, by omega, ?_, ?_,
          hCout_ok, by omega, by omega, fun ⟨hne, _⟩ => absurd hSt (hne i), fun _ _ => by omega⟩
        · intro h; rw [hSt] at h; cases h
        · intro h; rw [hSt] at h; cases h
      · have hδ : (ampCore M r).δ D.state σ = (ampFin, σ, fun _ => Move.N) := by
          rw [hDs]; change ampRoutineδ M r (ampCopy i true) σ = _
          simp only [ampCopy, ampRoutineδ, Bool.true_eq_false, ↓reduceIte]
          exact if_neg hbit
        have hCout : D.classicalNext.cont (ampCore M r).outT = D.cont (ampCore M r).outT := hCout_of_wb (by rw [hδ])
        have hHout : D.classicalNext.head (ampCore M r).outT = D.head (ampCore M r).outT := by
          dsimp only [Machine.Config.classicalNext]; rw [hδ]; simp [Move.toInt]
        have hSt : D.classicalNext.state = ampFin := by
          dsimp only [Machine.Config.classicalNext]; rw [hδ]
        refine ⟨hCin, by omega, by omega, ?_, ?_,
          by rw [hCout]; exact outTapeOK_mono (Nat.le_succ _) hout,
          by omega, by omega, fun ⟨_, hneF⟩ => absurd hSt hneF, ?_⟩
        · intro h; rw [hSt] at h; cases h
        · intro h; rw [hSt] at h; cases h
        · intro m hm; rw [hSt] at hm; unfold ampFin ampCopy at hm; rcases hm with ⟨⟩

lemma ampMachine_runSafe_aux {M : Machine} (hM : RunSafe M) (r : ℕ+) :
    RunSafe (ampMachine M r) := by
  unfold ampMachine
  split_ifs with hfin
  · exact valid_runSafe haltMachine_valid
  · have hgate_inj : ∀ p, (ampCore M r).IsGateState p → Function.Injective ((ampCore M r).gtapes p) := by
      intro p hp
      rcases p with k | ⟨i, cs, H⟩ | c | cp | u
      · simp [ampCore, Machine.IsGateState] at hp
      · have hgp : M.IsGateState (cs i) := by
          simp only [ampCore, Machine.IsGateState, Bool.and_eq_true, Bool.not_eq_true'] at hp
          exact ⟨hp.2.2, hp.2.1⟩
        intro a b hab
        have hcp : Function.Injective (ampCp M r i) := fun _ _ h => by
          unfold ampCp at h; injection h with h1; injection h1 with h2; exact (Prod.mk.inj h2).2
        exact hM.gate_inj (cs i) hgp (hcp hab)
      · simp [ampCore, Machine.IsGateState] at hp
      · simp [ampCore, Machine.IsGateState] at hp
      · simp [ampCore, Machine.IsGateState] at hp
    have hgate_qubit : ∀ p, (ampCore M r).IsGateState p →
        ∀ j, (ampCore M r).kind ((ampCore M r).gtapes p j) = TapeKind.qubit := by
      intro p hp j
      rcases p with k | ⟨i, cs, H⟩ | c | cp | u
      · simp [ampCore, Machine.IsGateState] at hp
      · have hgp : M.IsGateState (cs i) := by
          simp only [ampCore, Machine.IsGateState, Bool.and_eq_true, Bool.not_eq_true'] at hp
          exact ⟨hp.2.2, hp.2.1⟩
        exact hM.gate_qubit (cs i) hgp j
      · simp [ampCore, Machine.IsGateState] at hp
      · simp [ampCore, Machine.IsGateState] at hp
      · simp [ampCore, Machine.IsGateState] at hp
    refine ⟨⟨hgate_inj, hgate_qubit⟩, by simp [ampCore, ampIn, ampOut], rfl, rfl, ?_⟩
    intro x ρ
    suffices hinv : ∀ C ∈ ((ampCore M r).branch x ρ).support, AmpIOInv M r x ρ.length C by
      intro C hC
      rcases hinv C hC with ⟨hin, hi0, hi1, _, _, hout, ho0, ho1, _, _⟩
      exact ⟨hin, hi0, hi1, hout, ho0, ho1⟩
    induction ρ using List.reverseRecOn with
    | nil =>
        intro C hC
        have hEq : C = (ampCore M r).initConfig x := by
          have h := Finsupp.mem_support_iff.mp hC
          simp only [Machine.branch, List.foldl_nil, Finsupp.single_apply] at h
          by_contra hne; exact h (by simp [Ne.symm hne])
        subst hEq
        refine ⟨?_, le_rfl, le_rfl, fun _ => rfl, ?_, ?_, le_rfl, le_rfl, fun _ => rfl, ?_⟩
        · funext j
          simp only [Machine.initConfig, stringTape, Machine.blankOf, true_and]
          have hk : (ampCore M r).kind (ampCore M r).inT = TapeKind.classical := rfl
          rw [hk]; simp
        · intro h; cases h
        · refine ⟨by simp [Machine.initConfig], fun j hj => ?_, fun j hj => ?_⟩
          · have hne : (ampCore M r).outT ≠ (ampCore M r).inT := by intro h; cases h
            have hk : (ampCore M r).kind (ampCore M r).outT = TapeKind.classical := rfl
            simp [Machine.initConfig, Machine.blankOf, hne, hk, hj]
          · have hne : (ampCore M r).outT ≠ (ampCore M r).inT := by intro h; cases h
            have hk : (ampCore M r).kind (ampCore M r).outT = TapeKind.classical := rfl
            have hj0 : j ≠ 0 := by rcases hj with h1 | h2 <;> omega
            simp [Machine.initConfig, Machine.blankOf, hne, hk, hj0]
        · intro i h; cases h
    | append_singleton ρ rec ih =>
        intro C hC
        rw [branch_append_singleton] at hC
        obtain ⟨D, hD, hCD⟩ := mem_support_step_exists ((ampCore M r).proj rec ((ampCore M r).branch x ρ)) hC
        obtain ⟨hDv, hDr⟩ := mem_support_proj hD
        have hDinv := ih D hDv
        simp only [List.length_append, List.length_singleton]
        cases rec with
        | fn p =>
            rcases (record_fn_iff D p).mp hDr with ⟨hf, _⟩
            simp only [Machine.Config.stepBasis, hf, ↓reduceIte, Finsupp.mem_support_iff,
              Finsupp.single_apply] at hCD
            have hEq : C = D := by by_contra hne; exact hCD (by simp [Ne.symm hne])
            subst hEq
            rcases hDinv with ⟨hin, hi0, hi1, hs0, hs1, hout, ho0, ho1, hcopy0, hcopy1⟩
            exact ⟨hin, hi0, by omega, hs0, hs1, outTapeOK_mono (Nat.le_succ _) hout,
              ho0, by omega, hcopy0, hcopy1⟩
        | gt p =>
            rcases (record_gt_iff D p).mp hDr with ⟨hf, hg, _⟩
            simp only [Machine.Config.stepBasis, hf, hg, Bool.false_eq_true, ↓reduceIte] at hCD
            rcases mem_support_gateImage ⟨hgate_inj, hgate_qubit⟩ ⟨hf, hg⟩ hCD with ⟨hCs, hCh, hCc⟩
            rcases hDinv with ⟨hin, hi0, hi1, _, _, hout, ho0, ho1, hcopy0, _⟩
            have hDrun : ∃ i cs H, D.state = ampRun i cs H := by
              rcases hDs : D.state with k | ⟨i, cs, H⟩ | c | cp | u <;>
                simp [ampCore, hDs] at hg
              exact ⟨i, cs, H, rfl⟩
            rcases hDrun with ⟨i, cs, H, hDs⟩
            have hDout0 : D.head (ampCore M r).outT = 0 := by
              apply hcopy0
              refine ⟨fun m h => ?_, fun h => ?_⟩
              · rw [hDs] at h; unfold ampRun ampCopy at h; rcases h with ⟨⟩
              · rw [hDs] at h; unfold ampRun ampFin at h; rcases h with ⟨⟩
            have hCin : C.cont (ampCore M r).inT = stringTape x := by rw [hCc (ampCore M r).inT rfl, hin]
            have hCout : C.cont (ampCore M r).outT = D.cont (ampCore M r).outT := hCc (ampCore M r).outT rfl
            have hHin : C.head (ampCore M r).inT = D.head (ampCore M r).inT := by
              have h1 := congr_fun hCh (ampCore M r).inT
              have hmv : (ampCore M r).gmove D.state (ampCore M r).inT = Move.N := by rw [hDs]; rfl
              rw [hmv] at h1; simpa [Move.toInt] using h1
            have hHout : C.head (ampCore M r).outT = 0 := by
              have h1 := congr_fun hCh (ampCore M r).outT
              have hmv : (ampCore M r).gmove D.state (ampCore M r).outT = Move.N := by rw [hDs]; rfl
              rw [hmv, hDout0] at h1; simpa [Move.toInt] using h1
            have hnext_not_load : ∀ k : Fin 3, C.state ≠ Sum.inl k := by
              intro k; rw [hCs, hDs]; exact ampAfter_ne_load M r i cs H _ k
            have hnext_not_copyT : ∀ m, C.state ≠ ampCopy m true := by
              intro m; rw [hCs, hDs]; exact ampAfter_ne_copyT M r i m cs H _
            exact ⟨hCin, by omega, by omega,
              fun h => absurd h (hnext_not_load 0), fun h => absurd h (hnext_not_load 1),
              by rw [hCout]; exact outTapeOK_mono (Nat.le_succ _) hout,
              by omega, by omega, fun _ => hHout, fun m hm => absurd hm (hnext_not_copyT m)⟩
        | cl p σ =>
            rcases (record_cl_iff D p σ).mp hDr with ⟨hf, hg, _, _⟩
            simp only [Machine.Config.stepBasis, hf, hg, Bool.false_eq_true, ↓reduceIte,
              Finsupp.mem_support_iff, Finsupp.single_apply] at hCD
            have hEq : C = D.classicalNext := by by_contra hne; exact hCD (by simp [Ne.symm hne])
            subst hEq
            rcases hDs : D.state with k | ⟨i, cs, H⟩ | ⟨i, cs, H, j, cnt, agree, ph⟩ | ⟨i, scan⟩ | u
            · exact ampCore_step_load M r x ρ.length D k hDs hDinv
            · exact ampCore_step_run M r x ρ.length D i cs H hDs hDinv
            · exact ampCore_step_cmp M r x ρ.length D i j cs H cnt agree ph hDs hDinv
            · exact ampCore_step_copy M r x ρ.length D i scan hDs hDinv
            · simp [ampCore, hDs] at hf

end QuantumKtSoI_AmpMachineRunSafe_Aux

open QuantumKtSoI_AmpMachineRunSafe_Aux

theorem solution :
    (∀ {M : Machine}, M.Valid → RunSafe M) ∧
    (∀ (w : List Bool), RunSafe (litMachine w)) ∧
    RunSafe haltMachine ∧
    (∀ {M : Machine} (r : ℕ+), RunSafe M → RunSafe (ampMachine M r)) :=
  ⟨fun hM => valid_runSafe hM, fun w => valid_runSafe (litMachine_valid w),
   valid_runSafe haltMachine_valid, fun r hM => ampMachine_runSafe_aux hM r⟩
