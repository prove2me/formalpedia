-- Prove2me | Definitions.hex_90.hex_26.Def_DetPermanentApprox_RAM_Lemmas
-- name    : DetPermanentApprox_RAM_Lemmas
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:24:00.103245+00:00
-- url     : https://prove2.me/theorems/90264bcb-2b0f-58cd-aa90-13e8e94b21a7
-- title:
--   Correctness of compiled structured programs on the real pointer machine
-- statement:
--   Verified semantics of the structured programs of `DetPermanentApprox_RAM_Core` on the real pointer machine $\mathcal M$ of `SmaleNinth_RealRAM`.
--
--   For a statement $s$ compiled at offset $o$ inside a machine program $P$, the main facts proved here are:
--
--   1. **Compiler correctness.** If $\mathrm{Exec}_G(s,\sigma,\sigma',t)$, then running the compiled code of $s$ from $\sigma$ at program counter $o$ reaches $\sigma'$ at program counter $o+|s|$ after exactly $t$ machine steps, every visited state satisfies $G$, the program counter stays in $[o,o+|s|]$, and no division by zero occurs.
--   2. **Main programs.** For the main program of $s$ (its code followed by `accept`) and a run from the initial memory of an input list, $\mathrm{Exec}$ yields `validRun`, the final configuration, and `output` $=\sigma'(\mathrm{mem})(-1)$.
--   3. **Trace bounds.** If $\mathrm{Exec}$ holds under the invariant $\mathrm{TraceOK}_B$ from the initial state of a rational input and $|s|\le B$, then the run satisfies `traceBound` with bound $B$.
--   4. **Reasoning rules.** Monotonicity in $G$, determinism of $\mathrm{Exec}$ across invariants, conjunction of invariants, and loop rules: exactly $N$ iterations of a body of cost at most $c$ cost at most $N(c+2)+1$; an invariant with a decreasing natural measure $\mu$ gives cost at most $(c+2)\mu+1$.
--
--   These are the generic tools for exhibiting explicit algorithms with exact time and bit-length guarantees.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1 (computational model of §1.1); machine model SmaleNinth_RealRAM

import Definitions.hex_3b.hex_28.Def_DetPermanentApprox_RAM_Core

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt
open DetPermanentApprox.Main (legalDivision)

/-- `c` occurs in `P` starting at `off`. -/
def Embeds (P : RAMProgram) (code : List RAMInstr) (off : ℕ) : Prop :=
  ∀ (k : ℕ) (x : RAMInstr), code[k]? = some x → P[off + k]? = some x

theorem Embeds.append {P : RAMProgram} {l₁ l₂ : List RAMInstr} {off : ℕ}
    (h : Embeds P (l₁ ++ l₂) off) : Embeds P l₁ off ∧ Embeds P l₂ (off + l₁.length) := by
  constructor
  · intro k x hk
    apply h k x
    rw [List.getElem?_append_left]; exact hk
    exact (List.getElem?_eq_some_iff.1 hk).1
  · intro k x hk
    have := h (l₁.length + k) x (by rw [List.getElem?_append_right (by omega)]; simpa using hk)
    simpa [Nat.add_assoc] using this

theorem Embeds.head {P : RAMProgram} {i : RAMInstr} {l : List RAMInstr} {off : ℕ}
    (h : Embeds P (i :: l) off) : P[off]? = some i := by
  simpa using h 0 i rfl

theorem len_compile (s : Stmt) (off : ℕ) : (s.compile off).length = s.len := by
  induction s generalizing off <;> simp [Stmt.compile, Stmt.len, *] <;> omega

/-- A segment of execution: from pc `a` state `σ` to pc `b` state `σ'` in `t` steps, all visited
states satisfy `G`, all divisions legal, all pcs `≤ hi`. -/
def Seg (G : St → Prop) (P : RAMProgram) (hi : ℕ) (a : ℕ) (σ : St) (b : ℕ) (σ' : St)
    (t : ℕ) : Prop :=
  (RAMStep P)^[t] (σ.cfg a) = σ'.cfg b ∧
  (∀ k ≤ t, G (cfgSt ((RAMStep P)^[k] (σ.cfg a)))) ∧
  (∀ k < t, legalDivision P ((RAMStep P)^[k] (σ.cfg a))) ∧
  (∀ k ≤ t, ((RAMStep P)^[k] (σ.cfg a)).pc ≤ hi)

@[simp] theorem cfgSt_cfg (σ : St) (pc : ℕ) : cfgSt (σ.cfg pc) = σ := rfl
@[simp] theorem cfg_pc (σ : St) (pc : ℕ) : (σ.cfg pc).pc = pc := rfl

theorem Seg.refl {G P hi a σ} (hG : G σ) (ha : a ≤ hi) : Seg G P hi a σ a σ 0 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro k hk; obtain rfl : k = 0 := by omega
    simpa using hG
  · intro k hk; omega
  · intro k hk; obtain rfl : k = 0 := by omega
    simpa using ha

theorem Seg.mono {G P hi hi' a σ b σ' t} (h : Seg G P hi a σ b σ' t) (hh : hi ≤ hi') :
    Seg G P hi' a σ b σ' t :=
  ⟨h.1, h.2.1, h.2.2.1, fun k hk => (h.2.2.2 k hk).trans hh⟩

theorem Seg.trans {G P hi a σ b σ₁ c σ₂ t₁ t₂} (h₁ : Seg G P hi a σ b σ₁ t₁)
    (h₂ : Seg G P hi b σ₁ c σ₂ t₂) : Seg G P hi a σ c σ₂ (t₁ + t₂) := by
  have key : ∀ j, (RAMStep P)^[t₁ + j] (σ.cfg a) = (RAMStep P)^[j] (σ₁.cfg b) := by
    intro j; rw [Nat.add_comm, Function.iterate_add_apply, h₁.1]
  refine ⟨by rw [key]; exact h₂.1, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hk1 : k ≤ t₁
    · exact h₁.2.1 k hk1
    · obtain ⟨j, rfl⟩ : ∃ j, k = t₁ + j := ⟨k - t₁, by omega⟩
      rw [key]; exact h₂.2.1 j (by omega)
  · intro k hk
    by_cases hk1 : k < t₁
    · exact h₁.2.2.1 k hk1
    · obtain ⟨j, rfl⟩ : ∃ j, k = t₁ + j := ⟨k - t₁, by omega⟩
      rw [key]; exact h₂.2.2.1 j (by omega)
  · intro k hk
    by_cases hk1 : k ≤ t₁
    · exact h₁.2.2.2 k hk1
    · obtain ⟨j, rfl⟩ : ∃ j, k = t₁ + j := ⟨k - t₁, by omega⟩
      rw [key]; exact h₂.2.2.2 j (by omega)

theorem step_straight {P : RAMProgram} {pc : ℕ} {i : RAMInstr} (h : P[pc]? = some i)
    (hi : IsStraight i) (σ : St) : RAMStep P (σ.cfg pc) = (opEff i σ).cfg (pc + 1) := by
  cases i <;> simp_all [RAMStep, St.cfg, opEff, IsStraight]

theorem step_jle {P : RAMProgram} {pc r tgt : ℕ} (h : P[pc]? = some (.jle r tgt)) (σ : St) :
    RAMStep P (σ.cfg pc) = if σ.regs r ≤ 0 then σ.cfg tgt else σ.cfg (pc + 1) := by
  simp only [RAMStep, St.cfg, h]; by_cases hc : σ.regs r ≤ 0 <;> simp [hc]

theorem step_pjle {P : RAMProgram} {pc q q' tgt : ℕ} (h : P[pc]? = some (.pjle q q' tgt))
    (σ : St) :
    RAMStep P (σ.cfg pc) = if σ.ptrs q ≤ σ.ptrs q' then σ.cfg tgt else σ.cfg (pc + 1) := by
  simp only [RAMStep, St.cfg, h]; by_cases hc : σ.ptrs q ≤ σ.ptrs q' <;> simp [hc]

/-- One step of execution as a segment. -/
theorem Seg.one {G P hi a σ b σ'} (hstep : RAMStep P (σ.cfg a) = σ'.cfg b) (hG : G σ)
    (hG' : G σ') (hdiv : legalDivision P (σ.cfg a)) (ha : a ≤ hi) (hb : b ≤ hi) :
    Seg G P hi a σ b σ' 1 := by
  refine ⟨by simpa using hstep, ?_, ?_, ?_⟩
  · intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · simpa using hG
    · simpa [hstep] using hG'
  · intro k hk; obtain rfl : k = 0 := by omega
    simpa using hdiv
  · intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · simpa using ha
    · simpa [hstep] using hb

theorem legal_of_ne_div {P : RAMProgram} {pc : ℕ} {i : RAMInstr} (h : P[pc]? = some i)
    (hi : ∀ d a b, i ≠ .div d a b) (σ : St) : legalDivision P (σ.cfg pc) := by
  intro d a b hd
  rw [cfg_pc, h] at hd
  exact absurd (Option.some.inj hd) (hi d a b)

theorem Exec.start {G s σ σ' t} (h : Exec G s σ σ' t) : G σ := by
  induction h <;> assumption

theorem Exec.finish {G s σ σ' t} (h : Exec G s σ σ' t) : G σ' := by
  induction h <;> assumption

theorem Embeds.of_eq {P : RAMProgram} {c : List RAMInstr} {o o' : ℕ} (h : Embeds P c o)
    (he : o = o') : Embeds P c o' := he ▸ h

/-- Pieces of the compiled code of an `if`. -/
theorem embeds_if {P : RAMProgram} {j : RAMInstr} {ca cb : List RAMInstr} {tgt off : ℕ}
    (h : Embeds P ([j] ++ cb ++ [RAMInstr.pjle 0 0 tgt] ++ ca) off) :
    P[off]? = some j ∧ Embeds P cb (off + 1) ∧
      P[off + 1 + cb.length]? = some (RAMInstr.pjle 0 0 tgt) ∧
      Embeds P ca (off + cb.length + 2) := by
  have e := Embeds.append h
  have e1 := Embeds.append e.1
  have e2 := Embeds.append e1.1
  simp only [List.length_append, List.length_singleton] at e e1 e2
  refine ⟨Embeds.head (l := []) e2.1, e2.2, ?_, e.2.of_eq (by omega)⟩
  have := Embeds.head (l := []) e1.2
  rwa [show off + (1 + cb.length) = off + 1 + cb.length by omega] at this

/-- Pieces of the compiled code of a `while`. -/
theorem embeds_while {P : RAMProgram} {j : RAMInstr} {cb : List RAMInstr} {off : ℕ}
    (h : Embeds P ([j] ++ cb ++ [RAMInstr.pjle 0 0 off]) off) :
    P[off]? = some j ∧ Embeds P cb (off + 1) ∧
      P[off + 1 + cb.length]? = some (RAMInstr.pjle 0 0 off) := by
  have e := Embeds.append h
  have e1 := Embeds.append e.1
  simp only [List.length_append, List.length_singleton] at e e1
  refine ⟨Embeds.head (l := []) e1.1, e1.2, ?_⟩
  have := Embeds.head (l := []) e.2
  rwa [show off + (1 + cb.length) = off + 1 + cb.length by omega] at this

theorem jle_ne_div (r t : ℕ) : ∀ d a b, RAMInstr.jle r t ≠ .div d a b := by intros; simp
theorem pjle_ne_div (q q' t : ℕ) : ∀ d a b, RAMInstr.pjle q q' t ≠ .div d a b := by intros; simp

/-- Correctness of the compiler. -/
theorem compile_correct {G : St → Prop} {s : Stmt} {σ σ' : St} {t : ℕ} (h : Exec G s σ σ' t)
    {P : RAMProgram} {off : ℕ} (hP : Embeds P (s.compile off) off) :
    Seg G P (off + s.len) off σ (off + s.len) σ' t := by
  induction h generalizing off with
  | skip hG => simpa [Stmt.len] using Seg.refl (P := P) hG le_rfl
  | @op i σ hs hG hG' hd =>
    have hpc : P[off]? = some i := Embeds.head (l := []) hP
    refine Seg.one (step_straight hpc hs σ) hG hG' ?_ (by simp [Stmt.len]) (by simp [Stmt.len])
    intro d a b hdv
    rw [cfg_pc, hpc] at hdv
    cases Option.some.inj hdv
    exact hd
  | @seq a b σ σ₁ σ₂ t₁ t₂ _ _ iha ihb =>
    have hP' := Embeds.append (by simpa [Stmt.compile] using hP)
    rw [len_compile] at hP'
    have h1 := (iha hP'.1).mono (hi' := off + (a.seq b).len) (by simp [Stmt.len])
    have h2 := (ihb hP'.2).mono (hi' := off + (a.seq b).len) (by simp [Stmt.len]; omega)
    have := h1.trans h2
    simpa [Stmt.len, Nat.add_assoc] using this
  | @ifleT r a b σ σ' t hc ha iha =>
    obtain ⟨hpc, -, -, ea⟩ := embeds_if hP
    rw [len_compile] at ea
    have hl : off + (Stmt.ifle r a b).len = off + b.len + 2 + a.len := by
      simp only [Stmt.len]; omega
    rw [hl, show t + 1 = 1 + t by omega]
    have hA := (iha ea).mono (le_refl _)
    have hj : Seg G P (off + b.len + 2 + a.len) off σ (off + b.len + 2) σ 1 :=
      Seg.one (by rw [step_jle hpc, if_pos hc]) ha.start ha.start
        (legal_of_ne_div hpc (jle_ne_div _ _) σ) (by omega) (by omega)
    exact hj.trans hA
  | @ifleF r a b σ σ' t hc hb ihb =>
    obtain ⟨hpc, eb, hpc2, -⟩ := embeds_if hP
    rw [len_compile] at hpc2
    have hl : off + (Stmt.ifle r a b).len = off + b.len + 2 + a.len := by
      simp only [Stmt.len]; omega
    rw [hl, show t + 2 = 1 + t + 1 by omega]
    have hB := (ihb eb).mono (hi' := off + b.len + 2 + a.len) (by omega)
    have hj : Seg G P (off + b.len + 2 + a.len) off σ (off + 1) σ 1 :=
      Seg.one (by rw [step_jle hpc, if_neg hc]) hb.start hb.start
        (legal_of_ne_div hpc (jle_ne_div _ _) σ) (by omega) (by omega)
    have hj2 : Seg G P (off + b.len + 2 + a.len) (off + 1 + b.len) σ'
        (off + b.len + 2 + a.len) σ' 1 :=
      Seg.one (by rw [step_pjle hpc2, if_pos le_rfl]) hb.finish hb.finish
        (legal_of_ne_div hpc2 (pjle_ne_div _ _ _) σ') (by omega) le_rfl
    exact (hj.trans hB).trans hj2
  | @ifpleT q q' a b σ σ' t hc ha iha =>
    obtain ⟨hpc, -, -, ea⟩ := embeds_if hP
    rw [len_compile] at ea
    have hl : off + (Stmt.ifple q q' a b).len = off + b.len + 2 + a.len := by
      simp only [Stmt.len]; omega
    rw [hl, show t + 1 = 1 + t by omega]
    have hA := (iha ea).mono (le_refl _)
    have hj : Seg G P (off + b.len + 2 + a.len) off σ (off + b.len + 2) σ 1 :=
      Seg.one (by rw [step_pjle hpc, if_pos hc]) ha.start ha.start
        (legal_of_ne_div hpc (pjle_ne_div _ _ _) σ) (by omega) (by omega)
    exact hj.trans hA
  | @ifpleF q q' a b σ σ' t hc hb ihb =>
    obtain ⟨hpc, eb, hpc2, -⟩ := embeds_if hP
    rw [len_compile] at hpc2
    have hl : off + (Stmt.ifple q q' a b).len = off + b.len + 2 + a.len := by
      simp only [Stmt.len]; omega
    rw [hl, show t + 2 = 1 + t + 1 by omega]
    have hB := (ihb eb).mono (hi' := off + b.len + 2 + a.len) (by omega)
    have hj : Seg G P (off + b.len + 2 + a.len) off σ (off + 1) σ 1 :=
      Seg.one (by rw [step_pjle hpc, if_neg hc]) hb.start hb.start
        (legal_of_ne_div hpc (pjle_ne_div _ _ _) σ) (by omega) (by omega)
    have hj2 : Seg G P (off + b.len + 2 + a.len) (off + 1 + b.len) σ'
        (off + b.len + 2 + a.len) σ' 1 :=
      Seg.one (by rw [step_pjle hpc2, if_pos le_rfl]) hb.finish hb.finish
        (legal_of_ne_div hpc2 (pjle_ne_div _ _ _) σ') (by omega) le_rfl
    exact (hj.trans hB).trans hj2
  | @whileGtExit r body σ hG hc =>
    obtain ⟨hpc, -, -⟩ := embeds_while hP
    have hl : off + (Stmt.whileGt r body).len = off + body.len + 2 := by
      simp only [Stmt.len]; omega
    rw [hl]
    exact Seg.one (by rw [step_jle hpc, if_pos hc]) hG hG
      (legal_of_ne_div hpc (jle_ne_div _ _) σ) (by omega) le_rfl
  | @whileGtStep r body σ σ₁ σ₂ t₁ t₂ hc hb _ ihb ihw =>
    have hw := ihw hP
    obtain ⟨hpc, eb, hpc2⟩ := embeds_while hP
    rw [len_compile] at hpc2
    have hl : off + (Stmt.whileGt r body).len = off + body.len + 2 := by
      simp only [Stmt.len]; omega
    rw [hl] at hw ⊢
    rw [show t₁ + 2 + t₂ = 1 + t₁ + 1 + t₂ by omega]
    have hB := (ihb eb).mono (hi' := off + body.len + 2) (by omega)
    have hj : Seg G P (off + body.len + 2) off σ (off + 1) σ 1 :=
      Seg.one (by rw [step_jle hpc, if_neg hc]) hb.start hb.start
        (legal_of_ne_div hpc (jle_ne_div _ _) σ) (by omega) (by omega)
    have hj2 : Seg G P (off + body.len + 2) (off + 1 + body.len) σ₁ off σ₁ 1 :=
      Seg.one (by rw [step_pjle hpc2, if_pos le_rfl]) hb.finish hb.finish
        (legal_of_ne_div hpc2 (pjle_ne_div _ _ _) σ₁) (by omega) (by omega)
    exact ((hj.trans hB).trans hj2).trans hw
  | @whilePgtExit q q' body σ hG hc =>
    obtain ⟨hpc, -, -⟩ := embeds_while hP
    have hl : off + (Stmt.whilePgt q q' body).len = off + body.len + 2 := by
      simp only [Stmt.len]; omega
    rw [hl]
    exact Seg.one (by rw [step_pjle hpc, if_pos hc]) hG hG
      (legal_of_ne_div hpc (pjle_ne_div _ _ _) σ) (by omega) le_rfl
  | @whilePgtStep q q' body σ σ₁ σ₂ t₁ t₂ hc hb _ ihb ihw =>
    have hw := ihw hP
    obtain ⟨hpc, eb, hpc2⟩ := embeds_while hP
    rw [len_compile] at hpc2
    have hl : off + (Stmt.whilePgt q q' body).len = off + body.len + 2 := by
      simp only [Stmt.len]; omega
    rw [hl] at hw ⊢
    rw [show t₁ + 2 + t₂ = 1 + t₁ + 1 + t₂ by omega]
    have hB := (ihb eb).mono (hi' := off + body.len + 2) (by omega)
    have hj : Seg G P (off + body.len + 2) off σ (off + 1) σ 1 :=
      Seg.one (by rw [step_pjle hpc, if_neg hc]) hb.start hb.start
        (legal_of_ne_div hpc (pjle_ne_div _ _ _) σ) (by omega) (by omega)
    have hj2 : Seg G P (off + body.len + 2) (off + 1 + body.len) σ₁ off σ₁ 1 :=
      Seg.one (by rw [step_pjle hpc2, if_pos le_rfl]) hb.finish hb.finish
        (legal_of_ne_div hpc2 (pjle_ne_div _ _ _) σ₁) (by omega) (by omega)
    exact ((hj.trans hB).trans hj2).trans hw

/-! ## Top level -/

open DetPermanentApprox.Main (validRun output run traceBound halted rationalLength)

theorem run_eq_iter (P : RAMProgram) (input : List ℝ) (k : ℕ) :
    run P input k = (RAMStep P)^[k] ((initSt input).cfg 0) := rfl

theorem mainProgram_embeds (s : Stmt) : Embeds (mainProgram s) (s.compile 0) 0 := by
  intro k x hk
  simp only [mainProgram, zero_add]
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1]; exact hk

theorem mainProgram_accept (s : Stmt) : (mainProgram s)[s.len]? = some RAMInstr.accept := by
  simp [mainProgram, List.getElem?_append_right, len_compile]

theorem mainProgram_length (s : Stmt) : (mainProgram s).length = s.len + 1 := by
  simp [mainProgram, len_compile]

/-- Top-level correctness: a terminating `Exec` from the initial state gives a valid run of
`mainProgram s` whose output is the final memory cell `-1`, and every configuration of the run
up to time `t` satisfies `G` and has `pc ≤ s.len`. -/
theorem exec_main {G : St → Prop} {s : Stmt} {input : List ℝ} {σ' : St} {t : ℕ}
    (h : Exec G s (initSt input) σ' t) :
    validRun (mainProgram s) input t ∧ output (mainProgram s) input t = σ'.mem (-1) ∧
      run (mainProgram s) input t = σ'.cfg s.len ∧
      (∀ k ≤ t, G (cfgSt (run (mainProgram s) input k))) ∧
      (∀ k ≤ t, (run (mainProgram s) input k).pc ≤ s.len) := by
  have hseg := compile_correct h (mainProgram_embeds s)
  simp only [zero_add] at hseg
  obtain ⟨h1, h2, h3, h4⟩ := hseg
  refine ⟨⟨?_, fun k hk => ?_⟩, ?_, ?_, fun k hk => ?_, fun k hk => ?_⟩
  · show (mainProgram s)[(run (mainProgram s) input t).pc]? = some RAMInstr.accept
    rw [run_eq_iter, h1]; exact mainProgram_accept s
  · rw [run_eq_iter]; exact h3 k hk
  · show (run (mainProgram s) input t).mem (-1) = σ'.mem (-1)
    rw [run_eq_iter, h1]; rfl
  · rw [run_eq_iter, h1]
  · rw [run_eq_iter]; exact h2 k hk
  · rw [run_eq_iter]; exact h4 k hk

/-- Trace bound from an `Exec` whose invariant is `TraceOK B`. -/
theorem traceBound_of_exec {s : Stmt} {input : List ℚ} {σ' : St} {t B : ℕ}
    (h : Exec (TraceOK B) s (initSt (input.map (fun q => (q : ℝ)))) σ' t)
    (hB : s.len ≤ B) : traceBound (mainProgram s) input t B := by
  obtain ⟨-, -, -, hG, hpc⟩ := exec_main h
  intro k hk
  obtain ⟨hr, hm, hp⟩ := hG k hk
  refine ⟨hr, hm, hp, ?_⟩
  have := hpc k hk
  exact (Nat.size_le.2 (Nat.lt_two_pow_self)).trans (this.trans hB)

/-! ## Properties of `Exec` -/

theorem Exec.mono {G G' : St → Prop} (hG : ∀ x, G x → G' x) {s σ σ' t}
    (h : Exec G s σ σ' t) : Exec G' s σ σ' t := by
  induction h with
  | skip h => exact .skip (hG _ h)
  | op hs h1 h2 hd => exact .op hs (hG _ h1) (hG _ h2) hd
  | seq _ _ ih1 ih2 => exact .seq ih1 ih2
  | ifleT hc _ ih => exact .ifleT hc ih
  | ifleF hc _ ih => exact .ifleF hc ih
  | ifpleT hc _ ih => exact .ifpleT hc ih
  | ifpleF hc _ ih => exact .ifpleF hc ih
  | whileGtExit h hc => exact .whileGtExit (hG _ h) hc
  | whileGtStep hc _ _ ih1 ih2 => exact .whileGtStep hc ih1 ih2
  | whilePgtExit h hc => exact .whilePgtExit (hG _ h) hc
  | whilePgtStep hc _ _ ih1 ih2 => exact .whilePgtStep hc ih1 ih2

/-- Determinism. -/
theorem Exec.det {G G' : St → Prop} {s σ σ₁ σ₂ t₁ t₂} (h₁ : Exec G s σ σ₁ t₁)
    (h₂ : Exec G' s σ σ₂ t₂) : σ₁ = σ₂ ∧ t₁ = t₂ := by
  induction h₁ generalizing σ₂ t₂ with
  | skip => cases h₂; exact ⟨rfl, rfl⟩
  | op => cases h₂; exact ⟨rfl, rfl⟩
  | seq _ _ ih1 ih2 =>
    cases h₂ with
    | seq ha hb =>
      obtain ⟨rfl, rfl⟩ := ih1 ha
      obtain ⟨rfl, rfl⟩ := ih2 hb
      exact ⟨rfl, rfl⟩
  | ifleT hc _ ih =>
    cases h₂ with
    | ifleT _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
    | ifleF hc' _ => exact absurd hc hc'
  | ifleF hc _ ih =>
    cases h₂ with
    | ifleT hc' _ => exact absurd hc' hc
    | ifleF _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | ifpleT hc _ ih =>
    cases h₂ with
    | ifpleT _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
    | ifpleF hc' _ => exact absurd hc hc'
  | ifpleF hc _ ih =>
    cases h₂ with
    | ifpleT hc' _ => exact absurd hc' hc
    | ifpleF _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | whileGtExit _ hc =>
    cases h₂ with
    | whileGtExit => exact ⟨rfl, rfl⟩
    | whileGtStep hc' _ _ => exact absurd hc hc'
  | whileGtStep hc _ _ ih1 ih2 =>
    cases h₂ with
    | whileGtExit _ hc' => exact absurd hc' hc
    | whileGtStep _ hb hw =>
      obtain ⟨rfl, rfl⟩ := ih1 hb
      obtain ⟨rfl, rfl⟩ := ih2 hw
      exact ⟨rfl, rfl⟩
  | whilePgtExit _ hc =>
    cases h₂ with
    | whilePgtExit => exact ⟨rfl, rfl⟩
    | whilePgtStep hc' _ _ => exact absurd hc hc'
  | whilePgtStep hc _ _ ih1 ih2 =>
    cases h₂ with
    | whilePgtExit _ hc' => exact absurd hc' hc
    | whilePgtStep _ hb hw =>
      obtain ⟨rfl, rfl⟩ := ih1 hb
      obtain ⟨rfl, rfl⟩ := ih2 hw
      exact ⟨rfl, rfl⟩

/-- Two runs of the same program from the same state combine their invariants. -/
theorem Exec.and {G G' : St → Prop} {s σ σ₁ σ₂ t₁ t₂} (h₁ : Exec G s σ σ₁ t₁)
    (h₂ : Exec G' s σ σ₂ t₂) : Exec (fun x => G x ∧ G' x) s σ σ₁ t₁ := by
  induction h₁ generalizing σ₂ t₂ with
  | skip hG => cases h₂ with | skip hG' => exact .skip ⟨hG, hG'⟩
  | op hs a b c => cases h₂ with | op _ a' b' _ => exact .op hs ⟨a, a'⟩ ⟨b, b'⟩ c
  | seq _ _ ih1 ih2 =>
    cases h₂ with
    | seq ha hb =>
      have e := (Exec.det ‹Exec G _ _ _ _› ha).1
      subst e
      exact .seq (ih1 ha) (ih2 hb)
  | ifleT hc _ ih =>
    cases h₂ with
    | ifleT _ h => exact .ifleT hc (ih h)
    | ifleF hc' _ => exact absurd hc hc'
  | ifleF hc _ ih =>
    cases h₂ with
    | ifleT hc' _ => exact absurd hc' hc
    | ifleF _ h => exact .ifleF hc (ih h)
  | ifpleT hc _ ih =>
    cases h₂ with
    | ifpleT _ h => exact .ifpleT hc (ih h)
    | ifpleF hc' _ => exact absurd hc hc'
  | ifpleF hc _ ih =>
    cases h₂ with
    | ifpleT hc' _ => exact absurd hc' hc
    | ifpleF _ h => exact .ifpleF hc (ih h)
  | whileGtExit hG hc =>
    cases h₂ with
    | whileGtExit hG' => exact .whileGtExit ⟨hG, hG'⟩ hc
    | whileGtStep hc' _ _ => exact absurd hc hc'
  | whileGtStep hc hb1 _ ih1 ih2 =>
    cases h₂ with
    | whileGtExit _ hc' => exact absurd hc' hc
    | whileGtStep _ hb hw =>
      have e := (Exec.det hb1 hb).1
      subst e
      exact .whileGtStep hc (ih1 hb) (ih2 hw)
  | whilePgtExit hG hc =>
    cases h₂ with
    | whilePgtExit hG' => exact .whilePgtExit ⟨hG, hG'⟩ hc
    | whilePgtStep hc' _ _ => exact absurd hc hc'
  | whilePgtStep hc hb1 _ ih1 ih2 =>
    cases h₂ with
    | whilePgtExit _ hc' => exact absurd hc' hc
    | whilePgtStep _ hb hw =>
      have e := (Exec.det hb1 hb).1
      subst e
      exact .whilePgtStep hc (ih1 hb) (ih2 hw)

/-! ## Hoare-style rules -/

theorem exec_op {G : St → Prop} {i : RAMInstr} {σ : St} (hs : IsStraight i) (hG : G σ)
    (hG' : G (opEff i σ)) (hd : DivOK i σ) : Exec G (.op i) σ (opEff i σ) 1 :=
  .op hs hG hG' hd

theorem Exec.of_eq {G s σ σ' σ'' t t'} (h : Exec G s σ σ' t) (he : σ' = σ'') (ht : t = t') :
    Exec G s σ σ'' t' := he ▸ ht ▸ h

/-- `while 0 < regs r` running exactly `N` iterations through an indexed invariant. -/
theorem whileGt_count {G : St → Prop} {r : ℕ} {body : Stmt} (N c : ℕ) (I : ℕ → St → Prop)
    (hcont : ∀ i < N, ∀ x, I i x →
      ¬ x.regs r ≤ 0 ∧ ∃ y t, Exec G body x y t ∧ I (i + 1) y ∧ t ≤ c)
    (hstop : ∀ x, I N x → x.regs r ≤ 0 ∧ G x) :
    ∀ x, I 0 x → ∃ y t, Exec G (.whileGt r body) x y t ∧ I N y ∧ t ≤ N * (c + 2) + 1 := by
  suffices H : ∀ k i, i + k = N → ∀ x, I i x →
      ∃ y t, Exec G (.whileGt r body) x y t ∧ I N y ∧ t ≤ k * (c + 2) + 1 by
    intro x hx; exact H N 0 (by omega) x hx
  intro k
  induction k with
  | zero =>
    intro i hi x hx
    obtain rfl : i = N := by omega
    obtain ⟨h1, h2⟩ := hstop x hx
    exact ⟨x, 1, .whileGtExit h2 h1, hx, by omega⟩
  | succ k ih =>
    intro i hi x hx
    obtain ⟨hc, y, t, hb, hy, ht⟩ := hcont i (by omega) x hx
    obtain ⟨z, t', hw, hz, ht'⟩ := ih (i + 1) (by omega) y hy
    exact ⟨z, t + 2 + t', .whileGtStep hc hb hw, hz, by rw [Nat.succ_mul]; omega⟩

/-- `while ptrs q' < ptrs q` running exactly `N` iterations through an indexed invariant. -/
theorem whilePgt_count {G : St → Prop} {q q' : ℕ} {body : Stmt} (N c : ℕ) (I : ℕ → St → Prop)
    (hcont : ∀ i < N, ∀ x, I i x →
      ¬ x.ptrs q ≤ x.ptrs q' ∧ ∃ y t, Exec G body x y t ∧ I (i + 1) y ∧ t ≤ c)
    (hstop : ∀ x, I N x → x.ptrs q ≤ x.ptrs q' ∧ G x) :
    ∀ x, I 0 x → ∃ y t, Exec G (.whilePgt q q' body) x y t ∧ I N y ∧ t ≤ N * (c + 2) + 1 := by
  suffices H : ∀ k i, i + k = N → ∀ x, I i x →
      ∃ y t, Exec G (.whilePgt q q' body) x y t ∧ I N y ∧ t ≤ k * (c + 2) + 1 by
    intro x hx; exact H N 0 (by omega) x hx
  intro k
  induction k with
  | zero =>
    intro i hi x hx
    obtain rfl : i = N := by omega
    obtain ⟨h1, h2⟩ := hstop x hx
    exact ⟨x, 1, .whilePgtExit h2 h1, hx, by omega⟩
  | succ k ih =>
    intro i hi x hx
    obtain ⟨hc, y, t, hb, hy, ht⟩ := hcont i (by omega) x hx
    obtain ⟨z, t', hw, hz, ht'⟩ := ih (i + 1) (by omega) y hy
    exact ⟨z, t + 2 + t', .whilePgtStep hc hb hw, hz, by rw [Nat.succ_mul]; omega⟩

/-- `while 0 < regs r` with an invariant and a decreasing measure. -/
theorem whileGt_inv {G : St → Prop} {r : ℕ} {body : Stmt} (I : St → Prop) (μ : St → ℕ) (c : ℕ)
    (hIG : ∀ x, I x → G x)
    (hbody : ∀ x, I x → ¬ x.regs r ≤ 0 → ∃ y t, Exec G body x y t ∧ I y ∧ μ y < μ x ∧ t ≤ c) :
    ∀ x, I x → ∃ y t, Exec G (.whileGt r body) x y t ∧ I y ∧ y.regs r ≤ 0 ∧
      t ≤ (c + 2) * μ x + 1 := by
  intro x
  induction h : μ x using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    intro hx
    by_cases hc : x.regs r ≤ 0
    · exact ⟨x, 1, .whileGtExit (hIG x hx) hc, hx, hc, by omega⟩
    · obtain ⟨y, t, hb, hy, hμ, ht⟩ := hbody x hx hc
      obtain ⟨z, t', hw, hz, hzc, ht'⟩ := ih (μ y) (h ▸ hμ) y rfl hy
      refine ⟨z, t + 2 + t', .whileGtStep hc hb hw, hz, hzc, ?_⟩
      have : (c + 2) * μ y + (c + 2) ≤ (c + 2) * m := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (h ▸ hμ)
      omega

/-- `while ptrs q' < ptrs q` with an invariant and a decreasing measure. -/
theorem whilePgt_inv {G : St → Prop} {q q' : ℕ} {body : Stmt} (I : St → Prop) (μ : St → ℕ)
    (c : ℕ) (hIG : ∀ x, I x → G x)
    (hbody : ∀ x, I x → ¬ x.ptrs q ≤ x.ptrs q' →
      ∃ y t, Exec G body x y t ∧ I y ∧ μ y < μ x ∧ t ≤ c) :
    ∀ x, I x → ∃ y t, Exec G (.whilePgt q q' body) x y t ∧ I y ∧ y.ptrs q ≤ y.ptrs q' ∧
      t ≤ (c + 2) * μ x + 1 := by
  intro x
  induction h : μ x using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    intro hx
    by_cases hc : x.ptrs q ≤ x.ptrs q'
    · exact ⟨x, 1, .whilePgtExit (hIG x hx) hc, hx, hc, by omega⟩
    · obtain ⟨y, t, hb, hy, hμ, ht⟩ := hbody x hx hc
      obtain ⟨z, t', hw, hz, hzc, ht'⟩ := ih (μ y) (h ▸ hμ) y rfl hy
      refine ⟨z, t + 2 + t', .whilePgtStep hc hb hw, hz, hzc, ?_⟩
      have : (c + 2) * μ y + (c + 2) ≤ (c + 2) * m := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (h ▸ hμ)
      omega

end DetPermanentApprox.RAM


