-- Prove2me | Definitions.hex_56.hex_7c.Def_TFIMPhaseDiagram_Classical_M11L_MF
-- name    : TFIMPhaseDiagram_Classical_M11L_MF
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:01:24.746816+00:00
-- url     : https://prove2.me/theorems/567c13b4-5acc-4319-8026-2ae897b9c33f
-- title:
--   Theorem 11 program verification, module MF
-- statement:
--   Library module `MF` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_9e.hex_67.Def_TFIMPhaseDiagram_Classical_M11L_G_SB0b

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.MF
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P

abbrev Regs := (ℕ → ℝ) × (ℕ → ℕ)

def Spec (P : RAMProgram) (ω : Tape) (t a : ℕ) (pre : Regs → Prop) (T b : ℕ) (post : Regs → Prop) : Prop :=
  ∀ R N, pre (R, N) → ∃ R' N', exec P ω t ⟨a, R, N⟩ T = ⟨b, R', N'⟩ ∧ post (R', N')

lemma Spec.seq {P : RAMProgram} {ω : Tape} {t a b c T1 T2 : ℕ} {pre mid post : Regs → Prop}
    (h1 : Spec P ω t a pre T1 b mid) (h2 : Spec P ω (t + T1) b mid T2 c post) :
    Spec P ω t a pre (T1 + T2) c post := by
  intro R N hp
  obtain ⟨R1, N1, e1, hm⟩ := h1 R N hp
  obtain ⟨R2, N2, e2, hq⟩ := h2 R1 N1 hm
  exact ⟨R2, N2, by rw [exec_add, e1, e2], hq⟩

lemma Spec.seq' {P : RAMProgram} {ω : Tape} {t a b c T1 T2 T : ℕ} {pre mid post : Regs → Prop}
    (h1 : Spec P ω t a pre T1 b mid) (h2 : Spec P ω (t + T1) b mid T2 c post) (hT : T = T1 + T2) :
    Spec P ω t a pre T c post := hT ▸ h1.seq h2

lemma Spec.mono {P : RAMProgram} {ω : Tape} {t a b T : ℕ} {pre pre' post post' : Regs → Prop}
    (h : Spec P ω t a pre T b post) (hpre : ∀ x, pre' x → pre x) (hpost : ∀ x, post x → post' x) :
    Spec P ω t a pre' T b post' := by
  intro R N hp
  obtain ⟨R1, N1, e1, hq⟩ := h R N (hpre _ hp)
  exact ⟨R1, N1, e1, hpost _ hq⟩

lemma Spec.post_and {P : RAMProgram} {ω : Tape} {t a b T : ℕ} {pre post : Regs → Prop} (Q : Prop)
    (h : Spec P ω t a pre T b post) : Spec P ω t a (fun x => pre x ∧ Q) T b (fun x => post x ∧ Q) := by
  intro R N hp
  obtain ⟨R1, N1, e1, hq⟩ := h R N hp.1
  exact ⟨R1, N1, e1, hq, hp.2⟩

lemma Spec.zero {P : RAMProgram} {ω : Tape} {t a : ℕ} {pre post : Regs → Prop} (h : ∀ x, pre x → post x) :
    Spec P ω t a pre 0 a post := fun R N hp => ⟨R, N, rfl, h _ hp⟩

lemma Spec.block {P : RAMProgram} {ω : Tape} (A is B : List RAMInstruction) (hP : P = A ++ (is ++ B))
    (hstr : ∀ ins ∈ is, straight ins) (t a : ℕ) (ha : A.length = a) (pre post : Regs → Prop)
    (h : ∀ R N, pre (R, N) → post ((runList is ω t ⟨a, R, N⟩).R, (runList is ω t ⟨a, R, N⟩).N)) :
    Spec P ω t a pre is.length (a + is.length) post := by
  intro R N hp
  refine ⟨_, _, ?_, h R N hp⟩
  rw [exec_block' P ω A is B hP hstr t ⟨a, R, N⟩ ha.symm]
  have := runList_pc ω is t ⟨a, R, N⟩ hstr
  cases e : runList is ω t ⟨a, R, N⟩ with
  | mk pc R' N' => rw [e] at this; simp only at this; subst this; rfl

lemma Spec.jmp {P : RAMProgram} {ω : Tape} (t a l : ℕ) (h : P[a]? = some (.core (.nblt 3 2 l)))
    (pre : Regs → Prop) (hc : ∀ x, pre x → x.2 3 = 0 ∧ x.2 2 = 1) :
    Spec P ω t a pre 1 l pre := by
  intro R N hp
  refine ⟨R, N, ?_, hp⟩
  rw [exec_one]
  exact step_jmp P ω t ⟨a, R, N⟩ l h (hc _ hp).1 (hc _ hp).2

lemma Spec.nblt_true {P : RAMProgram} {ω : Tape} (t a i j l : ℕ) (h : P[a]? = some (.core (.nblt i j l)))
    (pre : Regs → Prop) (hc : ∀ x, pre x → x.2 i < x.2 j) :
    Spec P ω t a pre 1 l pre := by
  intro R N hp
  refine ⟨R, N, ?_, hp⟩
  rw [exec_one, step_nblt P ω t ⟨a, R, N⟩ i j l h, if_pos (hc _ hp)]

lemma Spec.nblt_false {P : RAMProgram} {ω : Tape} (t a i j l : ℕ) (h : P[a]? = some (.core (.nblt i j l)))
    (pre : Regs → Prop) (hc : ∀ x, pre x → ¬ x.2 i < x.2 j) :
    Spec P ω t a pre 1 (a + 1) pre := by
  intro R N hp
  refine ⟨R, N, ?_, hp⟩
  rw [exec_one, step_nblt P ω t ⟨a, R, N⟩ i j l h, if_neg (hc _ hp)]

def tau (t : ℕ) (Tb : ℕ → ℕ) : ℕ → ℕ
  | 0 => t
  | i + 1 => tau t Tb i + 1 + Tb i

def loopTime (Tb : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2
  | i + 1 => loopTime Tb i + 1 + Tb i

lemma tau_eq (t : ℕ) (Tb : ℕ → ℕ) (i : ℕ) : tau t Tb i + 2 = t + loopTime Tb i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [tau, loopTime]; omega

lemma tau_ge (t : ℕ) (Tb : ℕ → ℕ) (i : ℕ) : t ≤ tau t Tb i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => simp only [tau]; omega

lemma Spec.cast {P : RAMProgram} {ω : Tape} {t t' a b T T' : ℕ} {pre post : Regs → Prop}
    (h : Spec P ω t a pre T b post) (ht : t = t') (hT : T = T') : Spec P ω t' a pre T' b post := by
  subst ht hT; exact h

lemma loop_gen {P : RAMProgram} {ω : Tape} (hd ex c lim B : ℕ)
    (hhead : P[hd]? = some (.core (.nblt c lim B))) (hjmp : P[hd + 1]? = some (.core (.nblt 3 2 ex)))
    (n : ℕ) (t : ℕ) (Tb : ℕ → ℕ) (Inv : ℕ → Regs → Prop)
    (hinv : ∀ i ≤ n, ∀ x, Inv i x → x.2 c = i ∧ x.2 lim = n ∧ x.2 3 = 0 ∧ x.2 2 = 1)
    (hbody : ∀ i < n, Spec P ω (tau t Tb i + 1) B (Inv i) (Tb i) hd (Inv (i + 1))) :
    Spec P ω t hd (Inv 0) (loopTime Tb n) ex (Inv n) := by
  have key : ∀ i ≤ n, Spec P ω t hd (Inv 0) (tau t Tb i - t) hd (Inv i) := by
    intro i
    induction i with
    | zero => intro _; exact (Spec.zero (fun x hx => hx)).cast rfl (by simp [tau])
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have ht := tau_ge t Tb i
      have hb : Spec P ω (t + (tau t Tb i - t)) hd (Inv i) 1 B (Inv i) :=
        Spec.nblt_true _ hd c lim B hhead _ (fun x hx => by
          obtain ⟨a1, a2, -, -⟩ := hinv i (by omega) x hx; omega)
      have h2 : Spec P ω (t + (tau t Tb i - t) + 1) B (Inv i) (Tb i) hd (Inv (i + 1)) :=
        (hbody i (by omega)).cast (by omega) rfl
      exact (h1.seq (hb.seq h2)).cast rfl (by simp only [tau]; omega)
  have hn := key n le_rfl
  have ht := tau_ge t Tb n
  have hf : Spec P ω (t + (tau t Tb n - t)) hd (Inv n) 1 (hd + 1) (Inv n) :=
    Spec.nblt_false _ hd c lim B hhead _ (fun x hx => by
      obtain ⟨a1, a2, -, -⟩ := hinv n le_rfl x hx; omega)
  have hj : Spec P ω (t + (tau t Tb n - t) + 1) (hd + 1) (Inv n) 1 ex (Inv n) :=
    Spec.jmp _ (hd + 1) ex hjmp _ (fun x hx => by
      obtain ⟨-, -, a3, a4⟩ := hinv n le_rfl x hx; exact ⟨a3, a4⟩)
  have := tau_eq t Tb n
  exact (hn.seq (hf.seq hj)).cast rfl (by omega)

end TFIMPhaseDiagram.Classical.MF


