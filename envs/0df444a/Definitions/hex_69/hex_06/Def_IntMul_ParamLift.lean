-- Prove2me | Definitions.hex_69.hex_06.Def_IntMul_ParamLift
-- name    : IntMul_ParamLift
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-02T16:02:38.701307+00:00
-- url     : https://prove2.me/theorems/690691c5-2d3f-5b65-ae0a-9e7a3314e1b3
-- title:
--   Lifting a multitape machine to a parameterized one
-- statement:
--   Given a deterministic multitape machine $M$, this file constructs a machine $\mathrm{liftedMachine}(M)$ with one extra tape appended after all of $M$'s tapes. The extra tape is a designated parameter tape; the transition function ignores its contents once the start marker has been left behind, and reproduces $M$'s transition on every original tape. The main lemma proves by induction on configurations that, for every parameter word $p$ and every number of steps $t$, the lifted machine on input $x\#y$ with $p$ on the parameter tape agrees with $M$ on its state and on all original tapes after $t$ steps. Consequently, if $M$ halts with output $w$, so does the lifted machine, in exactly the same number of steps. This is the constant-overhead (in fact overhead-one) embedding of a fixed machine into the parameterized model of Section 6.2.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes, November 24, 2026, Section 6.2 (parameter tape and fixed interpreter); formalization in prove2me_workspace/Definitions/Def_IntMul_ParamLift.lean

import Definitions.hex_9c.hex_e8.Def_IntMul_ParamMachine

namespace IntMul.Kappa

set_option autoImplicit false

/-- Embed the indices of M's tapes into M.k+1. -/
def oldFin {k : ℕ} (i : Fin k) : Fin (k + 1) :=
  ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩

/-- Lift one machine to a parameterized machine by adding an ignored parameter tape. -/
noncomputable def liftedMachine (M : MultitapeTM) : MultitapeTM := by
  classical
  let old : Fin M.k → Fin (M.k + 1) := fun i => oldFin i
  exact {
    Sym := M.Sym
    instFintypeSym := M.instFintypeSym
    blank := M.blank
    startSym := M.startSym
    zero := M.zero
    one := M.one
    sep := M.sep
    syms_distinct := M.syms_distinct
    K := M.K
    instFintypeK := M.instFintypeK
    qStart := M.qStart
    qHalt := M.qHalt
    start_ne_halt := M.start_ne_halt
    k := M.k + 1
    two_le_k := by have := M.two_le_k; omega
    δ := fun q a =>
      let r := M.δ q (fun i : Fin M.k => a (old i))
      (r.1, fun i : Fin (M.k + 1) =>
        if h : i.val < M.k then r.2 ⟨i.val, h⟩
        else if q = M.qHalt then (a i, Move.stay)
        else if a i = M.startSym then (M.startSym, Move.stay)
        else (M.blank, Move.stay))
    start_preserved := by
      intro q a i hi
      by_cases h : i.val < M.k
      · let j : Fin M.k := ⟨i.val, h⟩
        have hji : old j = i := by ext; rfl
        have hi' : a (old j) = M.startSym := by simpa [hji] using hi
        have hp := M.start_preserved q (fun t : Fin M.k => a (old t)) j hi'
        constructor
        · simpa [h] using hp.1
        · simpa [h] using hp.2
      · simp [h, hi]
    start_only_at_start := by
      intro q a i hi
      by_cases h : i.val < M.k
      · let j : Fin M.k := ⟨i.val, h⟩
        have hji : old j = i := by ext; rfl
        have hi' : a (old j) ≠ M.startSym := by simpa [hji] using hi
        have hp := M.start_only_at_start q (fun t : Fin M.k => a (old t)) j hi'
        simpa [h] using hp
      · by_cases hq : q = M.qHalt
        · simpa [h, hq] using hi
        · by_cases hs : a i = M.startSym
          · exact (hi hs).elim
          · simp [h, hq, hs]
            intro hb
            have hbne : M.blank ≠ M.startSym := by
              intro heq
              have hnod := M.syms_distinct
              simp [heq] at hnod
            exact hbne hb
    halt_fixed := by
      intro a
      apply Prod.ext
      · simpa using congrArg Prod.fst (M.halt_fixed (fun t : Fin M.k => a (old t)))
      · funext i
        by_cases h : i.val < M.k
        · let j : Fin M.k := ⟨i.val, h⟩
          have hji : old j = i := by ext; rfl
          have hh := congrFun (congrArg Prod.snd (M.halt_fixed (fun t : Fin M.k => a (old t)))) j
          simpa [h, hji] using hh
        · simp [h]
    input_readonly := by
      intro q a
      have hk0 : 0 < M.k := by have := M.two_le_k; omega
      have h := M.input_readonly q (fun t : Fin M.k => a (old t))
      have hold : old ⟨0, hk0⟩ = (0 : Fin (M.k + 1)) := by ext; rfl
      simpa [hk0, hold] using h
  }

@[simp] lemma liftedMachine_tapeOf (M : MultitapeTM) : (liftedMachine M).tapeOf = M.tapeOf := rfl
@[simp] lemma liftedMachine_bitSym (M : MultitapeTM) : (liftedMachine M).bitSym = M.bitSym := rfl
@[simp] lemma liftedMachine_sep (M : MultitapeTM) : (liftedMachine M).sep = M.sep := rfl
@[simp] lemma liftedMachine_inTape_eq (M : MultitapeTM) : oldFin M.inTape = (liftedMachine M).inTape := by ext; rfl
@[simp] lemma liftedMachine_outTape_eq (M : MultitapeTM) : oldFin M.outTape = (liftedMachine M).outTape := by ext; rfl

variable (M : MultitapeTM)

local notation "U" => liftedMachine M

/-- Configurations agree if the state and all of M's tapes coincide along the embedding. -/
def Agrees (cU : (liftedMachine M).Cfg) (cM : M.Cfg) : Prop :=
  cU.state = cM.state ∧
  (∀ i : Fin M.k, cU.cells (oldFin i) = cM.cells i) ∧
  (∀ i : Fin M.k, cU.head (oldFin i) = cM.head i)

lemma agrees_init (p x y : List Bool) :
    Agrees M ((liftedMachine M).initCfgParam ⟨M.k, Nat.lt_succ_self M.k⟩ p x y)
      (M.initCfg x y) := by
  constructor
  · rfl
  constructor
  · intro i
    by_cases hi : i = M.inTape
    · subst i
      simp [MultitapeTM.initCfgParam, MultitapeTM.initCfg]
      rfl
    · have hi_val : i.val ≠ 0 := by
        intro h0
        apply hi
        ext
        rw [h0]
        rfl
      have hnefin : oldFin i ≠ (liftedMachine M).inTape := by
        intro h
        have hv := congrArg Fin.val h
        simp [oldFin] at hv
        apply hi
        ext
        exact hv
      have hnep : oldFin i ≠ ⟨M.k, Nat.lt_succ_self M.k⟩ := by
        intro h
        have hv := congrArg Fin.val h
        simp [oldFin] at hv
        omega
      by_cases h1 : oldFin i = (liftedMachine M).inTape
      · exact (hnefin h1).elim
      · by_cases h2 : oldFin i = ⟨M.k, Nat.lt_succ_self M.k⟩
        · exact (hnep h2).elim
        · simp only [MultitapeTM.initCfgParam, MultitapeTM.initCfg,
            liftedMachine_tapeOf, liftedMachine_bitSym, liftedMachine_sep]
          split_ifs <;> simp [oldFin, MultitapeTM.inTape, liftedMachine, hi_val] at * <;> omega
  · intro i
    rfl

lemma agrees_step {cU : (liftedMachine M).Cfg} {cM : M.Cfg} (h : Agrees M cU cM) :
    Agrees M ((liftedMachine M).step cU) (M.step cM) := by
  rcases h with ⟨hstate, hcells, hheads⟩
  have hsamples : (fun i : Fin M.k => cU.cells (oldFin i) (cU.head (oldFin i))) =
      (fun i : Fin M.k => cM.cells i (cM.head i)) := by
    funext i
    simp [hcells i, hheads i]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [MultitapeTM.step, liftedMachine, hstate, hsamples]
  · intro i
    funext p
    by_cases hp : p = cM.head i
    · subst hp
      have hhi : cU.head (oldFin i) = cM.head i := hheads i
      have hi_lt : (oldFin i).val < M.k := i.isLt
      have hfin : (⟨(oldFin i).val, hi_lt⟩ : Fin M.k) = i := by ext; rfl
      simpa [MultitapeTM.step, liftedMachine, hsamples, hstate, hhi, hi_lt, hfin]
    · have hhi : cU.head (oldFin i) = cM.head i := hheads i
      have hi_lt : (oldFin i).val < M.k := i.isLt
      simp [MultitapeTM.step, liftedMachine, hsamples, hstate, hhi, hi_lt, hp, hcells i]
  · intro i
    have hhi : cU.head (oldFin i) = cM.head i := hheads i
    have hi_lt : (oldFin i).val < M.k := i.isLt
    have hfin : (⟨(oldFin i).val, hi_lt⟩ : Fin M.k) = i := by ext; rfl
    simpa [MultitapeTM.step, liftedMachine, hsamples, hstate, hhi, hi_lt, hfin]

lemma agrees_iterate (p x y : List Bool) (t : ℕ) :
    Agrees M ((liftedMachine M).step^[t] ((liftedMachine M).initCfgParam ⟨M.k, Nat.lt_succ_self M.k⟩ p x y))
      ((M.step^[t]) (M.initCfg x y)) := by
  induction t with
  | zero => simpa using agrees_init M p x y
  | succ t ih => simpa [Function.iterate_succ_apply'] using agrees_step M ih

lemma param_of_multiplies (p x y : List Bool) (t : ℕ) (w : List Bool) :
    M.HaltsWithOutput x y t w →
    (liftedMachine M).HaltsWithOutputParam ⟨M.k, Nat.lt_succ_self M.k⟩ p x y t w := by
  intro h
  rcases h with ⟨hstate, hout⟩
  have ha := agrees_iterate M p x y t
  constructor
  · exact ha.1.trans hstate
  · have hout' := ha.2.1 M.outTape
    have hfin : oldFin M.outTape = (liftedMachine M).outTape := by
      ext
      simp [oldFin, MultitapeTM.outTape]
    have hcellsout : ((liftedMachine M).step^[t]
            ((liftedMachine M).initCfgParam ⟨M.k, Nat.lt_succ_self M.k⟩ p x y)).cells
            (liftedMachine M).outTape =
          ((M.step^[t]) (M.initCfg x y)).cells M.outTape := by
      simpa [hfin] using hout'
    rw [hcellsout, hout]
    simp [liftedMachine_tapeOf, liftedMachine_bitSym]
    rfl

end IntMul.Kappa


