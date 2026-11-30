-- Prove2me | Definitions.hex_bd.hex_8a.Def_HADA_Defs
-- name    : HADA_Defs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T06:34:04.03921+00:00
-- url     : https://prove2.me/theorems/bd8a5d99-2c86-558f-9f84-5d7879847f77
-- title:
--   Discrete-noise hierarchical ADA mechanism as an interactive process
-- statement:
--   Definitions of a discrete-noise version of the hierarchical adaptive-data-analysis mechanism (Algorithms 1–2), written as an interactive process so that its transcript law factorizes over its private components.
--
--   1. **Discrete Laplace noise.** For a scale $\sigma$, `dlap σ` is the law on $\mathbb Z$ with mass proportional to $e^{-|z|/\max(\sigma,1)}$; `vecMeas M σ` is the law of $M$ independent such coordinates and `noiseMeas C M σ` gives every component $c\in C$ an independent noise vector.
--   2. **Interactive process.** A process `Proc C M` has a controller `next` (from the history of (component, response) pairs to the next component, or stop) and a response function `resp c h η` (the integer response of component $c$ to history $h$ given its own noise vector $\eta$). `run` executes it with a fuel bound; `Valid` describes the histories the controller can produce; `cons c T` is the set of noise vectors of $c$ consistent with all of $c$'s responses in $T$.
--   3. **The mechanism.** Parameters `Prm` (blocks $p$ with sizes $n_j$, $k$ queries, threshold $\tau$, noise grid $\gamma$ and scale $\sigma$, correction limits $B_e$, fuel $F$). Components are the $k$ answers and the threshold phases $(e,\varphi)$ of the edges. The controller scans the edges $e=0,\dots,p-2$, testing the signs $q=+1$ and then $q=-1$ on each edge with the test
--   $$q\,(\mu_{e+1}(f)-\mu_e(f))+\gamma V\ \ge\ \tau+\gamma Z,$$
--   where $Z$ is the phase's threshold noise and $V$ a fresh test noise; a passing test is a correction (the scores of blocks $e$ and $e+1$ change by $qf$ and $-qf/4$, the edge's correction count increases, and the scan restarts). An edge whose correction count reached its limit $B_e$ stops the run. After the last edge the answer component releases $\lfloor\mu_0(f)/\gamma\rfloor+\eta_0$ (the public answer is $\gamma$ times it). The weights of a learned block are the maximizers of Equation (2) for its score vector; the anchor (last block) keeps uniform weights; $\mu_j(f)=\sum_iw_{j,i}f(X_{j,i})$.
--   4. **Interface with the ADA model.** `QA γ A` turns an analyst into a query source; `mech prm` is the randomized mechanism on $\sum_jn_j$ samples that splits the sample into blocks and replays the history at every round.
--   5. `compCount prm j` counts the private components reading block $j$ (Equation (15)) and `eps0 prm j` $=3\lceil(16/n_j)/\gamma\rceil/\sigma$ is the privacy parameter of each of them.
--
--   **Formalization Note.** The paper uses continuous Laplace noise; integer-valued noise makes the seed space countable, so every event is measurable, and keeps the privacy ratios of Lemmas 2.4 and 2.6 up to replacing the sensitivity $\Delta$ by $\lceil\Delta/\gamma\rceil\gamma$.
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Section 3, Algorithms 1–2 (pp.13–14), Equation (2), Equation (15) (p.24), Proof of Theorem 3.7 (p.25)

import Mathlib
import Definitions.hex_f3.hex_66.Def_IsRandomnessNecessaryADA_Plain_Protocol
import Definitions.hex_46.hex_c5.Def_HierADA_RandMechanism
import Definitions.hex_c3.hex_7f.Def_HierADA_regWeights

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

/-! ## Discrete Laplace noise on `ℤ` -/

/-- Unnormalized discrete Laplace weight `exp(-|z|/σ)` (scale `max σ 1`). -/
noncomputable def dlapR (σ : ℝ) (z : ℤ) : ℝ := Real.exp (-|(z : ℝ)| / max σ 1)

lemma dlapR_pos (σ : ℝ) (z : ℤ) : 0 < dlapR σ z := Real.exp_pos _

lemma dlapR_summable (σ : ℝ) : Summable (dlapR σ) := by
  have hs : 0 < max σ 1 := lt_max_of_lt_right one_pos
  have hq0 : 0 ≤ Real.exp (-1 / max σ 1) := (Real.exp_pos _).le
  have hq : Real.exp (-1 / max σ 1) < 1 := by
    rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) hs
  have hg : Summable (fun n : ℕ => Real.exp (-1 / max σ 1) ^ n) :=
    summable_geometric_of_lt_one hq0 hq
  have key : ∀ n : ℕ, Real.exp (-1 / max σ 1) ^ n = Real.exp (-|((n : ℤ) : ℝ)| / max σ 1) := by
    intro n
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    ring
  apply Summable.of_nat_of_neg
  · refine hg.congr fun n => ?_
    rw [key n]; rfl
  · refine hg.congr fun n => ?_
    rw [key n]; unfold dlapR; congr 2; push_cast; rw [abs_neg]

lemma dlap_tsum_ne_zero (σ : ℝ) : (∑' z, ENNReal.ofReal (dlapR σ z)) ≠ 0 := by
  intro h
  have := (ENNReal.tsum_eq_zero.mp h) 0
  rw [ENNReal.ofReal_eq_zero] at this
  exact absurd this (not_le.mpr (dlapR_pos σ 0))

lemma dlap_tsum_ne_top (σ : ℝ) : (∑' z, ENNReal.ofReal (dlapR σ z)) ≠ ⊤ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => (dlapR_pos σ z).le) (dlapR_summable σ)]
  exact ENNReal.ofReal_ne_top

/-- The discrete Laplace law on `ℤ` with scale `max σ 1`: mass proportional to `exp(-|z|/σ)`. -/
noncomputable def dlap (σ : ℝ) : PMF ℤ :=
  PMF.normalize (fun z => ENNReal.ofReal (dlapR σ z)) (dlap_tsum_ne_zero σ) (dlap_tsum_ne_top σ)

/-- Law of one noise vector: `M` independent discrete Laplace coordinates. -/
noncomputable def vecMeas (M : ℕ) (σ : ℝ) : Measure (Fin M → ℤ) :=
  Measure.pi fun _ => (dlap σ).toMeasure

/-- Law of the whole seed: one independent noise vector per component. -/
noncomputable def noiseMeas (C : Type) [Fintype C] (M : ℕ) (σ : ℝ) : Measure (C → Fin M → ℤ) :=
  Measure.pi fun _ : C => vecMeas M σ

/-! ## Generic interactive process with private per-component noise -/

/-- A history: the list of (acting component, its integer response). -/
abbrev Hist (C : Type) := List (C × ℤ)

instance (C : Type) : MeasurableSpace (Hist C) := ⊤

instance (C : Type) : MeasurableSingletonClass (Hist C) := ⟨fun _ => trivial⟩

/-- A controller `next` (which component acts next, or stop), and a response function: the response
of component `c` to the history `h` given its own noise vector. -/
structure Proc (C : Type) (M : ℕ) where
  next : Hist C → Option C
  resp : C → Hist C → (Fin M → ℤ) → ℤ

namespace Proc

variable {C : Type} {M : ℕ}

/-- Run from history `h` for at most `F` more steps. -/
def runFrom (P : Proc C M) (ω : C → Fin M → ℤ) : ℕ → Hist C → Hist C
  | 0, h => h
  | F + 1, h =>
    match P.next h with
    | none => h
    | some c => P.runFrom ω F (h ++ [(c, P.resp c h (ω c))])

/-- The complete history of a run with fuel `F`. -/
def run (P : Proc C M) (ω : C → Fin M → ℤ) (F : ℕ) : Hist C := P.runFrom ω F []

/-- `T` is a complete history the controller can produce with fuel `F` (responses arbitrary). -/
def Valid (P : Proc C M) (F : ℕ) (T : Hist C) : Prop :=
  T.length ≤ F ∧ (∀ i (hi : i < T.length), P.next (T.take i) = some (T[i]'hi).1) ∧
    (T.length < F → P.next T = none)

/-- The noise vectors of component `c` consistent with all of `c`'s responses in `T`. -/
def cons (P : Proc C M) (c : C) (T : Hist C) : Set (Fin M → ℤ) :=
  {η | ∀ i (hi : i < T.length), (T[i]'hi).1 = c → P.resp c (T.take i) η = (T[i]'hi).2}

end Proc

/-! ## The hierarchical mechanism (Algorithms 1–2 with correction limits, discrete noise) -/

/-- Parameters: `p` blocks of sizes `n`, `k` queries, threshold `τ`, noise grid `γ` and scale `σ`
(in grid units), correction limits `B e` of the edges, phase slots `Bmax` per edge, fuel `F`. -/
structure Prm where
  p : ℕ
  k : ℕ
  τ : ℝ
  γ : ℝ
  σ : ℝ
  n : Fin p → ℕ
  B : ℕ → ℕ
  Bmax : ℕ
  F : ℕ

/-- Components: the answer of query `t`, and phase `φ` of edge `e`. -/
abbrev Comp (prm : Prm) : Type := Fin prm.k ⊕ (Fin prm.p × Fin prm.Bmax)

/-- The seed space. -/
abbrev Seed (prm : Prm) : Type := Comp prm → Fin (prm.F + 1) → ℤ

/-- The seed law. -/
noncomputable def seedMeas (prm : Prm) : Measure (Seed prm) := noiseMeas (Comp prm) (prm.F + 1) prm.σ

/-- Controller state: current edge `e` of the scan and the sign being tested (`sg = false` for
`q = +1`), corrections per edge `T`, answers so far `ans` (grid units), and the list of corrections
`(edge, sign, index of the query being processed)`. -/
structure St where
  e : ℕ
  sg : Bool
  T : ℕ → ℕ
  ans : List ℤ
  corr : List (ℕ × ℤ × ℕ)

def St.init : St := ⟨0, false, fun _ => 0, [], []⟩

/-- One step of the controller state. -/
def St.step {k p b : ℕ} (st : St) (x : (Fin k ⊕ (Fin p × Fin b)) × ℤ) : St :=
  match x.1 with
  | Sum.inl _ => { st with e := 0, sg := false, ans := st.ans ++ [x.2] }
  | Sum.inr _ =>
    if x.2 = 1 then
      { st with corr := st.corr ++ [(st.e, if st.sg then -1 else 1, st.ans.length)],
                T := Function.update st.T st.e (st.T st.e + 1), e := 0, sg := false }
    else if st.sg then { st with e := st.e + 1, sg := false } else { st with sg := true }

def fold {k p b : ℕ} (h : List ((Fin k ⊕ (Fin p × Fin b)) × ℤ)) : St := h.foldl St.step St.init

variable {X : Type}

/-- Score function of block `j`: `G_j(x) = ∑_{corrections on edge j} q f(x) − ∑_{corrections on
edge j−1} (q/4) f(x)`, where `f` is the query being processed at the correction. -/
noncomputable def score (Q : List ℤ → StatisticalQuery X) (st : St) (j : ℕ) (x : X) : ℝ :=
  (st.corr.map fun c =>
    (if c.1 = j then (c.2.1 : ℝ) * (Q (st.ans.take c.2.2) x : ℝ) else 0) +
    (if c.1 + 1 = j then -(c.2.1 : ℝ) / 4 * (Q (st.ans.take c.2.2) x : ℝ) else 0)).sum

/-- Current weights of block `j`: Equation (2) for learned blocks, uniform for the anchor. -/
noncomputable def wts (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (st : St) (j : Fin prm.p) : Fin (prm.n j) → ℝ :=
  if j.val + 1 = prm.p then fun _ => 1 / (prm.n j : ℝ)
  else HierADA.regWeights prm.τ (prm.n j) (fun i => score Q st j.val (S j i))

/-- Current prediction `μ_j(f)` of block `j`. -/
noncomputable def mu (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (st : St) (j : Fin prm.p) (f : StatisticalQuery X) : ℝ :=
  ∑ i, wts prm S Q st j i * (f (S j i) : ℝ)

/-- The controller: test edge `e` (phase `T e`) unless its limit is reached, or answer. -/
def next (prm : Prm) (h : Hist (Comp prm)) : Option (Comp prm) :=
  let st := fold h
  if ht : st.ans.length < prm.k then
    if he : st.e + 1 < prm.p then
      if hb : st.T st.e < prm.B st.e ∧ st.T st.e < prm.Bmax then
        some (Sum.inr (⟨st.e, by omega⟩, ⟨st.T st.e, hb.2⟩))
      else none
    else some (Sum.inl ⟨st.ans.length, ht⟩)
  else none

/-- Responses. Answer: `⌊μ_0(f)/γ⌋ + η₀` (the public answer is `γ` times it). Signed test on edge
`e` with sign `q` (from the state): `1` iff `q (μ_{e+1}(f) − μ_e(f)) + γ V ≥ τ + γ Z`, where the
threshold noise `Z = η₀` is the phase's own and the test noise `V = η_{|h|+1}` is indexed by the
position of the step. -/
noncomputable def resp (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (c : Comp prm) (h : Hist (Comp prm))
    (η : Fin (prm.F + 1) → ℤ) : ℤ :=
  let st := fold h
  let f := Q st.ans
  match c with
  | Sum.inl _ =>
    (if hp : 0 < prm.p then ⌊mu prm S Q st ⟨0, hp⟩ f / prm.γ⌋ else 0) + η 0
  | Sum.inr (e, _) =>
    if he : e.val + 1 < prm.p then
      let d := mu prm S Q st ⟨e.val + 1, he⟩ f - mu prm S Q st e f
      let q : ℝ := if st.sg then -1 else 1
      let v : ℤ := if hv : h.length + 1 < prm.F + 1 then η ⟨h.length + 1, hv⟩ else 0
      if prm.τ + prm.γ * (η 0 : ℝ) ≤ q * d + prm.γ * (v : ℝ) then 1 else 0
    else 0

/-- The mechanism as an interactive process, for data blocks `S` and query source `Q`. -/
noncomputable def proc (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) : Proc (Comp prm) (prm.F + 1) :=
  ⟨next prm, resp prm S Q⟩

/-- The transcript of a run. -/
noncomputable def trans (prm : Prm) (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (ω : Seed prm) : Hist (Comp prm) :=
  (proc prm S Q).run ω prm.F

/-- The public transcript generated by analyst `A` from answers (grid units) `ans`. -/
noncomputable def pubT (γ : ℝ) (A : Analyst X) (ans : List ℤ) : Transcript (StatisticalQuery X) :=
  ans.foldl (fun T a => T ++ [(A T, γ * (a : ℝ))]) []

/-- The query source of analyst `A`. -/
noncomputable def QA (γ : ℝ) (A : Analyst X) : List ℤ → StatisticalQuery X :=
  fun ans => A (pubT γ A ans)

/-- Split an ordered sample into the blocks. -/
def blocksOf (prm : Prm) (s : Fin (∑ j, prm.n j) → X) : (j : Fin prm.p) → Fin (prm.n j) → X :=
  fun j i => s (finSigmaFinEquiv ⟨j, i⟩)

/-- The randomized mechanism: replay the history's queries followed by the current one and return
the corresponding answer (`0` if the run stopped earlier). -/
noncomputable def mech (prm : Prm) : HierADA.RandMechanism (Seed prm) X (∑ j, prm.n j) :=
  fun ω s hist f =>
    let Qs := hist.map Prod.fst ++ [f]
    let Q : List ℤ → StatisticalQuery X := fun as => Qs.getD as.length f
    match (fold (trans prm (blocksOf prm s) Q ω)).ans[hist.length]? with
    | some a => prm.γ * (a : ℝ)
    | none => 0

/-- Number of private components reading block `j` (Equation (15)): the `k` answers for block `0`,
and the phases of the edges `j − 1` and `j`. -/
def compCount (prm : Prm) (j : ℕ) : ℕ :=
  (if j = 0 then prm.k else 0) + (if 1 ≤ j then prm.B (j - 1) else 0) +
    (if j + 1 < prm.p then prm.B j else 0)

/-- Per-component privacy parameter for block `j` (sensitivity `16/n_j`, Lemma 3.6). -/
noncomputable def eps0 (prm : Prm) (j : Fin prm.p) : ℝ :=
  3 * (⌈(16 / (prm.n j : ℝ)) / prm.γ⌉₊ : ℝ) / prm.σ

end HADA


