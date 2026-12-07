-- Prove2me | Definitions.hex_1e.hex_b7.Def_LocalDecodersFT_RepetitionCA
-- name    : LocalDecodersFT_RepetitionCA
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:44.11175+00:00
-- url     : https://prove2.me/theorems/1eb73350-5da1-5bf4-84b1-610500ea3a3d
-- title:
--   The repetition-code CA decoder (Algorithm 1), its defect worldlines and the open-boundary splitting step
-- statement:
--   **Repetition-code decoder on $\mathbb Z$** (Algorithm 1). The check at $x$ is $Z_xZ_{x+1}$, so $s(x)=u(x)\oplus u(x+1)$ for the total error $u=E\oplus e$. With global clock $c(t)=t\bmod q$, one step updates
--   $$e(x,t+1)=e(x,t)\oplus[s(x,t)=1\wedge m(x-1,t)=1],$$
--   which moves the defect at $x$ to $x-1$. It sets $m(x,t+1)=1$ iff one of the following holds:
--   1. $s(x,t)=1$;
--   2. a defect arrives at $x$;
--   3. $s(x,t)=0$, $m(x,t)=0$, $c(t)=0$ and $m(x-1,t)=1$;
--   4. $s(x,t)=0$, $m(x,t)=1$ and $m(x-1,t)=1$.
--
--   Runs may start from the default configuration (trivial corrections and messages) or from an arbitrary configuration at any time $t_0$.
--
--   **Worldlines** (p. 29). A defect moving left continues if its target site is empty or its occupant moves simultaneously. It annihilates if it moves onto a stationary defect. A stationary defect continues if no defect enters its site. A worldline alive at times $0,\dots,T$ starts at a defect at time $0$ and survives every step before $T$.
--
--   **Open chain** (Section 4.3). There are qubits $1,\dots,L$ and checks $Z_xZ_{x+1}$ for $1\le x\le L-1$, and both ends condense. At times $t\in q_s\mathbb Z$, a splitting step precedes the update. The half $x\le\lfloor L/2\rfloor$ is shifted one site left and the rest one site right. Messages at the centre sites $\lfloor L/2\rfloor$ and $\lfloor L/2\rfloor+1$ are copied, not moved. Defects and messages leaving the chain are annihilated, and sites outside read as trivial messages.
--
--   **Formalization Note** The open-chain geometry and the placement of messages on the check sites are readings; the paper does not draw the chain.
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Section 4.1, Algorithm 1, pp. 28-29; association rules p. 29; Section 4.3, p. 32

import Mathlib

/-!
The code-capacity repetition-code CA decoder (Selub, Bhardwaj, Lake, arXiv:2609.11457v2,
Section 4, Algorithm 1, pp. 28-29), its defect worldlines (association rules, p. 29), and its
open-boundary version with the splitting step (Section 4.3, p. 32).

The lattice is `Λ = ℤ` (infinite system size, as in Section 4). The check at site `x` is
`Z_x Z_{x+1}`, so the syndrome is `s(x) = u(x) ⊕ u(x+1)` for the total `X`-error
`u = E ⊕ e` (initial errors `E`, corrections `e`). Flipping `e(x)` moves a defect from `x` to
`x − 1`. The clock is global: `c(t) = t mod q`.
-/

namespace LocalDecodersFT

/-- A configuration of the repetition-code decoder on `ℤ` (p. 28): the initial `X`-error
configuration `E` (fixed during decoding), the correction channel `e` and the message
channel `m`. The syndrome channel is the syndrome of `E ⊕ e` (`repSynd`), and the clock channel
is the global clock `t mod q`. -/
@[ext]
structure RepState where
  E : ℤ → ZMod 2
  e : ℤ → ZMod 2
  m : ℤ → Bool

namespace RepState

/-- Syndrome channel `s(x) = u(x) ⊕ u(x+1)` for `u = E ⊕ e`. -/
def s (st : RepState) (x : ℤ) : ZMod 2 := (st.E x + st.e x) + (st.E (x + 1) + st.e (x + 1))

/-- The default initial configuration with initial error configuration `E` (p. 20): trivial
corrections and messages. -/
def init (E : ℤ → ZMod 2) : RepState := ⟨E, 0, fun _ => false⟩

/-- The defect at `x` moves left at this step: `s(x) = 1` and `m(x − 1) = 1` (Algorithm 1,
lines 4-7). -/
def moves (st : RepState) (x : ℤ) : Prop := st.s x = 1 ∧ st.m (x - 1) = true

end RepState

open Classical in
/-- One synchronous update of Algorithm 1 (p. 29) at time `t` with clock period `q`
(clock value `c(t) = t mod q`):
* `e(x, t+1) = e(x, t) ⊕ [s(x,t) = 1 ∧ m(x−1,t) = 1]`;
* `m(x, t+1) = 1` iff (i) `s(x,t) = 1`, or (ii) a defect arrives at `x` (the defect at `x + 1`
  moves left), or (iii) `s(x,t) = 0 ∧ m(x,t) = 0 ∧ c(t) = 0 ∧ m(x−1,t) = 1`, or
  (iv) `s(x,t) = 0 ∧ m(x,t) = 1 ∧ m(x−1,t) = 1`. -/
noncomputable def repStep (q t : ℕ) (st : RepState) : RepState where
  E := st.E
  e := fun x => st.e x + if st.moves x then 1 else 0
  m := fun x => decide (st.s x = 1 ∨ st.moves (x + 1) ∨
      (st.s x = 0 ∧ st.m x = false ∧ t % q = 0 ∧ st.m (x - 1) = true) ∨
      (st.s x = 0 ∧ st.m x = true ∧ st.m (x - 1) = true))

/-- The run of the decoder started from an arbitrary configuration `st` at absolute time `t₀`:
`repRunFrom q st t₀ τ` is the configuration at time `τ` (equal to `st` for `τ ≤ t₀`); the step
from `τ` to `τ + 1` uses the clock value `τ mod q`. -/
noncomputable def repRunFrom (q : ℕ) (st : RepState) (t0 : ℕ) : ℕ → RepState
  | 0 => st
  | τ + 1 => if τ < t0 then st else repStep q τ (repRunFrom q st t0 τ)

/-- The run from the default initial configuration with initial errors `E` at time `0`. -/
noncomputable def repRun (q : ℕ) (E : ℤ → ZMod 2) : ℕ → RepState :=
  repRunFrom q (RepState.init E) 0

/-- The indicator of a finite set of integers as an `𝔽₂`-valued configuration. -/
noncomputable def finIndicator (S : Finset ℤ) : ℤ → ZMod 2 :=
  by classical exact fun x => if x ∈ S then 1 else 0

/-- Number of growth opportunities `N(t, t') = |{τ ∈ [t, t'−1] : c(τ) = 0}|` for the clock
`c(τ) = τ mod q` (Lemma 4.5, p. 30). -/
def repGrowthOpp (q t t' : ℕ) : ℕ := ((Finset.Ico t t').filter fun τ => τ % q = 0).card

/-! ### Defect worldlines (association rules, p. 29) -/

namespace RepState

/-- The position of the defect at `x` after the step: `x − 1` if it moves left, `x` otherwise. -/
noncomputable def next (st : RepState) (x : ℤ) : ℤ := by
  classical exact if st.moves x then x - 1 else x

/-- The defect at `x` is stationary: `s(x) = 1` and it does not move. -/
def stays (st : RepState) (x : ℤ) : Prop := st.s x = 1 ∧ ¬ st.moves x

/-- The worldline of the defect at `x` continues through the step, by the association rules of
p. 29: a defect moving left continues iff the target site is unoccupied or its occupying defect
simultaneously moves left (otherwise it annihilates with the stationary defect there); a
stationary defect continues iff no defect enters its site. -/
def survives (st : RepState) (x : ℤ) : Prop :=
  (st.moves x ∧ ¬ st.stays (x - 1)) ∨ (st.stays x ∧ ¬ st.moves (x + 1))

end RepState

/-- `X` is a **defect worldline** of the run `run`, alive at (at least) the times `0, 1, …, T`
(p. 29-30): `X(0)` is a defect at time `0`, and for every `t < T` the defect at `X(t)` survives
the step from `t` to `t + 1` under the association rules and is then at `X(t+1)`. -/
def IsRepWorldline (run : ℕ → RepState) (X : ℕ → ℤ) (T : ℕ) : Prop :=
  (run 0).s (X 0) = 1 ∧ ∀ t < T, (run t).survives (X t) ∧ X (t + 1) = (run t).next (X t)

/-! ### Open boundary conditions (Section 4.3, p. 32) -/

/-- The open chain of length `L` (reading of Section 4.3, p. 32): qubits at sites `1, …, L`,
checks `Z_x Z_{x+1}` at the sites `x = 1, …, L−1`, both ends condensing. Messages live on the
check sites; sites outside are treated as carrying trivial messages (footnote 26). -/
def IsCheckSite (L : ℕ) (x : ℤ) : Prop := 1 ≤ x ∧ x ≤ (L : ℤ) - 1

/-- Qubit sites of the open chain. -/
def IsQubitSite (L : ℕ) (x : ℤ) : Prop := 1 ≤ x ∧ x ≤ (L : ℤ)

/-- A configuration of the open chain is valid if errors, corrections and messages vanish
outside the chain. -/
def RepState.OpenValid (L : ℕ) (st : RepState) : Prop :=
  ∀ x, (¬ IsQubitSite L x → st.E x = 0 ∧ st.e x = 0) ∧ (¬ IsCheckSite L x → st.m x = false)

open Classical in
/-- Syndrome of the open chain: `u(x) ⊕ u(x+1)` at check sites, `0` elsewhere. -/
noncomputable def RepState.openS (L : ℕ) (st : RepState) (x : ℤ) : ZMod 2 :=
  if IsCheckSite L x then st.s x else 0

open Classical in
/-- The **splitting step** (p. 32), applied at times `t ∈ q_s ℤ` before the CA update. With
centre `c = ⌊L/2⌋`, the left half (`x ≤ c`) is translated one site to the left and the right
half (`x > c`) one site to the right:
* every defect at a check site `x ≤ c` moves to `x − 1` by flipping the qubit `x`, every defect
  at a check site `x ≥ c + 1` moves to `x + 1` by flipping the qubit `x + 1` (defects leaving the
  chain at the ends are annihilated);
* messages are translated outward, except at the centre sites `c` and `c + 1`, where they are
  copied (both the original site and its outward neighbour carry the message); messages
  translated out of the chain are annihilated. -/
noncomputable def repSplit (L : ℕ) (st : RepState) : RepState :=
  let c : ℤ := (L : ℤ) / 2
  { E := st.E
    e := fun y => st.e y +
      (if 1 ≤ y ∧ y ≤ c ∧ st.openS L y = 1 then 1 else 0) +
      (if c + 2 ≤ y ∧ y ≤ (L : ℤ) ∧ st.openS L (y - 1) = 1 then 1 else 0)
    m := fun y =>
      if IsCheckSite L y then
        (if y ≤ c - 1 then st.m (y + 1)
         else if y = c then st.m c
         else if y = c + 1 then st.m (c + 1)
         else st.m (y - 1))
      else false }

open Classical in
/-- The CA update of Algorithm 1 on the open chain at time `t` (p. 32, footnote 26): the same
rule, with syndromes read as `0` off the check sites and messages outside the chain read as
trivial; channels outside the chain stay zero. -/
noncomputable def repOpenStep (L q t : ℕ) (st : RepState) : RepState :=
  let s := st.openS L
  let mv : ℤ → Prop := fun x => s x = 1 ∧ st.m (x - 1) = true
  { E := st.E
    e := fun x => if IsQubitSite L x then st.e x + (if IsCheckSite L x ∧ mv x then 1 else 0)
      else 0
    m := fun x => if IsCheckSite L x then decide (s x = 1 ∨ (IsCheckSite L (x + 1) ∧ mv (x + 1)) ∨
        (s x = 0 ∧ st.m x = false ∧ t % q = 0 ∧ st.m (x - 1) = true) ∨
        (s x = 0 ∧ st.m x = true ∧ st.m (x - 1) = true)) else false }

open Classical in
/-- One step of the open-boundary repetition decoder at time `t` (p. 32): if `t ∈ q_s ℤ`, the
splitting step is applied first, then the CA update with clock value `t mod q`. -/
noncomputable def repOpenFullStep (L q qs t : ℕ) (st : RepState) : RepState :=
  repOpenStep L q t (if t % qs = 0 then repSplit L st else st)

/-- Run of the open-boundary decoder from configuration `st` at absolute time `t₀`. -/
noncomputable def repOpenRunFrom (L q qs : ℕ) (st : RepState) (t0 : ℕ) : ℕ → RepState
  | 0 => st
  | τ + 1 => if τ < t0 then st else repOpenFullStep L q qs τ (repOpenRunFrom L q qs st t0 τ)

end LocalDecodersFT


