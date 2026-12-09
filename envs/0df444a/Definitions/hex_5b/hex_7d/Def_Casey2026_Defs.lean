-- Prove2me | Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
-- name    : Casey2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:29:57.795629+00:00
-- url     : https://prove2.me/theorems/5b7d11f1-9069-5196-a24c-e96065b2b517
-- title:
--   Approval elections, Core, EJR+, FJR, payment systems, deviation potentials and powers, BPI, Core+, 2-Core+, FJR+, 2-FJR+, PAV score, uniform payment systems
-- statement:
--   An election has finite voters $N$ ($n=|N|$), finite candidates $C$, approval sets $A_i\subseteq C$ and a committee size $k$; the quota is $n/k$ (rational; it is $0$ when $k=0$). For a committee $W$, $s_i=|A_i\cap W|$, $N_c$ is the set of approvers of $c$ and $S_\ell=\{i:s_i<\ell\}$. $(S,T)$ is core-deviating if $S\ne\emptyset$, $|S|\ge|T|\,n/k$ and $|A_i\cap W|<|A_i\cap T|$ for all $i\in S$; EJR+-deviating at level $\ell$ if $|S|\ge\ell n/k$, $s_i<\ell$ on $S$ and some $c\notin W$ is approved by all of $S$; FJR-deviating at level $\ell$ if $S\ne\emptyset$, $|S|\ge|T|n/k$, $s_i<\ell$ and $|A_i\cap T|\ge\ell$ on $S$. A payment system $P=(p_{i,c},r_i)$ supports $W$ if all entries are $\ge0$, voters pay nothing to unapproved candidates, $r_i+\sum_cp_{i,c}=1$, and nobody pays a candidate outside $W$; it is capped if $\sum_{i\in N_c}p_{i,c}\le n/k$ for $c\in W$. With $m_i=\max(0,\max_{c\in W}p_{i,c})$: $d_i(\ell)=\max(r_i/(\ell-s_i),m_i)$, $\delta_c(\ell)=\sum_{i\in S_\ell\cap N_c}d_i(\ell)$, $d_i=\max(r_i,m_i)$, $\delta_c=\sum_{i\in N_c}d_i$. BPI: $\sum_{i\in N_c}1/(s_i+1)<n/k$ for all $c\notin W$; BPIPay, Core+, 2-Core+, EJRPlusPay, FJR+ and 2-FJR+ are the payment-system axioms of Definitions 4, 5, 7, 8, 10 and 13. $\mathrm{PAV}(W)=\sum_iH(s_i)$. uniformLevel and uniformBPI are the uniform payment systems of Lemmas 1 and 3.
-- source:
--   M. M. Casey, Two Paths to Core+, arXiv:2612.06283v1 (2026), Definitions 1, 3 to 8, 10, 12, 13 and Section 2.3.1

import Mathlib

/-!
# Definitions for Casey (2026), *Two Paths to Core+*

Source: Matthew M. Casey, *Two Paths to Core+*, arXiv:2612.06283v1 (2026), Sections 1 to 3.2.

An approval election has a finite set of voters `V`, a finite set of candidates `C`, an approval
set `approves i ⊆ C` for each voter and a committee size `k`. The Hare quota is `n / k` with
`n = |V|`. A committee is a finite set `W` of candidates; theorems that use `|W| = k` assume it.
Payment systems have nonnegative rational payments `pay i c` and remainders `rem i`.
-/

namespace Casey2026

/-- An approval election `(N, C, A, k)`. -/
structure Election (V C : Type*) where
  approves : V → Finset C
  k : ℕ

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]

/-- The Hare quota `n / k`. -/
def quota (E : Election V C) : ℚ := (Fintype.card V : ℚ) / E.k

/-- The satisfaction `s_i = |A_i ∩ W|`. -/
def sat (E : Election V C) (W : Finset C) (i : V) : ℕ := (E.approves i ∩ W).card

/-- The voters of `S` that approve `c` (`S ∩ N_c`). -/
def approversIn (E : Election V C) (S : Finset V) (c : C) : Finset V :=
  S.filter (fun i => c ∈ E.approves i)

/-- Definition 1: `(S, T)` is a core-deviating group for `W`. The group is nonempty, large
enough (`|S| ≥ |T| · n/k`), and every member approves strictly more of `T` than of `W`. -/
def IsCoreDeviating (E : Election V C) (W : Finset C) (S : Finset V) (T : Finset C) : Prop :=
  S.Nonempty ∧ (T.card : ℚ) * quota E ≤ S.card ∧
    ∀ i ∈ S, (E.approves i ∩ W).card < (E.approves i ∩ T).card

/-- Definition 1: `W` satisfies Core. -/
def Core (E : Election V C) (W : Finset C) : Prop :=
  ∀ S T, ¬ IsCoreDeviating E W S T

/-- Definition 3: `S` is an EJR+-deviating group at level `ℓ`. -/
def IsEJRPlusDeviating (E : Election V C) (W : Finset C) (ℓ : ℕ) (S : Finset V) : Prop :=
  (ℓ : ℚ) * quota E ≤ S.card ∧ (∀ i ∈ S, sat E W i < ℓ) ∧
    ∃ c ∉ W, ∀ i ∈ S, c ∈ E.approves i

/-- Definition 3: `W` satisfies EJR+. -/
def EJRPlus (E : Election V C) (W : Finset C) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ E.k → ∀ S, ¬ IsEJRPlusDeviating E W ℓ S

/-- Definition 12: `(S, T)` is an FJR-deviating group at level `ℓ` (with `S` nonempty). -/
def IsFJRDeviating (E : Election V C) (W : Finset C) (ℓ : ℕ) (S : Finset V) (T : Finset C) :
    Prop :=
  S.Nonempty ∧ (T.card : ℚ) * quota E ≤ S.card ∧ (∀ i ∈ S, sat E W i < ℓ) ∧
    ∀ i ∈ S, ℓ ≤ (E.approves i ∩ T).card

/-- Definition 12: `W` satisfies FJR. -/
def FJR (E : Election V C) (W : Finset C) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ E.k → ∀ S T, ¬ IsFJRDeviating E W ℓ S T

/-- A payment system: payments `p_{i,c}` and remainders `r_i`. -/
structure PaymentSystem (V C : Type*) where
  pay : V → C → ℚ
  rem : V → ℚ

/-- `P` supports `W`: payments and remainders are nonnegative, voters only pay for approved
candidates, each voter's remainder plus payments is `1`, and losing candidates receive nothing. -/
def Supports (E : Election V C) (P : PaymentSystem V C) (W : Finset C) : Prop :=
  (∀ i c, 0 ≤ P.pay i c) ∧ (∀ i, 0 ≤ P.rem i) ∧
    (∀ i, ∑ c ∈ Finset.univ.filter (fun c => c ∉ E.approves i), P.pay i c = 0) ∧
    (∀ i, P.rem i + ∑ c, P.pay i c = 1) ∧
    (∀ c ∉ W, ∑ i, P.pay i c = 0)

/-- Payment caps: every committee member receives at most `n/k` from its approvers. -/
def Capped (E : Election V C) (P : PaymentSystem V C) (W : Finset C) : Prop :=
  ∀ c ∈ W, ∑ i ∈ approversIn E Finset.univ c, P.pay i c ≤ quota E

/-- `max(0, max_{c ∈ W} p_{i,c})` (payments are nonnegative, so this is `max_{c ∈ W} p_{i,c}`
when `W` is nonempty). -/
def maxPay (P : PaymentSystem V C) (W : Finset C) (i : V) : ℚ :=
  W.fold max 0 (P.pay i)

/-- The deviating potential at target level `ℓ`: `max(r_i / (ℓ - s_i), max_{c ∈ W} p_{i,c})`
(Definition 4; with `ℓ = s_i + 1` it is the BPI potential of Definition 5). -/
def devPot (E : Election V C) (P : PaymentSystem V C) (W : Finset C) (i : V) (ℓ : ℕ) : ℚ :=
  max (P.rem i / ((ℓ : ℚ) - sat E W i)) (maxPay P W i)

/-- `S_ℓ = {i : s_i < ℓ}`. -/
def levelSet (E : Election V C) (W : Finset C) (ℓ : ℕ) : Finset V :=
  Finset.univ.filter (fun i => sat E W i < ℓ)

/-- The deviation power at level `ℓ`: `δ_c(ℓ) = ∑_{i ∈ S_ℓ ∩ N_c} d_i(ℓ)` (Definition 4). -/
def devPower (E : Election V C) (P : PaymentSystem V C) (W : Finset C) (ℓ : ℕ) (c : C) : ℚ :=
  ∑ i ∈ approversIn E (levelSet E W ℓ) c, devPot E P W i ℓ

/-- Definition 4: EJR+ via payment systems. -/
def EJRPlusPay (E : Election V C) (W : Finset C) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ E.k → ∃ P, Supports E P W ∧ ∀ c ∉ W, devPower E P W ℓ c < quota E

/-- The BPI deviating potential `d_i = max(r_i, max_{c ∈ W} p_{i,c})` (Definition 5). -/
def bpiPot (P : PaymentSystem V C) (W : Finset C) (i : V) : ℚ := max (P.rem i) (maxPay P W i)

/-- The BPI deviation power `δ_c = ∑_{i ∈ N_c} d_i` (Definition 5). -/
def bpiPower (E : Election V C) (P : PaymentSystem V C) (W : Finset C) (c : C) : ℚ :=
  ∑ i ∈ approversIn E Finset.univ c, bpiPot P W i

/-- Definition 5: Bounded PAV Improvement via payment systems. -/
def BPIPay (E : Election V C) (W : Finset C) : Prop :=
  ∃ P, Supports E P W ∧ ∀ c ∉ W, bpiPower E P W c < quota E

/-- Definition 6: Bounded PAV Improvement, `∑_{i ∈ N_c} 1/(s_i + 1) < n/k` for every `c ∉ W`. -/
def BPI (E : Election V C) (W : Finset C) : Prop :=
  ∀ c ∉ W, ∑ i ∈ approversIn E Finset.univ c, (1 : ℚ) / (sat E W i + 1) < quota E

/-- Definition 7: Core+. -/
def CorePlus (E : Election V C) (W : Finset C) : Prop :=
  ∃ P, Supports E P W ∧ Capped E P W ∧ ∀ c ∉ W, bpiPower E P W c < quota E

/-- Definition 8: 2-Core+ (target level `2 s_i + 1`). -/
def TwoCorePlus (E : Election V C) (W : Finset C) : Prop :=
  ∃ P, Supports E P W ∧ Capped E P W ∧
    ∀ c ∉ W, ∑ i ∈ approversIn E Finset.univ c, devPot E P W i (2 * sat E W i + 1) < quota E

/-- Definition 10: FJR+ via payment systems. -/
def FJRPlus (E : Election V C) (W : Finset C) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ E.k →
    ∃ P, Supports E P W ∧ Capped E P W ∧ ∀ c ∉ W, devPower E P W ℓ c < quota E

/-- Definition 13: 2-FJR+ (target level `2ℓ` for the voters of `S_ℓ`). -/
def TwoFJRPlus (E : Election V C) (W : Finset C) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ E.k →
    ∃ P, Supports E P W ∧ Capped E P W ∧
      ∀ c ∉ W, ∑ i ∈ approversIn E (levelSet E W ℓ) c, devPot E P W i (2 * ℓ) < quota E

/-- The PAV score `∑_i H(s_i)`, with `H` the harmonic numbers. -/
def PAV (E : Election V C) (W : Finset C) : ℚ := ∑ i, harmonic (sat E W i)

/-- The uniform payment system at level `ℓ` (Lemma 1): a voter with `s_i < ℓ` pays `1/ℓ` to each
approved committee member and keeps `(ℓ - s_i)/ℓ`; any other voter keeps `1`. -/
def uniformLevel (E : Election V C) (W : Finset C) (ℓ : ℕ) : PaymentSystem V C where
  pay i c := if sat E W i < ℓ ∧ c ∈ E.approves i ∩ W then 1 / (ℓ : ℚ) else 0
  rem i := if sat E W i < ℓ then ((ℓ : ℚ) - sat E W i) / ℓ else 1

/-- The uniform payment system (Lemma 3): `r_i = p_{i,c} = 1/(s_i + 1)` for `c ∈ A_i ∩ W`. -/
def uniformBPI (E : Election V C) (W : Finset C) : PaymentSystem V C where
  pay i c := if c ∈ E.approves i ∩ W then 1 / ((sat E W i : ℚ) + 1) else 0
  rem i := 1 / ((sat E W i : ℚ) + 1)

end Casey2026


