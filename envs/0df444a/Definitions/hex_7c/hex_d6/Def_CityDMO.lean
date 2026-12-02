-- Prove2me | Definitions.hex_7c.hex_d6.Def_CityDMO
-- name    : CityDMO
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-01T12:16:11.144242+00:00
-- url     : https://prove2.me/theorems/7cd664d7-bc1e-5051-bc37-16716b0b0122
-- title:
--   One-round PIR and the DMO oblivious-transfer construction
-- statement:
--   A **one-round single-server PIR** for $n$-bit databases with $\ell$-bit answers consists of finite nonempty coin sets $R$ (client) and $S$ (server), a query set $Q$, and maps $\mathrm{query}:[n]\times R\to Q$, $\mathrm{answer}:\{0,1\}^n\times Q\times S\to\{0,1\}^\ell$ and $\mathrm{decode}:[n]\times R\times\{0,1\}^\ell\to\{0,1\}$. It is **perfectly correct** if $\mathrm{decode}(i,r,\mathrm{answer}(x,\mathrm{query}(i,r),s))=x_i$ for all $x,i,r,s$.
--
--   All probabilities are uniform counting probabilities over finite types. A **distinguisher** on inputs $I$ has a finite coin set $C$ and a map $C\times I\to\{0,1\}$. Its **PIR advantage** is
--   $$\mathrm{advPIR}(D)=\big|\Pr[D(c,(i,j),\mathrm{query}(i,r))=1]-\Pr[D(c,(i,j),\mathrm{query}(j,r))=1]\big|$$
--   over uniform coins $c$, a uniform ordered pair $i\neq j$, and uniform $r$.
--
--   **The DMO construction with $k$ runs.** The receiver with choice bit $\sigma$ picks, for each run $t$, a uniform pair $(i_t,j_t)$ of distinct indices and coins $r_t$, and sends $\mathrm{query}(i_t,r_t)$ with the ordered pair $(u_t,v_t)=(i_t,j_t)$ if $\sigma=0$ and $(j_t,i_t)$ if $\sigma=1$. The sender with bits $(b_0,b_1)$ draws a uniform database $x^{(t)}$ and coins $s_t$ per run, sends the answers $a_t$, and sends $c_0=b_0\oplus\bigoplus_t x^{(t)}_{u_t}$ and $c_1=b_1\oplus\bigoplus_t x^{(t)}_{v_t}$. The receiver outputs $c_\sigma\oplus\bigoplus_t\mathrm{decode}(i_t,r_t,a_t)$.
--
--   **Sender privacy** `advS` is the advantage of an arbitrary function of the receiver's view (its coins, the answers and $(c_0,c_1)$) in telling whether the unchosen bit is $0$ or $1$. **Receiver privacy** `advR` is the advantage of a distinguisher in telling the receiver's message for $\sigma=0$ from that for $\sigma=1$. The **hybrid reduction** $\mathrm{red}(D,t)$ embeds a PIR challenge $((i,j),q)$ into run $t$, samples runs $u<t$ with choice $1$ and runs $u>t$ with choice $0$ itself, and runs $D$. Finally $\delta(n,\ell)=(1-2^\ell/2^n)/(n-1)$, with natural subtraction in $n-1$.
-- source:
--   G. Di Crescenzo, T. Malkin, R. Ostrovsky, Single Database Private Information Retrieval Implies Oblivious Transfer, EUROCRYPT 2000, LNCS 1807, https://doi.org/10.1007/3-540-45539-6_10 (main theorem: non-trivial single-server PIR implies honest-but-curious 1-out-of-2 OT, via parallel runs and XOR). The explicit bound delta(n,l) and the fixed hybrid reduction are this formalization's quantitative form.

import Mathlib

/-!
# Single-server PIR implies oblivious transfer (Di Crescenzo–Malkin–Ostrovsky)

A one-round single-server PIR for `n`-bit databases with `ℓ`-bit answers, and the
DMO construction of honest-but-curious bit 1-out-of-2 OT from `k` parallel PIR runs.

All randomness is uniform over finite types. Receiver privacy is computational, so it is
stated through an explicit reduction `red` (fixed here, before any scheme or
distinguisher). Sender privacy is statistical and holds against unbounded receivers.
-/

namespace CityDMO

/-- An `n`-bit database. -/
abbrev DB (n : ℕ) := Fin n → Bool

/-- An `ℓ`-bit string. -/
abbrev Bits (ℓ : ℕ) := Fin ℓ → Bool

/-- Ordered pairs of distinct indices. -/
abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-- XOR of `k` bits. -/
def xorAll {k : ℕ} (f : Fin k → Bool) : Bool := (List.ofFn f).foldr xor false

/-- A one-round single-server PIR for `n`-bit databases whose server answer is `ℓ` bits.
The receiver with index `i` and coins `r` sends `query i r`; the server with database `x`
and coins `s` replies `answer x q s`; the receiver outputs `decode i r a`. -/
structure PIR (n ℓ : ℕ) where
  /-- Receiver coins. -/
  R : Type
  [fintypeR : Fintype R]
  [nonemptyR : Nonempty R]
  /-- Server coins. -/
  S : Type
  [fintypeS : Fintype S]
  [nonemptyS : Nonempty S]
  /-- Query messages. -/
  Q : Type
  query : Fin n → R → Q
  answer : DB n → Q → S → Bits ℓ
  decode : Fin n → R → Bits ℓ → Bool

attribute [instance] PIR.fintypeR PIR.nonemptyR PIR.fintypeS PIR.nonemptyS

namespace PIR

variable {n ℓ : ℕ} (P : PIR n ℓ)

/-- Perfect correctness. -/
def Correct : Prop :=
  ∀ (x : DB n) (i : Fin n) (r : P.R) (s : P.S), P.decode i r (P.answer x (P.query i r) s) = x i

end PIR

/-- A randomized distinguisher with coins `C` for inputs of type `I`. -/
structure Dist (I : Type) where
  C : Type
  [fintypeC : Fintype C]
  run : C → I → Bool

attribute [instance] Dist.fintypeC

/-- PIR privacy advantage of a distinguisher that sees a random pair `(i, j)` of distinct
indices and a query, which was made either for `i` or for `j`. -/
noncomputable def advPIR {n ℓ : ℕ} (P : PIR n ℓ) (D : Dist (Pair n × P.Q)) : ℝ :=
  |prob (fun w : D.C × Pair n × P.R => D.run w.1 (w.2.1, P.query w.2.1.1.1 w.2.2) = true) -
    prob (fun w : D.C × Pair n × P.R => D.run w.1 (w.2.1, P.query w.2.1.1.2 w.2.2) = true)|

/-! ## The DMO construction with `k` parallel PIR runs

Receiver with choice bit `σ`, for each run `t`: picks a random pair `p = (i, j)` of distinct
indices and PIR coins `r`, sends `query i r` together with the ordered pair `(i, j)` if
`σ = false` and `(j, i)` if `σ = true`. Sender with bits `(b₀, b₁)`, for each run `t`: picks
a random database `x_t` and server coins `s_t`, replies `answer x_t q_t s_t`; finally sends
`c₀ = b₀ ⊕ ⨁_t x_t[u_t]` and `c₁ = b₁ ⊕ ⨁_t x_t[v_t]` where `(u_t, v_t)` is the ordered pair
of run `t`. The receiver outputs `c_σ ⊕ ⨁_t decode i_t r_t a_t`. -/

/-- Receiver coins for one run. -/
abbrev RCoin {n ℓ : ℕ} (P : PIR n ℓ) := Pair n × P.R

/-- Sender coins for one run. -/
abbrev SCoin {n ℓ : ℕ} (P : PIR n ℓ) := DB n × P.S

/-- The ordered pair sent with choice bit `σ`. -/
def order {n : ℕ} (σ : Bool) (p : Pair n) : Fin n × Fin n :=
  if σ then (p.1.2, p.1.1) else p.1

/-- The receiver's message in one run. -/
def rmsg {n ℓ : ℕ} (P : PIR n ℓ) (σ : Bool) (w : RCoin P) : P.Q × (Fin n × Fin n) :=
  (P.query w.1.1.1 w.2, order σ w.1)

/-- The server's PIR answer in one run. -/
def ans {n ℓ : ℕ} (P : PIR n ℓ) (w : RCoin P) (v : SCoin P) : Bits ℓ :=
  P.answer v.1 (P.query w.1.1.1 w.2) v.2

/-- The sender's masked bits `(c₀, c₁)`. -/
def masks {n ℓ k : ℕ} (P : PIR n ℓ) (σ b₀ b₁ : Bool) (w : Fin k → RCoin P)
    (v : Fin k → SCoin P) : Bool × Bool :=
  (xor b₀ (xorAll fun t => (v t).1 (order σ (w t).1).1),
   xor b₁ (xorAll fun t => (v t).1 (order σ (w t).1).2))

/-- The receiver's output. -/
def output {n ℓ k : ℕ} (P : PIR n ℓ) (σ b₀ b₁ : Bool) (w : Fin k → RCoin P)
    (v : Fin k → SCoin P) : Bool :=
  let c := masks P σ b₀ b₁ w v
  xor (if σ then c.2 else c.1) (xorAll fun t => P.decode (w t).1.1.1 (w t).2 (ans P (w t) (v t)))

/-- The honest receiver's view, excluding `σ`: its coins, the PIR answers, and `(c₀, c₁)`. -/
abbrev RView {n ℓ : ℕ} (P : PIR n ℓ) (k : ℕ) := (Fin k → RCoin P) × (Fin k → Bits ℓ) × Bool × Bool

/-- The receiver's view when it has choice `σ`, the chosen bit is `b`, and the other bit
is `b'`. -/
def rview {n ℓ k : ℕ} (P : PIR n ℓ) (σ b b' : Bool) (w : Fin k → RCoin P)
    (v : Fin k → SCoin P) : RView P k :=
  (w, (fun t => ans P (w t) (v t)),
    if σ then masks P σ b' b w v else masks P σ b b' w v)

/-- Sender privacy advantage of an unbounded receiver `A` with choice `σ` and chosen bit
`b`: how well it tells whether the other bit is `false` or `true`. -/
noncomputable def advS {n ℓ k : ℕ} (P : PIR n ℓ) (σ b : Bool) (A : RView P k → Bool) : ℝ :=
  |prob (fun u : (Fin k → RCoin P) × (Fin k → SCoin P) => A (rview P σ b false u.1 u.2) = true) -
    prob (fun u : (Fin k → RCoin P) × (Fin k → SCoin P) => A (rview P σ b true u.1 u.2) = true)|

/-- Receiver privacy advantage of a distinguisher that sees the receiver's message
(the sender's own inputs and coins are independent of it, so a distinguisher can sample
them itself). -/
noncomputable def advR {n ℓ k : ℕ} (P : PIR n ℓ) (D : Dist (Fin k → P.Q × (Fin n × Fin n))) :
    ℝ :=
  |prob (fun u : D.C × (Fin k → RCoin P) => D.run u.1 (fun t => rmsg P false (u.2 t)) = true) -
    prob (fun u : D.C × (Fin k → RCoin P) => D.run u.1 (fun t => rmsg P true (u.2 t)) = true)|

/-- The hybrid receiver message: runs `u < t` use choice `true`, the others choice `false`. -/
def hyb {n ℓ k : ℕ} (P : PIR n ℓ) (t : ℕ) (w : Fin k → RCoin P) : Fin k → P.Q × (Fin n × Fin n) :=
  fun u => rmsg P (decide (u.val < t)) (w u)

/-- The hybrid reduction for run `t`: given a challenge `(p, q)`, it places `(q, p)` in run
`t`, samples the other runs itself as in the hybrid message, and runs `D`. -/
def red {n ℓ k : ℕ} (P : PIR n ℓ) (D : Dist (Fin k → P.Q × (Fin n × Fin n))) (t : Fin k) :
    Dist (Pair n × P.Q) where
  C := D.C × (Fin k → RCoin P)
  run c z := D.run c.1 (Function.update (hyb P t.val c.2) t (z.2, z.1.1))

/-- The guessing bound `δ(n, ℓ) = (1 - 2^ℓ / 2^n) / (n - 1)` (with natural subtraction in
`n - 1`, so `δ = 0` for `n ≤ 1`). -/
noncomputable def δ (n ℓ : ℕ) : ℝ := (1 - (2 : ℝ) ^ ℓ / (2 : ℝ) ^ n) / ((n - 1 : ℕ) : ℝ)

end CityDMO


