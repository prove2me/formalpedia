-- Prove2me | Definitions.hex_06.hex_64.Def_QReverseShannon_Classical
-- name    : QReverseShannon_Classical
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:38:09.814097+00:00
-- url     : https://prove2.me/theorems/06649b86-8362-5dcc-bce0-a519e34a3f7d
-- title:
--   Classical channels, $I(X;Y)$, $C(\mathcal N)$, Wyner auxiliaries and the classical resource calculus
-- statement:
--   A discrete memoryless channel is a stochastic kernel $\mathcal N(y|x)$ on finite alphabets. $I(X;Y)=H(X)+H(Y)-H(XY)$, $H(Y|X)=H(XY)-H(X)$ in bits, and $C(\mathcal N)=\max_pI(X;Y)$ (Eq. (1)). A Wyner auxiliary is a joint law of $(X,W,Y)$ on a finite $W$ with $(X,Y)$-marginal $p(x)\mathcal N(y|x)$ and $I(X;Y|W)=0$. $I(X;W)$ and $I(XY;W)$ are its informations.
--
--   A classical protocol uses $c_b$ forward cbits, $r_b$ uniform shared bits and $m$ parallel uses of a source channel, whose outputs go to Bob (and also to Alice under feedback). Alice's first stage maps her input and the shared bits to a memory and the channel inputs. Her second stage maps the memory and the channel outputs (under feedback) to the message and her output. Bob maps the channel outputs, the message and the shared bits to his output. A target block has a relative input part with fixed law $\pi$ and a worst-case part. The error is the $\ell_1$ distance of the joint laws of input and outputs, for every worst-case input. $\beta\le\alpha$ means: for all $\varepsilon,\delta>0$ and all large $n$ there are $\eta>0$ (which may depend on $n$) and a protocol with at most $\lceil(1+\delta)nc\rceil$ cbits, $\lceil(1+\delta)nr\rceil$ rbits and $\lceil(1+\delta)n\rceil$ channel uses achieves an $n$-block of $\beta$ within $\varepsilon$, for every implementation of the channel uses that is $\eta$-accurate (on $p^{\otimes m}$ for a relative source, on every input otherwise). Targets: $\langle\mathcal N\rangle$, $\langle\mathcal N:p\rangle$ ($n$ uses, Bob outputs $y^n$), $\langle\mathcal N_F\rangle$, $\langle\mathcal N_F:p\rangle$ (Alice also outputs a copy of $y^n$), and $c[c\to c]+r[cc]$.
--
--   **Formalization Note.** Every resource of the classical calculus is forward-directed, so one-way protocols are general. For a worst-case source, $\eta$-robustness is equivalent to exact use, since post-processing does not increase $\ell_1$ distance; because $\eta$ may depend on $n$, a relative source $\langle\mathcal N:p\rangle$ is used exactly on the support of $p^{\otimes m}$ (a tolerance fixed before $n$ would make the paper's own $\langle\mathcal N:p\rangle\ge I(X;Y)_p[c\to c]$, p. 3, false).
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Eq. (1), p. 2; Sec. I-B, p. 3; Theorem 1, pp. 6-7

import Mathlib
import Definitions.hex_0a.hex_1a.Def_FuchsVdGraaf_entropy

/-!
# Classical channels, entropies, `C(N)`, Wyner auxiliaries, and the classical resource calculus

Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5:

* Eq. (1), p. 2: `C(N) = max_p I(X;Y) = max_p {H(X) + H(Y) − H(XY)}`.
* Sec. I-B, p. 3: `[cc]` "bits of shared randomness (rbits)", `[c → c]` "uses of noiseless classical
  bit channels (cbits)"; the relative resource `⟨N : p⟩` "whose asymptotic accuracy is guaranteed
  or required only when n uses of N are fed an input of the form `ρ^{⊗n}`"; "The classical version
  of a passive feedback channel has Alice obtain a copy of Bob's output `Y = N(X)`. We denote this
  form of channel by `N_F`." Reducibility: "for any ε, δ > 0 and for all sufficiently large n,
  n(1 + δ) copies of α can be transformed into n copies of β with overall error < ε".
* Theorem 1, p. 6: "Let N be a discrete memoryless classical channel with input X … `⟨N : X⟩ ≤
  c[c → c] + r[cc]` if and only if there exists a random variable W with `I(X; Y|W) = 0`, such that
  `c ≥ I(X; W)` and `c + r ≥ I(XY; W)`."

Distributions are functions to `ℝ` (nonnegative, summing to 1), channels are stochastic kernels,
entropy is the published Shannon entropy in bits. The classical error is the `ℓ₁` (total
variation, unhalved) distance of the joint law of input and outputs: under `p^{⊗n}` for a relative
resource, for every input for a worst-case one.
-/

namespace QReverseShannon

/-- A probability distribution on a finite set. -/
def IsDist {X : Type} [Fintype X] (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- A stochastic kernel (classical channel) `K(y|x) = K x y`. -/
def IsStoch {X Y : Type} [Fintype Y] (K : X → Y → ℝ) : Prop := ∀ x, IsDist (K x)

/-- Shannon entropy in bits (the published `FuchsVdGraaf.entropy`). -/
noncomputable def Hs {X : Type} [Fintype X] (p : X → ℝ) : ℝ := FuchsVdGraaf.entropy p

section Channel

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Joint law of `(X, Y)`, `p(x) N(y|x)`. -/
def jointXY (p : X → ℝ) (N : X → Y → ℝ) : X × Y → ℝ := fun q => p q.1 * N q.1 q.2

/-- Output law of `Y = N(X)`. -/
def outY (p : X → ℝ) (N : X → Y → ℝ) : Y → ℝ := fun y => ∑ x, p x * N x y

/-- `I(X;Y) = H(X) + H(Y) − H(XY)`. -/
noncomputable def mutXY (p : X → ℝ) (N : X → Y → ℝ) : ℝ :=
  Hs p + Hs (outY p N) - Hs (jointXY p N)

/-- `H(Y)`. -/
noncomputable def entY (p : X → ℝ) (N : X → Y → ℝ) : ℝ := Hs (outY p N)

/-- `H(Y|X) = H(XY) − H(X)`. -/
noncomputable def condYX (p : X → ℝ) (N : X → Y → ℝ) : ℝ := Hs (jointXY p N) - Hs p

/-- **Shannon capacity** `C(N) = max_p I(X;Y)` (Eq. (1)); bounded by `log|Y|`, attained. -/
noncomputable def capC (N : X → Y → ℝ) : ℝ := sSup {v | ∃ p, IsDist p ∧ v = mutXY p N}

/-- `max_p H(Y)`. -/
noncomputable def maxHY (N : X → Y → ℝ) : ℝ := sSup {v | ∃ p, IsDist p ∧ v = entY p N}

/-- A **Wyner auxiliary** for `(p, N)` (Theorem 1(c)): a joint law `π` of `(X, W, Y)` on a finite
alphabet `W` whose `(X,Y)` marginal is `p(x)N(y|x)` and with `I(X;Y|W) = 0`. -/
def IsWynerAux {W : Type} [Fintype W] (p : X → ℝ) (N : X → Y → ℝ) (π : X × W × Y → ℝ) : Prop :=
  IsDist π ∧ (∀ x y, ∑ w, π (x, w, y) = p x * N x y) ∧
    Hs (fun q : X × W => ∑ y, π (q.1, q.2, y)) + Hs (fun q : W × Y => ∑ x, π (x, q.1, q.2)) -
      Hs π - Hs (fun w : W => ∑ x, ∑ y, π (x, w, y)) = 0

/-- `I(X;W)` of a joint law `π` of `(X, W, Y)`. -/
noncomputable def mutXW {W : Type} [Fintype W] (π : X × W × Y → ℝ) : ℝ :=
  Hs (fun x : X => ∑ w, ∑ y, π (x, w, y)) + Hs (fun w : W => ∑ x, ∑ y, π (x, w, y)) -
    Hs (fun q : X × W => ∑ y, π (q.1, q.2, y))

/-- `I(XY;W)` of a joint law `π` of `(X, W, Y)`. -/
noncomputable def mutXYW {W : Type} [Fintype W] (π : X × W × Y → ℝ) : ℝ :=
  Hs (fun q : X × Y => ∑ w, π (q.1, w, q.2)) + Hs (fun w : W => ∑ x, ∑ y, π (x, w, y)) - Hs π

end Channel

/-! ## Classical protocols -/

/-- A **classical protocol** with forward communication only, using `cb` forward cbits, `rb` shared
random bits and `m` parallel uses of a source channel `U → V` (its outputs go to Bob; Alice sees
them too when the source channel has feedback). Alice's first stage maps her input and the shared
bits to a memory and the channel inputs; her second stage maps her memory and the channel outputs
to the message and her output; Bob maps the channel outputs, the message and the shared bits to
his output. Local randomness is built into the stochastic kernels. -/
structure CProto (XI YA YB U V : Type) (m cb rb : ℕ) where
  MemA : Type
  [fMem : Fintype MemA]
  [dMem : DecidableEq MemA]
  K1 : XI × (Fin rb → Bool) → MemA × (Fin m → U) → ℝ
  K2 : MemA × (Fin m → V) → (Fin cb → Bool) × YA → ℝ
  KB : (Fin m → V) × (Fin cb → Bool) × (Fin rb → Bool) → YB → ℝ

attribute [instance] CProto.fMem CProto.dMem

/-- The law `P(y_A, y_B | x)` of the outputs given the input, when the `m` channel uses are
implemented by the kernel `Wk`. -/
noncomputable def CProto.law {XI YA YB U V : Type} [Fintype U] [Fintype V] {m cb rb : ℕ}
    (P : CProto XI YA YB U V m cb rb) (Wk : (Fin m → U) → (Fin m → V) → ℝ) (x : XI)
    (y : YA × YB) : ℝ :=
  ∑ s : Fin rb → Bool, (1 / 2 ^ rb : ℝ) * ∑ mu : P.MemA × (Fin m → U), P.K1 (x, s) mu *
    ∑ v : Fin m → V, Wk mu.2 v * ∑ msg : Fin cb → Bool, P.K2 (mu.1, v) (msg, y.1) * P.KB (v, msg, s) y.2

/-- A classical **target** block: Alice's input `XF × XA`, the `XF` part distributed according to
the fixed law `π` (relative resource) and the `XA` part arbitrary (worst case), Alice's output
`YA`, Bob's output `YB`, and the ideal kernel `T`. -/
structure CTarget where
  XF : Type
  XA : Type
  YA : Type
  YB : Type
  [fXF : Fintype XF]
  [fXA : Fintype XA]
  [fYA : Fintype YA]
  [fYB : Fintype YB]
  π : XF → ℝ
  T : XF × XA → YA × YB → ℝ

attribute [instance] CTarget.fXF CTarget.fXA CTarget.fYA CTarget.fYB

/-- Error at most `ε`: for every worst-case input `x_A`, the `ℓ₁` distance between the joint laws
of `(X_F, Y_A, Y_B)` under the protocol and the ideal kernel, `X_F ∼ π`. -/
def CTarget.ErrLE (T : CTarget) (L : T.XF × T.XA → T.YA × T.YB → ℝ) (ε : ℝ) : Prop :=
  ∀ xa : T.XA, ∑ xf, ∑ y, |T.π xf * (L (xf, xa) y - T.T (xf, xa) y)| ≤ ε

/-- A classical **source**: `uses` (rate 1) of a source channel `Nsrc : U → V`, with feedback to
Alice when `fb`, relative to the input law `rel` (or worst case), plus `c` forward cbits and `r`
rbits (rates read through `⌈·⌉₊`). -/
structure CSource where
  U : Type
  V : Type
  [fU : Fintype U]
  [fV : Fintype V]
  Nsrc : U → V → ℝ
  uses : Bool
  fb : Bool
  rel : Option (U → ℝ)
  c : ℝ
  r : ℝ

attribute [instance] CSource.fU CSource.fV

/-- The channel uses of the block: `⌈(1+δ)n⌉` if the source has a channel, else none. -/
noncomputable def CSource.m (α : CSource) (δ : ℝ) (n : ℕ) : ℕ :=
  if α.uses then ⌈(1 + δ) * n⌉₊ else 0

/-- `Wk` implements the `m` source channel uses within `η`: on the input law `rel^{⊗m}` (`ℓ₁`
distance of the joint input–output laws) for a relative source, on every input otherwise. -/
def CSource.Accurate (α : CSource) (m : ℕ) (Wk : (Fin m → α.U) → (Fin m → α.V) → ℝ) (η : ℝ) : Prop :=
  match α.rel with
  | some p => ∑ u, ∑ v, |(∏ j, p (u j)) * (Wk u v - ∏ j, α.Nsrc (u j) (v j))| ≤ η
  | none => ∀ u, ∑ v, |Wk u v - ∏ j, α.Nsrc (u j) (v j)| ≤ η

/-- **Classical asymptotic reducibility** `β ≤ α`: for every `ε, δ > 0` and all large `n` there are a
tolerance `η > 0` (which may depend on `n`, so that exact copies of `α` are what is used; p. 3:
"n(1 + δ) copies of α") and some protocol on `n(1+δ)` copies of `α` (at most `⌈(1+δ)nc⌉` cbits and
`⌈(1+δ)nr⌉` rbits, `⌈(1+δ)n⌉` channel uses) produces an admissible block of `β` within `ε` for
**every** implementation of the channel uses that is `η`-accurate (exact uses being the case of a
worst-case source; a relative source is only guaranteed on its input law). Without feedback,
Alice's second stage does not see the channel outputs. -/
def CReduces (α : CSource) (β : ℕ → CTarget → Prop) : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ η > (0 : ℝ), ∃ T : CTarget, β n T ∧
    ∃ (cb rb : ℕ) (P : CProto (T.XF × T.XA) T.YA T.YB α.U α.V (α.m δ n) cb rb),
      cb ≤ ⌈(1 + δ) * n * α.c⌉₊ ∧ rb ≤ ⌈(1 + δ) * n * α.r⌉₊ ∧
      IsStoch P.K1 ∧ IsStoch P.K2 ∧ IsStoch P.KB ∧
      (α.fb = false → ∀ mem v v', P.K2 (mem, v) = P.K2 (mem, v')) ∧
      ∀ Wk, IsStoch Wk → α.Accurate (α.m δ n) Wk η → T.ErrLE (P.law Wk) ε

/-! ## Sources and targets -/

/-- The standard source `c[c→c] + r[cc]`. -/
def stdSrcC (c r : ℝ) : CSource where
  U := Unit
  V := Unit
  Nsrc := fun _ _ => 1
  uses := false
  fb := false
  rel := none
  c := c
  r := r

/-- The channel source `⟨N⟩`, `⟨N_F⟩` (`fb`), `⟨N : p⟩`, `⟨N_F : p⟩` (`rel = some p`), plus
`r[cc]`. -/
def chanSrcC {X Y : Type} [Fintype X] [Fintype Y] (N : X → Y → ℝ) (fb : Bool) (rel : Option (X → ℝ))
    (r : ℝ) : CSource where
  U := X
  V := Y
  Nsrc := N
  uses := true
  fb := fb
  rel := rel
  c := 0
  r := r

/-- The target `c[c→c] + r[cc]`: `⌈nc⌉` bits from Alice to Bob and `⌈nr⌉` uniform shared bits
(Alice's copy equal to Bob's). -/
noncomputable def stdTgtC (c r : ℝ) : ℕ → CTarget → Prop :=
  fun n T => T =
    { XF := Unit
      XA := Fin ⌈n * c⌉₊ → Bool
      YA := Fin ⌈n * r⌉₊ → Bool
      YB := (Fin ⌈n * c⌉₊ → Bool) × (Fin ⌈n * r⌉₊ → Bool)
      π := fun _ => 1
      T := fun x y => if y.2.1 = x.2 ∧ y.1 = y.2.2 then (1 / 2 ^ ⌈n * r⌉₊ : ℝ) else 0 }

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The target `⟨N⟩` (`rel = none`, worst case over `x^n`) or `⟨N : p⟩` (`rel = some p`, inputs
`p^{⊗n}`): `n` uses, Bob outputs `y^n`. -/
noncomputable def chanTgtC (N : X → Y → ℝ) (rel : Option (X → ℝ)) : ℕ → CTarget → Prop :=
  fun n T => match rel with
  | some p => T =
      { XF := Fin n → X, XA := Unit, YA := Unit, YB := Fin n → Y, π := fun x => ∏ j, p (x j)
        T := fun x y => ∏ j, N (x.1 j) (y.2 j) }
  | none => T =
      { XF := Unit, XA := Fin n → X, YA := Unit, YB := Fin n → Y, π := fun _ => 1
        T := fun x y => ∏ j, N (x.2 j) (y.2 j) }

/-- The feedback target `⟨N_F⟩` / `⟨N_F : p⟩`: as `chanTgtC`, and Alice outputs a copy of `y^n`. -/
noncomputable def chanFTgtC (N : X → Y → ℝ) (rel : Option (X → ℝ)) : ℕ → CTarget → Prop :=
  fun n T => match rel with
  | some p => T =
      { XF := Fin n → X, XA := Unit, YA := Fin n → Y, YB := Fin n → Y, π := fun x => ∏ j, p (x j)
        T := fun x y => if y.1 = y.2 then ∏ j, N (x.1 j) (y.2 j) else 0 }
  | none => T =
      { XF := Unit, XA := Fin n → X, YA := Fin n → Y, YB := Fin n → Y, π := fun _ => 1
        T := fun x y => if y.1 = y.2 then ∏ j, N (x.2 j) (y.2 j) else 0 }

end QReverseShannon


