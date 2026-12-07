-- Prove2me | Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA
-- name    : LocalDecodersFT_ToricCA
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:39.080064+00:00
-- url     : https://prove2.me/theorems/a663ebb4-84dc-5341-acdb-eb8efdcbbdc2
-- title:
--   The toric-code CA decoder (Algorithm 2), worldlines, the northeast half-ball, and the surface-code patch
-- statement:
--   **Toric-code decoder on $\mathbb Z^2$** (Algorithm 2). The site $r$ carries the check $s(r)$ and the qubits $e_x(r)$ (edge $r-\hat x\to r$) and $e_y(r)$ (edge $r-\hat y\to r$). Thus $s(r)=u_x(r)\oplus u_x(r+\hat x)\oplus u_y(r)\oplus u_y(r+\hat y)$. There are three message channels $m_{ij}$, $(i,j)\in\{(0,0),(1,0),(0,1)\}$, and $m_{ij}$ grows in the direction $((-1)^i\hat x,(-1)^j\hat y)$. The Toom vote $\mathrm{ToomVote}(i,j,r)$ is the majority of $m_{ij}$ at $r$, $r+(-1)^{i+1}\hat x$ and $r+(-1)^{j+1}\hat y$. In one step with clock value $c$:
--   1. a defect sets all three messages at its site. If $c=0$ it moves left when some $m_{0j}(r-\hat x)=1$, and otherwise down when some $m_{i0}(r-\hat y)=1$;
--   2. at a defect-free site, an absent message grows from either growth source when $c\in\{0,\dots,q-2\}$. A present $m_{00}$ survives iff its Toom vote is $1$. A present $m_{01}$ or $m_{10}$ survives iff its own Toom vote is $1$, or $m_{00}$ is present and survives its vote;
--   3. every site receiving a defect sets all messages.
--
--   **Worldlines** (p. 40). A moving defect continues iff it is the only one entering an empty or vacated site. A stationary defect continues iff zero or two defects enter. Otherwise both worldlines end.
--
--   **Half-ball** (p. 41-42). $B^{\nearrow}_\rho(x)=B_\rho(x)\cap\{x':x'_2-x_2\ge-(x'_1-x_1)\}$, with sectors $B^{\nearrow}_{\rho,10}$ ($x'_1\le x_1$) and $B^{\nearrow}_{\rho,01}$ ($x'_2\le x_2$). It is *filled* if it lies in $\operatorname{supp} m$ and its sectors lie in $\operatorname{supp} m_{10}$ and $\operatorname{supp} m_{01}$ respectively.
--
--   **Surface-code patch** (Section 5.3). This is the unrotated $L\times L$ patch with checks $[1,L-1]\times[1,L]$, horizontal qubits $[1,L]^2$ and vertical qubits $[1,L-1]\times[2,L]$. The decoded defects condense at the $\pm x$ boundaries. The splitting step uses a vertical cut at $x=\lfloor L/2\rfloor$ and acts row by row as for the chain.
--
--   **Formalization Note** The general-$q$ growth rule printed on p. 38 is used; for $q=3$ it is Algorithm 2. The patch geometry is a reading of footnote 11: the paper does not draw the patch.
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Section 5.1, Algorithm 2, pp. 36-39; association rules p. 40; half-ball pp. 41-42; Section 5.3, p. 45

import Mathlib

/-!
The code-capacity toric-code CA decoder (Selub, Bhardwaj, Lake, arXiv:2609.11457v2, Section 5.1,
Algorithm 2, pp. 36-39), its defect worldlines (association rules, p. 40), the northeast
half-ball and its sectors (p. 41-42), and the open-boundary (surface-code) version with the
splitting step (Section 5.3, p. 45).

The lattice is `Λ = ℤ²`. At site `r` sit the check `s(r)` and the two qubits `e_x(r)` (on the
horizontal edge from `r − x̂` to `r`) and `e_y(r)` (on the vertical edge from `r − ŷ` to `r`), so
`s(r) = u_x(r) ⊕ u_x(r + x̂) ⊕ u_y(r) ⊕ u_y(r + ŷ)` for the total `X`-error `u = E ⊕ e`; flipping
`e_x(r)` moves a defect from `r` to `r − x̂`, flipping `e_y(r)` moves it from `r` to `r − ŷ`.
The clock is global, `c(t) = t mod q`.
-/

namespace LocalDecodersFT

/-- A site of `ℤ²`. -/
abbrev Z2 := ℤ × ℤ

/-- The unit vector `x̂`. -/
def xhat : Z2 := (1, 0)
/-- The unit vector `ŷ`. -/
def yhat : Z2 := (0, 1)

/-- The `ℓ¹` distance on `ℤ²`. -/
def z2dist (a b : Z2) : ℕ := (a.1 - b.1).natAbs + (a.2 - b.2).natAbs

/-- The three message channels `m_{ij}`, `(i, j) ∈ ℳ₂ = {0,1}² ∖ {(1,1)}` (p. 36); `m_{ij}`
propagates in the direction `((−1)^i x̂, (−1)^j ŷ)`. -/
inductive Chan
  | c00
  | c10
  | c01
  deriving DecidableEq

namespace Chan

instance : Fintype Chan where
  elems := {c00, c10, c01}
  complete := by intro x; cases x <;> simp

/-- The first index `i` of `m_{ij}`. -/
def i : Chan → ℕ
  | c00 => 0
  | c10 => 1
  | c01 => 0

/-- The second index `j` of `m_{ij}`. -/
def j : Chan → ℕ
  | c00 => 0
  | c10 => 0
  | c01 => 1

/-- The first growth source `r + (−1)^{i+1} x̂` of channel `(i, j)` at `r` (p. 38). -/
def srcX (ch : Chan) (r : Z2) : Z2 := if ch.i = 0 then r - xhat else r + xhat

/-- The second growth source `r + (−1)^{j+1} ŷ` of channel `(i, j)` at `r` (p. 38). -/
def srcY (ch : Chan) (r : Z2) : Z2 := if ch.j = 0 then r - yhat else r + yhat

end Chan

/-- A configuration of the toric-code decoder on `ℤ²` (p. 36): the initial `X`-error
configuration `(E_x, E_y)`, the correction channels `(e_x, e_y)` and the three message channels.
The syndrome channel is the syndrome of `E ⊕ e`; the clock is global. -/
@[ext]
structure ToricState where
  Ex : Z2 → ZMod 2
  Ey : Z2 → ZMod 2
  ex : Z2 → ZMod 2
  ey : Z2 → ZMod 2
  m : Chan → Z2 → Bool

namespace ToricState

/-- Syndrome channel `s(r) = u_x(r) ⊕ u_x(r + x̂) ⊕ u_y(r) ⊕ u_y(r + ŷ)`, `u = E ⊕ e`. -/
def s (st : ToricState) (r : Z2) : ZMod 2 :=
  (st.Ex r + st.ex r) + (st.Ex (r + xhat) + st.ex (r + xhat)) +
    (st.Ey r + st.ey r) + (st.Ey (r + yhat) + st.ey (r + yhat))

/-- The default initial configuration with initial errors `(E_x, E_y)` (p. 20). -/
def init (Ex Ey : Z2 → ZMod 2) : ToricState := ⟨Ex, Ey, 0, 0, fun _ _ => false⟩

/-- Some message is non-trivial at `r`: `r ∈ supp m`. -/
def anyMsg (st : ToricState) (r : Z2) : Prop := ∃ ch, st.m ch r = true

/-- `ToomVote(i, j, r) = Maj(m_{ij}(r), m_{ij}(r + (−1)^{i+1} x̂), m_{ij}(r + (−1)^{j+1} ŷ))`
(p. 38). -/
def toom (st : ToricState) (ch : Chan) (r : Z2) : Bool :=
  (st.m ch r && st.m ch (ch.srcX r)) || (st.m ch r && st.m ch (ch.srcY r)) ||
    (st.m ch (ch.srcX r) && st.m ch (ch.srcY r))

/-- Leftward move indicator `ℓ(r, t) = [s(r) = 1 ∧ ∃ j, m_{0j}(r − x̂) = 1 ∧ c = 0]` (p. 38),
for a syndrome function `S` (the toric syndrome, or the patch syndrome of Section 5.3). -/
def movesLeftS (S : Z2 → ZMod 2) (st : ToricState) (clk : ℕ) (r : Z2) : Prop :=
  S r = 1 ∧ clk = 0 ∧ (st.m .c00 (r - xhat) = true ∨ st.m .c01 (r - xhat) = true)

/-- Downward move indicator `[s(r) = 1 ∧ ∃ i, m_{i0}(r − ŷ) = 1 ∧ ¬ℓ(r, t) ∧ c = 0]` (p. 38). -/
def movesDownS (S : Z2 → ZMod 2) (st : ToricState) (clk : ℕ) (r : Z2) : Prop :=
  S r = 1 ∧ clk = 0 ∧ ¬ st.movesLeftS S clk r ∧
    (st.m .c00 (r - yhat) = true ∨ st.m .c10 (r - yhat) = true)

/-- Site `r` receives an incoming defect (`r ∈ S_inc`). -/
def incomingS (S : Z2 → ZMod 2) (st : ToricState) (clk : ℕ) (r : Z2) : Prop :=
  st.movesLeftS S clk (r + xhat) ∨ st.movesDownS S clk (r + yhat)

/-- Leftward move indicator for the toric syndrome. -/
def movesLeft (st : ToricState) (clk : ℕ) (r : Z2) : Prop := st.movesLeftS st.s clk r

/-- Downward move indicator for the toric syndrome. -/
def movesDown (st : ToricState) (clk : ℕ) (r : Z2) : Prop := st.movesDownS st.s clk r

/-- Incoming-defect indicator for the toric syndrome. -/
def incoming (st : ToricState) (clk : ℕ) (r : Z2) : Prop := st.incomingS st.s clk r

end ToricState

open Classical in
/-- One synchronous update of Algorithm 2 (p. 39) with clock period `q` at a step whose clock
value is `clk = t mod q`. Messages grow (condition (iii)) when `clk ∈ {0, …, q−2}` (the
general-`q` convention printed on p. 38; for `q = 3` this is `clk ∈ {0, 1}` as in Algorithm 2).
* defect sites (`s(r) = 1`) set all three messages; if `clk = 0` the defect moves left if some
  `m_{0j}(r − x̂) = 1`, else down if some `m_{i0}(r − ŷ) = 1`;
* at defect-free sites, an absent message grows from either growth source when the clock allows;
  a present `m_{00}` survives iff its Toom vote is `1`; a present `m_{01}` or `m_{10}` survives iff
  its Toom vote is `1` or (`m_{00}(r) = 1` and the `m_{00}` Toom vote is `1`);
* every site receiving an incoming defect sets all three messages. -/
noncomputable def toricStepWith (q clk : ℕ) (S : Z2 → ZMod 2) (st : ToricState) : ToricState where
  Ex := st.Ex
  Ey := st.Ey
  ex := fun r => st.ex r + if st.movesLeftS S clk r then 1 else 0
  ey := fun r => st.ey r + if st.movesDownS S clk r then 1 else 0
  m := fun ch r =>
    if S r = 1 ∨ st.incomingS S clk r then true
    else if st.m ch r = false then
      (st.m ch (ch.srcX r) || st.m ch (ch.srcY r)) && decide (clk + 2 ≤ q)
    else if ch = .c00 then st.toom .c00 r
    else st.toom ch r || (st.m .c00 r && st.toom .c00 r)

/-- Algorithm 2 with the toric syndrome. -/
noncomputable def toricStepClk (q clk : ℕ) (st : ToricState) : ToricState :=
  toricStepWith q clk st.s st

/-- The update of Algorithm 2 from time `t` to `t + 1` (clock value `t mod q`). -/
noncomputable def toricStep (q t : ℕ) (st : ToricState) : ToricState :=
  toricStepClk q (t % q) st

/-- The run of the toric-code decoder started from configuration `st` at absolute time `t₀`
(equal to `st` for times `≤ t₀`). -/
noncomputable def toricRunFrom (q : ℕ) (st : ToricState) (t0 : ℕ) : ℕ → ToricState
  | 0 => st
  | τ + 1 => if τ < t0 then st else toricStep q τ (toricRunFrom q st t0 τ)

/-- The run from the default initial configuration with initial errors `(E_x, E_y)`. -/
noncomputable def toricRun (q : ℕ) (Ex Ey : Z2 → ZMod 2) : ℕ → ToricState :=
  toricRunFrom q (ToricState.init Ex Ey) 0

/-- The indicator of a finite set of sites. -/
noncomputable def z2Indicator (S : Finset Z2) : Z2 → ZMod 2 :=
  by classical exact fun r => if r ∈ S then 1 else 0

/-- Number of growth opportunities `N(t, t') = |{τ ∈ [t, t'−1] : c(τ) ∈ {0, 1}}|` for the clock
`c(τ) = τ mod 3` (Lemma 5.5, p. 41). -/
def toricGrowthOpp (t t' : ℕ) : ℕ := ((Finset.Ico t t').filter fun τ => τ % 3 ≤ 1).card

/-! ### Defect worldlines (association rules, p. 40) -/

namespace ToricState

/-- Position of the defect at `r` after a step with clock value `clk`. -/
noncomputable def next (st : ToricState) (clk : ℕ) (r : Z2) : Z2 := by
  classical exact
    if st.movesLeft clk r then r - xhat else if st.movesDown clk r then r - yhat else r

/-- The defect at `r` stays at its site. -/
def stays (st : ToricState) (clk : ℕ) (r : Z2) : Prop :=
  st.s r = 1 ∧ ¬ st.movesLeft clk r ∧ ¬ st.movesDown clk r

/-- The worldline of the defect at `r` continues through the step (association rules, p. 40):
* a moving defect continues iff it is the only defect to move into its target site and the
  target site is unoccupied or its occupant simultaneously moves;
* a stationary defect continues iff either no defect or two defects enter its site;
otherwise (two defects entering the same site, or one defect entering a site occupied by a
stationary defect) the worldline terminates. -/
def survives (st : ToricState) (clk : ℕ) (r : Z2) : Prop :=
  (st.movesLeft clk r ∧ ¬ st.stays clk (r - xhat) ∧ ¬ st.movesDown clk (r - xhat + yhat)) ∨
  (st.movesDown clk r ∧ ¬ st.stays clk (r - yhat) ∧ ¬ st.movesLeft clk (r - yhat + xhat)) ∨
  (st.stays clk r ∧ (st.movesLeft clk (r + xhat) ↔ st.movesDown clk (r + yhat)))

end ToricState

/-- `X` is a **defect worldline** of the run `run` (clock period `q`), alive at (at least) the
times `0, 1, …, T` (p. 40): `X(0)` is a defect at time `0`, and for every `t < T` the defect at
`X(t)` survives the step from `t` to `t+1` under the association rules and is then at
`X(t+1)`. -/
def IsToricWorldline (q : ℕ) (run : ℕ → ToricState) (X : ℕ → Z2) (T : ℕ) : Prop :=
  (run 0).s (X 0) = 1 ∧
    ∀ t < T, (run t).survives (t % q) (X t) ∧ X (t + 1) = (run t).next (t % q) (X t)

/-! ### Northeast half-ball (p. 41-42) -/

/-- The northeast half-ball `B↗_ρ(x) = B_ρ(x) ∩ {x' : x'₂ − x₂ ≥ −(x'₁ − x₁)}` (p. 41). -/
def halfBall (ρ : ℕ) (x : Z2) : Set Z2 :=
  {x' | z2dist x' x ≤ ρ ∧ -(x'.1 - x.1) ≤ x'.2 - x.2}

/-- The upper-left sector `B↗_{ρ,10}(x) = B↗_ρ(x) ∩ {x'₁ ≤ x₁}` (p. 42). -/
def halfBall10 (ρ : ℕ) (x : Z2) : Set Z2 := halfBall ρ x ∩ {x' | x'.1 ≤ x.1}

/-- The lower-right sector `B↗_{ρ,01}(x) = B↗_ρ(x) ∩ {x'₂ ≤ x₂}` (p. 42). -/
def halfBall01 (ρ : ℕ) (x : Z2) : Set Z2 := halfBall ρ x ∩ {x' | x'.2 ≤ x.2}

/-- The half-ball `B↗_ρ(x)` is **filled** in a configuration (Lemma 5.6, p. 42):
`B↗_ρ(x) ⊆ supp m`, `B↗_{ρ,10}(x) ⊆ supp m_{10}`, `B↗_{ρ,01}(x) ⊆ supp m_{01}`. -/
def HalfBallFilled (st : ToricState) (ρ : ℕ) (x : Z2) : Prop :=
  (∀ z ∈ halfBall ρ x, st.anyMsg z) ∧ (∀ z ∈ halfBall10 ρ x, st.m .c10 z = true) ∧
    (∀ z ∈ halfBall01 ρ x, st.m .c01 z = true)

/-! ### Open boundary conditions: the surface-code patch (Section 5.3, p. 45) -/

/-- Check sites of the unrotated `L × L` surface-code patch (reading of Section 5.3, see
footnote 11, p. 6): `(x, y)` with `1 ≤ x ≤ L − 1`, `1 ≤ y ≤ L`. The defects of the decoded
sector condense at the `−x` and `+x` boundaries. -/
def IsSurfCheck (L : ℕ) (r : Z2) : Prop :=
  1 ≤ r.1 ∧ r.1 ≤ (L : ℤ) - 1 ∧ 1 ≤ r.2 ∧ r.2 ≤ (L : ℤ)

/-- Horizontal qubits `e_x(x, y)` of the patch: `1 ≤ x ≤ L`, `1 ≤ y ≤ L` (the qubits at `x = 1`
and `x = L` connect a check to the condensing boundary). -/
def IsSurfQx (L : ℕ) (r : Z2) : Prop := 1 ≤ r.1 ∧ r.1 ≤ (L : ℤ) ∧ 1 ≤ r.2 ∧ r.2 ≤ (L : ℤ)

/-- Vertical qubits `e_y(x, y)` of the patch: `1 ≤ x ≤ L − 1`, `2 ≤ y ≤ L`. -/
def IsSurfQy (L : ℕ) (r : Z2) : Prop := 1 ≤ r.1 ∧ r.1 ≤ (L : ℤ) - 1 ∧ 2 ≤ r.2 ∧ r.2 ≤ (L : ℤ)

/-- A configuration of the patch is valid if errors and corrections vanish off the qubits of
the patch and messages vanish off its check sites. -/
def ToricState.SurfValid (L : ℕ) (st : ToricState) : Prop :=
  ∀ r, (¬ IsSurfQx L r → st.Ex r = 0 ∧ st.ex r = 0) ∧ (¬ IsSurfQy L r → st.Ey r = 0 ∧ st.ey r = 0) ∧
    (¬ IsSurfCheck L r → ∀ ch, st.m ch r = false)

open Classical in
/-- Syndrome on the patch: the toric syndrome at check sites, `0` elsewhere. -/
noncomputable def ToricState.surfS (L : ℕ) (st : ToricState) (r : Z2) : ZMod 2 :=
  if IsSurfCheck L r then st.s r else 0

open Classical in
/-- The splitting step of Section 5.3 (p. 45), applied at times `t ∈ q_s ℤ` before the CA update:
vertical cut at `x = ⌊L/2⌋` (the repetition-code convention); defects in the left half
(`x ≤ ⌊L/2⌋`) move one site in the `−x` direction (flipping `e_x(r)`), defects in the right half
one site in the `+x` direction (flipping `e_x(r + x̂)`), defects leaving the patch condense;
messages of all channels are translated row by row in the same way, except that at the central
cut (`x = ⌊L/2⌋, ⌊L/2⌋ + 1`) they are copied; messages leaving the patch are annihilated. -/
noncomputable def surfSplit (L : ℕ) (st : ToricState) : ToricState :=
  let c : ℤ := (L : ℤ) / 2
  { Ex := st.Ex
    Ey := st.Ey
    ex := fun r => st.ex r +
      (if 1 ≤ r.1 ∧ r.1 ≤ c ∧ st.surfS L r = 1 then 1 else 0) +
      (if c + 2 ≤ r.1 ∧ r.1 ≤ (L : ℤ) ∧ st.surfS L (r - xhat) = 1 then 1 else 0)
    ey := st.ey
    m := fun ch r =>
      if IsSurfCheck L r then
        (if r.1 ≤ c - 1 then st.m ch (r + xhat)
         else if r.1 = c then st.m ch r
         else if r.1 = c + 1 then st.m ch r
         else st.m ch (r - xhat))
      else false }

open Classical in
/-- The CA update of the toric decoder on the patch (clock value `clk`): Algorithm 2 with the
general-`q` growth convention, syndromes read as `0` off the check sites, messages outside the
patch read as trivial; corrections change only on qubits of the patch and messages only on
check sites. -/
noncomputable def surfStepClk (L q clk : ℕ) (st : ToricState) : ToricState :=
  let st0 : ToricState := { st with m := fun ch r => if IsSurfCheck L r then st.m ch r else false }
  let st1 := toricStepWith q clk (st.surfS L) st0
  { Ex := st.Ex
    Ey := st.Ey
    ex := fun r => if IsSurfQx L r then st1.ex r else st.ex r
    ey := fun r => if IsSurfQy L r then st1.ey r else st.ey r
    m := fun ch r => if IsSurfCheck L r then st1.m ch r else false }

open Classical in
/-- One step of the open-boundary toric decoder at time `t` (Section 5.3): splitting first if
`t ∈ q_s ℤ`, then the CA update with clock value `t mod q`. -/
noncomputable def surfFullStep (L q qs t : ℕ) (st : ToricState) : ToricState :=
  surfStepClk L q (t % q) (if t % qs = 0 then surfSplit L st else st)

/-- Run of the open-boundary toric decoder from configuration `st` at absolute time `t₀`. -/
noncomputable def surfRunFrom (L q qs : ℕ) (st : ToricState) (t0 : ℕ) : ℕ → ToricState
  | 0 => st
  | τ + 1 => if τ < t0 then st else surfFullStep L q qs τ (surfRunFrom L q qs st t0 τ)

end LocalDecodersFT


