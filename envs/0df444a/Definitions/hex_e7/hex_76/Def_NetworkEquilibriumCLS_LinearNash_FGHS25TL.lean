-- Prove2me | Definitions.hex_e7.hex_76.Def_NetworkEquilibriumCLS_LinearNash_FGHS25TL
-- name    : NetworkEquilibriumCLS_LinearNash_FGHS25TL
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:20:43.807061+00:00
-- url     : https://prove2.me/theorems/e776c29a-8ef1-55d8-807f-98a1e5dfe181
-- title:
--   Robust truncated-linear mesa circuit (FGHS25 §5) and its analysis predicates
-- statement:
--   This definition file contains the explicit truncated-linear circuit that realises the robust mesa construction of FGHS25, Lemma 5.1, together with the bookkeeping notions used to state its correctness.
--
--   **The circuit.** Fix $n\ge1$, $m$, a rational $\Gamma$ and a Boolean data circuit $B$ with $w=B.n$ input wires. Write $N=2^n-1$. Every gate is a truncated-linear gate $x_k := T_{[0,1]}(\alpha x_l+\beta x_r+\gamma)$, built with `mkG l r α β γ`; variables $0,1$ are the two inputs. The circuit `tlBuild n m Γ B` consists of four *slots* of equal length $SL$, one for each parity class $\sigma=(\sigma_0,\sigma_1)\in\{0,1\}^2$ of grid points, followed by six gates computing the maximum of the four slot outputs (`finalGate`). The gate at absolute offset $k$ is `gateAt n m Γ B k`. A slot of parity $\sigma$ consists of, in order:
--
--   1. two *bit-extraction blocks* (`extGate`, length $XL=6n-4$ each), one for each coordinate $x_i$. Block $i$ greedily reads the $n-1$ binary digits of $Z_i=(N x_i-\sigma_i+1)/2$, with a "dirty" detector that fires when $Z_i$ is close to a digit boundary;
--   2. input wires of $B$ (`wireGate`), which pack the extracted digits together with $\sigma$ into the grid word of a grid point $q$;
--   3. a gate-by-gate simulation of the Boolean circuit $B$ (`boolGate`);
--   4. two *data blocks* (`dataGate`), which turn the output bits of $B$ into the gradient $g(q)$ and accumulate the residual $x_i-q_i$;
--   5. the *piece section* (`pieceGate`): the centre value $a(q)+\langle g(q),x-q\rangle$, four steep pieces of slope $\Gamma$, their minimum, a rescaling, and a final gate that kills the output when a dirty detector fired. Its output is the slot's mesa value.
--
--   `tlDelta n m Γ δ'` is the perturbation bound
--   $$\delta=\frac{\min(\delta',1/1000)}{2^{n+20}\,(n+m+10)\,(|\mathrm{num}\,\Gamma|+1)}.$$
--
--   **Semantic helpers.** These are used in the correctness proof.
--
--   - `tv gates π y v` is the value of variable $v$ of the perturbed circuit at input $y$: each gate $k$ is evaluated as $T_{[0,1]}(\alpha x_l+\beta x_r+\gamma+\pi_k)$.
--   - `bv b` is $1$ or $0$ according to $b$.
--   - `gM n Z j` is the integer prefix read after $j$ greedy steps. `xi n Z j` is the comparison margin of step $j$.
--   - `OkE` and `CleanE` state that all margins up to $j$ are bounded away from $0$, with constants $1/100, 1/40$ and $1/16$ respectively.
--   - `Zc` is the decoded real coordinate.
--   - `gbit` is the value of a decoded bit.
--   - `cfr e` is the weight $\pm 2^{-(\lfloor e/2\rfloor+1)}$ of output bit $e$ of a data block.
--   - `CS` is the constant accumulated by the perturbations along a data block.
--   - `DataHyp`, `PieceHyp` and `ExtHyp` list the gate equations of a data block, of the piece section and of an extraction block, as satisfied by the values of the perturbed circuit.
--   - `ExtRes` is the conclusion of the extraction analysis. Either some margin was small and the dirty detector outputs $1$, or every digit was read correctly and the residual equals $Z_i-\lfloor Z_i\rfloor$ up to an error $E$.
--   - `muv` and `stOff` collect the perturbation shifts of the minimum/rescaling gates and of the steep pieces.
--   - `dbit` is output bit $e$ of $B$ at the grid word of $q$.
--   - `kapC` and `kap` give the total offset added by the perturbations to the five mesa heights of slot `base` at grid point $q$. The robust correctness proof shows $|\kappa|\le\delta'$.
--
--   The definitions let the four-slot construction of FGHS25 §5 be stated and verified piece by piece. The child lemmas `NetworkEquilibriumCLS.LinearNash.FGHS25.LC.*` analyse the individual blocks, and their combination proves `NetworkEquilibriumCLS.LinearNash.FGHS25.lemma_5_1_robust`.
--
--   **Formalization Note.** The layout (four parity slots, greedy digit extraction with a dirty detector, Boolean simulation, a minimum of five affine pieces, and a final maximum) follows the design of FGHS25 §5. The concrete gate constants and the perturbation bound $\delta$ were chosen for this formalization, which uses the truncated-linear gate model of `LinearKKT2D`.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Section 5 (Lemma 5.1, p.32; construction Sections 5.1-5.3, p.34-44); concrete truncated-linear gate constants are this formalization's own

import Mathlib
import Definitions.hex_2e.hex_11.Def_NetworkEquilibriumCLS_LinearNash_LinearKKT2D
import Definitions.hex_04.hex_1a.Def_ConstrSOSP_Circuit
import Definitions.hex_37.hex_25.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Bool

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.TLB

open NetworkEquilibriumCLS.LinearNash

def mkG (l r : ℕ) (a b c : ℚ) : TLGate := ⟨l, r, a, b, c⟩

/-- length of one coordinate's bit-extraction block -/
def XL (n : ℕ) : ℕ := 6 * n - 4
def W0 (n : ℕ) : ℕ := 2 * XL n + 1
def D0 (n : ℕ) (B : ConstrSOSP.Circuit) : ℕ := W0 n + B.n + B.gates.length
def P0 (n m : ℕ) (B : ConstrSOSP.Circuit) : ℕ := D0 n B + 2 * (6 * m + 2)
def SL (n m : ℕ) (B : ConstrSOSP.Circuit) : ℕ := P0 n m B + m + 20

/-- `N = 2ⁿ - 1` as a rational -/
def NQ (n : ℕ) : ℚ := 2 ^ n - 1
def KQ (n : ℕ) : ℚ := 2 ^ (n + 7)

/-- gate of the bit-extraction block of coordinate `i` (slot parity bit `si`), offset `o`,
block start (absolute variable) `cb` -/
def extGate (n i si cb o : ℕ) : TLGate :=
  if o = 0 then mkG 0 0 0 0 (-1)
  else if o = 1 then mkG i i (NQ n / 2 ^ (n + 2)) 0 (1 / 4 + (1 - (si : ℚ)) / 2 ^ (n + 2))
  else
    let j := (o - 2) / 6 + 1
    let t := (o - 2) % 6
    let rp := cb + 6 * j - 5
    let w : ℚ := 2 ^ (n - 1 - j)
    let θ : ℚ := 1 / 4 + w / 2 ^ (n + 1)
    if t = 0 then mkG rp rp (KQ n) 0 (-(KQ n * θ))
    else if t = 1 then mkG rp rp (-KQ n) 0 (KQ n * θ - 1)
    else if t = 2 then mkG rp rp (KQ n) 0 (-(KQ n * θ) - 2)
    else if t = 3 then mkG (cb + 6 * j - 3) (cb + 6 * j - 2) 1 1 0
    else if t = 4 then mkG (cb + 6 * (j - 1)) (cb + 6 * j - 1) 2 (-1) (3 / 4)
    else mkG rp (cb + 6 * j - 4) 1 (-(w / 2 ^ (n + 1))) 0

/-- the input-wire gate for wire `w` of the data circuit -/
def wireGate (n s0 s1 base w : ℕ) : TLGate :=
  if w + 1 < n then mkG (base + 6 * w + 2) (base + 6 * w + 2) 2 0 (-1 / 2)
  else if w + 1 = n then mkG 0 0 0 0 (if s0 = 1 then 2 else -1)
  else if w + 1 < 2 * n then
    mkG (base + XL n + 6 * (w - n) + 2) (base + XL n + 6 * (w - n) + 2) 2 0 (-1 / 2)
  else if w + 1 = 2 * n then mkG 0 0 0 0 (if s1 = 1 then 2 else -1)
  else mkG 0 0 0 0 (-1)

/-- simulation of one Boolean gate (`wb` = absolute variable of wire 0) -/
def boolGate (wb : ℕ) : ConstrSOSP.Gate → TLGate
  | .andG i j => mkG (wb + i) (wb + j) 2 2 (-5 / 2)
  | .orG i j => mkG (wb + i) (wb + j) 2 2 (-1 / 2)
  | .notG i => mkG (wb + i) (wb + i) (-2) 0 (3 / 2)

/-- data block of coordinate `i` (block start `db`, wire base `wb`, residual variable `rv`) -/
def dataGate (n m i wb rv db : ℕ) (B : ConstrSOSP.Circuit) (o : ℕ) : TLGate :=
  if o = 0 then mkG rv rv (2 ^ (n - 1)) 0 (3 / 8 - 2 ^ n / 8)
  else if o = 1 then mkG 0 0 0 0 (1 / 2)
  else
    let e := (o - 2) / 3
    let t := (o - 2) % 3
    let k := e / 2
    let s := e % 2
    let bv := wb + B.outs.getD ((1 + 2 * i + s) * m + k) 0
    let cf : ℚ := (if s = 0 then 1 else -1) / 2 ^ (k + 1)
    if t = 0 then mkG db bv 1 1 (-1)
    else if t = 1 then mkG (db + 2 + 3 * e) bv 1 (-1 / 2) (1 / 2)
    else mkG (db + 3 * e + 1) (db + 3 * e + 3) 1 cf (-cf / 2)

/-- the gates computing the mesa pieces, their minimum and the slot output (offset `p` after `P0`) -/
def pieceGate (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (base p : ℕ) : TLGate :=
  let X := XL n
  let wb := base + W0 n
  let P := base + P0 n m B
  let gq : ℚ := Γ * 2 ^ (n + 2) / NQ n
  let gc : ℚ := Γ * (2 ^ n + 1) / NQ n
  let gh : ℚ := Γ / (2 * NQ n)
  if p = 0 then
    mkG (base + D0 n B + 6 * m + 1) (base + D0 n B + (6 * m + 2) + 6 * m + 1) (4 / NQ n) (4 / NQ n)
      (1 / 4 - 4 / NQ n)
  else if p < m + 1 then mkG (P + p - 1) (wb + B.outs.getD (p - 1) 0) 1 (1 / 2 ^ (p + 1)) 0
  else if p = m + 1 then mkG (P + m) (P + m) 2 0 (-1 / 2)
  else if p = m + 2 then mkG (P + m + 1) (base + X - 1) 1 (-gq) (gc + gh)
  else if p = m + 3 then mkG (P + m + 1) (base + 2 * X - 1) 1 (-gq) (gc + gh)
  else if p = m + 4 then mkG (P + m + 1) (base + X - 1) 1 gq (-gc + gh)
  else if p = m + 5 then mkG (P + m + 1) (base + 2 * X - 1) 1 gq (-gc + gh)
  else if p = m + 6 then mkG (P + m + 1) (P + m + 1) (3 / 4) 0 (1 / 8)
  else if p < m + 11 then mkG (P + p - 5) (P + p - 5) (3 / 4) 0 (1 / 8)
  else if p = m + 11 then mkG (P + m + 9) (P + m + 10) 1 (-1) 0
  else if p = m + 12 then mkG (P + m + 9) (P + m + 11) 1 (-1) 0
  else if p = m + 13 then mkG (P + m + 8) (P + m + 12) 1 (-1) 0
  else if p = m + 14 then mkG (P + m + 8) (P + m + 13) 1 (-1) 0
  else if p = m + 15 then mkG (P + m + 7) (P + m + 14) 1 (-1) 0
  else if p = m + 16 then mkG (P + m + 7) (P + m + 15) 1 (-1) 0
  else if p = m + 17 then mkG (P + m + 6) (P + m + 16) 1 (-1) 0
  else if p = m + 18 then mkG (P + m + 6) (P + m + 17) 1 (-1) 0
  else mkG (P + m + 18) (base + 2 * X) (4 / 3) (-2) (-1 / 6)


/-- the gate at offset `o` of the slot with parity `σ` (`σ % 2`, `σ / 2`) -/
def slotGate (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (σ o : ℕ) : TLGate :=
  let base := 2 + σ * SL n m B
  let X := XL n
  let wb := base + W0 n
  if o < 2 * X then
    extGate n (o / X) (if o / X = 0 then σ % 2 else σ / 2) (base + (o / X) * X) (o % X)
  else if o = 2 * X then mkG (base + X - 2) (base + 2 * X - 2) 1 1 (-1 / 8)
  else if o < W0 n + B.n then wireGate n (σ % 2) (σ / 2) base (o - W0 n)
  else if o < D0 n B then boolGate wb (B.gates.getD (o - W0 n - B.n) (.notG 0))
  else if o < P0 n m B then
    let i := (o - D0 n B) / (6 * m + 2)
    dataGate n m i wb (base + i * X + X - 1) (base + D0 n B + i * (6 * m + 2)) B
      ((o - D0 n B) % (6 * m + 2))
  else pieceGate n m Γ B base (o - P0 n m B)

/-- the six gates computing the maximum of the four slot outputs -/
def finalGate (L f : ℕ) : TLGate :=
  let O (σ : ℕ) := 2 + σ * L + L - 1
  let F := 2 + 4 * L
  if f = 0 then mkG (O 1) (O 0) 1 (-1) 0
  else if f = 1 then mkG (O 0) F 1 1 0
  else if f = 2 then mkG (O 2) (F + 1) 1 (-1) 0
  else if f = 3 then mkG (F + 1) (F + 2) 1 1 0
  else if f = 4 then mkG (O 3) (F + 3) 1 (-1) 0
  else mkG (F + 3) (F + 4) 1 1 0

def gateAt (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (k : ℕ) : TLGate :=
  if k < 4 * SL n m B then slotGate n m Γ B (k / SL n m B) (k % SL n m B)
  else finalGate (SL n m B) (k - 4 * SL n m B)

/-- the robust mesa circuit -/
def tlBuild (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) : List TLGate :=
  (List.range (4 * SL n m B + 6)).map (gateAt n m Γ B)

/-- the perturbation bound `δ` -/
def tlDelta (n m : ℕ) (Γ δ' : ℚ) : ℚ :=
  min δ' (1 / 1000) / (2 ^ (n + 20) * (n + m + 10) * (|Γ.num| + 1))

end NetworkEquilibriumCLS.LinearNash.FGHS25.TLB

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash

/-- value of variable `v` of the perturbed circuit at input `y` -/
noncomputable def tv (gates : List TLGate) (π : ℕ → ℝ) (y : Fin 2 → ℝ) (v : ℕ) : ℝ :=
  (tlStep π [y 0, y 1] gates).getD v 0

def bv (b : Bool) : ℝ := if b then 1 else 0

/-- greedy binary decoding of a real `Z ∈ [0, 2^{n-1}]` with `n - 1` bits: prefix after `j` bits -/
noncomputable def gM (n : ℕ) (Z : ℝ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if ((gM n Z j : ℕ) : ℝ) + 2 ^ (n - 1 - (j + 1)) ≤ Z then gM n Z j + 2 ^ (n - 1 - (j + 1))
      else gM n Z j

/-- the comparison margin of bit `j` -/
noncomputable def xi (n : ℕ) (Z : ℝ) (j : ℕ) : ℝ := Z - (gM n Z (j - 1) : ℝ) - 2 ^ (n - 1 - j)

def OkE (n : ℕ) (Z : ℝ) (j : ℕ) : Prop := ∀ t, 1 ≤ t → t ≤ j → (xi n Z t < -1 / 100 ∨ 1 / 40 < xi n Z t)

def CleanE (n : ℕ) (Z : ℝ) (j : ℕ) : Prop := ∀ t, 1 ≤ t → t ≤ j → (xi n Z t ≤ -1 / 16 ∨ 1 / 16 ≤ xi n Z t)

/-- the real coordinate decoded by the extraction block -/
noncomputable def Zc (n : ℕ) (i : Fin 2) (si : ℝ) (x : Fin 2 → ℝ) : ℝ := (x i * (2 ^ n - 1) - si + 1) / 2

/-- value of bit `t` of the greedy decoding -/
noncomputable def gbit (n : ℕ) (Z : ℝ) (t : ℕ) : ℝ :=
  if ((gM n Z (t - 1) : ℕ) : ℝ) + 2 ^ (n - 1 - t) ≤ Z then 1 else 0

noncomputable def cfr (e : ℕ) : ℝ := (if e % 2 = 0 then 1 else -1) / 2 ^ (e / 2 + 1)

structure DataHyp (n m : ℕ) (V : ℕ → ℝ) (db rv : ℕ) (bitv : ℕ → ℕ) (π : ℕ → ℝ) : Prop where
  U : V db = clip (2 ^ (n - 1) * V rv + 0 * V rv + (3 / 8 - 2 ^ n / 8) + π (db - 2))
  S0 : V (db + 1) = clip (0 * V 0 + 0 * V 0 + 1 / 2 + π (db - 1))
  BM : ∀ e, e < 2 * m → V (db + 2 + 3 * e) = clip (1 * V db + 1 * V (bitv e) + (-1) + π (db + 3 * e))
  BM2 : ∀ e, e < 2 * m → V (db + 3 + 3 * e) =
    clip (1 * V (db + 2 + 3 * e) + (-1 / 2) * V (bitv e) + 1 / 2 + π (db + 3 * e + 1))
  S : ∀ e, e < 2 * m → V (db + 4 + 3 * e) =
    clip (1 * V (db + 1 + 3 * e) + cfr e * V (db + 3 + 3 * e) + (-(cfr e) / 2) + π (db + 3 * e + 2))

/-- gate equations of the piece section of a slot (`P` = absolute variable of the gate `W`) -/
structure PieceHyp (n m : ℕ) (Γ : ℝ) (V : ℕ → ℝ) (P S0f S1f v0 v1 bd : ℕ) (abit : ℕ → ℕ)
    (π : ℕ → ℝ) : Prop where
  W : V P = clip (4 / (2 ^ n - 1) * V S0f + 4 / (2 ^ n - 1) * V S1f + (1 / 4 - 4 / (2 ^ n - 1)) + π (P - 2))
  Sa : ∀ k, k < m → V (P + 1 + k) = clip (1 * V (P + k) + 1 / 2 ^ (k + 2) * V (abit k) + 0 + π (P + k - 1))
  Pc : V (P + m + 1) = clip (2 * V (P + m) + 0 * V (P + m) + (-1 / 2) + π (P + m - 1))
  Pr : V (P + m + 2) = clip (1 * V (P + m + 1) + -(Γ * 2 ^ (n + 2) / (2 ^ n - 1)) * V v0 +
    (Γ * (2 ^ n + 1) / (2 ^ n - 1) + Γ / (2 * (2 ^ n - 1))) + π (P + m))
  Pt : V (P + m + 3) = clip (1 * V (P + m + 1) + -(Γ * 2 ^ (n + 2) / (2 ^ n - 1)) * V v1 +
    (Γ * (2 ^ n + 1) / (2 ^ n - 1) + Γ / (2 * (2 ^ n - 1))) + π (P + m + 1))
  Pl : V (P + m + 4) = clip (1 * V (P + m + 1) + Γ * 2 ^ (n + 2) / (2 ^ n - 1) * V v0 +
    (-(Γ * (2 ^ n + 1) / (2 ^ n - 1)) + Γ / (2 * (2 ^ n - 1))) + π (P + m + 2))
  Pb : V (P + m + 5) = clip (1 * V (P + m + 1) + Γ * 2 ^ (n + 2) / (2 ^ n - 1) * V v1 +
    (-(Γ * (2 ^ n + 1) / (2 ^ n - 1)) + Γ / (2 * (2 ^ n - 1))) + π (P + m + 3))
  rc : V (P + m + 6) = clip (3 / 4 * V (P + m + 1) + 0 * V (P + m + 1) + 1 / 8 + π (P + m + 4))
  rs : ∀ j, j < 4 → V (P + m + 7 + j) = clip (3 / 4 * V (P + m + 2 + j) + 0 * V (P + m + 2 + j) + 1 / 8 +
    π (P + m + 5 + j))
  mw : ∀ j, j < 4 → V (P + m + 11 + 2 * j) = clip (1 * V (P + m + 9 - j) + (-1) * V (P + m + 10 + 2 * j) + 0 +
    π (P + m + 9 + 2 * j))
  mo : ∀ j, j < 4 → V (P + m + 12 + 2 * j) = clip (1 * V (P + m + 9 - j) + (-1) * V (P + m + 11 + 2 * j) + 0 +
    π (P + m + 10 + 2 * j))
  O : V (P + m + 19) = clip (4 / 3 * V (P + m + 18) + (-2) * V bd + (-1 / 6) + π (P + m + 17))

/-- the shifts accumulated by the rescaling and minimum gates (`Q = P + m`) -/
noncomputable def muv (π : ℕ → ℝ) (Q : ℕ) : Fin 5 → ℝ :=
  ![4 / 3 * (π (Q + 4) + π (Q + 16)),
    4 / 3 * (π (Q + 5) + π (Q + 14) - π (Q + 15) + π (Q + 16)),
    4 / 3 * (π (Q + 6) + π (Q + 12) - π (Q + 13) + π (Q + 14) - π (Q + 15) + π (Q + 16)),
    4 / 3 * (π (Q + 7) + π (Q + 10) - π (Q + 11) + π (Q + 12) - π (Q + 13) + π (Q + 14) - π (Q + 15) +
      π (Q + 16)),
    4 / 3 * (π (Q + 8) - π (Q + 9) + π (Q + 10) - π (Q + 11) + π (Q + 12) - π (Q + 13) + π (Q + 14) -
      π (Q + 15) + π (Q + 16))]

/-- the extraction result at the last bit, as delivered by `ext_main` -/
def ExtRes (n : ℕ) (i : Fin 2) (si : ℝ) (V : (Fin 2 → ℝ) → ℕ → ℝ) (cb : ℕ) (δ E : ℝ) : Prop :=
  ∀ x, 0 ≤ Zc n i si x → Zc n i si x ≤ 2 ^ (n - 1) →
    (OkE n (Zc n i si x) (n - 1) →
      V x (cb + 6 * (n - 1) + 1) = 1 / 4 + (Zc n i si x - gM n (Zc n i si x) (n - 1)) / 2 ^ (n + 1) + E ∧
      (∀ t, t < n - 1 → V x (cb + 6 * t + 2) = gbit n (Zc n i si x) (t + 1)) ∧
      0 ≤ V x (cb + 6 * (n - 1)) ∧ V x (cb + 6 * (n - 1)) ≤ 1 ∧
      (CleanE n (Zc n i si x) (n - 1) → V x (cb + 6 * (n - 1)) = 0)) ∧
    (¬ OkE n (Zc n i si x) (n - 1) → 3 / 4 - 2 * δ ≤ V x (cb + 6 * (n - 1)))


/-- constant accumulated along the S-chain -/
noncomputable def CS (db : ℕ) (b : ℕ → Bool) (π : ℕ → ℝ) (e : ℕ) : ℝ :=
  π (db - 1) + ∑ e' ∈ Finset.range e,
    (cfr e' * (bv (b e') * π (db + 3 * e') + π (db + 3 * e' + 1)) + π (db + 3 * e' + 2))

/-- hypotheses: the extraction block gate equations, for every input `x` -/
structure ExtHyp (n : ℕ) (i : Fin 2) (si : ℝ) (V : (Fin 2 → ℝ) → ℕ → ℝ) (cb : ℕ) (π : ℕ → ℝ) : Prop where
  acc0 : ∀ x, V x cb = clip (-1 + π (cb - 2))
  r0 : ∀ x, V x (cb + 1) = clip ((2 ^ n - 1) / 2 ^ (n + 2) * x i + (1 / 4 + (1 - si) / 2 ^ (n + 2)) + π (cb - 1))
  b : ∀ x j, j + 2 ≤ n → V x (cb + 6 * j + 2) = clip (2 ^ (n + 7) * V x (cb + 6 * j + 1) -
      2 ^ (n + 7) * (1 / 4 + 2 ^ (n - 1 - (j + 1)) / 2 ^ (n + 1)) + π (cb + 6 * j))
  lo : ∀ x j, j + 2 ≤ n → V x (cb + 6 * j + 3) = clip (-(2 ^ (n + 7)) * V x (cb + 6 * j + 1) +
      (2 ^ (n + 7) * (1 / 4 + 2 ^ (n - 1 - (j + 1)) / 2 ^ (n + 1)) - 1) + π (cb + 6 * j + 1))
  hi : ∀ x j, j + 2 ≤ n → V x (cb + 6 * j + 4) = clip (2 ^ (n + 7) * V x (cb + 6 * j + 1) +
      (-(2 ^ (n + 7) * (1 / 4 + 2 ^ (n - 1 - (j + 1)) / 2 ^ (n + 1))) - 2) + π (cb + 6 * j + 2))
  cl : ∀ x j, j + 2 ≤ n → V x (cb + 6 * j + 5) = clip (V x (cb + 6 * j + 3) + V x (cb + 6 * j + 4) +
      π (cb + 6 * j + 3))
  acc : ∀ x j, j + 2 ≤ n → V x (cb + 6 * j + 6) = clip (2 * V x (cb + 6 * j) - V x (cb + 6 * j + 5) +
      3 / 4 + π (cb + 6 * j + 4))
  r : ∀ x j, j + 2 ≤ n → V x (cb + 6 * j + 7) = clip (V x (cb + 6 * j + 1) -
      2 ^ (n - 1 - (j + 1)) / 2 ^ (n + 1) * V x (cb + 6 * j + 2) + π (cb + 6 * j + 5))

open FGHS25.TLB

abbrev GQ (n : ℕ) := Fin (2 ^ n - 1 + 1) × Fin (2 ^ n - 1 + 1)

/-- data-circuit output bit `e` of the gradient block `i` at grid point `q` -/
def dbit (n m : ℕ) (B : ConstrSOSP.Circuit) (q : GQ n) (i e : ℕ) : Bool :=
  (B.eval (gridWord n B.n (q.1.val, q.2.val))).getD ((1 + 2 * i + e % 2) * m + e / 2) false

/-- the constant of the centre piece -/
noncomputable def kapC (n m : ℕ) (B : ConstrSOSP.Circuit) (π : ℕ → ℝ) (base : ℕ) (E0 E1 : ℝ) (q : GQ n) : ℝ :=
  2 * (4 / (2 ^ n - 1) * (circG n m B q 0 * (2 ^ (n - 1) * E0 + π (base + D0 n B - 2)) +
      CS (base + D0 n B) (dbit n m B q 0) π (2 * m) +
      circG n m B q 1 * (2 ^ (n - 1) * E1 + π (base + D0 n B + (6 * m + 2) - 2)) +
      CS (base + D0 n B + (6 * m + 2)) (dbit n m B q 1) π (2 * m)) +
    π (base + P0 n m B - 2) + ∑ k ∈ Finset.range m, π (base + P0 n m B + k - 1)) +
  π (base + P0 n m B + m - 1)

/-- the constants of the steep pieces -/
noncomputable def stOff (n : ℕ) (Γ : ℝ) (π : ℕ → ℝ) (Q : ℕ) (E0 E1 : ℝ) : Fin 5 → ℝ :=
  ![0, -(Γ * 2 ^ (n + 2) / (2 ^ n - 1)) * E0 + π Q, -(Γ * 2 ^ (n + 2) / (2 ^ n - 1)) * E1 + π (Q + 1),
    Γ * 2 ^ (n + 2) / (2 ^ n - 1) * E0 + π (Q + 2), Γ * 2 ^ (n + 2) / (2 ^ n - 1) * E1 + π (Q + 3)]

/-- the total offset of the mesa constants of slot `base` -/
noncomputable def kap (n m : ℕ) (Γ : ℝ) (B : ConstrSOSP.Circuit) (π : ℕ → ℝ) (base : ℕ) (E0 E1 c : ℝ)
    (q : GQ n) (d : Fin 5) : ℝ :=
  kapC n m B π base E0 E1 q + stOff n Γ π (base + P0 n m B + m) E0 E1 d +
    muv π (base + P0 n m B + m) d + π (base + P0 n m B + m + 17) + c

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC


