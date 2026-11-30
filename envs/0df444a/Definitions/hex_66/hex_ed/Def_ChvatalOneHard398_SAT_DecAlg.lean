-- Prove2me | Definitions.hex_66.hex_ed.Def_ChvatalOneHard398_SAT_DecAlg
-- name    : ChvatalOneHard398_SAT_DecAlg
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:00:59.887912+00:00
-- url     : https://prove2.me/theorems/66edbef1-0270-5f4b-92df-a8667fc02fe5
-- title:
--   Theorem 26 — the query-decoding oracle algorithm
-- statement:
--   The oracle algorithm of Theorem 26: it decodes a bounded-distance-decoding instance from the answers of a SAT oracle that is asked formulas $F(p,h,H,D,t)$ of Proposition 16.
--
--   **Input.** A BDD instance $x=(B,t)$, where $B\in\mathbb Q^{n\times n}$ is a basis of the lattice $\Lambda$ and $t\in\mathbb Q^n$ is the target, together with the history $a_1a_2\cdots a_\ell\in\{0,1\}^*$ of oracle answers so far. A rounding map $f$ (Lemma 25) is applied to $(x,\nu)$ with $\nu=(n+1)^4$. It returns a basis $B'$ of $\Lambda$, a lattice vector $v_0$, an integral matrix $M_0$ and an integral target $t'$; all of them are resized to dimension $n$ (truncated or padded with zeros).
--
--   **Small dimensions ($n<N_0$, no queries).** For every integral error vector $e$ in the box $\{-E,\dots,E\}^n$ with $E=((n+1)^4+2)\,3^n$, set $w=\operatorname{adj}(M_0)(t'-e)$. If $\det M_0$ divides every entry of $w$, then $y=w/\det M_0$ is a candidate, and its squared distance $\|v_0+B'y-t\|^2$ is computed. The output is $v_0+B'y$ for the first candidate of minimum distance; if there is no candidate, the output is $v_0$.
--
--   **Large dimensions ($n\ge N_0$).** Let $p$ be the list of maximal prime powers $q^{\lfloor\log_q P\rfloor}\le P=2(n-\lfloor n/16\rfloor)$, let $h_{\max}=\lfloor\log_2\prod_j p_j\rfloor$, let $D=|\det M_0|$, and let $B=8(L+1)^3$, where $L$ is the encoding length of the rounding output.
--
--   1. If $D<2$, output $v_0$.
--   2. *Base phase.* While all answers so far are $0$ and $\ell<h_{\max}$, ask $F(p,\ell+1,\operatorname{adj}(M_0)\bmod D,D,t')$.
--   3. *Bit phase.* Once the first $1$ has appeared, at position $j<h_{\max}$, set $h=j+1$. The bits of $y^*_i+2^B$ are recovered coordinate by coordinate, $W=B+1$ bits per coordinate. To learn bit $k$ of coordinate $i$, given the value $s=-2^B+(\text{bits found so far})$, ask $F(p,h,H_{i,k},2^kD,t'-sM_0e_i)$, where row $r$ of $H_{i,k}$ is $(c_r\operatorname{adj}(M_0))_r \bmod 2^kD$ with $c_i=1$ and $c_r=2^k$ for $r\ne i$. Once all $nW$ bits are known, output $v_0+B'y$ with $y_r=-2^B+\sum_{l<W}[\text{answer}=0]\,2^l$.
--   4. On any history that the algorithm cannot reach, output $v_0$.
--
--   The definition also fixes the round polynomial $\mathrm{rounds}(q)=X\big(8(q\circ(2X+1+(X+1)^4+3)+1)^3+1\big)+2X(2X+1)+2$, which bounds the number of oracle calls when $q$ bounds the output length of $f$.
--
--   **Formalization Note.** The algorithm is `decAlg N0 f`, with next-step map `decNext N0 f`. The threshold $N_0$ is a parameter; the proof chooses it from eventual numeric inequalities. The rounding output is an arbitrary `RoundData`, so its matrices are resized with `rszM`/`rszV` before they are used.
-- source:
--   Alberto Del Pia, 0/1 integer programming over polytopes of Chvátal rank one is as hard as lattice problems, STOC 2027 submission #398, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/398.pdf, Theorem 26, pp. 30-33 (proof of Theorem 26, bit recovery and Lemma 25 rounding)

import Mathlib
import Definitions.hex_30.hex_7a.Def_ChvatalOneHard398_SAT_Oracle
import Definitions.hex_61.hex_59.Def_ChvatalOneHard398_SAT_Rounding

namespace ChvatalOneHard398.SAT.Dec
open OnlineCRS.Combine
open scoped BigOperators

def rszM {m : ℕ} (n : ℕ) {α : Type} [Zero α] (M : Matrix (Fin m) (Fin m) α) :
    Matrix (Fin n) (Fin n) α :=
  fun i j => if h : i.1 < m ∧ j.1 < m then M ⟨i.1, h.1⟩ ⟨j.1, h.2⟩ else 0

def rszV {m : ℕ} (n : ℕ) {α : Type} [Zero α] (v : Fin m → α) : Fin n → α :=
  fun i => if h : i.1 < m then v ⟨i.1, h⟩ else 0

theorem rszM_self {n : ℕ} {α : Type} [Zero α] (M : Matrix (Fin n) (Fin n) α) : rszM n M = M := by
  funext i j; simp [rszM, i.2, j.2]

theorem rszV_self {n : ℕ} {α : Type} [Zero α] (v : Fin n → α) : rszV n v = v := by
  funext i; simp [rszV, i.2]

def nu (n : ℕ) : ℚ := ((n : ℚ) + 1) ^ 4

def PP (n : ℕ) : ℕ := 2 * (n - n / 16)

def moduli (n : ℕ) : List ℕ :=
  ((List.range (PP n + 1)).filter (fun q => decide (Nat.Prime q))).map
    (fun q => q ^ Nat.log q (PP n))

def hmax (n : ℕ) : ℕ := Nat.log 2 (moduli n).prod

def outVec {n : ℕ} (B' : Matrix (Fin n) (Fin n) ℚ) (v0 : Fin n → ℚ) (y : Fin n → ℤ) : List ℚ :=
  List.ofFn (fun r => v0 r + ∑ j, B' r j * (y j : ℚ))

def baseQuery {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (h : ℕ) : Params :=
  ⟨n, n, moduli n, h, M0.det.natAbs, fun r j => M0.adjugate r j % (M0.det.natAbs : ℤ), t'⟩

def bitQuery {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (h : ℕ) (i : Fin n)
    (k : ℕ) (s : ℤ) : Params :=
  ⟨n, n, moduli n, h, 2 ^ k * M0.det.natAbs,
    fun r j => ((if r = i then 1 else 2 ^ k) * M0.adjugate r j) %
      ((2 ^ k * M0.det.natAbs : ℕ) : ℤ),
    fun r => t' r - s * M0 r i⟩

def bitSum (rest : List Bool) (base len : ℕ) : ℤ :=
  ∑ l ∈ Finset.range len, if rest.getD (base + l) false then 0 else (2 : ℤ) ^ l

def boxList : ℕ → ℕ → List (List ℤ)
  | 0, _ => [[]]
  | n+1, E => (List.range (2*E+1)).flatMap
      (fun (a : ℕ) => (boxList n E).map (fun v => ((a : ℤ) - (E : ℤ)) :: v))

def Ebox (n : ℕ) : ℕ := ((n + 1) ^ 4 + 2) * 3 ^ n

def pickMin {β : Type} : Option (β × ℚ) → β × ℚ → Option (β × ℚ)
  | none, c => some c
  | some b, c => if c.2 < b.2 then some c else some b

def candOf {n : ℕ} (B' : Matrix (Fin n) (Fin n) ℚ) (v0 : Fin n → ℚ) (M0 : Matrix (Fin n) (Fin n) ℤ)
    (t' : Fin n → ℤ) (t : Fin n → ℚ) (e : List ℤ) : Option ((Fin n → ℤ) × ℚ) :=
  let w := Matrix.mulVec M0.adjugate (fun r => t' r - e.getD r.1 0)
  if ∀ r, M0.det ∣ w r then
    some (fun r => w r / M0.det,
      ∑ r, (v0 r + ∑ j, B' r j * ((w j / M0.det : ℤ) : ℚ) - t r) ^ 2)
  else none

def smallOut {n : ℕ} (B' : Matrix (Fin n) (Fin n) ℚ) (v0 : Fin n → ℚ)
    (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (t : Fin n → ℚ) : List ℚ :=
  match ((boxList n (Ebox n)).filterMap (candOf B' v0 M0 t' t)).foldl pickMin none with
  | none => outVec B' v0 0
  | some b => outVec B' v0 b.1

def bitsB (o : RoundData) : ℕ := 8 * ((encRoundData o).length + 1) ^ 3

theorem div_lt_of_lt_mul' {a n W : ℕ} (h : a < n * W) : a / W < n := by
  rcases Nat.eq_zero_or_pos W with hW | hW
  · subst hW; simp at h
  · exact (Nat.div_lt_iff_lt_mul hW).2 h

def coreLarge {n : ℕ} (B' : Matrix (Fin n) (Fin n) ℚ) (v0 : Fin n → ℚ)
    (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (H B : ℕ) (hist : List Bool) :
    Formula ⊕ List ℚ :=
  if M0.det.natAbs < 2 then .inr (outVec B' v0 0)
  else
    if hist.findIdx id = hist.length then
      if hist.length < H then .inl (latticeFormula (baseQuery M0 t' (hist.length + 1)))
      else .inr (outVec B' v0 0)
    else if hist.findIdx id < H then
      if hq : (hist.drop (hist.findIdx id + 1)).length < n * (B + 1) then
        .inl (latticeFormula (bitQuery M0 t' (hist.findIdx id + 1)
          ⟨(hist.drop (hist.findIdx id + 1)).length / (B + 1), div_lt_of_lt_mul' hq⟩
          ((hist.drop (hist.findIdx id + 1)).length % (B + 1) + 1)
          (-(2:ℤ) ^ B + bitSum (hist.drop (hist.findIdx id + 1))
            ((hist.drop (hist.findIdx id + 1)).length / (B + 1) * (B + 1))
            ((hist.drop (hist.findIdx id + 1)).length % (B + 1)))))
      else
        .inr (outVec B' v0 (fun r => -(2:ℤ) ^ B +
          bitSum (hist.drop (hist.findIdx id + 1)) (r.1 * (B + 1)) (B + 1)))
    else .inr (outVec B' v0 0)

def decNext (N0 : ℕ) (f : RoundInput → RoundData) (z : BDDInput × List Bool) :
    Formula ⊕ List ℚ :=
  if z.1.n < N0 then
    .inr (smallOut (rszM z.1.n (f (z.1, nu z.1.n)).basis) (rszV z.1.n (f (z.1, nu z.1.n)).v0)
      (rszM z.1.n (f (z.1, nu z.1.n)).matrix) (rszV z.1.n (f (z.1, nu z.1.n)).target) z.1.target)
  else
    coreLarge (rszM z.1.n (f (z.1, nu z.1.n)).basis) (rszV z.1.n (f (z.1, nu z.1.n)).v0)
      (rszM z.1.n (f (z.1, nu z.1.n)).matrix) (rszV z.1.n (f (z.1, nu z.1.n)).target)
      (hmax z.1.n) (bitsB (f (z.1, nu z.1.n))) z.2

def decAlg (N0 : ℕ) (f : RoundInput → RoundData) : OracleAlg BDDInput Formula (List ℚ) :=
  ⟨decNext N0 f⟩

noncomputable def roundsPoly (q : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.X * (8 * (q.comp (2 * Polynomial.X + 1 + (Polynomial.X + 1) ^ 4 + 3) + 1) ^ 3 + 1) +
    2 * Polynomial.X * (2 * Polynomial.X + 1) + 2

end ChvatalOneHard398.SAT.Dec


