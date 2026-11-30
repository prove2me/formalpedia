-- Prove2me | Definitions.hex_a7.hex_d5.Def_NetworkEquilibriumCLS_LinearNash_CLSPPAD
-- name    : NetworkEquilibriumCLS_LinearNash_CLSPPAD
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:16:36.801583+00:00
-- url     : https://prove2.me/theorems/a7d5645e-6fe7-48e5-880a-3420450dbf76
-- title:
--   CLS $\subseteq$ PPAD: instance readers, Sperner labelling and answer decoder
-- statement:
--   Concrete polynomial-time ingredients of the reduction **CLS $\subseteq$ PPAD** (3D-Continuous-Localopt $\le$ End-of-Line) via Brouwer's theorem and Sperner's lemma on Kuhn's triangulation.
--
--   **Instance readers.** For a code $s=\mathrm{enc}(C)$ of a CLS instance $C=(\text{gates},\text{outputs},\varepsilon,L)$, the readers `rNat`, `rInt`, `rRat`, `rGate`, `rList` parse the self-delimiting codes; `pre s` is the circuit part (gate list and output list), `epsOf s` $=\varepsilon$ and `lipOf s` $=L$. The function `E` is the budgeted exact evaluator of a straight-line arithmetic circuit (all gate values are kept exactly as rationals, and values exceeding $2^{K}$ in absolute value or denominator, $K=n^3$ for input length $n$, are replaced by $0$; for well-behaved circuits this never affects an output). `evq s x` lists the four raw output values at the rational point $x$; `pq s x` $=p(x)=\operatorname{clip}(\text{output}_0)$ and `gq s x` $=g(x)=(\operatorname{clip}(\text{output}_{1}),\operatorname{clip}(\text{output}_2),\operatorname{clip}(\text{output}_3))$ with $\operatorname{clip}(q)=\max(0,\min(1,q))$.
--
--   **Sperner labelling.** Let $M=\mathrm{Mof}(s)=2^{2|s|+3}$. A grid point of the order simplex is $y=(y_0\le y_1\le y_2)$ with $y_i\le M$; its cuts are $0,y_0,y_1,y_2,M$ and its pieces $\lambda_j=\mathrm{cut}_{j+1}-\mathrm{cut}_j$ ($j=0,\dots,3$), so $\sum_j\lambda_j=M$. The cube point of $y$ is
--   $$r(y)=\bigl(\min(1,4\lambda_0/M),\ \min(1,4\lambda_1/M),\ \min(1,4\lambda_2/M)\bigr)\in[0,1]^3,$$
--   and the cube is mapped back into the simplex by $e(z)=(z_0/4,\,z_1/4,\,z_2/4,\,1-(z_0+z_1+z_2)/4)$. The label of $y$ is
--   $$\mathrm{lab}(y)=\min\{\,j\le 3:\ \lambda_j>0\ \text{and}\ M\,e(g(r(y)))_j\le\lambda_j\,\}$$
--   (the least coordinate that the map $e\circ g\circ r$ does not increase; such a $j$ exists because both vectors sum to $M$).
--
--   **Answer decoder.** `ansCLS s vs` takes the four vertices $v_0,\dots,v_3$ of a fully labelled Kuhn simplex. With $x=r(v_0)$, it returns a $g$-Lipschitz violation $(x, r(v_b))$ if $\mathrm{dist}_\infty(g(x),g(r(v_b)))>L\,\mathrm{dist}_\infty(x,r(v_b))$ for some $b\in\{1,2,3\}$; otherwise the point $x$ itself if $p(g(x))\ge p(x)-\varepsilon$; otherwise the pair $(x,g(x))$ as a $p$-Lipschitz violation. Answers are coded in the format of `clsSearch`.
--
--   This is the concrete form of the argument of Daskalakis–Papadimitriou that CLS $\subseteq$ PPAD: a fully labelled simplex of a fine enough triangulation yields an approximate fixed point of $g$, hence an $\varepsilon$-local optimum of $p$ or a Lipschitz violation.
--
--   **Formalization Note** The readers and the evaluator are the same functions as in the proved platform theorem `NadlerCLS.circ_eval_polyTime`; `dist3` is the $\ell_\infty$ distance of the first three coordinates.
-- source:
--   Daskalakis–Papadimitriou, Continuous Local Search, SODA 2011, https://doi.org/10.1137/1.9781611973082.62, Section 2 (CLS ⊆ PPAD); Papadimitriou 1994, On the complexity of the parity argument, JCSS 48, Section on Brouwer/Sperner (PPAD membership via Sperner path following); Kuhn's triangulation of the simplex; Fearnley–Goldberg–Hollender–Savani 2022, The Complexity of Gradient Descent, arXiv:2011.01929, Definition 4 (3D-Continuous-Localopt).

import Mathlib
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity
import Definitions.hex_10.hex_5e.Def_ContiguousCake597_Approximate_MEMDefs

set_option autoImplicit false

namespace NetworkEquilibriumCLS.LinearNash.CLSPPAD

/-! ### Readers for the self-delimiting codes (as in `NadlerCLS.circ_eval_polyTime`) -/

def rNat (w : List Bool) : ℕ × List Bool :=
  let k := w.idxOf false
  (Turing.MultiTapeTM.ofBits ((w.drop (k + 1)).take k), w.drop (k + 1 + k))

def rInt (w : List Bool) : ℤ × List Bool :=
  let p := rNat w.tail
  (if w.headD false then -(p.1 : ℤ) else (p.1 : ℤ), p.2)

def rRat (w : List Bool) : ℚ × List Bool :=
  let p := rInt w
  let q := rNat p.2
  ((p.1 : ℚ) / (q.1 : ℚ), q.2)

/-- Tuple form of an arithmetic gate: tag, two arguments, rational constant. -/
abbrev Gt := ℕ × ℕ × ℕ × ℚ

def rGate (w : List Bool) : Gt × List Bool :=
  let p := rNat w
  if p.1 = 1 then ((1, 0, 0, (rRat p.2).1), (rRat p.2).2)
  else if p.1 = 0 then ((0, (rNat p.2).1, 0, 0), (rNat p.2).2)
  else ((p.1, (rNat p.2).1, (rNat (rNat p.2).2).1, 0), (rNat (rNat p.2).2).2)

def rItems {α : Type} (rd : List Bool → α × List Bool) (k : ℕ) (w : List Bool) :
    List α × List Bool :=
  (w.take (min w.length k)).foldl (fun st _ => (st.1 ++ [(rd st.2).1], (rd st.2).2)) ([], w)

/-- Read a length-prefixed list. -/
def rList {α : Type} (rd : List Bool → α × List Bool) (w : List Bool) : List α × List Bool :=
  rItems rd (rNat w).1 (rNat w).2

/-! ### Budgeted exact evaluator of arithmetic circuits (as in `NadlerCLS.circ_eval_polyTime`) -/

def capv (K : ℕ) (v : ℚ) : ℚ := if |v| ≤ 2 ^ K ∧ (v.den : ℚ) ≤ 2 ^ K then v else 0

def raw (xs prior : List ℚ) (g : Gt) : ℚ :=
  if g.1 = 0 then xs.getD g.2.1 0 else if g.1 = 1 then g.2.2.2
  else if g.1 = 2 then prior.getD g.2.1 0 + prior.getD g.2.2.1 0
  else if g.1 = 3 then prior.getD g.2.1 0 - prior.getD g.2.2.1 0
  else if g.1 = 4 then prior.getD g.2.1 0 * prior.getD g.2.2.1 0
  else if g.1 = 5 then min (prior.getD g.2.1 0) (prior.getD g.2.2.1 0)
  else if g.1 = 6 then max (prior.getD g.2.1 0) (prior.getD g.2.2.1 0)
  else if g.1 = 7 then (if prior.getD g.2.2.1 0 < prior.getD g.2.1 0 then 1 else 0)
  else 0

def estep (par : ℕ × List ℚ) (prior : List ℚ) (g : Gt) : List ℚ :=
  prior ++ [capv par.1 (raw par.2 prior g)]

def evalAll (K : ℕ) (xs : List ℚ) (gs : List Gt) : List ℚ := gs.foldl (estep (K, xs)) []

def printL (l : List ℚ) : List Bool := encList encRat l

/-- Evaluator: input `encList gateCode gates ++ encList encNat outputs ++ encVector x`, output the
code of the list of output values. -/
def E (w : List Bool) : List Bool :=
  let pg := rList rGate w
  let po := rList rNat pg.2
  let px := rList rRat po.2
  let vals := evalAll (w.length ^ 3) px.1 pg.1
  printL (po.1.map (fun o => vals.getD o 0))

/-! ### The CLS instance read off a code `s = encCLS C` -/

/-- The circuit part `encList gateCode gates ++ encList encNat outputs` of `s`. -/
def pre (s : List Bool) : List Bool :=
  s.take (s.length - (rList rNat (rList rGate s).2).2.length)

/-- The accuracy `ε` of `s`. -/
def epsOf (s : List Bool) : ℚ := (rRat (rList rNat (rList rGate s).2).2).1

/-- The Lipschitz constant `L` of `s`. -/
def lipOf (s : List Bool) : ℚ := (rRat (rRat (rList rNat (rList rGate s).2).2).2).1

/-- Exact values of the four (unclipped) outputs of the circuit of `s` at the rational point `x`. -/
def evq (s : List Bool) (x : List ℚ) : List ℚ := (rList rRat (E (pre s ++ encList encRat x))).1

def clipQ (q : ℚ) : ℚ := max 0 (min 1 q)

/-- The potential `p(x)` (clipped output 0). -/
def pq (s : List Bool) (x : List ℚ) : ℚ := clipQ ((evq s x).getD 0 0)

/-- The neighbour map `g(x)` (clipped outputs 1, 2, 3). -/
def gq (s : List Bool) (x : List ℚ) : List ℚ := (List.range 3).map fun i => clipQ ((evq s x).getD (i + 1) 0)

/-! ### Sperner labelling of the order simplex (DP11 CLS ⊆ PPAD via Brouwer/Sperner) -/

/-- Cut `j` of a grid point `y = (y₀ ≤ y₁ ≤ y₂)`: `0, y₀, y₁, y₂, M`. -/
def cutN (M : ℕ) (y : List ℕ) (j : ℕ) : ℕ :=
  if 1 ≤ j ∧ j ≤ y.length then y.getD (j - 1) 0 else if j = 0 then 0 else M

/-- Piece `j` (barycentric coordinate times `M`). -/
def pc (M : ℕ) (y : List ℕ) (j : ℕ) : ℕ := cutN M y (j + 1) - cutN M y j

/-- The cube point `r(λ) = (min(1, 4λ₀), min(1, 4λ₁), min(1, 4λ₂))` of a grid point. -/
def pt (s : List Bool) (y : List ℕ) : List ℚ :=
  (List.range 3).map fun i => min 1 (4 * (pc (ContiguousCake597.Approximate.MEM.Mof s) y i : ℚ) /
    (ContiguousCake597.Approximate.MEM.Mof s : ℚ))

/-- `M · e(z)` where `e(z) = (z₀/4, z₁/4, z₂/4, 1 − (z₀+z₁+z₂)/4)` embeds the cube in the simplex. -/
def emb (M : ℕ) (z : List ℚ) (j : ℕ) : ℚ :=
  if j < 3 then (M : ℚ) * z.getD j 0 / 4
  else (M : ℚ) * (1 - (z.getD 0 0 + z.getD 1 0 + z.getD 2 0) / 4)

/-- Sperner label: least `j` with `λⱼ > 0` and `G(λ)ⱼ ≤ λⱼ`, where `G = e ∘ g ∘ r`. -/
def labCLS (s : List Bool) (y : List ℕ) : ℕ :=
  let M := ContiguousCake597.Approximate.MEM.Mof s
  let z := gq s (pt s y)
  ((List.range 4).filter fun j => decide (0 < pc M y j) && decide (emb M z j ≤ (pc M y j : ℚ))).headD 0

def dist3 (x z : List ℚ) : ℚ :=
  max |x.getD 0 0 - z.getD 0 0| (max |x.getD 1 0 - z.getD 1 0| |x.getD 2 0 - z.getD 2 0|)

/-- Answer read off the four vertices `vs` of a fully labelled room: a violation of the Lipschitz
condition of `g` between vertex 0 and another vertex, else the point of vertex 0 if it is an
`ε`-local optimum, else a violation of the Lipschitz condition of `p` between it and its image. -/
def ansCLS (s : List Bool) (vs : List (List ℕ)) : List Bool :=
  let x0 := pt s (vs.getD 0 [])
  let bad := (List.range 3).filter fun b =>
    decide (lipOf s * dist3 x0 (pt s (vs.getD (b + 1) [])) < dist3 (gq s x0) (gq s (pt s (vs.getD (b + 1) []))))
  if bad = [] then
    (if pq s x0 - epsOf s ≤ pq s (gq s x0) then false :: encList encRat x0
     else true :: false :: (encList encRat x0 ++ encList encRat (gq s x0)))
  else true :: true :: (encList encRat x0 ++ encList encRat (pt s (vs.getD (bad.headD 0 + 1) [])))

end NetworkEquilibriumCLS.LinearNash.CLSPPAD


