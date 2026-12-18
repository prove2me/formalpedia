-- Prove2me | Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit
-- name    : ProperEqExtensive_Circuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:24.145834+00:00
-- url     : https://prove2.me/theorems/4f8a3cbd-a8f5-5031-baf7-772ae2787a75
-- title:
--   Arithmetic and Boolean circuits; the classes FIXP_a, PPAD, PLS, CLS; LCP families affine in ε
-- statement:
--   An arithmetic circuit is a straight-line list of gates (inputs, rational constants, $+,-,\times,\max,\min$ of earlier gates) with designated outputs (§2.2). It is piecewise linear if every multiplication gate has a constant-gate operand, piecewise linear in input $p$ if every multiplication gate has an operand that is a constant gate or depends on no input other than $p$, and multilinear for a game (with input $k$ owned by player $\mathrm{blk}(k)$) if it uses only inputs, constants, $+$ and $\times$ and the operands of every multiplication depend on disjoint sets of players. FIXP$_a$ (Definition 2.7): total search problems reducing to: given a circuit $f:[0,1]^n\to[0,1]^n$ and rational $\delta>0$, find a rational $x\in[0,1]^n$ with $\|x-x^*\|_2\le\delta$ for a fixed point $x^*$. PPAD (Definition 2.8): reducing to: given a piecewise linear circuit $f:[0,1]^n\to[0,1]^n$, find an exact (rational) fixed point. PLS: reducing to LocalOpt (Boolean circuits $S,V$ on $n$ bits; find $v$ with $V(S(v))\ge V(v)$). CLS: reducing to Continuous-LocalOpt (rational $\varepsilon,L>0$, piecewise linear circuits $p:[0,1]^n\to[0,1]$, $g:[0,1]^n\to[0,1]^n$; find rational $x$ with $p(g(x))\ge p(x)-\varepsilon$ or rational $x,y$ violating $L$-Lipschitzness of $p$ or $g$ in $\|\cdot\|_2$). None of the classes requires efficient verification (Remark 2.9). Codes that encode no valid instance of a canonical problem have every string as a solution. An LCP family $\mathrm{LCP}(\varepsilon)$: $v\ge0$, $w=q_0+\varepsilon q_1+(M_0+\varepsilon M_1)v\ge0$, $v^\top w=0$, with a fixed coordinate selection of $m$ coordinates.
--
--   **Formalization Note** The paper does not define PLS or CLS; the Lean uses their standard complete problems (Johnson–Papadimitriou–Yannakakis 1988; Daskalakis–Papadimitriou 2011; Fearnley et al. 2023) with Remark 2.9's no-verification convention. "Multilinear" is the paper's gate condition read with player blocks, which makes the utility affine in each player's strategy as §2.1 requires.
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, §2.2, p. 6 (PDF 8); Definitions 2.7-2.8, p. 6 (PDF 8); Lemma 5.5, p. 14 (PDF 16)

import Mathlib
import Definitions.hex_57.hex_2d.Def_ProperEqExtensive_Cx

noncomputable section

namespace ProperEqExtensive

open Classical

/-! ### Arithmetic circuits (§2.2, p. 6, PDF 8) -/

/-- A gate of an arithmetic circuit: an input variable, a rational constant, or one of
`+, −, ×, max, min` applied to two earlier gates (referred to by their position). -/
inductive Gate
  | input (k : ℕ)
  | const (q : ℚ)
  | add (a b : ℕ)
  | sub (a b : ℕ)
  | mul (a b : ℕ)
  | max (a b : ℕ)
  | min (a b : ℕ)

/-- An arithmetic circuit with `nIn` inputs: a straight-line list of gates (gate `i` may only use
gates `< i`) and a list of output gates. -/
structure Circuit where
  nIn : ℕ
  gates : List Gate
  outs : List ℕ

/-- The value of a gate given the input assignment and the values of the earlier gates. -/
def Gate.eval (inp : ℕ → ℝ) (prev : List ℝ) : Gate → ℝ
  | .input k => inp k
  | .const q => (q : ℝ)
  | .add a b => prev.getD a 0 + prev.getD b 0
  | .sub a b => prev.getD a 0 - prev.getD b 0
  | .mul a b => prev.getD a 0 * prev.getD b 0
  | .max a b => Max.max (prev.getD a 0) (prev.getD b 0)
  | .min a b => Min.min (prev.getD a 0) (prev.getD b 0)

/-- The operands of a gate. -/
def Gate.args : Gate → List ℕ
  | .input _ => []
  | .const _ => []
  | .add a b => [a, b]
  | .sub a b => [a, b]
  | .mul a b => [a, b]
  | .max a b => [a, b]
  | .min a b => [a, b]

/-- The set of input variables a gate syntactically depends on, given those of earlier gates. -/
def Gate.supp (prev : List (Finset ℕ)) : Gate → Finset ℕ
  | .input k => {k}
  | .const _ => ∅
  | g => (g.args.map (fun a => prev.getD a ∅)).foldr (· ∪ ·) ∅

namespace Circuit

/-- The values of all gates on the input assignment `inp`. -/
def values (C : Circuit) (inp : ℕ → ℝ) : List ℝ :=
  C.gates.foldl (fun vals g => vals ++ [g.eval inp vals]) []

/-- The syntactic input-supports of all gates. -/
def supports (C : Circuit) : List (Finset ℕ) :=
  C.gates.foldl (fun acc g => acc ++ [g.supp acc]) []

/-- The value of the `o`-th output on the input assignment `inp`. -/
def outVal (C : Circuit) (inp : ℕ → ℝ) (o : ℕ) : ℝ :=
  (C.values inp).getD (C.outs.getD o 0) 0

/-- Extend a vector `x ∈ ℝ^n` by zeros to an input assignment. -/
def extend {n : ℕ} (x : Fin n → ℝ) : ℕ → ℝ := fun k => if h : k < n then x ⟨k, h⟩ else 0

/-- The function `ℝ^n → ℝ^p` computed by the circuit. -/
def toFun (C : Circuit) {n : ℕ} (p : ℕ) (x : Fin n → ℝ) : Fin p → ℝ :=
  fun o => C.outVal (extend x) o

/-- Well-formedness: inputs are among the `nIn` input variables, every gate uses only earlier
gates, and every output is a gate. -/
def WellFormed (C : Circuit) : Prop :=
  (∀ i (h : i < C.gates.length), (∀ k, C.gates[i] = .input k → k < C.nIn) ∧
      ∀ a ∈ (C.gates[i]).args, a < i) ∧
    ∀ o ∈ C.outs, o < C.gates.length

/-- The circuit has `n` inputs and `p` outputs. -/
def HasShape (C : Circuit) (n p : ℕ) : Prop := C.WellFormed ∧ C.nIn = n ∧ C.outs.length = p

/-- §2.2: a circuit is piecewise linear if every multiplication gate is a multiplication by a
rational constant (one operand is a constant gate). -/
def IsPL (C : Circuit) : Prop :=
  ∀ i (h : i < C.gates.length) a b, C.gates[i] = .mul a b →
    (∃ q, C.gates[a]? = some (.const q)) ∨ (∃ q, C.gates[b]? = some (.const q))

/-- Piecewise linear "when the input `p` is treated as a constant" (Lemma 5.4): every
multiplication gate has an operand that is a constant gate or depends on no input other than
`p`. -/
def IsPLInParam (C : Circuit) (p : ℕ) : Prop :=
  ∀ i (h : i < C.gates.length) a b, C.gates[i] = .mul a b →
    ((∃ q, C.gates[a]? = some (.const q)) ∨ C.supports.getD a ∅ ⊆ {p}) ∨
    ((∃ q, C.gates[b]? = some (.const q)) ∨ C.supports.getD b ∅ ⊆ {p})

/-- §2.2: a multilinear circuit for a game whose input `k` belongs to player `blk k`: it uses only
inputs, rational constants, `+` and `×`, and the two operands of every multiplication gate
depend on disjoint sets of players. Such a circuit is affine in each player's block of inputs. -/
def IsMultilinear (C : Circuit) (blk : ℕ → ℕ) : Prop :=
  ∀ i (h : i < C.gates.length),
    (∃ k, C.gates[i] = .input k) ∨ (∃ q, C.gates[i] = .const q) ∨ (∃ a b, C.gates[i] = .add a b) ∨
    ∃ a b, C.gates[i] = .mul a b ∧
      Disjoint ((C.supports.getD a ∅).image blk) ((C.supports.getD b ∅).image blk)

/-- `C` maps `[0,1]^n` into `[0,1]^p`. -/
def MapsCube (C : Circuit) (n p : ℕ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) → ∀ o, C.toFun p x o ∈ Set.Icc (0 : ℝ) 1

end Circuit

/-- Code of a gate. -/
def encGate : Gate → List Bool
  | .input k => encNat 0 ++ encNat k
  | .const q => encNat 1 ++ encRat q
  | .add a b => encNat 2 ++ encNat a ++ encNat b
  | .sub a b => encNat 3 ++ encNat a ++ encNat b
  | .mul a b => encNat 4 ++ encNat a ++ encNat b
  | .max a b => encNat 5 ++ encNat a ++ encNat b
  | .min a b => encNat 6 ++ encNat a ++ encNat b

/-- Code of a circuit: number of inputs, gate list, output list. -/
def encCircuit (C : Circuit) : List Bool :=
  encNat C.nIn ++ encList encGate C.gates ++ encList encNat C.outs

/-- Euclidean distance `‖x − y‖₂` on `ℝ^n`. -/
def eucDist {n : ℕ} (x y : Fin n → ℝ) : ℝ := Real.sqrt (∑ k, (x k - y k) ^ 2)

/-- The unit cube `[0,1]^n`. -/
def cube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1}

/-! ### Boolean circuits (for the PLS-complete problem LocalOpt) -/

/-- A gate of a Boolean circuit. -/
inductive BGate
  | input (k : ℕ)
  | tt
  | ff
  | and (a b : ℕ)
  | or (a b : ℕ)
  | not (a : ℕ)

/-- A Boolean circuit: straight-line gate list and outputs. -/
structure BCircuit where
  nIn : ℕ
  gates : List BGate
  outs : List ℕ

/-- Value of a Boolean gate given the inputs and the earlier gate values. -/
def BGate.eval (inp : ℕ → Bool) (prev : List Bool) : BGate → Bool
  | .input k => inp k
  | .tt => true
  | .ff => false
  | .and a b => prev.getD a false && prev.getD b false
  | .or a b => prev.getD a false || prev.getD b false
  | .not a => !(prev.getD a false)

/-- The operands of a Boolean gate. -/
def BGate.args : BGate → List ℕ
  | .input _ => []
  | .tt => []
  | .ff => []
  | .and a b => [a, b]
  | .or a b => [a, b]
  | .not a => [a]

namespace BCircuit

/-- Values of all gates. -/
def values (C : BCircuit) (inp : ℕ → Bool) : List Bool :=
  C.gates.foldl (fun vals g => vals ++ [g.eval inp vals]) []

/-- The output bit string of `C` on the bit string `x`. -/
def run (C : BCircuit) (x : List Bool) : List Bool :=
  C.outs.map (fun o => (C.values (fun k => x.getD k false)).getD o false)

/-- Well-formedness with `n` inputs and `p` outputs. -/
def HasShape (C : BCircuit) (n p : ℕ) : Prop :=
  C.nIn = n ∧ C.outs.length = p ∧ (∀ o ∈ C.outs, o < C.gates.length) ∧
    ∀ i (h : i < C.gates.length), (∀ k, C.gates[i] = .input k → k < n) ∧
      ∀ a ∈ (C.gates[i]).args, a < i

end BCircuit

/-- Code of a Boolean gate. -/
def encBGate : BGate → List Bool
  | .input k => encNat 0 ++ encNat k
  | .tt => encNat 1
  | .ff => encNat 2
  | .and a b => encNat 3 ++ encNat a ++ encNat b
  | .or a b => encNat 4 ++ encNat a ++ encNat b
  | .not a => encNat 5 ++ encNat a

/-- Code of a Boolean circuit. -/
def encBCircuit (C : BCircuit) : List Bool :=
  encNat C.nIn ++ encList encBGate C.gates ++ encList encNat C.outs

/-- The number written in binary by a bit string (most significant bit first). -/
def bitsVal (l : List Bool) : ℕ := l.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

/-! ### Canonical complete problems and the classes FIXP_a, PPAD, PLS, CLS -/

/-- Definition 2.7: the FIXP_a problem. Instance: an arithmetic circuit `f : [0,1]^n → [0,1]^n`
(gates `+, −, ×, max, min`, rational constants) and a rational `δ > 0` in binary. Solutions: (codes
of) rational points `x ∈ [0,1]^n` with `‖x − x*‖₂ ≤ δ` for a fixed point `x*` of `f`. Strings that
encode no instance have every string as a solution. -/
def fixpaProblem : SearchProblem := fun c =>
  {y | (¬ ∃ (C : Circuit) (n : ℕ) (δ : ℚ), C.HasShape n n ∧ C.MapsCube n n ∧ 0 < δ ∧
          c = encNat n ++ encCircuit C ++ encRat δ) ∨
    ∃ (C : Circuit) (n : ℕ) (δ : ℚ), C.HasShape n n ∧ C.MapsCube n n ∧ 0 < δ ∧
      c = encNat n ++ encCircuit C ++ encRat δ ∧
      ∃ x : Fin n → ℚ, y = encRatVec x ∧ (fun k => (x k : ℝ)) ∈ cube n ∧
        ∃ xs ∈ cube n, C.toFun n xs = xs ∧ eucDist (fun k => (x k : ℝ)) xs ≤ δ}

/-- Definition 2.8: the PPAD problem. Instance: a piecewise linear arithmetic circuit
`f : [0,1]^n → [0,1]^n`. Solutions: (codes of) exact rational fixed points of `f`. -/
def ppadProblem : SearchProblem := fun c =>
  {y | (¬ ∃ (C : Circuit) (n : ℕ), C.HasShape n n ∧ C.IsPL ∧ C.MapsCube n n ∧
          c = encNat n ++ encCircuit C) ∨
    ∃ (C : Circuit) (n : ℕ), C.HasShape n n ∧ C.IsPL ∧ C.MapsCube n n ∧
      c = encNat n ++ encCircuit C ∧
      ∃ x : Fin n → ℚ, y = encRatVec x ∧ (fun k => (x k : ℝ)) ∈ cube n ∧
        C.toFun n (fun k => (x k : ℝ)) = fun k => (x k : ℝ)}

/-- LocalOpt (the standard PLS-complete problem, Johnson–Papadimitriou–Yannakakis 1988, in the
form used by Fearnley et al. 2023). Instance: Boolean circuits `S, V : {0,1}^n → {0,1}^n`.
Solutions: bit strings `v ∈ {0,1}^n` with `V(S(v)) ≥ V(v)` (values read in binary). -/
def localOptProblem : SearchProblem := fun c =>
  {y | (¬ ∃ (S V : BCircuit) (n : ℕ), S.HasShape n n ∧ V.HasShape n n ∧
          c = encNat n ++ encBCircuit S ++ encBCircuit V) ∨
    ∃ (S V : BCircuit) (n : ℕ), S.HasShape n n ∧ V.HasShape n n ∧
      c = encNat n ++ encBCircuit S ++ encBCircuit V ∧
      ∃ v : List Bool, v.length = n ∧ y = encBits v ∧ bitsVal (V.run v) ≤ bitsVal (V.run (S.run v))}

/-- Continuous-LocalOpt (the standard CLS-complete problem, Daskalakis–Papadimitriou 2011,
Fearnley et al. 2023). Instance: rationals `ε, L > 0` and piecewise linear arithmetic circuits
`p : [0,1]^n → [0,1]`, `g : [0,1]^n → [0,1]^n`. Solutions: a rational `x ∈ [0,1]^n` with
`p(g(x)) ≥ p(x) − ε`, or rational `x, y ∈ [0,1]^n` witnessing that `p` or `g` is not
`L`-Lipschitz (Euclidean norm). -/
def contLocalOptProblem : SearchProblem := fun c =>
  {y | (¬ ∃ (P G : Circuit) (n : ℕ) (ε L : ℚ), P.HasShape n 1 ∧ G.HasShape n n ∧ P.IsPL ∧ G.IsPL ∧
          P.MapsCube n 1 ∧ G.MapsCube n n ∧ 0 < ε ∧ 0 < L ∧
          c = encNat n ++ encCircuit P ++ encCircuit G ++ encRat ε ++ encRat L) ∨
    ∃ (P G : Circuit) (n : ℕ) (ε L : ℚ), P.HasShape n 1 ∧ G.HasShape n n ∧ P.IsPL ∧ G.IsPL ∧
      P.MapsCube n 1 ∧ G.MapsCube n n ∧ 0 < ε ∧ 0 < L ∧
      c = encNat n ++ encCircuit P ++ encCircuit G ++ encRat ε ++ encRat L ∧
      ((∃ x : Fin n → ℚ, y = encNat 0 ++ encRatVec x ∧ (fun k => (x k : ℝ)) ∈ cube n ∧
          P.toFun 1 (G.toFun n (fun k => (x k : ℝ))) 0 ≥ P.toFun 1 (fun k => (x k : ℝ)) 0 - ε) ∨
       (∃ x z : Fin n → ℚ, y = encNat 1 ++ encRatVec x ++ encRatVec z ∧
          (fun k => (x k : ℝ)) ∈ cube n ∧ (fun k => (z k : ℝ)) ∈ cube n ∧
          (|P.toFun 1 (fun k => (x k : ℝ)) 0 - P.toFun 1 (fun k => (z k : ℝ)) 0| >
              L * eucDist (fun k => (x k : ℝ)) (fun k => (z k : ℝ)) ∨
           eucDist (G.toFun n (fun k => (x k : ℝ))) (G.toFun n (fun k => (z k : ℝ))) >
              L * eucDist (fun k => (x k : ℝ)) (fun k => (z k : ℝ)))))}

/-- Definition 2.7: `R ∈ FIXP_a`: `R` is total and polynomial-time reduces to the FIXP_a
problem (no efficient verification is required, Remark 2.9). -/
def InFIXPa (R : SearchProblem) : Prop := R.Total ∧ SearchReduces R fixpaProblem

/-- Definition 2.8 with Remark 2.9: `R ∈ PPAD`: total and reduces to the PPAD problem. -/
def InPPAD (R : SearchProblem) : Prop := R.Total ∧ SearchReduces R ppadProblem

/-- `R ∈ PLS`: total and reduces to LocalOpt (no efficient verification, as in Remark 2.9). -/
def InPLS (R : SearchProblem) : Prop := R.Total ∧ SearchReduces R localOptProblem

/-- `R ∈ CLS`: total and reduces to Continuous-LocalOpt (no efficient verification). -/
def InCLS (R : SearchProblem) : Prop := R.Total ∧ SearchReduces R contLocalOptProblem

/-! ### Linear complementarity problems with parameters affine in `ε` (Lemma 5.5) -/

/-- A family `LCP(ε)` in `N` variables whose data are affine in `ε`: find `v ≥ 0` with
`w = q(ε) + M(ε) v ≥ 0` and `vᵀw = 0`, where `M(ε) = M₀ + ε M₁`, `q(ε) = q₀ + ε q₁`. The map
`proj` reads `m` designated coordinates of a solution. -/
structure LCPFamily (m : ℕ) where
  N : ℕ
  M0 : Fin N → Fin N → ℚ
  M1 : Fin N → Fin N → ℚ
  q0 : Fin N → ℚ
  q1 : Fin N → ℚ
  proj : Fin m → Fin N

namespace LCPFamily

variable {m : ℕ}

/-- `w = q(ε) + M(ε) v`. -/
def slack (L : LCPFamily m) (ε : ℝ) (v : Fin L.N → ℝ) (i : Fin L.N) : ℝ :=
  (L.q0 i : ℝ) + ε * L.q1 i + ∑ j, ((L.M0 i j : ℝ) + ε * L.M1 i j) * v j

/-- `v` solves `LCP(ε)`. -/
def Solves (L : LCPFamily m) (ε : ℝ) (v : Fin L.N → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ (∀ i, 0 ≤ L.slack ε v i) ∧ ∑ i, v i * L.slack ε v i = 0

end LCPFamily

/-- Code of an LCP family. -/
def encLCP {m : ℕ} (L : LCPFamily m) : List Bool :=
  encNat L.N ++ encList encRatVec (List.ofFn L.M0) ++ encList encRatVec (List.ofFn L.M1) ++
    encRatVec L.q0 ++ encRatVec L.q1 ++ encList encNat (List.ofFn fun i => (L.proj i : ℕ))

end ProperEqExtensive


