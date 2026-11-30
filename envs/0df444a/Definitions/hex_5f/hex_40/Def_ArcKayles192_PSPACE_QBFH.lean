-- Prove2me | Definitions.hex_5f.hex_40.Def_ArcKayles192_PSPACE_QBFH
-- name    : ArcKayles192_PSPACE_QBFH
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:57:08.171558+00:00
-- url     : https://prove2.me/theorems/5f40cf89-29cd-5640-830c-ecaeec286661
-- title:
--   Space-bounded TM2 configurations and the Savitch QBF (PSPACE-hardness of QBF)
-- statement:
--   Shared vocabulary for the PSPACE-hardness of QBF: a space-bounded multi-stack Turing machine (Mathlib's `FinTM2`) is reduced to a CNF quantified Boolean formula by the Savitch / Stockmeyer–Meyer construction.
--
--   **Part 1: machines.** Let $M$ be a `FinTM2`. Every symbol that can ever lie on a work stack $k$ is either pushed by an instruction of the program (pushed values are functions of the finite internal state) or belongs to the finite input/output alphabet; this finite set is $\mathrm{Sym}(M,k)$. A configuration $c$ is *good for space* $P$ if all its stack symbols lie in $\mathrm{Sym}$ and its total stack length $\sum_k |c.\mathrm{stk}\,k|$ is at most $P$. The *total step* $\mathrm{stepTotal}(c)$ performs one step of $M$, and leaves halted configurations fixed.
--
--   A configuration is encoded by the fixed-width bit string $\mathrm{encCfg}(M,P,c)$: the label and the state, then for each stack the first $P$ cells from the top, every item written as a width-$B$ unary code, where an empty cell has code $0$. Its length
--
--   $$\mathrm{encLen}(M,P) = B\,(2+|K|\,P)$$
--
--   depends only on $M$ and $P$.
--
--   **Part 2: formulas.** Given a Boolean circuit $C$ on $N$ bits, words $X, Y\in\{0,1\}^N$ and a depth $K$, the CNF QBF $\mathrm{qbfOf}(N,K,C,X,Y)$ has the prefix
--
--   $$\exists U_0V_0\;\exists Z_1\forall b_1\exists U_1V_1\;\cdots\;\exists Z_K\forall b_K\exists U_KV_K\;\exists g .$$
--
--   Its matrix consists of four groups of clauses:
--
--   1. unit clauses $U_0=X$ and $V_0=Y$;
--   2. multiplexer clauses, saying that $(U_i,V_i)=(U_{i-1},Z_i)$ if $b_i=0$ and $(U_i,V_i)=(Z_i,V_{i-1})$ if $b_i=1$;
--   3. Tseitin clauses for the gates $g$ of $C$ evaluated on $U_K$;
--   4. clauses saying $V_K=C(U_K)$.
--
--   This formula is true iff $C^{2^K}(X)=Y$.
--
--   **Formalization Note** CNF instances are built with `ofLists` from a variable count, a prefix list and clauses given as lists of literals (variable, sign); the circuits are those of `AMRangeAvoid.Characterization`.
-- source:
--   Standard reduction (Stockmeyer–Meyer 1973; Savitch 1970), as cited in Bonnet, Arc Kayles is PSPACE-complete, STOC 2027 #192, §2.2 p.4 (PSPACE-hardness of Pos CNF via Schaefer [13])

import Mathlib
import Definitions.hex_34.hex_40.Def_QBFBackdoor_encCNF
import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol
import Definitions.hex_3c.hex_01.Def_OptimalQueuingComplexity_Restless_PSPACEComplete

/-! # Shared notions for PSPACE-hardness of QBF (TM2 space-bounded machines → CNF QBF)

Part 1: a space-bounded Mathlib `FinTM2`: the finitely many symbols that can ever be on a stack,
"good" configurations (symbols from that finite set, total stack length ≤ P), the total step
function (absorbing at halted configurations), and a fixed-width bit encoding of configurations.

Part 2: a CNF QBF, built from a Boolean circuit `C` on `N` bits, two `N`-bit words `X, Y` and a
depth `K`, that is true iff `C^[2^K] X = Y` (Savitch/Stockmeyer–Meyer with multiplexers). -/

namespace ArcKayles192.PSPACE.QBFH

open Turing AMRangeAvoid.Characterization

instance instFintypeK (M : FinTM2) : Fintype M.K := M.kFin
instance instFintypeΛ (M : FinTM2) : Fintype M.Λ := M.ΛFin
instance instFintypeσ (M : FinTM2) : Fintype M.σ := M.σFin
instance instFintypeΓ₀ (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

section Machine

variable (M : FinTM2)

/-- Configurations of `M` (unfolded). -/
abbrev CfgT := Turing.TM2.Cfg M.Γ M.Λ M.σ

/-- The symbols (with their stack) pushed by some `push` instruction of a statement. -/
def pushed : Turing.TM2.Stmt M.Γ M.Λ M.σ → Set (Σ k, M.Γ k)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, M.Γ k)) ∪ pushed q
  | .peek _ _ q => pushed q
  | .pop _ _ q => pushed q
  | .load _ q => pushed q
  | .branch _ q₁ q₂ => pushed q₁ ∪ pushed q₂
  | .goto _ => ∅
  | .halt => ∅

/-- The symbols that may appear on stack `k`: those pushed by the program, and every symbol of
the input stack `k₀` and of the output stack `k₁`. -/
def Sym (k : M.K) : Set (M.Γ k) :=
  {γ | (⟨k, γ⟩ : Σ k, M.Γ k) ∈ ⋃ l, pushed M (M.m l)} ∪ {_γ | k = M.k₀ ∨ k = M.k₁}

/-- The total step function: one step, or stay put at a halted configuration. -/
def stepTotal (c : CfgT M) : CfgT M := (M.step c).getD c

/-- Total stack length of a configuration (the space measure of `InPSPACE`). -/
def stackSize (c : CfgT M) : ℕ := ∑ k, (c.stk k).length

/-- A configuration is good for space `P`: its symbols lie in `Sym` and its total stack length is
at most `P`. -/
def Good (P : ℕ) (c : CfgT M) : Prop :=
  (∀ k, ∀ γ ∈ c.stk k, γ ∈ Sym M k) ∧ stackSize M c ≤ P

/-- Width-`B` code of a number `j ≤ B` (`j` ones then zeros; always of length `B`). -/
def ucode (B j : ℕ) : List Bool := List.replicate (min j B) true ++ List.replicate (B - j) false

/-- Number of symbols of stack `k` (0 if `Sym` is infinite, which does not happen for the
machines considered). -/
noncomputable def symCard (k : M.K) : ℕ := by
  classical
  exact if h : (Sym M k).Finite then @Fintype.card _ h.fintype else 0

/-- Index (from 1) of a symbol of `Sym M k`; 0 for other symbols. -/
noncomputable def symIdx (k : M.K) (γ : M.Γ k) : ℕ := by
  classical
  exact if h : (Sym M k).Finite ∧ γ ∈ Sym M k then
    (((@Fintype.equivFin _ h.1.fintype) ⟨γ, h.2⟩ : Fin _) : ℕ) + 1 else 0

/-- Index of a label (0 = halted). -/
noncomputable def labIdx : Option M.Λ → ℕ
  | none => 0
  | some l => (Fintype.equivFin M.Λ l : ℕ) + 1

/-- Index of an internal state. -/
noncomputable def stIdx (v : M.σ) : ℕ := Fintype.equivFin M.σ v

/-- Cell index: 0 for an empty cell (above the top of the stack). -/
noncomputable def cellIdx (k : M.K) : Option (M.Γ k) → ℕ
  | none => 0
  | some γ => symIdx M k γ

/-- The common code width. -/
noncomputable def width : ℕ := (∑ k, symCard M k) + Fintype.card M.Λ + Fintype.card M.σ + 1

/-- A fixed enumeration of the stacks. -/
noncomputable def kList : List M.K := (Finset.univ : Finset M.K).toList

/-- **Fixed-width encoding** of a configuration with stacks padded/truncated to `P` cells
(cell `i` of stack `k` is the `i`-th symbol from the top). Length `encLen M P`. -/
noncomputable def encCfg (P : ℕ) (c : CfgT M) : List Bool :=
  ucode (width M) (labIdx M c.l) ++ ucode (width M) (stIdx M c.var) ++
    (kList M).flatMap (fun k => (List.range P).flatMap
      (fun i => ucode (width M) (cellIdx M k (c.stk k)[i]?)))

/-- The length of `encCfg M P c`. -/
noncomputable def encLen (P : ℕ) : ℕ := width M * (2 + Fintype.card M.K * P)

end Machine

section Formula

/-- A CNF QBF instance from a variable count, a prefix (`true` = ∃, `false` = ∀; missing entries
read as `false`) and clauses given as lists of literals `(variable, sign)`; literals with an
out-of-range variable are dropped. -/
def ofLists (n : ℕ) (q : List Bool) (cls : List (List (ℕ × Bool))) : QBFBackdoor.CNFInst where
  n := n
  m := cls.length
  φ := { q := fun j => q.getD j.val false
         clause := fun i => ((cls.get i).filterMap
           (fun l => if h : l.1 < n then some ((⟨l.1, h⟩ : Fin n), l.2) else none)).toFinset }

/-- First variable of level `i ≥ 1` (levels have `3N+1` variables `Z_i, b_i, U_i, V_i`). -/
def lvlBase (N i : ℕ) : ℕ := 2 * N + (i - 1) * (3 * N + 1)
/-- Variable `U_i[j]` (`U_0` = variables `0..N-1`). -/
def uVar (N i j : ℕ) : ℕ := if i = 0 then j else lvlBase N i + N + 1 + j
/-- Variable `V_i[j]` (`V_0` = variables `N..2N-1`). -/
def vVar (N i j : ℕ) : ℕ := if i = 0 then N + j else lvlBase N i + 2 * N + 1 + j
/-- Variable `Z_i[j]`, `i ≥ 1`. -/
def zVar (N i j : ℕ) : ℕ := lvlBase N i + j
/-- The universal variable `b_i`, `i ≥ 1`. -/
def bVar (N i : ℕ) : ℕ := lvlBase N i + N
/-- First gate variable. -/
def gBase (N K : ℕ) : ℕ := 2 * N + K * (3 * N + 1)
/-- Number of variables with `G` gates. -/
def nVars (N K G : ℕ) : ℕ := gBase N K + G
/-- Quantifier prefix: the variables `b_i` are universal, all others existential. -/
def prefixBits (N K G : ℕ) : List Bool :=
  (List.range (nVars N K G)).map
    (fun x => !(decide (2 * N ≤ x ∧ x < gBase N K ∧ (x - 2 * N) % (3 * N + 1) = N)))

/-- Clauses for `a ↔ b`. -/
def eqClauses (a b : ℕ) : List (List (ℕ × Bool)) := [[(a, false), (b, true)], [(a, true), (b, false)]]
/-- Clauses for `g → (a ↔ b)` where `g` is a literal written positively in the clause:
`g ∨ (a ↔ b)`. -/
def guardEq (g : ℕ × Bool) (a b : ℕ) : List (List (ℕ × Bool)) := (eqClauses a b).map (g :: ·)

/-- Multiplexer clauses of level `i ≥ 1`: `b_i = 0 → (U_i, V_i) = (U_{i-1}, Z_i)` and
`b_i = 1 → (U_i, V_i) = (Z_i, V_{i-1})`. -/
def muxClauses (N i : ℕ) : List (List (ℕ × Bool)) :=
  (List.range N).flatMap fun j =>
    guardEq (bVar N i, true) (uVar N i j) (uVar N (i - 1) j) ++
    guardEq (bVar N i, true) (vVar N i j) (zVar N i j) ++
    guardEq (bVar N i, false) (uVar N i j) (zVar N i j) ++
    guardEq (bVar N i, false) (vVar N i j) (vVar N (i - 1) j)

/-- Unit clauses `U_0 = X`, `V_0 = Y`. -/
def unitClauses (N : ℕ) (X Y : List Bool) : List (List (ℕ × Bool)) :=
  (List.range N).map (fun j => [(uVar N 0 j, X.getD j false)]) ++
    (List.range N).map (fun j => [(vVar N 0 j, Y.getD j false)])

/-- Tseitin clauses of gate number `t` (variable `gb + t`), inputs read from `U_K`. -/
def gateClauses (N K gb : ℕ) : Gate × ℕ → List (List (ℕ × Bool))
  | (.const b, t) => [[(gb + t, b)]]
  | (.input i, t) => eqClauses (gb + t) (uVar N K i)
  | (.neg i, t) => [[(gb + t, false), (gb + i, false)], [(gb + t, true), (gb + i, true)]]
  | (.conj i j, t) => [[(gb + t, false), (gb + i, true)], [(gb + t, false), (gb + j, true)],
      [(gb + t, true), (gb + i, false), (gb + j, false)]]
  | (.disj i j, t) => [[(gb + t, true), (gb + i, false)], [(gb + t, true), (gb + j, false)],
      [(gb + t, false), (gb + i, true), (gb + j, true)]]

/-- Output clauses `V_K[j] ↔ (output gate j)`. -/
def outClauses (N K gb : ℕ) (outs : List ℕ) : List (List (ℕ × Bool)) :=
  outs.zipIdx.flatMap fun oj => eqClauses (vVar N K oj.2) (gb + oj.1)

/-- **The QBF** `∃U₀V₀ ∃Z₁∀b₁∃U₁V₁ … ∃Z_K∀b_K∃U_KV_K ∃gates. U₀=X ∧ V₀=Y ∧ MUX ∧ V_K = C(U_K)`. -/
def qbfOf (N K : ℕ) (C : Circuit) (X Y : List Bool) : QBFBackdoor.CNFInst :=
  ofLists (nVars N K C.gates.length) (prefixBits N K C.gates.length)
    (unitClauses N X Y ++ (List.range K).flatMap (fun i => muxClauses N (i + 1)) ++
      C.gates.zipIdx.flatMap (gateClauses N K (gBase N K)) ++
      outClauses N K (gBase N K) C.outputs)

end Formula

end ArcKayles192.PSPACE.QBFH


