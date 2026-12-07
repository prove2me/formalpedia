-- Prove2me | Definitions.hex_92.hex_37.Def_CoupledLayerProduct_Balanced
-- name    : CoupledLayerProduct_Balanced
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:48:39.057405+00:00
-- url     : https://prove2.me/theorems/9237104e-88b6-5934-aaac-86c604825e98
-- title:
--   Balanced product $\mathrm{CSS}_1\otimes_G\mathrm{CSS}_2$ and its coupled-layer construction
-- statement:
--   Let a group $G$ act by permutations of the bases, from the right on $A_1,Q_1,B_1$ (written $u\cdot g$) and from the left on $A_2,Q_2,B_2$.
--
--   1. **Compatibility.** The action on $\mathrm{CSS}_1$ is compatible with the checks if $q\cdot g\in a\cdot g\iff q\in a$ and $q\cdot g\in b\cdot g\iff q\in b$; likewise $g\cdot q\in g\cdot a\iff q\in a$ etc. on $\mathrm{CSS}_2$. The action on a set is **free** if no $g\neq1$ has a fixed point.
--   2. **Orbit representatives.** A choice $w\mapsto\tilde w$ of a representative in each orbit of $G\backslash W$; $g_w$ denotes an element with $w=g_w\cdot\tilde w$ (unique when the action is free). $\tilde A_2,\tilde B_2,\tilde Q_2$ are the sets of representatives.
--   3. **Balanced product.** $V\otimes_G W=V\otimes W/(v\cdot g\otimes w\sim v\otimes g\cdot w)$; on bases, its basis is the set of classes $[u\otimes w]$ of basis pairs. The balanced product code $\mathrm{CSS}_1\otimes_G\mathrm{CSS}_2$ is Eq. (1) with $\otimes$ replaced by $\otimes_G$: X-checks $(A_1\otimes_G Q_2)\oplus(Q_1\otimes_G A_2)$, qubits $(A_1\otimes_G B_2)\oplus(Q_1\otimes_G Q_2)\oplus(B_1\otimes_G A_2)$, Z-checks $(B_1\otimes_G Q_2)\oplus(Q_1\otimes_G B_2)$, with the coboundaries induced by $\delta_{C\otimes D}$: the X-stabilizer of a check class $[c]$ is $[\delta^{-1}(c)]$, and the Z-stabilizer of a Z-check class is the corresponding row of the induced $\delta^0$ in the class bases.
--   4. **Coupled-layer construction.** Qubits $(A_1\times\tilde B_2)\sqcup(Q_1\times\tilde Q_2)\sqcup(B_1\times\tilde A_2)$, identified with the qubit classes by $\iota(u,\tilde w)=[u\otimes\tilde w]$;
--   $$\mathcal S_0=\big\langle a_1^{(\tilde q_2)},\,b_1^{(\tilde q_2)},\,X_{a_1,\tilde b_2},\,Z_{b_1,\tilde a_2}\big\rangle,$$
--   $$\alpha(q_1,\tilde a_2)=\prod_{b_1\ni q_1}X_{b_1,\tilde a_2}\prod_{q_2\in\tilde a_2}X_{q_1\cdot g_{q_2},\tilde q_2},\qquad \beta(q_1,\tilde b_2)=\prod_{a_1\ni q_1}Z_{a_1,\tilde b_2}\prod_{q_2\in\tilde b_2}Z_{q_1\cdot g_{q_2},\tilde q_2},$$
--   $$\xi(a_1,\tilde q_2)=a_1^{(\tilde q_2)}\prod_{b_2\ni\tilde q_2}X_{a_1\cdot g_{b_2},\tilde b_2},\qquad \zeta(b_1,\tilde q_2)=b_1^{(\tilde q_2)}\prod_{a_2\ni\tilde q_2}Z_{b_1\cdot g_{a_2},\tilde a_2},$$
--   $$\mu(r,\tilde b_2)=\prod_{a_1\in r}X_{a_1,\tilde b_2},\qquad \nu(m,\tilde a_2)=\prod_{b_1\in m}Z_{b_1,\tilde a_2},$$
--   where inside a product $\tilde q_2,\tilde b_2,\tilde a_2$ denote the representatives of the orbits of $q_2,b_2,a_2$.
--
--   These objects state the coupled-layer construction of the balanced product.
--
--   **Formalization Note** The right action is a left action of $G^{\mathrm{op}}$ ($u\cdot g$ = `op g • u`). The class basis is `Quot` of the relation $(v\cdot g,w)\sim(v,g\cdot w)$; the induced maps use an arbitrary member of each class (`Quot.out`). $g_w$ is chosen with `Classical.choose`.
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Construction of Quantum Product Codes, arXiv:2603.08711v2, main text p. 4 (PDF 4: balanced product, representatives, S0, alpha, beta, xi, zeta); Supplementary Material Sec. IV, SM p. 8 (PDF 13: actions by permutations of bases); SM p. 28 (PDF 33: mu, nu)

import Mathlib
import Definitions.hex_bd.hex_90.Def_CoupledLayerProduct_Basic
import Definitions.hex_6d.hex_54.Def_CoupledLayerProduct_Tensor

set_option linter.unusedVariables false

noncomputable section

/-!
The balanced product `CSS1 ⊗_G CSS2` and its coupled-layer construction for a free group action
(Zhang, Wei, Tantivasadakarn, *Coupled-Layer Construction of Quantum Product Codes*,
arXiv:2603.08711v2, main text p. 4, PDF 4; Supplementary Material Sec. III, SM p. 8, PDF 13;
SM p. 28, PDF 33).

A group `G` acts by permutations of the bases, from the right on `A1, Q1, B1` (written `u · g`,
encoded as a left action of `Gᵐᵒᵖ`: `u · g = op g • u`, so `(u · g) · h = u · (g h)`) and from
the left on `A2, Q2, B2`. Orbit representatives `w̃` of `G \ W` are fixed (`OrbitReps`), and
`g_w` is a group element with `w = g_w · w̃` (unique when the action is free).
-/

namespace CoupledLayerProduct

open MulOpposite

/-- `G` acts on the bases of `CSS1` from the right compatibly with the checks:
`q · g ∈ a · g ⟺ q ∈ a` and `q · g ∈ b · g ⟺ q ∈ b`. -/
def IsRightEquivariant (G : Type*) [Group G] {A Q B : Type*} [Fintype Q]
    [MulAction Gᵐᵒᵖ A] [MulAction Gᵐᵒᵖ Q] [MulAction Gᵐᵒᵖ B] (C : CSSCode A Q B) : Prop :=
  (∀ (g : G) a q, C.hX (op g • a) (op g • q) = C.hX a q) ∧
  (∀ (g : G) b q, C.hZ (op g • b) (op g • q) = C.hZ b q)

/-- `G` acts on the bases of `CSS2` from the left compatibly with the checks:
`g · q ∈ g · a ⟺ q ∈ a` and `g · q ∈ g · b ⟺ q ∈ b`. -/
def IsLeftEquivariant (G : Type*) [Group G] {A Q B : Type*} [Fintype Q]
    [MulAction G A] [MulAction G Q] [MulAction G B] (C : CSSCode A Q B) : Prop :=
  (∀ (g : G) a q, C.hX (g • a) (g • q) = C.hX a q) ∧
  (∀ (g : G) b q, C.hZ (g • b) (g • q) = C.hZ b q)

/-- The action of `G` on `W` is free: no non-identity element has a fixed point. -/
def IsFreeOn (G W : Type*) [Group G] [MulAction G W] : Prop :=
  ∀ (g : G) (w : W), g • w = w → g = 1

/-- A choice of orbit representatives `w̃ = rep w` for the left action of `G` on `W`:
`rep w` lies in the orbit of `w` and depends only on the orbit. -/
structure OrbitReps (G W : Type*) [Group G] [MulAction G W] where
  /-- the representative `w̃` of the orbit of `w` -/
  rep : W → W
  /-- `w = g · w̃` for some `g` -/
  exists_smul_rep : ∀ w, ∃ g : G, g • rep w = w
  /-- the representative depends only on the orbit -/
  rep_smul : ∀ (g : G) (w : W), rep (g • w) = rep w

namespace OrbitReps

variable {G W : Type*} [Group G] [MulAction G W]

/-- `g_w`: a group element with `w = g_w · w̃` (the unique one when the action is free). -/
noncomputable def gOf (R : OrbitReps G W) (w : W) : G :=
  Classical.choose (R.exists_smul_rep w)

/-- The set of chosen representatives, `G \ W` in the basis. -/
abbrev Reps (R : OrbitReps G W) := {w : W // R.rep w = w}

lemma rep_rep (R : OrbitReps G W) (w : W) : R.rep (R.rep w) = R.rep w := by
  obtain ⟨g, hg⟩ := R.exists_smul_rep w
  have h := R.rep_smul g (R.rep w)
  rw [hg] at h
  exact h.symm

/-- The representative `w̃` of the orbit of `w`, as an element of `Reps`. -/
def toRep (R : OrbitReps G W) (w : W) : R.Reps := ⟨R.rep w, R.rep_rep w⟩

end OrbitReps

section Construction

variable {G : Type*} [Group G] {A1 Q1 B1 A2 Q2 B2 : Type*}
  [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
  [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
  [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
  [MulAction Gᵐᵒᵖ A1] [MulAction Gᵐᵒᵖ Q1] [MulAction Gᵐᵒᵖ B1]
  [MulAction G A2] [MulAction G Q2] [MulAction G B2]

/-- The qubits of the balanced coupled-layer construction,
`(A1 × B̃2) ⊕ (Q1 × Q̃2) ⊕ (B1 × Ã2)`: one layer `CSS1^(q̃2)` per representative `q̃2`,
X-ancillas `X_{a1,b̃2}` and Z-ancillas `Z_{b1,ã2}`. -/
abbrev BQubits (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2) :=
  (A1 × RB.Reps) ⊕ (Q1 × RQ.Reps) ⊕ (B1 × RA.Reps)

variable (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2)

/-- Indicator of the ancilla `(a1, b̃2)`. -/
def bAB (a1 : A1) (b : RB.Reps) : BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB → ZMod 2 :=
  Pi.single (Sum.inl (a1, b)) 1

/-- Indicator of the layer qubit `(q1, q̃2)`. -/
def bQQ (q1 : Q1) (q : RQ.Reps) : BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB → ZMod 2 :=
  Pi.single (Sum.inr (Sum.inl (q1, q))) 1

/-- Indicator of the ancilla `(b1, ã2)`. -/
def bBA (b1 : B1) (a : RA.Reps) : BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB → ZMod 2 :=
  Pi.single (Sum.inr (Sum.inr (b1, a))) 1

/-- `a1^(q̃2) = ∏_{q1 ∈ a1} X_{q1,q̃2}`. -/
def balLayerX (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)
    (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2) (a1 : A1) (q : RQ.Reps) : Pauli (BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB) :=
  Xop (∑ q1, C1.hX a1 q1 • bQQ RA RQ RB q1 q)

/-- `b1^(q̃2) = ∏_{q1 ∈ b1} Z_{q1,q̃2}`. -/
def balLayerZ (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)
    (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2) (b1 : B1) (q : RQ.Reps) : Pauli (BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB) :=
  Zop (∑ q1, C1.hZ b1 q1 • bQQ RA RQ RB q1 q)

/-- The stacked system `S0 = ⟨a1^(q̃2), b1^(q̃2), X_{a1,b̃2}, Z_{b1,ã2}⟩` (main text p. 4, PDF 4). -/
def balS0 (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)
    (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2) : Submodule (ZMod 2) (Pauli (BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB)) :=
  Submodule.span (ZMod 2)
    (Set.range (fun p : A1 × RQ.Reps => balLayerX C1 C2 RA RQ RB p.1 p.2) ∪
     Set.range (fun p : B1 × RQ.Reps => balLayerZ C1 C2 RA RQ RB p.1 p.2) ∪
     Set.range (fun p : A1 × RB.Reps => Xop (bAB RA RQ RB p.1 p.2)) ∪
     Set.range (fun p : B1 × RA.Reps => Zop (bBA RA RQ RB p.1 p.2)))

/-- `α(q1, ã2) := ∏_{b1 ∋ q1} X_{b1,ã2} ∏_{q2 ∈ ã2} X_{q1·g_{q2}, q̃2}`. -/
def balAlpha (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)
    (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2) (q1 : Q1) (a : RA.Reps) :
    Pauli (BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB) :=
  Xop (∑ b1, C1.hZ b1 q1 • bBA RA RQ RB b1 a +
       ∑ q2, C2.hX a.1 q2 • bQQ RA RQ RB (op (RQ.gOf q2) • q1) (RQ.toRep q2))

/-- `β(q1, b̃2) := ∏_{a1 ∋ q1} Z_{a1,b̃2} ∏_{q2 ∈ b̃2} Z_{q1·g_{q2}, q̃2}`. -/
def balBeta (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)
    (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2) (q1 : Q1) (b : RB.Reps) :
    Pauli (BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB) :=
  Zop (∑ a1, C1.hX a1 q1 • bAB RA RQ RB a1 b +
       ∑ q2, C2.hZ b.1 q2 • bQQ RA RQ RB (op (RQ.gOf q2) • q1) (RQ.toRep q2))

/-- `ξ(a1, q̃2) := a1^(q̃2) ∏_{b2 ∋ q̃2} X_{a1·g_{b2}, b̃2}`. -/
def balXi (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)
    (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2) (a1 : A1) (q : RQ.Reps) :
    Pauli (BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB) :=
  balLayerX C1 C2 RA RQ RB a1 q +
    Xop (∑ b2, C2.hZ b2 q.1 • bAB RA RQ RB (op (RB.gOf b2) • a1) (RB.toRep b2))

/-- `ζ(b1, q̃2) := b1^(q̃2) ∏_{a2 ∋ q̃2} Z_{b1·g_{a2}, ã2}`. -/
def balZeta (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)
    (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2) (b1 : B1) (q : RQ.Reps) :
    Pauli (BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB) :=
  balLayerZ C1 C2 RA RQ RB b1 q +
    Zop (∑ a2, C2.hX a2 q.1 • bBA RA RQ RB (op (RA.gOf a2) • b1) (RA.toRep a2))

/-- `μ(r_X, b̃2) := ∏_{a1 ∈ r_X} X_{a1,b̃2}` (SM p. 28, PDF 33). -/
def balMu (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)
    (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2) (r : A1 → ZMod 2) (b : RB.Reps) :
    Pauli (BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB) :=
  Xop (∑ a1, r a1 • bAB RA RQ RB a1 b)

/-- `ν(m_Z, ã2) := ∏_{b1 ∈ m_Z} Z_{b1,ã2}` (SM p. 28, PDF 33). -/
def balNu (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)
    (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2) (m : B1 → ZMod 2) (a : RA.Reps) :
    Pauli (BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB) :=
  Zop (∑ b1, m b1 • bBA RA RQ RB b1 a)

/-- The measured set `{α(q1, ã2)} ∪ {β(q1, b̃2)}`. -/
def balCouplingSet (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)
    (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2) : Set (Pauli (BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB)) :=
  Set.range (fun p : Q1 × RA.Reps => balAlpha C1 C2 RA RQ RB p.1 p.2) ∪
  Set.range (fun p : Q1 × RB.Reps => balBeta C1 C2 RA RQ RB p.1 p.2)

end Construction

section BalancedProductCode

variable (G : Type*) [Group G]

/-- The balanced relation on basis pairs, `(v · g, w) ∼ (v, g · w)`
(`V ⊗_G W = V ⊗ W / (v·g ⊗ w ∼ v ⊗ g·w)`, main text p. 4, PDF 4). -/
def BalRel (U W : Type*) [MulAction Gᵐᵒᵖ U] [MulAction G W] (x y : U × W) : Prop :=
  ∃ g : G, x.1 = op g • y.1 ∧ y.2 = g • x.2

/-- The basis of `V ⊗_G W`: orbits of basis pairs under the balanced relation. -/
abbrev BalT (U W : Type*) [MulAction Gᵐᵒᵖ U] [MulAction G W] := Quot (BalRel G U W)

variable {A1 Q1 B1 A2 Q2 B2 : Type*}
  [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
  [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
  [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
  [MulAction Gᵐᵒᵖ A1] [MulAction Gᵐᵒᵖ Q1] [MulAction Gᵐᵒᵖ B1]
  [MulAction G A2] [MulAction G Q2] [MulAction G B2]

/-- X-checks of `CSS1 ⊗_G CSS2`: `(A1 ⊗_G Q2) ⊕ (Q1 ⊗_G A2)`. -/
abbrev BalXChecks := BalT G A1 Q2 ⊕ BalT G Q1 A2

/-- Qubits of `CSS1 ⊗_G CSS2`: `(A1 ⊗_G B2) ⊕ (Q1 ⊗_G Q2) ⊕ (B1 ⊗_G A2)`. -/
abbrev BalQubits := BalT G A1 B2 ⊕ BalT G Q1 Q2 ⊕ BalT G B1 A2

/-- Z-checks of `CSS1 ⊗_G CSS2`: `(B1 ⊗_G Q2) ⊕ (Q1 ⊗_G B2)`. -/
abbrev BalZChecks := BalT G B1 Q2 ⊕ BalT G Q1 B2

/-- The orbit of a qubit of `CSS1 ⊗ CSS2`. -/
def orbitQ : Qubits A1 Q1 B1 A2 Q2 B2 →
    BalQubits G (A1 := A1) (Q1 := Q1) (B1 := B1) (A2 := A2) (Q2 := Q2) (B2 := B2) :=
  Sum.map (Quot.mk _) (Sum.map (Quot.mk _) (Quot.mk _))

/-- The orbit of a Z-check of `CSS1 ⊗ CSS2`. -/
def orbitZ : ZChecks Q1 B1 Q2 B2 →
    BalZChecks G (Q1 := Q1) (B1 := B1) (Q2 := Q2) (B2 := B2) :=
  Sum.map (Quot.mk _) (Quot.mk _)

/-- A basis pair in a given X-check orbit (any choice). -/
noncomputable def outX : BalXChecks G (A1 := A1) (Q1 := Q1) (A2 := A2) (Q2 := Q2) →
    XChecks A1 Q1 A2 Q2 :=
  Sum.map Quot.out Quot.out

/-- A basis pair in a given qubit orbit (any choice). -/
noncomputable def outQ : BalQubits G (A1 := A1) (Q1 := Q1) (B1 := B1) (A2 := A2) (Q2 := Q2)
    (B2 := B2) → Qubits A1 Q1 B1 A2 Q2 B2 :=
  Sum.map Quot.out (Sum.map Quot.out Quot.out)

variable (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)

open Classical in
/-- The coboundary `δ^{-1}` of `CSS1 ⊗_G CSS2`, induced on orbits: the X-stabilizer of the
X-check orbit `O`, as a vector on qubit orbits, is `[δ^{-1}_{C⊗D}(c)]` for any `c ∈ O`, i.e. its
coefficient at the qubit orbit `P` is `∑_{x ∈ P} δ^{-1}_{C⊗D}(c)_x`. -/
noncomputable def balXCheck (O : BalXChecks G (A1 := A1) (Q1 := Q1) (A2 := A2) (Q2 := Q2))
    (P : BalQubits G (A1 := A1) (Q1 := Q1) (B1 := B1) (A2 := A2) (Q2 := Q2) (B2 := B2)) :
    ZMod 2 :=
  ∑ x : Qubits A1 Q1 B1 A2 Q2 B2,
    if orbitQ G x = P then tensorXCheck C1 C2 (outX G O) x else 0

open Classical in
/-- The Z-stabilizer of the Z-check orbit `O` of `CSS1 ⊗_G CSS2`: the row `O` of the matrix of
the induced coboundary `δ^0` in the orbit bases, i.e. its coefficient at the qubit orbit `P` is
the coefficient of `O` in `[δ^0_{C⊗D}(x)]` for any `x ∈ P`, namely `∑_{c ∈ O} δ^0_{C⊗D}(x)_c`. -/
noncomputable def balZCheck (O : BalZChecks G (Q1 := Q1) (B1 := B1) (Q2 := Q2) (B2 := B2))
    (P : BalQubits G (A1 := A1) (Q1 := Q1) (B1 := B1) (A2 := A2) (Q2 := Q2) (B2 := B2)) :
    ZMod 2 :=
  ∑ c : ZChecks Q1 B1 Q2 B2,
    if orbitZ G c = O then tensorZCheck C1 C2 c (outQ G P) else 0

variable {G} (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2)

/-- The identification `ι` of the coupled-layer qubits with the qubit orbits of
`CSS1 ⊗_G CSS2`: `(u, w̃) ↦ [u ⊗ w̃]`. -/
def balIota : BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB →
    BalQubits G (A1 := A1) (Q1 := Q1) (B1 := B1) (A2 := A2) (Q2 := Q2) (B2 := B2) :=
  Sum.map (fun p => Quot.mk _ (p.1, p.2.1))
    (Sum.map (fun p => Quot.mk _ (p.1, p.2.1)) (fun p => Quot.mk _ (p.1, p.2.1)))

/-- The X-stabilizer space of `CSS1 ⊗_G CSS2`, transported to the coupled-layer qubits by `ι`. -/
noncomputable def balXStab :
    Submodule (ZMod 2) (Pauli (BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB)) :=
  Submodule.span (ZMod 2)
    (Set.range (fun O => Xop (fun ω => balXCheck G C1 C2 O (balIota RA RQ RB ω))))

/-- The Z-stabilizer space of `CSS1 ⊗_G CSS2`, transported to the coupled-layer qubits by `ι`. -/
noncomputable def balZStab :
    Submodule (ZMod 2) (Pauli (BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB)) :=
  Submodule.span (ZMod 2)
    (Set.range (fun O => Zop (fun ω => balZCheck G C1 C2 O (balIota RA RQ RB ω))))

end BalancedProductCode

end CoupledLayerProduct

end


