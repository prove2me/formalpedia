-- Prove2me | Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm
-- name    : WeldedTreeLB_CompPerm
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:48.673319+00:00
-- url     : https://prove2.me/theorems/487b4bd4-def1-52c8-a169-cbe90f1d5a57
-- title:
--   Compressed permutation oracle cpO, sanitization (Definition 2.2), cpO̅, and the bound functions ε_perm, ν_perm, σ_perm
-- statement:
--   Section 2.1 and p. 9.
--
--   - Databases are partial injections $I$ (here `PEquiv`), $|I|=|\mathrm{Dom}(I)|$; for $x\notin\mathrm{Dom}(I)$, $|+_{x,I}\rangle=(M-|I|)^{-1/2}\sum_{y\notin\mathrm{Im}(I)}|I[x\to y]\rangle$ (1), and the compression $C_x=1+\sum_{I\in\mathbf I|^x}(|+_{x,I}\rangle\langle I|+|I\rangle\langle+_{x,I}|-|I\rangle\langle I|-|+_{x,I}\rangle\langle+_{x,I}|)$ (2).
--   - $\Pi_x=\sum_{x\in\mathrm{Dom}(I)}|I\rangle\langle I|$, the validity projector $\overline\Pi_x=C_x\Pi_xC_x^\dagger$ (6); sanitized decompression $\overline C_x^\dagger=\Pi_xC_x^\dagger$ and sanitized compression $\overline C_x=C_x\Pi_x$ (7); the flip $F|I\rangle=|I^{-1}\rangle$.
--   - Query registers $(b,x,z)$: direction bit, input $x\in[L]$, a $k$-bit answer register, elements of $[L]$ written through a fixed injective encoding $\mathrm{enc}:[L]\hookrightarrow\{0,1\}^k$. Lookup $P|x,z\rangle|I\rangle=|x,z\oplus I(x)\rangle|I\rangle$ for $x\in\mathrm{Dom}(I)$ (3).
--   - $\mathrm{cpO}=\sum_b|b\rangle\langle b|\otimes F^bCPC^\dagger F^b$ (4), $\overline{\mathrm{cpO}}=\sum_b|b\rangle\langle b|\otimes F^b\overline CP\overline C^\dagger F^b$ (9), the validity projector $\overline\Pi=\sum_{b,x}|b,x\rangle\langle b,x|\otimes F^b\overline\Pi_xF^b$ (8), and the ordinary permutation oracle $|b,x,z\rangle\mapsto|b,x,z\oplus\pi^{(-1)^b}(x)\rangle$.
--   - $\rho^{(\mathrm{perm})}_A$ (average over uniform $\pi$), the compressed states $|\psi_q\rangle$, $|\overline\psi_q\rangle$ from $|\emptyset\rangle$.
--   - $\varepsilon_{\mathrm{perm}}$ is a **soundness bound** when $\tfrac12\|\rho^{(\mathrm{perm})}_A-\rho^{(\mathrm{cpO})}_A\|_1\le\varepsilon_{\mathrm{perm}}(q,L)$ for every $L$, encoding, finite workspace, algorithm and $q$; $\nu_{\mathrm{perm}}$ is a **reachable-validity bound** when it is nondecreasing in $r$ and $\|(1-\overline\Pi)\psi\|\le\nu_{\mathrm{perm}}(r,L)$ for every state reached after at most $r$ ordinary compressed permutation queries with the next query prepared; $\sigma_{\mathrm{perm}}(Q,L)=2\sum_{r=1}^Q\nu_{\mathrm{perm}}(r,L)$ (36).
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Section 2.1, eqs. (1)-(9), pp. 4-6; Definition 2.2, p. 5; eq. (36), p. 9

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic

/-!
# Compressed permutation oracles, sanitization, and the soundness and validity bounds

Section 2.1 of arXiv:2609.26712v1 (pp. 4–6) and the bound functions `ε_perm`, `ν_perm`,
`σ_perm` of p. 9, eq. (36).
-/

namespace WeldedTreeLB

open scoped ComplexConjugate

variable {α β : Type}

/-- Partial injections `α ⇀ β` are finite when `α`, `β` are. -/
noncomputable instance instFintypePEquiv [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] : Fintype (PEquiv α β) :=
  Fintype.ofEquiv
    {p : (α → Option β) × (β → Option α) // ∀ a b, p.2 b = some a ↔ p.1 a = some b}
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun f => ⟨(f.toFun, f.invFun), f.inv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

open Classical in
/-- The size `|I| = |Dom(I)|` of a partial injection (a database). -/
noncomputable def dbSize [Fintype α] (I : PEquiv α β) : ℕ :=
  (Finset.univ.filter fun x => I x ≠ none).card

open Classical in
/-- The one-point extensions `I[x → y]` (`y ∉ Im(I)`) of a database `I` with `x ∉ Dom(I)`:
the databases `J` that are defined at `x` and agree with `I` elsewhere. -/
noncomputable def extensions [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (I : PEquiv α β) (x : α) : Finset (PEquiv α β) :=
  Finset.univ.filter fun J => J x ≠ none ∧ ∀ x', x' ≠ x → J x' = I x'

/-- `|+_{x,I}⟩ = (|β| − |I|)^{-1/2} ∑_{y ∉ Im(I)} |I[x → y]⟩` (eq. (1), p. 5, with `|β| = M`). -/
noncomputable def plusVec [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (I : PEquiv α β) (x : α) : Hil (PEquiv α β) :=
  ((Real.sqrt ((Fintype.card β : ℝ) - dbSize I))⁻¹ : ℂ) • ∑ J ∈ extensions I x, ket J

open Classical in
/-- The compression operator `C_x = 1 + ∑_{I ∈ 𝐈|x} (|+_{x,I}⟩⟨I| + |I⟩⟨+_{x,I}| − |I⟩⟨I| −
|+_{x,I}⟩⟨+_{x,I}|)` (eq. (2), p. 5): it swaps `|I⟩` with `|+_{x,I}⟩` for every `I` with
`x ∉ Dom(I)` and fixes their orthogonal complement. -/
noncomputable def compress [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (x : α) :
    Op (PEquiv α β) :=
  1 + ∑ I ∈ Finset.univ.filter (fun I : PEquiv α β => I x = none),
    (ketBra (plusVec I x) (ket I) + ketBra (ket I) (plusVec I x) - ketBra (ket I) (ket I) -
      ketBra (plusVec I x) (plusVec I x))

open Classical in
/-- `Π_x = ∑_{x ∈ Dom(I)} |I⟩⟨I|` (eq. (6), p. 5). -/
noncomputable def domProj [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (x : α) :
    Op (PEquiv α β) :=
  diagProj fun I : PEquiv α β => I x ≠ none

/-- The validity projector `Π̄_x = C_x Π_x C_x†` (eq. (6), p. 5). -/
noncomputable def validProjAt [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (x : α) :
    Op (PEquiv α β) :=
  compress x * domProj x * dag (compress x)

/-- The sanitized compression `C̄_x := C_x Π_x = Π̄_x C_x` (eq. (7), p. 5); its adjoint
`C̄_x† = Π_x C_x† = C_x† Π̄_x` is the sanitized decompression, which agrees with `C_x†` on valid
inputs and annihilates the invalid component. -/
noncomputable def sanCompress [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (x : α) :
    Op (PEquiv α β) :=
  compress x * domProj x

/-- The flip `F|I⟩ = |I⁻¹⟩` (eq. (3), p. 5). -/
noncomputable def flip [Fintype α] [DecidableEq α] : Op (PEquiv α α) :=
  basisMap PEquiv.symm

/-! ### The registers of a permutation query on `[L]` -/

/-- The query registers of a permutation query on `[L]`: a direction bit `b` (`false` = forward
`π`, `true` = inverse `π⁻¹`), an input `x ∈ [L]` and a `k`-bit answer register `z`. The elements of
`[L]` are written into the answer register through a fixed injective encoding
`enc : [L] ↪ {0,1}^k` ("fixed distinct bit-string encodings", p. 5). -/
abbrev CPReg (L k : ℕ) := Bool × Fin L × Bits k

/-- The database of a compressed permutation oracle on `[L]`: a partial permutation of `[L]`. -/
abbrev PPerm (L : ℕ) := PEquiv (Fin L) (Fin L)

variable {L k : ℕ}

/-- `∑_b |b⟩⟨b| ⊗ T_b` on the query registers and the database, for operators `T_b` that act
trivially on the direction bit. -/
noncomputable def selDir {D : Type} [Fintype D] [DecidableEq D]
    (T : Bool → Op (CPReg L k × D)) : Op (CPReg L k × D) :=
  ofMat fun a a' => if a.1.1 = a'.1.1 then entry (T a.1.1) a a' else 0

/-- The compression `C` coherently controlled on the query point `x` (p. 5). -/
noncomputable def cC : Op (CPReg L k × PPerm L) :=
  ctrl fun a : CPReg L k => compress a.2.1

/-- The sanitized compression `C̄`, controlled on the query point (p. 6). -/
noncomputable def cCbar : Op (CPReg L k × PPerm L) :=
  ctrl fun a : CPReg L k => sanCompress a.2.1

/-- The flip `F` on the database, identity on the query registers. -/
noncomputable def cF : Op (CPReg L k × PPerm L) :=
  onDb flip

/-- The database lookup `P|x, z⟩|I⟩ = |x, z ⊕ I(x)⟩|I⟩` if `x ∈ Dom(I)`, and the identity
otherwise (eq. (3), p. 5). -/
noncomputable def cLookup (enc : Fin L ↪ Bits k) : Op (CPReg L k × PPerm L) :=
  basisMap fun a =>
    ((a.1.1, a.1.2.1,
      match a.2 a.1.2.1 with
      | some y => bxor a.1.2.2 (enc y)
      | none => a.1.2.2), a.2)

/-- The compressed permutation oracle `cpO = ∑_b |b⟩⟨b| ⊗ F^b C P C† F^b` (eq. (4), p. 5). -/
noncomputable def cpO (enc : Fin L ↪ Bits k) : Op (CPReg L k × PPerm L) :=
  selDir fun b =>
    if b then cF * cC * cLookup enc * dag cC * cF else cC * cLookup enc * dag cC

/-- The sanitized compressed permutation oracle `cpO̅ = ∑_b |b⟩⟨b| ⊗ F^b C̄ P C̄† F^b`
(eq. (9), p. 6). -/
noncomputable def cpObar (enc : Fin L ↪ Bits k) : Op (CPReg L k × PPerm L) :=
  selDir fun b =>
    if b then cF * cCbar * cLookup enc * dag cCbar * cF else cCbar * cLookup enc * dag cCbar

/-- The validity projector on states with query registers,
`Π̄ = ∑_{b,x} |b, x⟩⟨b, x| ⊗ F^b Π̄_x F^b` (eq. (8), p. 5); the answer register is untouched. -/
noncomputable def validProj : Op (CPReg L k × PPerm L) :=
  ctrl fun a : CPReg L k =>
    if a.1 then flip * validProjAt a.2.1 * flip else validProjAt a.2.1

/-- The ordinary permutation oracle `|b, x, z⟩ ↦ |b, x, z ⊕ π^{(-1)^b}(x)⟩` for a permutation `π`
of `[L]` and its inverse (p. 5), on the query registers (the second factor is trivial). -/
noncomputable def permOracle (enc : Fin L ↪ Bits k) (π : Equiv.Perm (Fin L)) :
    Op (CPReg L k × Unit) :=
  basisMap fun a =>
    ((a.1.1, a.1.2.1, bxor a.1.2.2 (enc (if a.1.1 then π.symm a.1.2.1 else π a.1.2.1))), a.2)

/-! ### Experiments and the bound functions of p. 9 -/

variable {W : Type} [Fintype W] [DecidableEq W]

/-- A `q`-query algorithm is a unit initial state `init` of its registers and unitaries
`U 0, U 1, …` (only `U 0, …, U q` matter). -/
def IsAlg {Q : Type} [Fintype Q] [DecidableEq Q] (init : Hil (Q × W)) (U : ℕ → Op (Q × W)) :
    Prop :=
  ‖init‖ = 1 ∧ ∀ i, U i ∈ unitary (Op (Q × W))

/-- Final reduced state `ρ_A^{(perm)}` of the algorithm after `q` queries to a uniformly random
permutation of `[L]` and its inverse. -/
noncomputable def permRho (enc : Fin L ↪ Bits k) (init : Hil (CPReg L k × W))
    (U : ℕ → Op (CPReg L k × W)) (q : ℕ) : Matrix (CPReg L k × W) (CPReg L k × W) ℂ :=
  ((Nat.factorial L : ℂ))⁻¹ •
    ∑ π : Equiv.Perm (Fin L), reduced (run U (permOracle enc π) (tens init (ket ())) q)

/-- The joint algorithm–database state after `q` queries to `cpO`, from the empty database. -/
noncomputable def cpState (enc : Fin L ↪ Bits k) (init : Hil (CPReg L k × W))
    (U : ℕ → Op (CPReg L k × W)) (q : ℕ) : Hil ((CPReg L k × W) × PPerm L) :=
  run U (cpO enc) (tens init (ket ⊥)) q

/-- The vector obtained from `cpState` by replacing each query with `cpO̅` (Lemma 2.3, p. 6). -/
noncomputable def cpStateBar (enc : Fin L ↪ Bits k) (init : Hil (CPReg L k × W))
    (U : ℕ → Op (CPReg L k × W)) (q : ℕ) : Hil ((CPReg L k × W) × PPerm L) :=
  run U (cpObar enc) (tens init (ket ⊥)) q

/-- `ε_perm` is a uniform trace-distance soundness bound for compressed permutation oracles
(p. 9): for every `L`, every encoding, every finite workspace, every algorithm and every `q`,
`½‖ρ_A^{(perm)} − ρ_A^{(cpO)}‖₁ ≤ ε_perm(q, L)`. -/
def IsSoundnessBound (eps : ℕ → ℕ → ℝ) : Prop :=
  ∀ (L k : ℕ) (enc : Fin L ↪ Bits k) (W : Type) [Fintype W] [DecidableEq W]
    (init : Hil (CPReg L k × W)) (U : ℕ → Op (CPReg L k × W)), IsAlg init U →
    ∀ q : ℕ, (1 / 2 : ℝ) *
      traceNorm (permRho enc init U q - reduced (cpState enc init U q)) ≤ eps q L

/-- `ψ` is a state reached after at most `r` ordinary compressed permutation queries, with the
next query prepared: the state `run U cpO (init ⊗ |∅⟩) j` of an algorithm, `j ≤ r`. -/
def IsReachedCP (enc : Fin L ↪ Bits k) (W : Type) [Fintype W] [DecidableEq W] (r : ℕ)
    (ψ : Hil ((CPReg L k × W) × PPerm L)) : Prop :=
  ∃ (init : Hil (CPReg L k × W)) (U : ℕ → Op (CPReg L k × W)) (j : ℕ),
    IsAlg init U ∧ j ≤ r ∧ ψ = run U (cpO enc) (tens init (ket ⊥)) j

/-- `ν_perm` is a reachable-validity bound (p. 9): nondecreasing in `r`, and
`‖(1 − Π̄)|ψ⟩‖ ≤ ν_perm(r, L)` for every normalized state reached after at most `r` ordinary
permutation queries on `[L]` with the next query prepared. -/
def IsReachValidityBound (nu : ℕ → ℕ → ℝ) : Prop :=
  (∀ L, Monotone fun r => nu r L) ∧
  ∀ (L k : ℕ) (enc : Fin L ↪ Bits k) (W : Type) [Fintype W] [DecidableEq W] (r : ℕ)
    (ψ : Hil ((CPReg L k × W) × PPerm L)), IsReachedCP enc W r ψ →
    ‖ψ - liftW (validProj (L := L) (k := k)) ψ‖ ≤ nu r L

/-- `σ_perm(Q, L) := 2 ∑_{r=1}^{Q} ν_perm(r, L)` (eq. (36), p. 9). -/
noncomputable def sigmaPerm (nu : ℕ → ℕ → ℝ) (Q L : ℕ) : ℝ :=
  2 * ∑ r ∈ Finset.Icc 1 Q, nu r L

end WeldedTreeLB


