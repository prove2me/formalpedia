-- Prove2me | Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
-- name    : NestedCollisionTS_Compressed
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:05:46.67648+00:00
-- url     : https://prove2.me/theorems/cf84d7d1-42fa-5bdf-9967-7f9d745b9410
-- title:
--   The oracles StO, PhO, StdDecomp, CStO, CPhO and HaO, unitary query algorithms, the labeled-collision projectors Π_v, P, P_v and V, and the tuple-count projectors of Section 7.2
-- statement:
--   - Registers: $X$ (query), $U=[2^k]$ (answer), $W$, $R$ (output) and the oracle register $D$, which holds a standard oracle $\alpha\to[2^k]$ or a compressed database $\alpha\to[2^k]\cup\{\perp\}$. The query register is read through `addr : X → Option α`: in Sections 4–5 $X=\alpha$; in Section 7.2 $X$ has an extra symbol $\perp$ on which every oracle is the identity.
--   - `sdMat` is $\mathsf{StdDecomp}_x$ on one entry: it swaps $|\perp\rangle$ with the uniform superposition and is the identity on the orthogonal complement. `stdDecomp` applies it to the entry addressed by $X$.
--   - $\mathsf{CStO}=\mathsf{StdDecomp}\cdot\mathsf{CStO}'\cdot\mathsf{StdDecomp}$ and $\mathsf{CPhO}=\mathsf{StdDecomp}\cdot\mathsf{CPhO}'\cdot\mathsf{StdDecomp}$, with $u\oplus\perp=u$ and $\langle u,\perp\rangle=0$. $\mathsf{StO}$ and $\mathsf{PhO}=V^\dagger\mathsf{StO}V$ act on a standard register ($V$ is the Hadamard transform of $U$). $\mathsf{HaO}$ maps $|x,u\rangle|D\rangle\mapsto|x,u\rangle|D\oplus(x,u)\rangle$ (pp. 14-19).
--   - `UAlg`: unitaries $U_0,\dots,U_T$ on $XUWR$ and an initial state. `run` gives $|\Phi_i\rangle$ with a given oracle unitary; `outProb` is the distribution of the measurement of $R$. `randomOracleOut` is the output distribution with a uniformly random oracle queried by $\mathsf{StO}$, and `phaseSim` is the simulator of Corollary 4.4.
--   - Section 5: `piV` ($\Pi_v$: $v$ non-$\perp$ entries of label $y^*$), `pColl` ($P$: a label-$y^*$ collision in $D$), `pV` $=\Pi_vP$, `avgLoad` ($V$ of Definition 5.3), and `lblCollSuccess`, the success probability in Labeled Collision Finding (Definition 5.1) with a random $G$ queried by phase queries.
--   - Section 7.2: `dbSize`, `dbTupleCount`/`dbMaxSameSum` (distinct valid $i$-tuples of non-$\perp$ entries with a common sum), `dbProj`, the first-hit operator `firstHitOp` of Theorem 7.4, and $f_{K,k_1,\dots,k_\ell}$ (`fSol`).
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Section 4 (pp. 14-19), Definitions 5.1-5.3 (pp. 19-20), Section 7.2 (pp. 30-31)

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic

set_option autoImplicit false

/-!
# Oracle formulations and the compressed oracle (Sections 4, 5 and 7.2)

Hao, Huang, Liu, arXiv:2602.23763v3, Section 4 (pp. 14-19: `StO`, `PhO`, `StdDecomp`, `CStO`,
`CPhO`, `HaO`), Section 5 (pp. 19-20: Definitions 5.1-5.3) and Section 7.2 (p. 30: the
tuple-counting projectors).

Registers. The algorithm registers are `X` (query), `U = [2^k]` (answer), `W` (work) and `R`
(output); the oracle register `D` holds either a function `α → [2^k]` (standard oracle; also the
database in the Hadamard basis for `HaO`) or a compressed database `α → [2^k] ∪ {⊥}` (`none` is
`⊥`). The query register is read through `addr : X → Option α`: in Sections 4-5 `X = α` and
`addr = some`; in Section 7.2 the query register also has a symbol `⊥` on which every oracle is
the identity (p. 30), i.e. `X = Option α`, `addr = id`.

An algorithm with `T` queries (p. 17) is a sequence of unitaries `U_0, …, U_T` on `XUWR` and an
initial state of `XUWR` (the paper starts from `|0⟩`; any fixed state is allowed here, `U_0` being
arbitrary anyway). With an oracle unitary `O` on the joint system its states are
`|Φ_0⟩ = (U_0 ⊗ I)|Φ_init⟩`, `|Φ_i⟩ = (U_i ⊗ I) O |Φ_{i-1}⟩`; its output is the measurement of `R`
in the computational basis.
-/

namespace NestedCollisionTS

open scoped Matrix

/-- The algorithm registers `X ⊗ U ⊗ W ⊗ R`, with `U = [2^k]`. -/
abbrev AReg (X W R : Type) (k : ℕ) := X × Fin (2 ^ k) × W × R

/-- Compressed databases `α → [2^k] ∪ {⊥}`. -/
abbrev CDB (α : Type) (k : ℕ) := α → Option (Fin (2 ^ k))

/-- Standard oracles / Hadamard-basis databases `α → [2^k]`. -/
abbrev SDB (α : Type) (k : ℕ) := α → Fin (2 ^ k)

variable {X W R α : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [Fintype R]
  [DecidableEq R] [Fintype α] [DecidableEq α] {k : ℕ}

/-- `1/√(2^k)` as a complex number. -/
noncomputable def invSqrtPow (k : ℕ) : ℂ := ((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ)

/-- `StdDecomp_x` on one database entry `D_x` (p. 16): it swaps `|⊥⟩` with the uniform
superposition `2^{-k/2} ∑_y |y⟩` and is the identity on the orthogonal complement (the states
`2^{-k/2} ∑_y (-1)^{⟨u,y⟩}|y⟩`, `u ≠ 0`). -/
noncomputable def sdMat (k : ℕ) : Matrix (Option (Fin (2 ^ k))) (Option (Fin (2 ^ k))) ℂ :=
  Matrix.of fun o o' => match o, o' with
    | none, none => 0
    | none, some _ => invSqrtPow k
    | some _, none => invSqrtPow k
    | some z, some w => (if z = w then 1 else 0) - (((2 : ℝ) ^ k)⁻¹ : ℝ)

/-- `StdDecomp` (p. 16): `StdDecomp_x` on the entry `D_x` addressed by the query register `x`;
the identity on the other registers (and on every register when `addr x = ⊥`). -/
noncomputable def stdDecomp (addr : X → Option α) :
    Matrix (AReg X W R k × CDB α k) (AReg X W R k × CDB α k) ℂ :=
  Matrix.of fun i j =>
    if i.1 = j.1 then
      match addr j.1.1 with
      | none => if i.2 = j.2 then 1 else 0
      | some a => if (∀ b, b ≠ a → i.2 b = j.2 b) then sdMat k (i.2 a) (j.2 a) else 0
    else 0

/-- `u ⊕ D(x)` with `u ⊕ ⊥ = u` (p. 15). -/
def xorOpt (u : Fin (2 ^ k)) : Option (Fin (2 ^ k)) → Fin (2 ^ k)
  | none => u
  | some v => bxor u v

/-- The bijection of `CStO'` (p. 15): `|x, u, w, r⟩|D⟩ ↦ |x, u ⊕ D(x), w, r⟩|D⟩`. -/
def cstoPrimeEquiv (addr : X → Option α) :
    AReg X W R k × CDB α k ≃ AReg X W R k × CDB α k where
  toFun i := match addr i.1.1 with
    | none => i
    | some a => ((i.1.1, xorOpt i.1.2.1 (i.2 a), i.1.2.2), i.2)
  invFun i := match addr i.1.1 with
    | none => i
    | some a => ((i.1.1, xorOpt i.1.2.1 (i.2 a), i.1.2.2), i.2)
  left_inv i := by
    rcases i with ⟨⟨x, u, w, r⟩, D⟩
    rcases h : addr x with _ | a
    · simp only [h]
    · rcases hD : D a with _ | v
      · simp [h, hD, xorOpt]
      · simp [h, hD, xorOpt, bxor, BitVec.xor_assoc]
  right_inv i := by
    rcases i with ⟨⟨x, u, w, r⟩, D⟩
    rcases h : addr x with _ | a
    · simp only [h]
    · rcases hD : D a with _ | v
      · simp [h, hD, xorOpt]
      · simp [h, hD, xorOpt, bxor, BitVec.xor_assoc]

/-- The compressed standard oracle `CStO = StdDecomp · CStO' · StdDecomp` (p. 15). -/
noncomputable def cStO (addr : X → Option α) :
    Matrix (AReg X W R k × CDB α k) (AReg X W R k × CDB α k) ℂ :=
  stdDecomp addr * permMat (cstoPrimeEquiv addr) * stdDecomp addr

/-- `CPhO'` (p. 16): `|x, u, w, r⟩|D⟩ ↦ (-1)^{⟨u, D(x)⟩} |x, u, w, r⟩|D⟩`, with `⟨u, ⊥⟩ = 0`. -/
noncomputable def cphoPrime (addr : X → Option α) :
    Matrix (AReg X W R k × CDB α k) (AReg X W R k × CDB α k) ℂ :=
  Matrix.diagonal fun i => match addr i.1.1 with
    | none => 1
    | some a => match i.2 a with
      | none => 1
      | some v => sgn i.1.2.1 v

/-- The compressed phase oracle `CPhO = StdDecomp · CPhO' · StdDecomp` (p. 16). -/
noncomputable def cPhO (addr : X → Option α) :
    Matrix (AReg X W R k × CDB α k) (AReg X W R k × CDB α k) ℂ :=
  stdDecomp addr * cphoPrime addr * stdDecomp addr

/-- The bijection of the standard oracle on a standard database (p. 14):
`|x, u, w, r⟩|H⟩ ↦ |x, u ⊕ H(x), w, r⟩|H⟩`. -/
def stoEquiv (addr : X → Option α) : AReg X W R k × SDB α k ≃ AReg X W R k × SDB α k where
  toFun i := match addr i.1.1 with
    | none => i
    | some a => ((i.1.1, bxor i.1.2.1 (i.2 a), i.1.2.2), i.2)
  invFun i := match addr i.1.1 with
    | none => i
    | some a => ((i.1.1, bxor i.1.2.1 (i.2 a), i.1.2.2), i.2)
  left_inv i := by
    rcases i with ⟨⟨x, u, w, r⟩, H⟩
    rcases h : addr x with _ | a
    · simp only [h]
    · simp [h, bxor, BitVec.xor_assoc]
  right_inv i := by
    rcases i with ⟨⟨x, u, w, r⟩, H⟩
    rcases h : addr x with _ | a
    · simp only [h]
    · simp [h, bxor, BitVec.xor_assoc]

/-- The standard oracle `StO` with the oracle register `D` holding the function (p. 14). -/
def stO (addr : X → Option α) : Matrix (AReg X W R k × SDB α k) (AReg X W R k × SDB α k) ℂ :=
  permMat (stoEquiv addr)

/-- The Walsh-Hadamard matrix `H^{⊗k}` on `[2^k]`: entries `2^{-k/2} (-1)^{⟨a, b⟩}`. -/
noncomputable def hadMat (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  Matrix.of fun a b => sgn a b * invSqrtPow k

/-- `V = I_X ⊗ H^{⊗k} ⊗ I_{WR}` on the algorithm registers (p. 15). -/
noncomputable def hadU : Matrix (AReg X W R k) (AReg X W R k) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 ∧ i.2.2 = j.2.2 then hadMat k i.2.1 j.2.1 else 0

/-- An operator on the algorithm registers, tensored with the identity on the oracle register. -/
def liftA {Dr : Type} [DecidableEq Dr] (Uop : Matrix (AReg X W R k) (AReg X W R k) ℂ) :
    Matrix (AReg X W R k × Dr) (AReg X W R k × Dr) ℂ :=
  Matrix.of fun i j => if i.2 = j.2 then Uop i.1 j.1 else 0

/-- The phase oracle `PhO = V† · StO · V` (p. 15). -/
noncomputable def phO (addr : X → Option α) :
    Matrix (AReg X W R k × SDB α k) (AReg X W R k × SDB α k) ℂ :=
  (liftA (hadU (X := X) (W := W) (R := R) (k := k)))ᴴ * stO addr * liftA hadU

/-- The bijection of the compressed Hadamard oracle `HaO` (pp. 18-19): the database (in the
Hadamard basis) is `D : α → [2^k]` and `|x, u, w, r⟩|D⟩ ↦ |x, u, w, r⟩|D ⊕ (x, u)⟩`. -/
def haoEquiv (addr : X → Option α) : AReg X W R k × SDB α k ≃ AReg X W R k × SDB α k where
  toFun i := match addr i.1.1 with
    | none => i
    | some a => (i.1, Function.update i.2 a (bxor (i.2 a) i.1.2.1))
  invFun i := match addr i.1.1 with
    | none => i
    | some a => (i.1, Function.update i.2 a (bxor (i.2 a) i.1.2.1))
  left_inv i := by
    rcases i with ⟨⟨x, u, w, r⟩, D⟩
    rcases h : addr x with _ | a
    · simp only [h]
    · simp [h, bxor, BitVec.xor_assoc]
  right_inv i := by
    rcases i with ⟨⟨x, u, w, r⟩, D⟩
    rcases h : addr x with _ | a
    · simp only [h]
    · simp [h, bxor, BitVec.xor_assoc]

/-- The compressed Hadamard oracle `HaO` (p. 18). -/
def haO (addr : X → Option α) : Matrix (AReg X W R k × SDB α k) (AReg X W R k × SDB α k) ℂ :=
  permMat (haoEquiv addr)

/-! ### Unitary query algorithms (p. 17) -/

/-- A quantum algorithm making `T` oracle queries: unitaries `U_0, …, U_T` on `XUWR` and an
initial unit vector of `XUWR`. -/
structure UAlg (X W R : Type) [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] (k T : ℕ) where
  /-- the local unitaries -/
  U : Fin (T + 1) → Matrix (AReg X W R k) (AReg X W R k) ℂ
  hU : ∀ i, U i ∈ Matrix.unitaryGroup (AReg X W R k) ℂ
  /-- the initial state of `XUWR` -/
  φ0 : AReg X W R k → ℂ
  hφ0 : IsUnitVec φ0

/-- The states `|Φ_i⟩` (after `i` queries and `U_i`) of `A` run with the oracle unitary `O` on
`XUWR ⊗ D`, from `|φ0⟩ ⊗ |d0⟩`. -/
noncomputable def UAlg.run {Dr : Type} [Fintype Dr] [DecidableEq Dr] {T : ℕ}
    (A : UAlg X W R k T) (O : Matrix (AReg X W R k × Dr) (AReg X W R k × Dr) ℂ) (d0 : Dr) :
    Fin (T + 1) → (AReg X W R k × Dr → ℂ) :=
  fun i => Nat.rec (motive := fun _ => AReg X W R k × Dr → ℂ)
    ((liftA (A.U 0)).mulVec (fun z => A.φ0 z.1 * ket d0 z.2))
    (fun j ψ => (liftA (A.U ⟨min (j + 1) T, by omega⟩)).mulVec (O.mulVec ψ)) i.val

/-- The final state `|Φ_T⟩`. -/
noncomputable def UAlg.final {Dr : Type} [Fintype Dr] [DecidableEq Dr] {T : ℕ}
    (A : UAlg X W R k T) (O : Matrix (AReg X W R k × Dr) (AReg X W R k × Dr) ℂ) (d0 : Dr) :
    AReg X W R k × Dr → ℂ :=
  A.run O d0 (Fin.last T)

/-- The probability that measuring `R` in a joint state `ψ` gives `r`. -/
noncomputable def outProb {Dr : Type} [Fintype Dr] (ψ : AReg X W R k × Dr → ℂ) (r : R) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : AReg X W R k × Dr => i.1.2.2.2 = r), Complex.normSq (ψ i)

/-- The standard oracle of a fixed classical function `H : α → [2^k]`, acting on `XUWR`. -/
def stOFixed (addr : X → Option α) (H : α → Fin (2 ^ k)) :
    Matrix (AReg X W R k × Unit) (AReg X W R k × Unit) ℂ :=
  Matrix.of fun i j => if i.2 = j.2 then stO (W := W) (R := R) addr (i.1, H) (j.1, H) else 0

/-- The output distribution of `A` with a quantum random oracle `H : α → [2^k]` queried by `StO`
(the uniform average over `H`; equivalently the oracle register `D` in uniform superposition,
Lemma 4.1). -/
noncomputable def UAlg.randomOracleOut {T : ℕ} (A : UAlg X W R k T) (addr : X → Option α)
    (r : R) : ℝ :=
  avg fun H : α → Fin (2 ^ k) => outProb (A.final (stOFixed addr H) ()) r

/-- The algorithm `B` of Corollary 4.4 (p. 17): since `StO = V · PhO · V` (`V = V† = V⁻¹`), the
algorithm `U_T · StO · U_{T-1} ⋯ StO · U_0` equals `(U_T V) · PhO · (V U_{T-1} V) ⋯ PhO · (V U_0)`;
`B` uses these unitaries. -/
noncomputable def UAlg.phaseSim {T : ℕ} (A : UAlg X W R k T) :
    Fin (T + 1) → Matrix (AReg X W R k) (AReg X W R k) ℂ :=
  fun i => (if i.val < T then hadU else 1) * A.U i * (if 0 < i.val then hadU else 1)

/-! ### Section 5: labeled collisions (Definitions 5.1-5.3) -/

/-- `|D|_{y*}`: the number of non-`⊥` entries of `D` with label `y*` (Definition 5.2). -/
def lblCount {L : Type} [DecidableEq L] (Lbl : α → L) (ystar : L) (D : CDB α k) : ℕ :=
  (Finset.univ.filter fun a => D a ≠ none ∧ Lbl a = ystar).card

/-- `D` contains a pair of label-`y*` collisions (Definition 5.2, projector `P`). -/
def HasLblCollision {L : Type} (Lbl : α → L) (ystar : L) (D : CDB α k) : Prop :=
  ∃ a a', a ≠ a' ∧ D a = D a' ∧ D a ≠ none ∧ Lbl a = ystar ∧ Lbl a' = ystar

/-- The projector `Π_v` (Definition 5.2): `|D|_{y*} = v`. -/
def piV {L : Type} [DecidableEq L] (Lbl : α → L) (ystar : L) (v : ℕ) :
    Matrix (AReg X W R k × CDB α k) (AReg X W R k × CDB α k) ℂ :=
  Matrix.diagonal fun i => if lblCount Lbl ystar i.2 = v then 1 else 0

/-- The projector `P` (Definition 5.2): the database contains a label-`y*` collision. -/
noncomputable def pColl {L : Type} (Lbl : α → L) (ystar : L) :
    Matrix (AReg X W R k × CDB α k) (AReg X W R k × CDB α k) ℂ := by
  classical
  exact Matrix.diagonal fun i => if HasLblCollision Lbl ystar i.2 then 1 else 0

/-- `P_v = Π_v P` (Definition 5.2). -/
noncomputable def pV {L : Type} [DecidableEq L] (Lbl : α → L) (ystar : L) (v : ℕ) :
    Matrix (AReg X W R k × CDB α k) (AReg X W R k × CDB α k) ℂ :=
  piV Lbl ystar v * pColl Lbl ystar

/-- `V` of Definition 5.3: the run `|Φ_i⟩` of `A` with `CPhO` from the empty database,
`p_{i,v} = ‖Π_v|Φ_i⟩‖²`, `V_i = ∑_v v p_{i,v}`, `V = (1/T) ∑_{i=1}^T V_i`. -/
noncomputable def avgLoad {L : Type} [DecidableEq L] {T : ℕ} (A : UAlg α W R k T)
    (Lbl : α → L) (ystar : L) : ℝ :=
  (T : ℝ)⁻¹ * ∑ i ∈ (Finset.univ : Finset (Fin (T + 1))).filter (fun i => 1 ≤ i.val),
    ∑ v ∈ Finset.range (Fintype.card α + 1),
      (v : ℝ) * ∑ z, Complex.normSq
        ((piV (W := W) (R := R) Lbl ystar v).mulVec
          (A.run (cPhO (W := W) (R := R) (k := k) (some : α → Option α)) (fun _ => none) i) z)

/-- The phase oracle of a fixed classical function `G : α → [2^k]` on `XUWR`:
`|x, u, w, r⟩ ↦ (-1)^{⟨u, G(x)⟩} |x, u, w, r⟩`. -/
noncomputable def phOFixed (G : α → Fin (2 ^ k)) :
    Matrix (AReg α W R k × Unit) (AReg α W R k × Unit) ℂ :=
  Matrix.diagonal fun i => sgn i.1.2.1 (G i.1.1)

/-- Success probability in Labeled Collision Finding (Definition 5.1) of `A` making phase queries
to a random oracle `G : α → [2^k]`: its output `out r = (x, x')` satisfies `x ≠ x'`,
`Lbl x = Lbl x' = y*`, `G x = G x'`. -/
noncomputable def lblCollSuccess {L : Type} [DecidableEq L] {T : ℕ} (A : UAlg α W R k T)
    (Lbl : α → L) (ystar : L) (out : R → α × α) : ℝ :=
  avg fun G : α → Fin (2 ^ k) =>
    ∑ r ∈ Finset.univ.filter (fun r : R => (out r).1 ≠ (out r).2 ∧ Lbl (out r).1 = ystar ∧
        Lbl (out r).2 = ystar ∧ G (out r).1 = G (out r).2),
      outProb (A.final (phOFixed G) ()) r

/-! ### Section 7.2: counting tuples in a compressed database -/

/-- The value of a non-`⊥` database entry (`⊥ ↦ 0`, only used on non-`⊥` entries). -/
def dval : Option (Fin (2 ^ k)) → Fin (2 ^ k)
  | none => 0
  | some v => v

/-- The number of non-`⊥` entries of a database. -/
def dbSize (D : CDB α k) : ℕ := (Finset.univ.filter fun a => D a ≠ none).card

/-- The number of distinct `i`-tuples (valid, i.e. `x₁ < ⋯ < x_i`) of non-`⊥` entries of `D`
with sum `y` mod `2^k` (p. 30). -/
def dbTupleCount {M : ℕ} (i : ℕ) (D : CDB (Fin M) k) (y : Fin (2 ^ k)) : ℕ :=
  (Finset.univ.filter fun x : Tup M i =>
    IsValid x ∧ (∀ j, D (x j) ≠ none) ∧ ∑ j, dval (D (x j)) = y).card

/-- The largest number of distinct `i`-tuples with the same sum in `D`. -/
def dbMaxSameSum {M : ℕ} (i : ℕ) (D : CDB (Fin M) k) : ℕ :=
  Finset.univ.sup fun y : Fin (2 ^ k) => dbTupleCount i D y

/-- A diagonal projector on `XUWR ⊗ D` given by a condition on the database. -/
noncomputable def dbProj (P : CDB α k → Prop) :
    Matrix (AReg X W R k × CDB α k) (AReg X W R k × CDB α k) ℂ := by
  classical
  exact Matrix.diagonal fun i => if P i.2 then 1 else 0

/-- The product `f(b-1) ⋯ f(a+1) f(a)` (the reversed product `∏_{j=b-1}^{a}` of Theorem 7.4,
p. 31: the factor `f(a)` acts first); the identity when `b ≤ a`. -/
def descProd {ι : Type} [Fintype ι] [DecidableEq ι] (f : ℕ → Matrix ι ι ℂ) (a b : ℕ) :
    Matrix ι ι ℂ :=
  ((List.range' a (b - a)).map f).reverse.prod

/-- The `j`-th step `𝒪_j (U_j ⊗ I)` of Theorem 7.4 (p. 31): `𝒪_j = CPhO` for `j < T` and
`𝒪_j = StdDecomp` for `T ≤ j < 2T`. The query register has a `⊥` symbol (`X = Option [M]`) on
which both act as the identity (p. 30). -/
noncomputable def thm74Step {M n : ℕ} (T : ℕ)
    (U : ℕ → Matrix (AReg (Option (Fin M)) W R n) (AReg (Option (Fin M)) W R n) ℂ) (j : ℕ) :
    Matrix (AReg (Option (Fin M)) W R n × CDB (Fin M) n)
      (AReg (Option (Fin M)) W R n × CDB (Fin M) n) ℂ :=
  (if j < T then cPhO (id : Option (Fin M) → Option (Fin M))
    else stdDecomp (id : Option (Fin M) → Option (Fin M))) * liftA (U j)

/-- The operator of Theorem 7.4 (p. 31) whose image of `|ψ_st⟩` has squared norm the probability
that at some point of the `2T` steps the database contains `K` distinct `ℓ`-tuples with the same
sum: `∑_{i=0}^{2T-1} (∏_{j=2T-1}^{i+1} 𝒪_j U_j) Π^{ℓ,*}_{≥K} 𝒪_i U_i ∏_{j=i-1}^{0} (Π^{ℓ,*}_{<K} 𝒪_j U_j)`
(the index `i` is the first step after which `K` such tuples exist). -/
noncomputable def firstHitOp {M n : ℕ} (l K T : ℕ)
    (U : ℕ → Matrix (AReg (Option (Fin M)) W R n) (AReg (Option (Fin M)) W R n) ℂ) :
    Matrix (AReg (Option (Fin M)) W R n × CDB (Fin M) n)
      (AReg (Option (Fin M)) W R n × CDB (Fin M) n) ℂ :=
  ∑ i ∈ Finset.range (2 * T),
    descProd (thm74Step T U) (i + 1) (2 * T) *
      dbProj (fun D => K ≤ dbMaxSameSum l D) * thm74Step T U i *
      descProd (fun j => dbProj (fun D => dbMaxSameSum l D < K) * thm74Step T U j) 0 i

/-- The polynomial `f_{K,k₁,…,k_ℓ}(x) = x^ℓ + ∑_{i=0}^{ℓ-1} k_{ℓ-i} x^i − K` of Theorem 7.4
(p. 31), with `k : ℕ → ℕ` giving `k₁, …, k_ℓ` at `1, …, ℓ`. -/
noncomputable def fSol (l K : ℕ) (k : ℕ → ℕ) (x : ℝ) : ℝ :=
  x ^ l + ∑ i ∈ Finset.range l, (k (l - i) : ℝ) * x ^ i - K

end NestedCollisionTS


