-- Prove2me | Definitions.hex_7d.hex_46.Def_FoxmanQFT_PaperBasis
-- name    : FoxmanQFT_PaperBasis
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:01.987845+00:00
-- url     : https://prove2.me/theorems/7d468e1c-5bdb-52e3-903b-64cdb4bc29e3
-- title:
--   Bratteli-path helpers, Young-diagram labels, Appendix-D signs and the paper's Fourier bases
-- statement:
--   Along the chains (5.23)–(5.24) every algebra is semisimple with irreps labelled by Young diagrams (pairs for the walled Brauer algebra), and the basis vectors of an irrep are the **Bratteli paths** to it. This module fixes the paper's Fourier basis:
--
--   1. **Paths.** $P(k)$ is the label of a path at level $k$, $P_{\le k}$ its truncation, and $P\sim_L Q$ means that $P,Q$ agree at every level outside the set $L$ (p. 58).
--   2. **Labels** (Theorems 4.12–4.15). The branching rules (Theorem 5.2) determine the label of each irrep from the labels one level down, except at the first levels where two one-dimensional irreps restrict to the same irrep. There the labels are fixed by generator values: on $P_1(d)$ the zero-box irrep is the one with $\rho(p_1)\ne0$ (Example 3.2); on $B_2(d)$ the zero-box irrep is the one with $\rho(e_1)\ne0$; on $B_{1,1}(d)$ the label $(\varnothing,\varnothing)$ is the one with $\rho(f)\neq0$; and the two-box label $(2)$ (left or right side) is the one on which the swap of the corresponding two columns acts by $+1$.
--   3. **Signs** (Appendix D). The orthogonal form $\rho(D^{\mathrm{op}})=\rho(D)^\dagger$ (5.25) fixes the path vectors only up to a phase per edge of the Bratteli diagram. For the Brauer algebra the paper's entries of $\lambda(s_i)$ in the two-orders case are $+\sqrt{1-1/\Delta_i^2}$ (D.2) and those of $\lambda(e_i)$ are products of nonnegative square roots (D.7); for the partition algebra the entries of $\lambda(p_i)$ and $\lambda(b_i)$ are nonnegative (Lemma D.5), and so is the entry of $\lambda(s_i)$ between the two paths that add two boxes $a\ne b$ in the two orders (from (D.52), Case 4 of $\sigma_{2i}$ and Case 5 of $\sigma_{2i+1}$). The sign predicates ask these entries to be nonnegative reals. They determine the basis up to one phase per irrep, which the Fourier transform does not see.
--   4. The **paper's basis** of $B_n(d)$, $P_n(d)$, $P_{n-1/2}(d)$ is an adapted basis with the orthogonal form, the labels and the signs. For $B_{r,s}(d)$ the paper gives no phases along its chain (5.24): Appendix D.2 (p. 60) applies formulas written for the chain $B_{0,0}\subseteq\dots\subseteq B_{r,0}\subseteq\dots\subseteq B_{r,s}$, on which the swaps and $e_r$ act between consecutive levels, to (5.24), on which they do not. The class $\mathrm{IsWalledOrthoBasis}$ is therefore the orthogonal-form adapted bases along (5.24) with the labels, with no sign condition. Schur multiplicities $m_\rho$, the character of an irrep, the transport of labels to an arbitrary Fourier basis (isomorphic irreps get the same label), and the quantity $|\langle\tilde a|\Pi_r|\tilde a\rangle_0-\langle\tilde a,\tilde a\rangle_0|$ of Theorem 4.26 complete the module.
--
--   **Formalization Note** Labels and signs are fixed by conditions, not by the explicit formulas of [Naz96], [GBO23], [Eny13]; the sign conditions are the reading recorded in the moderation notes.
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, pp. 24–35, 58–65

import Definitions.hex_2d.hex_e7.Def_FoxmanQFT_Diagrams

/-!
# The paper's Fourier bases of the diagram algebras

Foxman, Nehoran, Ding, *Efficient Quantum Fourier Transforms For Semisimple Algebras*,
arXiv:2605.05337v2, Sections 4.3, 5.3, 5.4 and Appendix D (PDF pp. 24–35, 58–65).

The chains (5.23)–(5.24) and their Bratteli diagrams are the public definitions
`partitionLevel`, `brauerLevel`, `walledLevel` and `partitionBratteli`, `brauerBratteli`,
`walledBratteli`; a subalgebra adapted (Gelfand–Tsetlin) system of Fourier bases along a chain is
the public `GTSystem`. All members of a chain are realised inside the diagrams with `n` columns
(a smaller algebra gets vertical strands in its missing columns). This module adds:

* helpers on Bratteli paths: the entry `P(k)` at level `k`, truncation `P_{≤ k}`, and agreement
  of two paths off a set of levels (`P ∼_i Q`, PDF p. 58);
* the **Young-diagram labelling** of Theorems 4.12–4.15 (PDF p. 25). Along a chain the branching
  rules of Theorem 5.2 determine the label of every irrep from the labels one level down, except
  at the few levels where two irreps restrict to the same irreps; there the label is fixed by the
  value of one generator on a one-dimensional irrep (`ρ_∅(p_1) = d`, `ρ_□(p_1) = 0`, Example 3.2;
  `s_1` acts by `+1` on the label with one row of two boxes and by `-1` on the one with one column;
  the zero-box irrep is the one on which the contraction acts non-trivially). These conditions are
  the `…Pin` predicates;
* the **sign convention** of the orthogonal form (Section 5.4 fixes the basis vectors up to a
  phase per Bratteli edge; Appendix D fixes the phases through the matrix entries of the
  generators) for `B_n(d)` and `P_n(d)`, `P_{n-1/2}(d)`: the `…Sign` predicates ask entries that
  Appendix D gives as nonnegative to be nonnegative reals. These pins determine the basis up to a
  phase per irrep (which the Fourier transform does not see): every loop of the Bratteli diagram
  is generated by loops on which a pinned entry is non-zero (argument in MODERATION_NOTES.md);
* `IsPaperBasisBrauer`, `IsPaperBasisPartition`: orthogonal form (5.25) + labelling + signs: the
  Fourier basis with respect to which the paper's Fourier transform is taken (Theorem 6.12, PDF
  p. 52); `IsWalledOrthoBasis`: orthogonal form + labelling along (5.24), with no sign convention,
  since the paper gives none for that chain (PDF p. 60);
* Schur multiplicities `m_ρ` per irrep and the transport of the labels `|λ|` to an arbitrary
  Fourier basis of the same algebra (irreps with the same character carry the same label).
-/

set_option warn.classDefReducibility false

namespace FoxmanQFT

open SemisimpleQFT
open scoped BigOperators ComplexConjugate

section Paths

variable {V : Type} {B : Bratteli V}

/-- The entry `P(k)` of a Bratteli path at level `k` (for `k` beyond the length, the endpoint). -/
def lv {t : ℕ} (P : B.Path t) (k : ℕ) : V :=
  if h : k < t + 1 then Subtype.val P ⟨k, h⟩ else P.last

/-- PDF p. 34, Eq. (5.22): the truncation `P_{≤ k}` of a path of length `t ≥ k`. -/
def restrict {t : ℕ} (P : B.Path t) (k : ℕ) (hk : k ≤ t) : B.Path k :=
  ⟨fun i => Subtype.val P ⟨i.val, by omega⟩,
    fun i => (Subtype.property P).1 ⟨i.val, by omega⟩,
    fun i => by
      have h := (Subtype.property P).2 ⟨i.val, by omega⟩
      simpa [Fin.castSucc, Fin.succ] using h⟩

/-- PDF p. 58: `P` and `Q` agree at every level `k ≤ t` outside the set of levels `L`
(`P ∼_i Q` is `AgreeExcept P Q (· = i)`). -/
def AgreeExcept {t : ℕ} (P Q : B.Path t) (L : ℕ → Prop) : Prop :=
  ∀ k : ℕ, k ≤ t → ¬ L k → lv P k = lv Q k

/-- The vertices of a Bratteli diagram at one level form a finite set. -/
instance vtxFinite [Finite V] (B : Bratteli V) (t : ℕ) : Finite (B.Vtx t) :=
  inferInstanceAs (Finite {v : V // B.vert t v})

noncomputable instance vtxFintype [Finite V] (B : Bratteli V) (t : ℕ) : Fintype (B.Vtx t) :=
  Fintype.ofFinite _

end Paths

/-- Lemma D.6 (PDF p. 65): the `μ`-eigenvectors of a matrix `M` supported on the set of indices
`S` (the subspace `{v | v_j = 0 for j ∉ S, M v = μ v}`). -/
noncomputable def supportedEigen {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (S : ι → Prop) (μ : ℂ) : Submodule ℂ (ι → ℂ) :=
  Module.End.eigenspace (Matrix.toLin' M) μ ⊓
    ⨅ (j : ι) (_ : ¬ S j), LinearMap.ker (LinearMap.proj j : (ι → ℂ) →ₗ[ℂ] ℂ)

/-- The length of the first row of a Young diagram (`0` for the empty one). -/
def firstRow {N : ℕ} (s : Shape N) : ℕ := if h : 0 < N then ((s.1 ⟨0, h⟩ : Fin (N + 1)) : ℕ) else 0

/-- A complex number that is a nonnegative real. -/
def IsNonnegReal (z : ℂ) : Prop := z.im = 0 ∧ 0 ≤ z.re

/-- A subalgebra adapted system of Fourier bases along a chain `level` of diagram algebras with
parameter `d` and Bratteli diagram `B`, with top level `m`. -/
abbrev ChainGT {n : ℕ} (m : ℕ) (level : ℕ → Set (Diagram n)) (d : ℕ) {V : Type} [Finite V]
    (B : Bratteli V) :=
  GTSystem m (fun t => diagramAlgebra (level t) d) B

/-- The matrix `⊕_ρ ρ(D)` of a diagram `D` of the level-`t` algebra in the adapted basis (rows and
columns indexed by the Bratteli paths of length `t`). -/
noncomputable def repAt {n m : ℕ} {level : ℕ → Set (Diagram n)} {d : ℕ} {V : Type} [Finite V]
    {B : Bratteli V} (G : ChainGT m level d B) (t : ℕ) (ht : t ≤ m) (D : level t) :
    Matrix (B.Path t) (B.Path t) ℂ :=
  (G.F t ht).rep (diag (level t) d D)

/-! ### Young-diagram labels (Theorems 4.12–4.15, branching rules Theorem 5.2) -/

/-- Labels of the Brauer chain `B_0 ⊆ … ⊆ B_n` (top `m = n`): on `B_2(d)` the zero-box irrep is
the one on which `e_1` is non-zero, and among the two-box irreps the label `(2)` is the one on
which `s_1` acts by `1`. -/
def BrauerPin {n d : ℕ} (G : ChainGT n (brauerLevel n) d (brauerBratteli n)) : Prop :=
  ∀ (h : 2 ≤ n) (D : brauerLevel n 2) (P : (brauerBratteli n).Path 2),
    (D.1 = contrGen n 1 2 → (P.last.size = 0 ↔ repAt G 2 h D P P ≠ 0)) ∧
    (D.1 = swapGen n 1 → P.last.size = 2 → (repAt G 2 h D P P = 1 ↔ firstRow P.last = 2))

/-- Labels of the partition chain `P_0 ⊆ P_{1/2} ⊆ … ` inside `n` columns, with top level `m`
(`m = 2n` for `P_n(d)`, `m = 2n - 1` for `P_{n-1/2}(d)`): on `P_1(d)` (level 2) the zero-box
irrep is the one on which `p_1` is non-zero (Example 3.2, Eq. (3.5)); on `P_2(d)` (level 4) the
label `(2)` is the two-box irrep on which `s_1` acts by `1`. -/
def PartitionPin {n m d : ℕ} (G : ChainGT m (partitionLevel n) d (partitionBratteli n)) : Prop :=
  (∀ (h : 2 ≤ m) (D : partitionLevel n 2) (P : (partitionBratteli n).Path 2),
    D.1 = pointGen n 1 → (P.last.size = 0 ↔ repAt G 2 h D P P ≠ 0)) ∧
  (∀ (h : 4 ≤ m) (D : partitionLevel n 4) (P : (partitionBratteli n).Path 4),
    D.1 = swapGen n 1 → P.last.size = 2 → (repAt G 4 h D P P = 1 ↔ firstRow P.last = 2))

/-- The level of the chain (5.24) at which the right diagram of a label first has two boxes. -/
def walledRightPinLevel (r : ℕ) : ℕ := if 2 ≤ r then 4 else r + 2

/-- Labels of the walled Brauer chain (5.24) for `B_{r,s}(d)`, `N = r + s`: on `B_{1,1}(d)`
(level 2) the label `(∅, ∅)` is the irrep on which the contraction `f` of the columns `1`, `r+1`
is non-zero; on `B_{2,1}(d)` (level 3) the left label `(2)` is the one on which `s_1` acts by `1`;
at the first level where the right label can have two boxes, the right label `(2)` is the one on
which the swap `s_{r+1}` of the first two right columns acts by `1`. -/
def WalledPin {r N d : ℕ} (G : ChainGT N (walledLevel r N) d (walledBratteli r N)) : Prop :=
  (∀ (h : 2 ≤ N) (D : walledLevel r N 2) (P : (walledBratteli r N).Path 2), 1 ≤ r →
    D.1 = contrGen N 1 (r + 1) → (pairSize P.last = 0 ↔ repAt G 2 h D P P ≠ 0)) ∧
  (∀ (h : 3 ≤ N) (D : walledLevel r N 3) (P : (walledBratteli r N).Path 3), 2 ≤ r →
    D.1 = swapGen N 1 → P.last.1.size = 2 →
      (repAt G 3 h D P P = 1 ↔ firstRow P.last.1 = 2)) ∧
  (∀ (h : walledRightPinLevel r ≤ N) (D : walledLevel r N (walledRightPinLevel r))
    (P : (walledBratteli r N).Path (walledRightPinLevel r)),
    D.1 = swapGen N (r + 1) → P.last.2.size = 2 →
      (repAt G (walledRightPinLevel r) h D P P = 1 ↔ firstRow P.last.2 = 2))

/-! ### Signs of the orthogonal form (Appendix D) -/

/-- Brauer algebra, Lemma D.1 (PDF pp. 58–59): every entry of `λ(e_i)` is a nonnegative real
((D.6)–(D.7): `λ(e_i)_{PQ} = δ_{P∼_iQ} √(λ(e_i)_{PP} λ(e_i)_{QQ})`), and for `P ≠ Q`, `P ∼_i Q`
with `P(i-1) ≠ P(i+1)` the entry `λ(s_i)_{QP} = +√(1 - 1/Δ_i²)` is a nonnegative real ((D.2)). -/
def BrauerSign {n d : ℕ} (G : ChainGT n (brauerLevel n) d (brauerBratteli n)) : Prop :=
  (∀ (i : ℕ) (D : brauerLevel n n), 1 ≤ i → i + 1 ≤ n → D.1 = contrGen n i (i + 1) →
    ∀ P Q, IsNonnegReal (repAt G n le_rfl D P Q)) ∧
  (∀ (i : ℕ) (D : brauerLevel n n), 1 ≤ i → i + 1 ≤ n → D.1 = swapGen n i →
    ∀ P Q : (brauerBratteli n).Path n, P ≠ Q → AgreeExcept P Q (· = i) →
      lv P (i - 1) ≠ lv P (i + 1) → IsNonnegReal (repAt G n le_rfl D Q P))

/-- Partition algebra, Lemma D.5 and Eqs. (D.21)–(D.24), (D.52) (PDF pp. 61–65), with top level
`m`: every entry of `λ(p_i)` and of `λ(b_i)` is a nonnegative real, and for the swap `s_i` and paths
`P ≠ Q` that add two different boxes `a`, `b` to `P(2i-1)` in the two orders (levels `2i`, `2i+1`),
the entry `λ(s_i)_{QP}` is a nonnegative real. -/
def PartitionSign {n m d : ℕ} (G : ChainGT m (partitionLevel n) d (partitionBratteli n)) : Prop :=
  (∀ (i : ℕ) (D : partitionLevel n m), D.1 = pointGen n i ∨ D.1 = bridgeGen n i →
    ∀ P Q, IsNonnegReal (repAt G m le_rfl D P Q)) ∧
  (∀ (i : ℕ) (D : partitionLevel n m), 1 ≤ i → i + 1 ≤ n → 2 * i + 2 ≤ m → D.1 = swapGen n i →
    ∀ P Q : (partitionBratteli n).Path m, P ≠ Q →
      AgreeExcept P Q (fun k => k = 2 * i ∨ k = 2 * i + 1) →
      lv P (2 * i - 2) = lv P (2 * i - 1) → lv P (2 * i) = lv P (2 * i + 1) →
      lv Q (2 * i) = lv Q (2 * i + 1) → AddBox (lv P (2 * i - 1)) (lv P (2 * i)) →
      AddBox (lv Q (2 * i - 1)) (lv Q (2 * i)) → lv P (2 * i) ≠ lv Q (2 * i) →
      AddBox (lv P (2 * i + 1)) (lv P (2 * i + 2)) →
      IsNonnegReal (repAt G m le_rfl D Q P))

/-! ### The paper's basis -/

/-- The paper's Fourier basis of `B_n(d)`: the subalgebra adapted basis of the chain (5.23) in
the orthogonal form (5.25), with the labels of Theorem 4.14 and the signs of Lemma D.1. -/
def IsPaperBasisBrauer {n d : ℕ} (G : ChainGT n (brauerLevel n) d (brauerBratteli n)) : Prop :=
  IsOrthogonalForm (S := brauerLevel n n) (d := d) G.top ∧ BrauerPin G ∧ BrauerSign G

/-- An orthogonal-form Fourier basis of `B_{r,s}(d)` (`N = r + s`, `r ≤ s`) adapted to the
chain (5.24), with the labels of Theorem 4.15. Unlike `IsPaperBasisBrauer` and
`IsPaperBasisPartition` there is no sign predicate: the paper does not specify the phases of the
orthogonal form along (5.24). Appendix D.2 (PDF p. 60) transplants the formulas (D.12)–(D.15) of
[GBO23], written for the chain (D.10), to the oscillating chain (5.24), where the swaps of two left
(or two right) columns and the contraction `e_r` are not local (they do not act between
consecutive levels), so those formulas do not determine a basis there. Statements that are
insensitive to the phases quantify over every such basis; the phase-sensitive ones (Theorem 6.12,
Lemma 6.6) assert existence of one such basis. -/
def IsWalledOrthoBasis {r N d : ℕ} (G : ChainGT N (walledLevel r N) d (walledBratteli r N)) :
    Prop :=
  IsOrthogonalForm (S := walledLevel r N N) (d := d) G.top ∧ WalledPin G

/-- The paper's Fourier basis of the member at level `m` of the partition chain (5.23) inside `n`
columns (`P_n(d)` for `m = 2n`, `P_{n-1/2}(d)` for `m = 2n - 1`): orthogonal form, the labels of
Theorems 4.12–4.13 and the signs of Lemma D.5. -/
def IsPaperBasisPartition {n m d : ℕ} (G : ChainGT m (partitionLevel n) d (partitionBratteli n)) :
    Prop :=
  IsOrthogonalForm (S := partitionLevel n m) (d := d) G.top ∧ PartitionPin G ∧ PartitionSign G

/-! ### Multiplicities and labels of an arbitrary Fourier basis -/

section Labels

variable {n : ℕ} {S : Set (Diagram n)} {d : ℕ}

/-- PDF p. 27: the multiplicity `m_ρ` of the irrep `ρ` in the Schur representation on
`(ℂ^d)^{⊗ n}` (computed at a basis index of `ρ`). -/
noncomputable def multOf {Λ J : Type*} [Fintype J] [DecidableEq J]
    (F : FourierData (diagramAlgebra S d) Λ J) (ρ : Λ) : ℕ :=
  schurMult F (Classical.choose (F.lab_surjective ρ))

open Classical in
/-- The character `a ↦ Tr ρ(a)` of the irrep to which the basis index `i` belongs. -/
noncomputable def irrepChar {A : Type*} [Ring A] [Algebra ℂ A] {Λ J : Type*} [Fintype J]
    [DecidableEq J] (F : FourierData A Λ J) (i : J) (a : A) : ℂ :=
  ∑ j : J, if F.lab j = F.lab i then F.rep a j j else 0

/-- The labels `size : Λ → ℕ` of the irreps of a Fourier basis `F` are those transported from the
labels `size' : Λ' → ℕ` of another Fourier basis `F'` of the same algebra: irreps with the same
character (that is, isomorphic irreps) get the same label. -/
def LabelsFrom {A : Type*} [Ring A] [Algebra ℂ A] {Λ J Λ' J' : Type*} [Fintype J] [DecidableEq J]
    [Fintype J'] [DecidableEq J'] (F : FourierData A Λ J) (size : Λ → ℕ)
    (F' : FourierData A Λ' J') (size' : Λ' → ℕ) : Prop :=
  ∀ (i : J) (i' : J'), (∀ a : A, irrepChar F i a = irrepChar F' i' a) →
    size (F.lab i) = size' (F'.lab i')

/-- Theorem 4.26 (PDF p. 30, Eq. (4.24)) with the target number of boxes `r` given explicitly:
for the scaled diagram `a` of `D` and `|ã⟩ = F̃T_A |a⟩`, `|⟨ã|Π_r|ã⟩₀ - ⟨ã, ã⟩₀|`, `Π_r` the
projection onto the span of the states `|λ, i, j⟩` with `|λ| = r`. -/
noncomputable def concDefectAt {Λ J : Type*} [Fintype J] [DecidableEq J]
    (F : FourierData (diagramAlgebra S d) Λ J) (size : Λ → ℕ) (r : ℕ) (D : S) : ℝ :=
  |(∑ p : F.Idx, if size (F.lab p.row) = r then ‖F.FTtilde (diagBasis S d) p D‖ ^ 2 else 0) -
    ∑ p : F.Idx, ‖F.FTtilde (diagBasis S d) p D‖ ^ 2|

end Labels

end FoxmanQFT


