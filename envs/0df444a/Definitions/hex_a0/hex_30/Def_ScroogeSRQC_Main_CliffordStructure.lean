-- Prove2me | Definitions.hex_a0.hex_30.Def_ScroogeSRQC_Main_CliffordStructure
-- name    : ScroogeSRQC_Main_CliffordStructure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:18.134732+00:00
-- url     : https://prove2.me/theorems/a030f076-a763-5585-9ae1-e21818a24306
-- title:
--   Tripartitions $\mathcal T$, Good Clifford circuits, column width, holes and column-wise decomposability
-- statement:
--   Appendix C 3 considers depth-$d$ brickwork Clifford circuits on the $\sqrt n\times\sqrt n$ grid with constants $a,b\ge1$; columns are numbered $1,\dots,\sqrt n$.
--
--   1. $L$ (resp. $R$) is the set of qubits in columns $\le\sqrt n/2$ (resp. $>\sqrt n/2$); $\mathcal H_L$ (resp. $\mathcal H_R$) the vertical strips of $\lceil a\log_2n\rceil\times1$ qubits in $L$ (resp. $R$); $\mathcal K_L=\{K_j:j\le\sqrt n/2\}$ with $K_j$ the columns $1,\dots,j$, and $\mathcal K_R=\{K_j:j>\sqrt n/2\}$ with $K_j$ the columns $j,\dots,\sqrt n$.
--   2. $\mathcal T=\{(A_1,A_2)\in\mathcal K_L\times\mathcal H_R:\mathrm{dist}(A_1,A_2)\ge\sqrt n/3\}\cup\{(A_1,A_2)\in\mathcal K_R\times\mathcal H_L:\mathrm{dist}(A_1,A_2)\ge\sqrt n/3\}$ (Eq. (C51)); with $A=A_1\cup A_2$ the shield $B$ is the set of qubits outside $A$ within distance $b\log_2n$ of $A$.
--   3. A circuit is **Good** if for every $(A_1,A_2)\in\mathcal T$, every Z-type Pauli supported on $A_1$ that stabilizes (up to sign) the post-measurement state on $A_1\cup A_2$ for every outcome $x$ on $[n]\setminus(A_1\cup A_2)$ of positive probability also stabilizes (up to sign) the background state $\rho_{A_1}$ (the reduced state on $A_1$ after measuring $B$ with outcome $x_B$) for at least one such outcome.
--   4. The **column width** of a Z-type Pauli $P$ is $\mathrm{cw}(P)=k-j+1$ with $j,k$ its leftmost and rightmost non-trivial columns. $P$ **has a hole** if it acts as the identity on some $\lceil a\log_2n\rceil\times1$ strip. $P$ is **column-wise decomposable** if $P=\prod_{j=1}^rQ_j$ with $r\ge1$ and every $Q_j$ a Z-type stabilizer of $|\psi\rangle$ of column width at most $b\log_2n+1$ (Eq. (C53)).
--
--   These objects carry Theorem 4 and Corollaries 2–3.
--
--   **Formalization Note** Good is defined by the property that the proof of Theorem 4 uses (PDF p. 45: "Since $U$ is Good, $P_R$ or $-P_R$ being a Z-type stabilizer of $|\psi'\rangle$ local on $A_1$ implies that $P_R$ or $-P_R$ is a Z-type stabilizer of $\rho_{A_1}$"), not through the probabilistic events of the Scrooge Hypothesis and Corollary 1 that the paper uses to show that Good circuits are typical. Only one outcome is required, so that every reading of the paper's definition in which the Corollary 1 event $S^Z_{\psi'_{A_1}}=S^Z_{\rho_{A_1}}$ occurs for some outcome implies it. The strip height $a\log_2n$ is rounded up; the other thresholds are compared as real numbers. The identity has column width $0$.
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, Appendix C 3, PDF pp. 44–46: Eq. (C51), Good (p. 45), cw(P), holes, Eq. (C53)

import Mathlib
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_fa.hex_c0.Def_ScroogeSRQC_Main_Stabilizer
import Definitions.hex_ae.hex_88.Def_ScroogeSRQC_Main_Circuit
import Definitions.hex_f6.hex_14.Def_ScroogeSRQC_Main_Algorithm1

/-!
# Tripartitions `T`, Good Clifford circuits, column width and holes (Appendix C 3)

Liu, McGinley, Schuster, Gosset, arXiv:2608.12255v1, Appendix C 3 (PDF pp. 44–46): the halves
`L, R`, the strips `H_L, H_R` of `a log₂ n × 1` qubits, the column prefixes/suffixes `K_L, K_R`,
the set `T` of Eq. (C51), the shields `B = B1 ∪ B2` (qubits outside `A` within distance
`b log₂ n` of `A`), Good circuits (PDF p. 45), column width `cw(P)`, holes and column-wise
decomposability.

Columns are numbered `1, …, √n` (`colOf`). Here `√n = m`, `n = m²` and `log₂ n = log₂(m²)`; the
strip height `a log₂ n` is rounded up to an integer, `⌈a log₂ n⌉`.
-/

noncomputable section

namespace ScroogeSRQC.Main

open Matrix

/-- `log₂ n` for `n = m²`. -/
def log2n (m : ℕ) : ℝ := Real.logb 2 ((m : ℝ) ^ 2)

/-- The height `⌈a log₂ n⌉` of a hole / strip. -/
def stripHeight (a : ℝ) (m : ℕ) : ℕ := ⌈a * log2n m⌉₊

/-- `H` is a vertical strip of `h × 1` qubits: `h` consecutive rows of one column. -/
def IsStrip {m : ℕ} (h : ℕ) (H : Finset (GQ m)) : Prop :=
  ∃ r0 c : ℕ, r0 + h ≤ m ∧ c < m ∧
    H = Finset.univ.filter (fun q : GQ m => (q.2 : ℕ) = c ∧ r0 ≤ (q.1 : ℕ) ∧ (q.1 : ℕ) < r0 + h)

/-- The qubit lies in the left half `L` (columns `1, …, √n/2`). -/
def InLeft {m : ℕ} (q : GQ m) : Prop := (colOf q : ℝ) ≤ (m : ℝ) / 2

/-- `H ∈ H_L` (resp. `H_R`): a strip of height `⌈a log₂ n⌉` inside `L` (resp. `R`). -/
def IsHL {m : ℕ} (a : ℝ) (H : Finset (GQ m)) : Prop :=
  IsStrip (stripHeight a m) H ∧ ∀ q ∈ H, InLeft q

def IsHR {m : ℕ} (a : ℝ) (H : Finset (GQ m)) : Prop :=
  IsStrip (stripHeight a m) H ∧ ∀ q ∈ H, ¬ InLeft q

/-- `K ∈ K_L`: `K = K_j`, the columns `1, …, j`, for some `j ≤ √n/2`. -/
def IsKL {m : ℕ} (K : Finset (GQ m)) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) ≤ (m : ℝ) / 2 ∧ K = Finset.univ.filter (fun q : GQ m => colOf q ≤ j)

/-- `K ∈ K_R`: `K = K_j`, the columns `j, …, √n`, for some `√n/2 < j ≤ √n`. -/
def IsKR {m : ℕ} (K : Finset (GQ m)) : Prop :=
  ∃ j : ℕ, (m : ℝ) / 2 < (j : ℝ) ∧ j ≤ m ∧ K = Finset.univ.filter (fun q : GQ m => j ≤ colOf q)

/-- `(A1, A2) ∈ T` (Eq. (C51), PDF p. 44). -/
def InT {m : ℕ} (a : ℝ) (A1 A2 : Finset (GQ m)) : Prop :=
  ((IsKL A1 ∧ IsHR a A2) ∨ (IsKR A1 ∧ IsHL a A2)) ∧ (m : ℝ) / 3 ≤ (setDist A1 A2 : ℝ)

/-- The shield `B = B1 ∪ B2`: the qubits outside `A` within distance `b log₂ n` of `A` (so that
`C`, the remaining qubits, has `dist(A, C) > b log₂ n`; PDF p. 44). -/
def shield {m : ℕ} (b : ℝ) (A : Finset (GQ m)) : Finset (GQ m) :=
  Finset.univ.filter (fun q => q ∉ A ∧ ∃ p ∈ A, (gridDist q p : ℝ) ≤ b * log2n m)

/-- **Good circuits** (PDF p. 45), in the form used by the proof of Theorem 4: for every
`(A1, A2) ∈ T`, with `A = A1 ∪ A2` and the shield `B`, every Z-type Pauli supported on `A1` that
stabilizes (up to sign) the post-measurement state on `A1 ∪ A2` for every outcome `x` on
`[n] \ (A1 ∪ A2)` of positive probability also stabilizes (up to sign) the background state
`ρ_{A1}` for at least one such outcome: the reduced state on `A1` of the post-measurement state
after measuring `B` with the outcome `x_B`. (Any reading of the paper's probabilistic definition
— the Corollary 1 event `S^Z_{ψ'_{A1}} = S^Z_{ρ_{A1}}` occurs for some outcome — implies this.)
Post-measurement states are left unnormalized (stabilization is scale-invariant). -/
def Good {m d : ℕ} (a b : ℝ) (g : Gates m d) : Prop :=
  ∀ A1 A2 : Finset (GQ m), InT a A1 A2 →
    ∀ z : GQ m → Bool, (∀ q, z q = true → q ∈ A1) →
      (∀ x : GQ m → Bool, 0 < marg (outProb g) (Finset.univ \ (A1 ∪ A2)) x →
        ∃ s, zPauli s z *ᵥ (fun y => if (∀ q, q ∉ A1 ∪ A2 → y q = x q) then outState g y else 0) =
          (fun y => if (∀ q, q ∉ A1 ∪ A2 → y q = x q) then outState g y else 0)) →
      ∃ x : GQ m → Bool, 0 < marg (outProb g) (Finset.univ \ (A1 ∪ A2)) x ∧
        ∃ s', zPauli s' (restr A1 z) *
            reduce A1 (proj (fun y => if (∀ q ∈ shield b (A1 ∪ A2), y q = x q) then outState g y
              else 0)) =
          reduce A1 (proj (fun y => if (∀ q ∈ shield b (A1 ∪ A2), y q = x q) then outState g y
              else 0))

/-- The **column width** `cw(P) = k - j + 1` of the Z-type Pauli `Z(z)`, where `j` and `k` are the
leftmost and rightmost columns on which it acts nontrivially (`0` for the identity). -/
def colWidth {m : ℕ} (z : GQ m → Bool) : ℕ :=
  if h : (Finset.univ.filter (fun q => z q = true)).Nonempty then
    (Finset.univ.filter (fun q => z q = true)).sup' h colOf -
      (Finset.univ.filter (fun q => z q = true)).inf' h colOf + 1
  else 0

/-- `Z(z)` **has a hole**: it acts as the identity on some strip of `⌈a log₂ n⌉ × 1` qubits. -/
def HasHole {m : ℕ} (a : ℝ) (z : GQ m → Bool) : Prop :=
  ∃ H : Finset (GQ m), IsStrip (stripHeight a m) H ∧ ∀ q ∈ H, z q = false

/-- `±Z(z)` is a Z-type stabilizer of `ψ`. -/
def IsZStab {m : ℕ} (ψ : (GQ m → Bool) → ℂ) (p : Bool × (GQ m → Bool)) : Prop :=
  zPauli p.1 p.2 *ᵥ ψ = ψ

/-- `±Z(z)` is a product `Q₁ ⋯ Q_r` of Z-type stabilizers of `ψ` of column width at most `w`,
with `r ≤ rmax` (taking `rmax` large expresses no bound on `r`). -/
def DecomposesInto {m : ℕ} (ψ : (GQ m → Bool) → ℂ) (w : ℝ) (rmax : ℕ)
    (p : Bool × (GQ m → Bool)) : Prop :=
  ∃ l : List (Bool × (GQ m → Bool)), l ≠ [] ∧ l.length ≤ rmax ∧
    (∀ q ∈ l, IsZStab ψ q ∧ (colWidth q.2 : ℝ) ≤ w) ∧
    zPauli p.1 p.2 = (l.map (fun q => zPauli q.1 q.2)).prod

/-- `±Z(z)` is **column-wise decomposable** (PDF p. 45, Eq. (C53)): a product of `r ≥ 1` Z-type
stabilizers of `ψ`, each of column width at most `b log₂ n + 1`. -/
def ColDecomposable {m : ℕ} (b : ℝ) (ψ : (GQ m → Bool) → ℂ) (p : Bool × (GQ m → Bool)) : Prop :=
  ∃ l : List (Bool × (GQ m → Bool)), l ≠ [] ∧
    (∀ q ∈ l, IsZStab ψ q ∧ (colWidth q.2 : ℝ) ≤ b * log2n m + 1) ∧
    zPauli p.1 p.2 = (l.map (fun q => zPauli q.1 q.2)).prod

/-- The product of the entries of the list `G` with indices in `T` (Z-type Paulis commute). -/
def subProd {m : ℕ} (G : List (Bool × (GQ m → Bool))) (T : Finset (Fin G.length)) :
    Matrix (GQ m → Bool) (GQ m → Bool) ℂ :=
  (((List.finRange G.length).filter (fun i => i ∈ T)).map
    (fun i => zPauli (G.get i).1 (G.get i).2)).prod

/-- `G` is a set of **independent generators** of the Z-type stabilizer subgroup of `ψ`: its
elements are Z-type stabilizers of `ψ`, no nonempty sub-product is the identity, and every
Z-type stabilizer of `ψ` is a sub-product. -/
def IsIndepZGenerators {m : ℕ} (ψ : (GQ m → Bool) → ℂ) (G : List (Bool × (GQ m → Bool))) :
    Prop :=
  (∀ p ∈ G, IsZStab ψ p) ∧
    (∀ T : Finset (Fin G.length), T.Nonempty → subProd G T ≠ 1) ∧
    ∀ p : Bool × (GQ m → Bool), IsZStab ψ p → ∃ T, zPauli p.1 p.2 = subProd G T

/-- The grid qubit underlying a qubit of the region `X`, extended by `false` off `X`: the
Z-string of a Pauli on `X` viewed on the whole grid (used for its column width). -/
def extendZ {m : ℕ} (X : Finset (GQ m)) (z : ↥X → Bool) : GQ m → Bool :=
  glue (fun _ => false) X z

end ScroogeSRQC.Main


