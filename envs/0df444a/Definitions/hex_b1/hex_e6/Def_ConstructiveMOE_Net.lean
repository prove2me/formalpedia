-- Prove2me | Definitions.hex_b1.hex_e6.Def_ConstructiveMOE_Net
-- name    : ConstructiveMOE_Net
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:31:47.09155+00:00
-- url     : https://prove2.me/theorems/b1e6647f-e453-577d-b984-58ccc7f7c5eb
-- title:
--   The Frobenius sphere $S_F$, the explicit nets $\mathcal N_\eta=\{A_q\}$ (3.10)–(3.12) and $\mathcal M_h\subset\mathbb C^N$, and $\varepsilon$-nets
-- statement:
--   For a finite ordered index set, $S_F:=\{A: A=A^*,\ \|A\|_{hs}=1,\ \operatorname{diag}(A)=0\}$. For $a<b$, $E^R_{ab}=\frac1{\sqrt2}(|a\rangle\langle b|+|b\rangle\langle a|)$ and $E^I_{ab}=\frac{i}{\sqrt2}(|a\rangle\langle b|-|b\rangle\langle a|)$ ($r$ of them in total, $r=k(k-1)$ for $k\times k$ matrices). For $q=(x_{ab},y_{ab})_{a<b}\in\{-\eta,\dots,\eta\}^r\setminus\{0\}$,
--   $$A_q:=\frac{\sum_{a<b}(x_{ab}E^R_{ab}+y_{ab}E^I_{ab})}{\sqrt{\sum_{a<b}(x_{ab}^2+y_{ab}^2)}}\qquad(3.12),$$
--   and $\mathcal N_\eta=\{A_q\}$ (3.10). $\mathcal N_\eta$ is an $\varepsilon$-net of $S_F$ if every $A\in S_F$ has some $A_q$ with $\|A-A_q\|_{hs}\le\varepsilon$. Further $\mathcal M_h:=\{z/\|z\|_2: 0\ne z\in(\mathbb Z+i\mathbb Z)^N,\ |\operatorname{Re}z_s|,|\operatorname{Im}z_s|\le h\}$.
--
--   **Formalization Note** The box of $q$ is a finset of functions from the pairs $a<b$ to $\mathbb Z\times\mathbb Z$; $\mathcal N_\eta$ and $\mathcal M_h$ are image finsets. A Gaussian integer $z_s$ is encoded by $(\operatorname{Re}z_s,\operatorname{Im}z_s)$.
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Section 3.2, p. 7, (3.10)–(3.12); Appendix B.2, p. 16

import Mathlib
import Definitions.hex_86.hex_8b.Def_ConstructiveMOE_Entropy

open Matrix

/-!
# The Frobenius sphere `S_F`, the explicit nets `N_η` (3.10) and `M_h` (Appendix B.2)

Shou–Gorshkov, arXiv:2609.23946v2, Section 3.2, p. 7, (3.10)–(3.12); Appendix B.2, p. 16.

For a finite linearly ordered index set `ι` (`[k]`, or the tuples `s` of Appendix B):
* `S_F := {A : A = A*, ‖A‖_hs = 1, diag(A) = 0}` (p. 7).
* For `a < b`, `E^R_ab = (|a⟩⟨b| + |b⟩⟨a|)/√2` and `E^I_ab = i(|a⟩⟨b| − |b⟩⟨a|)/√2`; there are
  `r = |ι|(|ι| − 1)` of them (two per pair `a < b`).
* `q = (x_ab, y_ab)_{a<b} ∈ {−η, …, η}^r \ {0}` (integer coordinates) and
  `A_q := Σ_{a<b} (x_ab E^R_ab + y_ab E^I_ab) / (Σ_{a<b} (x_ab² + y_ab²))^{1/2}` (3.12);
  `N_η = {A_q}` (3.10), here as the image finset of the box of `q`.
* `N_η` is an `ε`-net of `S_F` when every `A ∈ S_F` has some `A_q` with `‖A − A_q‖_hs ≤ ε`.
* `M_h := {z/‖z‖₂ : 0 ≠ z ∈ (Z + iZ)^N, |Re z_s|, |Im z_s| ≤ h}` (p. 16); a Gaussian integer
  vector is encoded by its pairs `(Re z_s, Im z_s) ∈ Z × Z`.
-/

namespace ConstructiveMOE

noncomputable section

/-- The index pairs `a < b` of the real coordinates of `S_F` (p. 7). -/
abbrev Pairs (ι : Type*) [LinearOrder ι] := {p : ι × ι // p.1 < p.2}

/-- `E^R_ab = (|a⟩⟨b| + |b⟩⟨a|)/√2` (p. 7). -/
def ER {ι : Type*} [DecidableEq ι] (a b : ι) : Matrix ι ι ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (Matrix.single a b 1 + Matrix.single b a 1)

/-- `E^I_ab = i(|a⟩⟨b| − |b⟩⟨a|)/√2` (p. 7). -/
def EI {ι : Type*} [DecidableEq ι] (a b : ι) : Matrix ι ι ℂ :=
  (Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) • (Matrix.single a b 1 - Matrix.single b a 1)

/-- The integer box `{−η, …, η}^r \ {0}` of coordinate vectors `q = (x_ab, y_ab)_{a<b}` (3.10). -/
def qBox (ι : Type*) [Fintype ι] [LinearOrder ι] (η : ℕ) : Finset (Pairs ι → ℤ × ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(η : ℤ)) η ×ˢ Finset.Icc (-(η : ℤ)) η).erase 0

/-- The net point `A_q = Σ_{a<b} (x_ab E^R_ab + y_ab E^I_ab) / (Σ_{a<b} (x_ab² + y_ab²))^{1/2}` (3.12). -/
def Aq {ι : Type*} [Fintype ι] [LinearOrder ι] (q : Pairs ι → ℤ × ℤ) : Matrix ι ι ℂ :=
  ((Real.sqrt (∑ p, (((q p).1 : ℝ) ^ 2 + ((q p).2 : ℝ) ^ 2)) : ℝ) : ℂ)⁻¹ •
    ∑ p : Pairs ι, (((q p).1 : ℂ) • ER p.1.1 p.1.2 + ((q p).2 : ℂ) • EI p.1.1 p.1.2)

open scoped Classical in
/-- The explicit net `N_η = {A_q : q ∈ {−η, …, η}^r \ {0}}` (3.10), as a set of matrices. -/
def netSet (ι : Type*) [Fintype ι] [LinearOrder ι] (η : ℕ) : Finset (Matrix ι ι ℂ) :=
  (qBox ι η).image Aq

/-- Membership in the Frobenius sphere `S_F = {A : A = A*, ‖A‖_hs = 1, diag(A) = 0}` (p. 7). -/
def InSF {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : Prop :=
  A.IsHermitian ∧ hsNorm A = 1 ∧ ∀ i, A i i = 0

/-- `N_η` is an `ε`-net of `S_F`: every `A ∈ S_F` is within Hilbert–Schmidt distance `ε` of some
`A_q` (p. 7). -/
def IsEpsNet (ι : Type*) [Fintype ι] [LinearOrder ι] (η : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Matrix ι ι ℂ, InSF A → ∃ q ∈ qBox ι η, hsNorm (A - Aq q) ≤ ε

/-- The box of nonzero Gaussian integer vectors `z ∈ (Z + iZ)^N` with `|Re z_s|, |Im z_s| ≤ h`,
each `z_s` encoded as `(Re z_s, Im z_s)` (p. 16). -/
def zBox (ι : Type*) [Fintype ι] [DecidableEq ι] (h : ℕ) : Finset (ι → ℤ × ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(h : ℤ)) h ×ˢ Finset.Icc (-(h : ℤ)) h).erase 0

/-- The Gaussian integer vector `z_s = Re z_s + i Im z_s`. -/
def zVec {ι : Type*} (z : ι → ℤ × ℤ) : ι → ℂ :=
  fun s => ((z s).1 : ℂ) + ((z s).2 : ℂ) * Complex.I

open scoped Classical in
/-- The net `M_h = {z/‖z‖₂ : 0 ≠ z ∈ (Z + iZ)^N, |Re z_s|, |Im z_s| ≤ h} ⊂ C^N` (p. 16). -/
def Mnet (ι : Type*) [Fintype ι] [DecidableEq ι] (h : ℕ) : Finset (ι → ℂ) :=
  (zBox ι h).image fun z => ((vecNorm (zVec z) : ℝ) : ℂ)⁻¹ • zVec z

end

end ConstructiveMOE


