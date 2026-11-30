-- Prove2me | Definitions.hex_dc.hex_12.Def_MetricSelfDualCompletion_Completion_Host_AGRows
-- name    : MetricSelfDualCompletion_Completion_Host_AGRows
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:49:45.507904+00:00
-- url     : https://prove2.me/theorems/dc12eaf1-f430-5334-a750-21e638417660
-- title:
--   Explicit AG rows on the second Garcia–Stichtenoth tower over F_256
-- statement:
--   Explicit algebraic-geometry (AG) codes on the second Garcia–Stichtenoth tower over $\mathbb F_{256}$ (with $q=16$), presented by their evaluated generators.
--
--   **Good points.** For a height $h\ge 1$, a good point is a tuple $p=(p_0,\dots,p_h)\in\mathbb F_{256}^{h+1}$ with
--   $$p_0^{16}+p_0\neq 0,\qquad p_{i+1}^{16}+p_{i+1}=\frac{p_i^{16}}{p_i^{15}+1}\quad(0\le i<h).$$
--   These are the rational points of the tower $F_h=\mathbb F_{256}(x_0,\dots,x_h)$, $x_{i+1}^{16}+x_{i+1}=\varphi(x_i)$, $\varphi(y)=y^{16}/(y^{15}+1)$, that lie over the $240$ values $x_0=\beta$ with $\beta^{16}+\beta\neq0$.
--
--   **Local expansions.** At a good point $p$ the local parameter is $s=x_0-p_0$. The series $\mathrm{ser}_0=p_0+s$ and, recursively, $\mathrm{ser}_{i+1}$ is the unique power series root of $y^{16}+y=\varphi(\mathrm{ser}_i)$ with constant term $p_{i+1}$. It is computed by the fixed-point iteration $y\mapsto \varphi(\mathrm{ser}_i)+y^{16}$, whose $n$-th coefficient is stable after $n+1$ steps. For $a\in\{0,\dots,15\}^h$ the series $\mathrm{monoS}_a=\prod_r \mathrm{ser}_r^{a_r}$ is the expansion of the standard monomial $m_a=\prod_r x_r^{a_r}$.
--
--   **Rows.** Put $\kappa=\lfloor h/4\rfloor+3$ and $Q^*=16^{\kappa}$. A row index is a triple $(i,a,j)$ with $i<120$, $a\in\{0,\dots,15\}^h$ and $j<Q^*$. The row value at the good point $P=p$ is
--   $$\mathrm{agRow}_{(i,a,j)}(P)=p_0^{\,i}\Big(\sum_{l<Q^*}p_0^{\,l}\,[s^l]\big(\mathrm{ser}_0^{\,j}\,\mathrm{monoS}_a\big)\Big)^{1/Q^*},$$
--   where the $Q^*$-th root in $\mathbb F_{256}$ is $y\mapsto y^{16^{\kappa\bmod 2}}$. The bracket is the value at $P$ of $x_0^{\,i}\,C(x_0^{\,j}m_a)$, where $C$ is the $\kappa$-fold $x_0$-adic Cartier coefficient map, $\pi=\sum_{j<Q^*}x_0^{\,j}\pi_j^{Q^*}\mapsto\pi_0$. The code $\mathrm{agCode}_h$ is the $\mathbb F_{256}$-span of all rows, a subspace of $\mathbb F_{256}^{\mathrm{Pt}_h}$.
--
--   **Level.** $\mathrm{levelOf}(\Delta)=\lfloor\log_{16}\Delta\rfloor+1$ is the height used for designed distance $\Delta$.
--
--   These codes are sandwiched between Riemann–Roch codes of the tower, so both the code and its dual have linear minimum distance.
--
--   **Formalization Note.** Points are tuples indexed by `Fin (h+1)`; `ptc` reads a coordinate as a natural-number index. Series live in `PowerSeries F256`, and `F256` is the platform's `AdjoinRoot (X^8+X^5+X^4+X^3+1)` over `ZMod 2`.
-- source:
--   Garcia–Stichtenoth, Invent. Math. 121 (1995) / J. Number Theory 61 (1996) second tower; Chao–Liu–Li–Ma–Wang, Quasilinear Encoding via Short Cartier Bases, Sec. 3 (Cartier extraction, eq. (3.3),(3.4))

import Mathlib
import Definitions.hex_80.hex_10.Def_QEC_Coding_FiniteFieldMultiplication_Field

namespace MetricSelfDualCompletion.Completion.Host.AG

open QEC.Coding PowerSeries

noncomputable section

/-- Good rational points of the height-`h` second Garcia–Stichtenoth tower over `F₂₅₆`
(`q = 16`): tuples `(x₀, …, x_h)` with `x₀¹⁶ + x₀ ≠ 0` and `x_{i+1}¹⁶ + x_{i+1} = x_i¹⁶/(x_i¹⁵ + 1)`. -/
def IsGoodPt (h : ℕ) (p : Fin (h + 1) → F256) : Prop :=
  p 0 ^ 16 + p 0 ≠ 0 ∧
    ∀ i : Fin h, p i.succ ^ 16 + p i.succ = p i.castSucc ^ 16 / (p i.castSucc ^ 15 + 1)

/-- The set of good points, as a type. -/
abbrev Pt (h : ℕ) : Type := {p : Fin (h + 1) → F256 // IsGoodPt h p}

instance (h : ℕ) : Fintype (Pt h) := by classical exact Subtype.fintype _

/-- Coordinate `i` of a point (`0` beyond the height). -/
def ptc {h : ℕ} (p : Fin (h + 1) → F256) (i : ℕ) : F256 :=
  if hi : i < h + 1 then p ⟨i, hi⟩ else 0

/-- `φ(y) = y¹⁶ (y¹⁵ + 1)⁻¹` on power series. -/
def phiS (y : PowerSeries F256) : PowerSeries F256 := y ^ 16 * (y ^ 15 + 1)⁻¹

/-- Fixed-point iteration `y ↦ A + y¹⁶` started at the constant `c`. -/
def asIter (A : PowerSeries F256) (c : F256) : ℕ → PowerSeries F256
  | 0 => PowerSeries.C c
  | n + 1 => A + asIter A c n ^ 16

/-- The power-series root of `y¹⁶ + y = A` with constant term `c` (coefficient `n` is read
off after `n + 1` iterations, where it has stabilized). -/
def asRoot (A : PowerSeries F256) (c : F256) : PowerSeries F256 :=
  PowerSeries.mk fun n => PowerSeries.coeff n (asIter A c (n + 1))

/-- Taylor expansions of the tower coordinates at the point `p` in the local parameter
`s = x₀ - p₀`: `x₀ = p₀ + s` and `x_{i+1}` is the root of `y¹⁶ + y = φ(x_i)` through `p_{i+1}`. -/
def ser {h : ℕ} (p : Fin (h + 1) → F256) : ℕ → PowerSeries F256
  | 0 => PowerSeries.C (ptc p 0) + PowerSeries.X
  | i + 1 => asRoot (phiS (ser p i)) (ptc p (i + 1))

/-- Number of Cartier extractions and `Q* = 16^κ`. -/
def kap (h : ℕ) : ℕ := h / 4 + 3
def Qst (h : ℕ) : ℕ := 16 ^ kap h

/-- Row indices: `(i, a, j)` with `i < 120`, `a ∈ {0,…,15}^h`, `j < Q*`. -/
abbrev RowIdx (h : ℕ) : Type := Fin 120 × (Fin h → Fin 16) × Fin (Qst h)

/-- Taylor series of the standard monomial `m_a = ∏ x_r^{a_r}` at `p`. -/
def monoS {h : ℕ} (p : Fin (h + 1) → F256) (a : Fin h → Fin 16) : PowerSeries F256 :=
  ∏ r : Fin h, ser p ((r : ℕ) + 1) ^ (a r : ℕ)

/-- The generator `x₀^i · C(x₀^j m_a)` evaluated at the good point `P`, where `C` is the
`κ`-fold `x₀`-adic Cartier coefficient map: its value at `P` is the `Q*`-th root of
`∑_{l < Q*} p₀^l · [s^l](x₀^j m_a)`, and the `Q*`-th root in `F₂₅₆` is `y ↦ y^(16^(κ mod 2))`. -/
def agRow (h : ℕ) (ρ : RowIdx h) (P : Pt h) : F256 :=
  P.1 0 ^ (ρ.1 : ℕ) *
    (∑ l ∈ Finset.range (Qst h),
        P.1 0 ^ l * PowerSeries.coeff l (ser P.1 0 ^ (ρ.2.2 : ℕ) * monoS P.1 ρ.2.1)) ^
      (16 ^ (kap h % 2))

/-- The explicit AG code of height `h`: the `F₂₅₆`-span of the rows. -/
def agCode (h : ℕ) : Submodule F256 (Pt h → F256) :=
  Submodule.span F256 (Set.range (agRow h))

/-- Height used for designed distance `Δ`. -/
def levelOf (Δ : ℕ) : ℕ := Nat.log 16 Δ + 1

end

end MetricSelfDualCompletion.Completion.Host.AG


