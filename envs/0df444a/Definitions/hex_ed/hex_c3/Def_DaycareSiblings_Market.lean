-- Prove2me | Definitions.hex_ed.hex_c3.Def_DaycareSiblings_Market
-- name    : DaycareSiblings_Market
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:39.160481+00:00
-- url     : https://prove2.me/theorems/edc30006-8262-53c4-b053-5b7e3a49360b
-- title:
--   Daycare market, matchings, cutoffs, personalized choice sets and stability (Definition 1)
-- statement:
--   A **daycare market** has a finite set of facilities $\mathcal D$ containing parental care $0$ and the licensed daycares $\mathcal D^I$ ($0\notin\mathcal D^I$), and vacancies $Q(d,g)\in\mathbb N_0\cup\{\infty\}$ for each facility $d$ and grade $g\in\{0,\dots,5\}$. These are finite for licensed daycares and $\infty$ for parental care. Each child $c$ has a grade $G(c)$, an effective priority score $e_c\in\mathbb R$, a current assignment $\bar D(c)$ and a family. $\mathcal C$ is the set of applying children, $\bar C(f)$ the children of family $f$ and $C(f)=\bar C(f)\cap\mathcal C$.
--
--   - A **matching** $\mu$ assigns every child a facility. Non-applying children keep $\bar D(c)$. An applying child either gets a licensed daycare or keeps $\bar D(c)$. It is **feasible** if $|\mu^{-1}(d,g)\cap\mathcal C|\le Q(d,g)$ for every $(d,g)$.
--   - The **cutoff** is $P_{d,g}(\mu)=\min\{e_c : \mu(c)=d,\ G(c)=g,\ c\in\mathcal C\}$ if $|\mu^{-1}(d,g)\cap\mathcal C|=Q(d,g)$, and $0$ if the cell is under-subscribed. The minimum of the empty set (a cell with $Q(d,g)=0$) is $+\infty$.
--   - The **personalized choice set** $\mathcal A_f(e_f,\mu)$ is the set of tuples $\delta\in\mathcal D^{|\bar C(f)|}$ with $\delta(c)=\bar D(c)$ for $c\in\bar C(f)\setminus C(f)$ and $e_c\ge P_{\delta(c),G(c)}(\mu)$ for $c\in C(f)$.
--   - **Definition 1.** Given preferences $(\succ_f)$, family $f$ **blocks** $\mu$ with $\delta$ if $\delta\succ_f\mu(f)$ and $\delta\in\mathcal A_f(e_f,\mu)$. A feasible $\mu$ is **stable** if no family blocks it. The preferences **represented by** utilities $u_{f,\delta}$ are $\delta\succ_f\delta'\iff u_{f,\delta}>u_{f,\delta'}$.
--
--   **Formalization Note.** Tuples are maps from the subtype of $f$'s children to facilities. Cutoffs take values in `WithTop ℝ`. "Feasible" is not defined in the paper; the capacity condition above is the reading under which $P_{d,g}$ is defined for every cell.
-- source:
--   Kuno, Moriwaki, Takenami, Daycare Matching with Siblings: Social Implementation and Welfare Evaluation, arXiv:2604.13597v4, Section 5.1, Section 5.2, Definition 1 and Section 5.3, p. 13, 16–18

import Mathlib

/-!
# Daycare market, matchings, cutoffs and stability

Kuno, Moriwaki and Takenami, *Daycare Matching with Siblings: Social Implementation and Welfare
Evaluation*, arXiv:2604.13597v4, Section 5.1 (p. 13), Section 5.2 (pp. 16–17, Definition 1) and
Section 5.3 (p. 18). Printed page = PDF page − 1.

* Facilities `D` form a finite type with a distinguished parental care `0` (`parental`) and the
  licensed daycares `𝒟^I` (`licensed`); the remaining facilities are nonlicensed daycares and
  kindergartens.
* Children `C` form a finite type; each child has a grade `G(c) ∈ {0,…,5}`, an effective priority
  score `e_c ∈ ℝ` and a current assignment `D̄(c) ∈ 𝒟`. The applying children are `𝒞 ⊆ 𝒞̄`.
* Families `F`; `C̄(f)` is the set of all children of `f` (`Kids f`) and `C(f) = C̄(f) ∩ 𝒞` its
  applying children.
* Vacancies `Q(d, g) ∈ ℕ₀ ∪ {∞}` (`ℕ∞`): finite for licensed daycares, `∞` for parental care.
-/

namespace DaycareSiblings

/-- The grades `𝒢 = {0, 1, …, 5}` (p. 13). -/
abbrev Grade := Fin 6

/-- The primitives of a daycare market (Section 5.1, p. 13; Section 5.2, p. 16).

* `parental` is parental care `d = 0`, `licensed` the licensed daycares `𝒟^I`;
* `capacity d g = Q(d, g) ∈ ℕ₀ ∪ {∞}`: a natural number for a licensed daycare; `∞` for parental
  care (which is not capacity constrained), and for nonlicensed daycares and kindergartens either
  `∞` (available) or `0` (an age group they do not serve, footnote 13);
* `grade c = G(c)`, `score c = e_c` (tie-broken effective score), `current c = D̄(c)`;
* `applying` is the set `𝒞` of children for whom an application is submitted;
* `family c` is the family of child `c`, so `C̄(f) = {c | family c = f}`. -/
structure Market (D C F : Type*) where
  parental : D
  licensed : Set D
  parental_not_licensed : parental ∉ licensed
  capacity : D → Grade → ℕ∞
  capacity_licensed : ∀ d ∈ licensed, ∀ g, capacity d g ≠ ⊤
  capacity_parental : ∀ g, capacity parental g = ⊤
  grade : C → Grade
  score : C → ℝ
  current : C → D
  applying : Finset C
  family : C → F

namespace Market

variable {D C F : Type*} [DecidableEq D] [Fintype C] (M : Market D C F)

/-- `C̄(f)`: all children of family `f`, as a type. A tuple of daycares for `f` is a map
`Kids f → D`, i.e. an element of `𝒟^{|C̄(f)|}` indexed by the children themselves. -/
abbrev Kids (f : F) := {c : C // M.family c = f}

/-- A **matching** (p. 16): every non-applying child stays at its current facility
(`μ(c) = D̄(c)` for `c ∈ 𝒞̄ \ 𝒞`), and an applying child either receives a licensed placement or
retains `D̄(c)`. -/
def IsMatching (μ : C → D) : Prop :=
  (∀ c, c ∉ M.applying → μ c = M.current c) ∧
  (∀ c ∈ M.applying, μ c ∈ M.licensed ∨ μ c = M.current c)

/-- `|μ⁻¹(d, g) ∩ 𝒞|`: the number of applying children of grade `g` matched to `d`. -/
def cellCount (μ : C → D) (d : D) (g : Grade) : ℕ :=
  (M.applying.filter (fun c => μ c = d ∧ M.grade c = g)).card

/-- A **feasible** matching: a matching with `|μ⁻¹(d, g) ∩ 𝒞| ≤ Q(d, g)` for every facility `d`
and grade `g` (the paper uses "feasible" in Definition 1 without defining it; this is the
capacity reading under which the cutoff `P_{d,g}(μ)` below is defined for every cell). -/
def IsFeasible (μ : C → D) : Prop :=
  M.IsMatching μ ∧ ∀ d g, (M.cellCount μ d g : ℕ∞) ≤ M.capacity d g

/-- The **cutoff score** `P_{d,g}(μ)` (p. 16):
`min {e_c | μ(c) = d, G(c) = g, c ∈ 𝒞}` if `|μ⁻¹(d, g) ∩ 𝒞| = Q(d, g)`, and `0` if
`|μ⁻¹(d, g) ∩ 𝒞| < Q(d, g)`.

Values are in `WithTop ℝ`: the minimum of the empty set (a cell with `Q(d, g) = 0`, e.g. an age
group a facility does not serve) is `⊤ = +∞`, so no child clears it. A cell with `Q(d, g) = ∞` is
never full and has cutoff `0`. The `else` branch also covers over-full cells, which a feasible
matching does not have. -/
noncomputable def cutoff (μ : C → D) (d : D) (g : Grade) : WithTop ℝ :=
  if (M.cellCount μ d g : ℕ∞) = M.capacity d g then
    (M.applying.filter (fun c => μ c = d ∧ M.grade c = g)).inf (fun c => ((M.score c : ℝ) : WithTop ℝ))
  else 0

/-- The family's tuple `μ(f) = (μ(c))_{c ∈ C̄(f)}`. -/
def familyTuple (μ : C → D) (f : F) : M.Kids f → D := fun c => μ c.1

/-- The **personalized choice set** `𝒜_f(e_f, μ)` (p. 18): the tuples `δ ∈ 𝒟^{|C̄(f)|}` with
`δ(c) = D̄(c)` for every non-applying child `c ∈ C̄(f) \ C(f)` and `e_c ≥ P_{δ(c),G(c)}(μ)` for
every applying child `c ∈ C(f)`. -/
def choiceSet (μ : C → D) (f : F) : Set (M.Kids f → D) :=
  {δ | (∀ c : M.Kids f, c.1 ∉ M.applying → δ c = M.current c.1) ∧
       (∀ c : M.Kids f, c.1 ∈ M.applying →
          M.cutoff μ (δ c) (M.grade c.1) ≤ ((M.score c.1 : ℝ) : WithTop ℝ))}

/-- A **preference profile** `(≻_f)_{f ∈ ℱ}`: `pref f δ δ'` means `δ ≻_f δ'`. -/
abbrev PrefProfile := ∀ f : F, (M.Kids f → D) → (M.Kids f → D) → Prop

/-- **Blocking coalition** (Definition 1, p. 17): family `f` blocks `μ` with the tuple `δ` iff
(i) `δ ≻_f μ(f)`, (ii) `δ(c) = D̄(c)` for all `c ∈ C̄(f) \ C(f)`, and (iii)
`e_c ≥ P_{δ(c),G(c)}(μ)` for all `c ∈ C(f)`; (ii)–(iii) say `δ ∈ 𝒜_f(e_f, μ)`. -/
def Blocks (pref : M.PrefProfile) (μ : C → D) (f : F) (δ : M.Kids f → D) : Prop :=
  pref f δ (M.familyTuple μ f) ∧ δ ∈ M.choiceSet μ f

/-- **Stability** (Definition 1, p. 17): a feasible matching is stable iff it admits no blocking
coalition. -/
def IsStable (pref : M.PrefProfile) (μ : C → D) : Prop :=
  M.IsFeasible μ ∧ ∀ f (δ : M.Kids f → D), ¬ M.Blocks pref μ f δ

/-- The preference profile **represented by utilities** `u_{f,δ}` (Assumption 1, p. 17):
`δ ≻_f δ' ⇔ u_{f,δ} > u_{f,δ'}`. -/
def prefOfUtility (u : ∀ f : F, (M.Kids f → D) → ℝ) : M.PrefProfile :=
  fun f δ δ' => u f δ' < u f δ

end Market

end DaycareSiblings


