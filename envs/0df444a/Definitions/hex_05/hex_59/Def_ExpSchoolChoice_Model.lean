-- Prove2me | Definitions.hex_05.hex_59.Def_ExpSchoolChoice_Model
-- name    : ExpSchoolChoice_Model
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:18:32.803551+00:00
-- url     : https://prove2.me/theorems/0559c0cf-87de-50e8-985c-a2b0d6c000df
-- title:
--   Ranks, rank efficiency, pairs that block a matching, justified envy, stability, JE triples, rank profiles and RM outcomes
-- statement:
--   A school choice problem $(I,S,q,(\succ_i),(\lhd_s))$ uses the published primitives of `SchoolChoice.TTC`: preferences $P_i$ and priorities as rank bijections (rank $0$ = most preferred / highest priority), matchings $\mu:I\to S$ with $|\mu^{-1}(s)|\le q_s$, and Pareto efficiency (Section 3, p. 9).
--
--   1. **Rank** $\mathrm{rk}_i(s)=P_i(s)+1$, so the top choice has rank $1$ (p. 9). **Total rank** $\sum_i \mathrm{rk}_i(\mu(i))$ and **average rank** $\bar r=\frac1{|I|}\sum_i\mathrm{rk}_i(\mu(i))\in\mathbb Q$.
--   2. **Rank efficiency** (p. 9): no matching $\nu$ has $\sum_i\mathrm{rk}_i(\nu(i))<\sum_i\mathrm{rk}_i(\mu(i))$.
--   3. **Blocking pair** (p. 9): $(i,s)$ blocks $\mu$ if $s\succ_i\mu(i)$ and either $s$ has an unfilled seat ($|\mu^{-1}(s)|<q_s$) or some $j$ with $\mu(j)=s$ has $i\lhd_s j$. Student $i$ **experiences justified envy** if some $(i,s)$ blocks $\mu$; `envyStudents` is the set of such students. $\mu$ is **stable** if no pair blocks it.
--   4. **JE triples** (Table 20 caption, p. 44): $(i,s,j)$ with $s\succ_i\mu(i)$, $\mu(j)=s$ and $i\lhd_s j$; **JE students** are the first coordinates of JE triples.
--   5. **Rank profile** $\rho(\mu)=(\rho_1,\dots,\rho_{|S|})$ with $\rho_k=\#\{i:\mathrm{rk}_i(\mu(i))=k\}$ (Table 20 caption), as a list.
--   6. **RM outcomes** (p. 12, footnote 6): the set `rmSet` of matchings minimizing total rank over all matchings; RM picks one of them at random, so it is modelled as this set.
--   7. Helpers `prefOfList`/`priorityOfList` turn a list (most preferred / highest priority first) into a preference / priority.
--
--   **Formalization Note** The published ranks are 0-based; every total, profile and average uses the paper's 1-based $\mathrm{rk}$. `IsRankEfficient` and `IsStable` are properties of a map, used together with `IsMatching`, as for the published `IsParetoEfficient`.
-- source:
--   Freer, Klein and Ortega, Experimental School Choice with Parents, arXiv:2603.24615v1, Section 3, p. 9; Section 3.1, p. 12 and footnote 6; Table 20 caption, p. 44

import Mathlib
import Definitions.hex_db.hex_7f.Def_SchoolChoice_TTC_Model

namespace ExpSchoolChoice

/-!
# Ranks, rank efficiency, stability, justified envy and rank profiles

Freer, Klein and Ortega, *Experimental School Choice with Parents*, arXiv:2603.24615v1,
Section 3, p. 9 (PDF 10), and the Table 20 caption, p. 44 (PDF 45).

A school choice problem `(I, S, q, (≻_i), (⊲_s))` is given by the published primitives of
`SchoolChoice.TTC`: a strict complete preference of student `i` is a rank bijection
`P i : S ≃ Fin |S|` (`P i s < P i t` means `s ≻_i t`, rank `0` the favourite), a strict priority
of school `s` is a rank bijection `pri s : I ≃ Fin |I|` (`pri s i < pri s j` means `i ⊲_s j`,
i.e. `i` has higher priority), capacities are `q : S → ℕ`, and a matching is a map `μ : I → S`
with `SchoolChoice.TTC.IsMatching q μ`. Pareto efficiency is the published
`SchoolChoice.TTC.IsParetoEfficient`.

**Formalization Note.**
* The published ranks are 0-based; the paper's rank `rk_i(s)` (p. 9: `rk_i(s) = 1` for the top
  choice) is `rk (P i) s = P i s + 1`. Every total, profile and average below uses `rk`.
* `IsRankEfficient` and `IsStable` are properties of a map `μ : I → S`; "a rank-efficient
  (stable) matching" is `IsMatching q μ` together with the property, as for the published
  `IsParetoEfficient`.
* The rank profile is the list `[ρ_1, …, ρ_|S|]` (Table 20 caption); its `k`-th entry
  (0-based position `k`) counts the students with paper rank `k + 1`.
-/

open SchoolChoice.TTC

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- The paper's 1-based rank `rk_i(s)` (p. 9): `1` for the student's top choice. -/
def rk (p : Pref S) (s : S) : ℕ := (p s : ℕ) + 1

/-- Total rank `Σ_{i ∈ I} rk_i(μ(i))` of an assignment `μ` (p. 9). -/
def totalRank (P : I → Pref S) (μ : I → S) : ℕ := ∑ i, rk (P i) (μ i)

/-- Average assigned rank `r̄ = (1/|I|) Σ_i rk_i(μ(i))` (Section 4.1, Table 20), in `ℚ`. -/
def averageRank (P : I → Pref S) (μ : I → S) : ℚ := (totalRank P μ : ℚ) / (Fintype.card I : ℚ)

/-- Rank efficiency (p. 9): there is no matching `ν` with strictly smaller total rank. -/
def IsRankEfficient (q : S → ℕ) (P : I → Pref S) (μ : I → S) : Prop :=
  ¬ ∃ ν : I → S, IsMatching q ν ∧ totalRank P ν < totalRank P μ

/-- `(i, s)` blocks `μ` (p. 9): `s ≻_i μ(i)`, and either `s` has an unfilled seat under `μ` or
some student `j` with `μ(j) = s` has lower priority at `s` than `i` (`i ⊲_s j`). -/
def Blocks (q : S → ℕ) (P : I → Pref S) (pri : S → Priority I) (μ : I → S) (i : I) (s : S) :
    Prop :=
  P i s < P i (μ i) ∧
    ((Finset.univ.filter (fun j => μ j = s)).card < q s ∨ ∃ j, μ j = s ∧ pri s i < pri s j)

/-- Student `i` experiences justified envy at `μ` (p. 9): some pair `(i, s)` blocks `μ`. -/
def HasJustifiedEnvy (q : S → ℕ) (P : I → Pref S) (pri : S → Priority I) (μ : I → S) (i : I) :
    Prop :=
  ∃ s, Blocks q P pri μ i s

open Classical in
/-- The set of students who experience justified envy at `μ` (p. 9; Section 4.1 counts them). -/
noncomputable def envyStudents (q : S → ℕ) (P : I → Pref S) (pri : S → Priority I) (μ : I → S) :
    Finset I :=
  Finset.univ.filter (fun i => HasJustifiedEnvy q P pri μ i)

/-- Stability (p. 9): no student–school pair blocks `μ`. -/
def IsStable (q : S → ℕ) (P : I → Pref S) (pri : S → Priority I) (μ : I → S) : Prop :=
  ∀ i s, ¬ Blocks q P pri μ i s

/-- The justified-envy triples of `μ` (Table 20 caption, p. 44): `(i, s, j)` with `s ≻_i μ(i)`,
`j ∈ μ(s)` (i.e. `μ(j) = s`) and `i ⊲_s j`. -/
def jeTriples (P : I → Pref S) (pri : S → Priority I) (μ : I → S) : Finset (I × S × I) :=
  Finset.univ.filter (fun t => P t.1 t.2.1 < P t.1 (μ t.1) ∧ μ t.2.2 = t.2.1 ∧
    pri t.2.1 t.1 < pri t.2.1 t.2.2)

/-- The JE students of Table 20: the students appearing as first coordinate of a JE triple. -/
def jeStudents (P : I → Pref S) (pri : S → Priority I) (μ : I → S) : Finset I :=
  (jeTriples P pri μ).image Prod.fst

/-- The rank profile `ρ(μ) = (ρ_1, …, ρ_|S|)` (Table 20 caption): the list whose entry at
0-based position `k` is the number of students assigned their `(k+1)`-th ranked school. -/
def rankProfile (P : I → Pref S) (μ : I → S) : List ℕ :=
  (List.range (Fintype.card S)).map
    (fun k => (Finset.univ.filter (fun i => rk (P i) (μ i) = k + 1)).card)

/-- The set of rank-minimizing matchings, i.e. the possible outcomes of the Rank-Minimizing
mechanism RM (p. 12 and footnote 6): matchings `μ` that minimize `Σ_i rk_i(μ(i))` over all
matchings. RM selects one of them at random, so it is modelled as this set. -/
def rmSet (q : S → ℕ) (P : I → Pref S) : Set (I → S) :=
  {μ | IsMatching q μ ∧ IsRankEfficient q P μ}

/-- The position equivalence of a list `f : Fin m → Fin m` without repetition: it sends an
entry `x` to the position `k` with `f k = x` (computable inverse of a bijection). -/
def finListEquiv {m : ℕ} (f : Fin m → Fin m) (hf : Function.Bijective f) : Fin m ≃ Fin m where
  toFun := Fintype.bijInv hf
  invFun := f
  left_inv := Fintype.rightInverse_bijInv hf
  right_inv := Fintype.leftInverse_bijInv hf

/-- A strict preference given as the list of schools from most to least preferred:
`prefOfList f hf` ranks `f 0` first, `f 1` second, and so on. -/
def prefOfList {m : ℕ} (f : Fin m → Fin m) (hf : Function.Bijective f) : Pref (Fin m) :=
  (finListEquiv f hf).trans (finCongr (Fintype.card_fin m).symm)

/-- A strict priority given as the list of students from highest to lowest priority. -/
def priorityOfList {n : ℕ} (f : Fin n → Fin n) (hf : Function.Bijective f) : Priority (Fin n) :=
  (finListEquiv f hf).trans (finCongr (Fintype.card_fin n).symm)

end ExpSchoolChoice


