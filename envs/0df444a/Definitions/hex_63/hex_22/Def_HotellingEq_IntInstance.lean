-- Prove2me | Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance
-- name    : HotellingEq_IntInstance
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:34.224877+00:00
-- url     : https://prove2.me/theorems/63228593-8f99-5718-aad3-3d3019809708
-- title:
--   Section 3 instances, bit(i), χᵢ and reflections
-- statement:
--   A Section 3 instance (R ≥ 1 an integer, voter locations Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 voters at each p ∈ Pv) with its voter measure Σ F(p)δ_p and the normalized measure; bit(i) = 2^{−i}ℤ ∩ [0, R]; χᵢ = {x ± k/2^m : x ∈ {0, …, R}, k ∈ {0, …, 2i}} ∩ [0, R] and χ = χ_m; the reflection fr(x, p) = 2p − x, B(x, Pv), B₂(x, Pv), their dummy versions (empty at ±∞); the barrier sets of Lemma 2; moving one candidate. arXiv:2412.12523v2, PDF pp. 8-12.
-- source:
--   arXiv:2412.12523v2, §3 definitions

import Definitions.hex_de.hex_34.Def_HotellingEq_utilTriple

set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory

/-!
# Section 3: integral voters, `bit(i)`, `χᵢ`, reflections (PDF pp. 7-12, 34)
-/

/-- An instance `I = (Pv, m, F, R)` of Section 3 without `m` (PDF p. 8): `R` a positive integer,
voter locations `Pv ⊆ {0, …, R}` (nonempty, `ℤ₊` read as the nonnegative integers, as in
Appendix D.3), and `F(p) ≥ 1` voters at each `p ∈ Pv` (`Pv` is the support). -/
structure IntInstance where
  R : ℕ
  R_pos : 1 ≤ R
  Pv : Finset ℕ
  Pv_le : ∀ p ∈ Pv, p ≤ R
  Pv_nonempty : Pv.Nonempty
  F : ℕ → ℕ
  F_pos : ∀ p ∈ Pv, 1 ≤ F p

namespace IntInstance

/-- The voter measure `∑_{p ∈ Pv} F(p) · δ_p` (utilities are vote counts). -/
def μ (I : IntInstance) : Measure ℝ :=
  ∑ p ∈ I.Pv, ((I.F p : ENNReal)) • Measure.dirac ((p : ℕ) : ℝ)

/-- The voter locations as a set of reals. -/
def PvR (I : IntInstance) : Set ℝ := {x | ∃ p ∈ I.Pv, x = (p : ℝ)}

/-- The candidate space `Pc = [0, R]`. -/
def Pc (I : IntInstance) : Set ℝ := Set.Icc 0 (I.R : ℝ)

/-- The total number of voters `∑_p F(p)`. -/
def total (I : IntInstance) : ℕ := ∑ p ∈ I.Pv, I.F p

/-- Votes rescaled to total mass `1` (footnote 7, PDF p. 29). -/
def μNorm (I : IntInstance) : Measure ℝ := ((I.total : ENNReal)⁻¹) • I.μ

end IntInstance

/-- `bit(i) = {x = a/b ∈ ℚ₊ ∩ [0, R] : b = 2^i}` (PDF p. 8), read as `2^{−i} ℤ ∩ [0, R]` (the
fraction need not be reduced; `0 ∈ bit(i)`). -/
def bit (R : ℕ) (i : ℕ) : Set ℝ :=
  {x | 0 ≤ x ∧ x ≤ (R : ℝ) ∧ ∃ a : ℤ, x = (a : ℝ) / 2 ^ i}

/-- `χᵢ = {x ± k/2^m | x ∈ {0, …, R}, k ∈ {0, …, 2i}} ∩ [0, R]` (PDF p. 12). -/
def chiSet (R m i : ℕ) : Set ℝ :=
  {y | ∃ x : ℕ, x ≤ R ∧ ∃ k : ℕ, k ≤ 2 * i ∧
      (y = (x : ℝ) + (k : ℝ) / 2 ^ m ∨ y = (x : ℝ) - (k : ℝ) / 2 ^ m)} ∩ Set.Icc 0 (R : ℝ)

/-- `χ = χ_m` (PDF p. 8). -/
def chi (R m : ℕ) : Set ℝ := chiSet R m m

/-- The reflection `fr(x, p) = 2p − x` (PDF p. 9). -/
def fr (x p : ℝ) : ℝ := 2 * p - x

/-- `B(x, Pv) = {fr(x, p) | p ∈ Pv}` (PDF p. 10). -/
def reflSet (Pv : Finset ℕ) (x : ℝ) : Set ℝ := {y | ∃ p ∈ Pv, y = fr x (p : ℝ)}

/-- `B₂(x, Pv) = {fr(fr(x, p), q) | p, q ∈ Pv, (x < p ∧ fr(x, p) < q) ∨ (x > p ∧ fr(x, p) > q)}`
(PDF p. 10), as a finite set. -/
def refl2Finset (Pv : Finset ℕ) (x : ℝ) : Finset ℝ :=
  ((Pv ×ˢ Pv).filter (fun pq : ℕ × ℕ =>
      (x < (pq.1 : ℝ) ∧ fr x (pq.1 : ℝ) < (pq.2 : ℝ)) ∨
      ((pq.1 : ℝ) < x ∧ (pq.2 : ℝ) < fr x (pq.1 : ℝ)))).image
    (fun pq : ℕ × ℕ => fr (fr x (pq.1 : ℝ)) (pq.2 : ℝ))

/-- `B₂(x, Pv)` as a set. -/
def refl2Set (Pv : Finset ℕ) (x : ℝ) : Set ℝ := ↑(refl2Finset Pv x)

/-- `B` of a possibly-dummy left candidate (`B(−∞, Pv) = ∅`). -/
def reflBot (Pv : Finset ℕ) (x : WithBot ℝ) : Set ℝ := botElim x ∅ (reflSet Pv)
/-- `B₂` of a possibly-dummy left candidate (`B₂(−∞, Pv) = ∅`). -/
def refl2Bot (Pv : Finset ℕ) (x : WithBot ℝ) : Set ℝ := botElim x ∅ (refl2Set Pv)
/-- `B` of a possibly-dummy right candidate (`B(+∞, Pv) = ∅`). -/
def reflTop (Pv : Finset ℕ) (x : WithTop ℝ) : Set ℝ := topElim x ∅ (reflSet Pv)
/-- `B₂` of a possibly-dummy right candidate (`B₂(+∞, Pv) = ∅`). -/
def refl2Top (Pv : Finset ℕ) (x : WithTop ℝ) : Set ℝ := topElim x ∅ (refl2Set Pv)

/-- The barrier set of Lemma 2 for shifting the candidate at `s` to the right:
`B(s_{i−1}) ∪ B₂(s_{i−1}) ∪ B₂(s_{i−2}) ∪ Pv`. -/
def barrierRight (Pv : Finset ℕ) (S : Finset ℝ) (s : ℝ) : Set ℝ :=
  reflBot Pv (leftNbr S s) ∪ refl2Bot Pv (leftNbr S s) ∪ refl2Bot Pv (leftNbr2 S s) ∪
    {x | ∃ p ∈ Pv, x = (p : ℝ)}

/-- The barrier set of Lemma 2 for shifting the candidate at `s` to the left:
`B(s_{i+1}) ∪ B₂(s_{i+1}) ∪ B₂(s_{i+2}) ∪ Pv`. -/
def barrierLeft (Pv : Finset ℕ) (S : Finset ℝ) (s : ℝ) : Set ℝ :=
  reflTop Pv (rightNbr S s) ∪ refl2Top Pv (rightNbr S s) ∪ refl2Top Pv (rightNbr2 S s) ∪
    {x | ∃ p ∈ Pv, x = (p : ℝ)}

/-- Move the candidate at `s` to `x` (all others fixed). -/
def moveTo (S : Finset ℝ) (s x : ℝ) : Finset ℝ := insert x (S.erase s)

end HotellingEq


