-- Prove2me | Definitions.hex_13.hex_b8.Def_SampMinEnt_Samp
-- name    : SampMinEnt_Samp
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:08:08.943709+00:00
-- url     : https://prove2.me/theorems/13b8b69a-4759-5508-b44f-ddd9fba22820
-- title:
--   The protocols Samp (Figure 10) and ReSamp (Figure 11), uniform subset seeds, and the seeded cq output state
-- statement:
--   Bit strings are `Bool`-valued.
--
--   - **Samp**$(Z,r,S)$ (Figure 10) for an $L$-bit string with $L=q^4$, $r\mid q^3$: partition $Z$ into $n=rL^{1/4}=rq$ blocks of $t=L^{3/4}/r=q^3/r$ bits, pick an $r$-subset $S\subseteq[n]$, output $X_S$, the concatenation of the chosen blocks in increasing order ($rt=L^{3/4}$ bits, indexed by `Fin r × Fin t`). The seed is identified with the subset ("we slightly abuse notation by identifying the random bits with the subset"), uniform over the $\binom nr$ subsets of size $r$.
--   - **ReSamp**$(Z,f,r,S)$ (Figure 11): $Z^{(0)}=Z$, $Z^{(i)}=\mathrm{Samp}(Z^{(i-1)},r,S^{(i)})$ with independent uniform seeds, output $Z^{(f)}$. For $L=Q^{4^f}$ the lengths are $L^{(i)}=Q^{4^{f-i}3^i}=L^{(3/4)^i}$ and round $i$ has $n^{(i)}=rL^{(i-1)1/4}$ blocks of $L^{(i-1)3/4}/r$ bits.
--   - For a classical map $g(Z,s)$ and a seed $s\sim P$ independent of $\rho_{ZE}$: $\sum_sP(s)|s\rangle\langle s|\otimes\rho_{g(Z,s)E}$ (`seededOutput`, conditioning system $SE$), and $\rho_{ZSE}=\rho_{ZE}\otimes\sum_sP(s)|s\rangle\langle s|$ (`withSeed`).
--
--   **Formalization Note** *Integrality* (an unstated premise of Figure 10): Samp needs $L^{1/4}\in\mathbb N$ and $r\mid L^{3/4}$; over $f$ rounds this holds exactly when $L=Q^{4^f}$ and $r\mid Q^{3^f}$. The theorems assume it. Intermediate strings are $\mathbb N$-indexed sequences; positions past a string's end read `false` and subsets of the wrong size give the all-`false` string; neither occurs under the integrality premise for seeds of size $r$, and wrong-size seeds have probability $0$.
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Figure 10, p. 42; Figure 11, p. 43

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators

open Matrix

/-!
König, Renner, arXiv:0712.4291v1, Figure 10, p. 42: "Samp(Z, r, S): Input: L-bit string Z,
parameter r and ⌈log binom(rL^{1/4}, r)⌉ independent random bits S. Output: L^{3/4}-bit substring of
Z. Procedure: Partition Z into n = L/t blocks Z = (X_1, …, X_n) of t = L^{3/4}/r bits each. Use
random bits to pick a subset S ⊂ [n] of size |S| = r at random. Output X_S, i.e., the
concatenation of the corresponding blocks. … We slightly abuse notation by identifying the random
bits with the subset we choose at random." Figure 11, p. 43: "ReSample(Z, f, r, S): … Let
Z^{(0)} = Z. Iterate the following, for i = 1, …, f: Use independent random bits S^{(i)} from S to
generate Z^{(i)} = Samp(Z^{(i−1)}, r, S^{(i)}). Output Z^{(f)}."

Bit strings are `Bool`-valued. `Samp` is written for a string of length `L = q⁴` (so
`L^{1/4} = q`, `n = r q` blocks of `t = q³/r` bits, output length `r t = q³ = L^{3/4}`); the seed is
the subset itself, uniform over the `r`-subsets of `[n]`.
-/

namespace SampMinEnt

/-- Position in `Z` of output bit `(b, u)` of `Samp`: bit `u` of the block `s_b`, where
`s_0 < s_1 < … < s_{r−1}` are the elements of `s`. -/
def sampPos (n r t : ℕ) (s : Finset (Fin n)) (h : s.card = r) (b : Fin r) (u : Fin t) : ℕ :=
  ((s.orderIsoOfFin h b : Fin n) : ℕ) * t + u

/-- `Samp`: the concatenation `X_S` of the blocks of `t` bits of `z` indexed by `s` (in increasing
order), as a string indexed by `Fin r × Fin t` (`r t` bits). Positions past the end of `z` (which
do not occur when `n t = L`) read `false`; subsets of the wrong size give the zero string. -/
def samp {L : ℕ} (n r t : ℕ) (z : Fin L → Bool) (s : Finset (Fin n)) : Fin r × Fin t → Bool :=
  fun p => if h : s.card = r then
      (if hp : sampPos n r t s h p.1 p.2 < L then z ⟨sampPos n r t s h p.1 p.2, hp⟩ else false)
    else false

/-- The uniform distribution over the `r`-subsets of `[n]` (the `binom([n], r)`-subset sampler). -/
noncomputable def uniformSubsets (n r : ℕ) (s : Finset (Fin n)) : ℝ :=
  if s.card = r then ((Nat.choose n r : ℕ) : ℝ)⁻¹ else 0

/-- `L^{(i)}`, the length after `i` rounds of `ReSamp` on `L = Q^{4^f}` bits: `Q^{4^{f−i} 3^i}`
(`= L^{(3/4)^i}`). -/
def resLen (Q f i : ℕ) : ℕ := Q ^ (4 ^ (f - i) * 3 ^ i)

/-- `L^{(i)1/4}`, the number of blocks per sampled block in round `i + 1`:
`Q^{4^{f−i−1} 3^i}`. -/
def resQ (Q f i : ℕ) : ℕ := Q ^ (4 ^ (f - i - 1) * 3 ^ i)

/-- The number `n^{(i+1)} = r L^{(i)1/4}` of blocks in round `i + 1`. -/
def resBlocks (Q f r i : ℕ) : ℕ := r * resQ Q f i

/-- The block length `t^{(i+1)} = L^{(i)3/4}/r` in round `i + 1`. -/
def resBlockLen (Q f r i : ℕ) : ℕ := resQ Q f i ^ 3 / r

/-- The seed of `ReSamp`: one subset `S^{(i+1)} ⊆ [n^{(i+1)}]` for each round. -/
abbrev ResSeed (Q f r : ℕ) : Type := (i : Fin f) → Finset (Fin (resBlocks Q f r i))

/-- Independent uniform `r`-subsets for the `f` rounds. -/
noncomputable def resSeedDist (Q f r : ℕ) (S : ResSeed Q f r) : ℝ :=
  ∏ i : Fin f, uniformSubsets (resBlocks Q f r (i : ℕ)) r (S i)

/-- Strings read as `ℕ`-indexed bit sequences (bits past the length read `false`). -/
def toSeq {L : ℕ} (z : Fin L → Bool) : ℕ → Bool := fun k => if h : k < L then z ⟨k, h⟩ else false

/-- One round of `Samp` on an `ℕ`-indexed string of length `L = n t`, writing the output
`Fin r × Fin t` as positions `b t + u`. -/
def sampSeq (n r t : ℕ) (z : ℕ → Bool) (s : Finset (Fin n)) : ℕ → Bool :=
  fun k => if h : s.card = r ∧ 0 < t ∧ k < r * t then
      z (sampPos n r t s h.1 ⟨k / t, (Nat.div_lt_iff_lt_mul h.2.1).2 h.2.2⟩
        ⟨k % t, Nat.mod_lt k h.2.1⟩)
    else false

/-- The intermediate strings `Z^{(i)}` of `ReSamp` (as `ℕ`-indexed sequences). -/
def resIter {L : ℕ} (Q f r : ℕ) (z : Fin L → Bool) (S : ResSeed Q f r) : ℕ → ℕ → Bool
  | 0 => toSeq z
  | i + 1 => if h : i < f then
      sampSeq (resBlocks Q f r i) r (resBlockLen Q f r i) (resIter Q f r z S i) (S ⟨i, h⟩)
    else resIter Q f r z S i

/-- `ReSamp(Z, f, r, S) = Z^{(f)}`, the output string of `L^{(f)} = Q^{3^f}` bits. -/
def reSamp {L : ℕ} (Q f r : ℕ) (z : Fin L → Bool) (S : ResSeed Q f r) :
    Fin (Q ^ (3 ^ f)) → Bool :=
  fun k => resIter Q f r z S f k

/-- The cq state `Σ_s P(s) |s⟩⟨s| ⊗ ρ_{g(Z, s) E}` of the output of a classical map `g` applied to
the classical register `Z` of `ρ_{ZE}` and an independent seed `s ∼ P`, with conditioning system
`S E` (the seed is kept). -/
noncomputable def seededOutput {Z Z' Sd E : Type} [Fintype Z] [Fintype Sd] [DecidableEq Sd]
    [DecidableEq Z'] (g : Z → Sd → Z') (P : Sd → ℝ) (ρ : Matrix (Z × E) (Z × E) ℂ) :
    Matrix (Z' × (Sd × E)) (Z' × (Sd × E)) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2.1 = q.2.1 then
      (P p.2.1 : ℂ) * ∑ x ∈ Finset.univ.filter (fun x => g x p.2.1 = p.1), ρ (x, p.2.2) (x, q.2.2)
    else 0

/-- The state `ρ_{Z S E} = ρ_{ZE} ⊗ Σ_s P(s)|s⟩⟨s|` of `Z`, an independent seed `S ∼ P` and `E`,
with conditioning system `S E`. -/
noncomputable def withSeed {Z Sd E : Type} [DecidableEq Sd] (P : Sd → ℝ)
    (ρ : Matrix (Z × E) (Z × E) ℂ) : Matrix (Z × (Sd × E)) (Z × (Sd × E)) ℂ :=
  Matrix.of fun p q => if p.2.1 = q.2.1 then (P p.2.1 : ℂ) * ρ (p.1, p.2.2) (q.1, q.2.2) else 0

end SampMinEnt


