-- Prove2me | Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
-- name    : BoundedPrimeGap_definitions_v2
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-08T05:51:16.669707+00:00
-- url     : https://prove2.me/theorems/060bff7c-3880-5a47-a1f5-05c8ecfcf501
-- title:
--   Prime gaps: admissible tuples, DHL, EH and the variational functional (reduced classes)
-- statement:
--   Defines, in namespace `BoundedPrimeGap`: `IsAdmissible` (a strictly increasing $k$-tuple of natural offsets missing a residue class modulo every prime); `diameter` and $H(k)$, the minimal diameter of an admissible $k$-tuple; $\mathrm{DHL}[k,j]$, the assertion that every admissible $k$-tuple has infinitely many translates with at least $j$ primes; the discrepancy $\Delta(x,q,a)$ of the von Mangoldt function on $[x,2x)$, its maximum over the reduced residue classes $(a,q)=1$, and $\mathrm{EH}[\theta]$; the dilated simplex $(1+\varepsilon)\mathcal R_k$, the functionals $I(F)$ and $J_{i,1-\varepsilon}(F)$, and $M_{k,\varepsilon}$ as a supremum of their ratio. Natural offsets lose no generality because an integer tuple can be translated without changing its diameter.
-- source:
--   D.H.J. Polymath 2014, arXiv:1407.4897v4, https://arxiv.org/abs/1407.4897, Section 1, Claim 2.2, Claim 3.1, Sections 3 and Theorem 3.12

import Mathlib

namespace BoundedPrimeGap

/-- An admissible k-tuple: k strictly increasing offsets whose residues never cover
    all residue classes modulo any prime. Natural-number offsets lose no generality:
    an integer tuple can be translated to this form without changing its diameter. -/
def IsAdmissible {k : ℕ} (h : Fin k → ℕ) : Prop :=
  StrictMono h ∧ ∀ p : ℕ, p.Prime → ¬ Function.Surjective (fun i : Fin k => (h i : ZMod p))

/-- The diameter h_{k-1} - h_0 of a tuple of offsets. -/
noncomputable def diameter {k : ℕ} (h : Fin k → ℕ) : ℕ :=
  sSup (Set.range h) - sInf (Set.range h)

/-- H(k): the minimal diameter of an admissible k-tuple. -/
noncomputable def H (k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ h : Fin k → ℕ, IsAdmissible h ∧ diameter h = d}

/-- DHL[k,j]: every admissible k-tuple has infinitely many translates containing
    at least j primes. -/
def DHL (k j : ℕ) : Prop :=
  ∀ h : Fin k → ℕ, IsAdmissible h →
    {n : ℕ | (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card ≥ j}.Infinite

/-- The discrepancy of von Mangoldt's function on [x,2x) in the residue class a mod q. -/
noncomputable def Δ (x q a : ℕ) : ℝ :=
  (∑ n ∈ Finset.Ico x (2*x), if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0)
    - (1 / (Nat.totient q : ℝ)) *
      (∑ n ∈ Finset.Ico x (2*x), if n.Coprime q then ArithmeticFunction.vonMangoldt n else 0)

/-- The largest discrepancy over reduced residue classes a mod q. -/
noncomputable def maxDisc (x q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    (((Finset.range q).filter (fun a => Nat.Coprime a q)).image (fun a => |Δ x q a|)).sup'
      (by
        apply Finset.image_nonempty.mpr
        by_cases hq : q = 1
        · subst q
          simp
        · have hq2 : 2 ≤ q := by omega
          refine ⟨1, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · omega
          · exact Nat.coprime_one_left q
      ) id

/-- EH[θ]: averaged equidistribution of primes in arithmetic progressions up to x^θ. -/
def EH (θ : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ∀ Q : ℕ, (Q : ℝ) ≤ Real.rpow (x : ℝ) θ →
    (∑ q ∈ (Finset.range (Q+1)).filter (fun q => 1 ≤ q), maxDisc x q) ≤
      C * (x : ℝ) / Real.rpow (Real.log (x : ℝ)) A

/-- The dilated simplex c·R_k. -/
def simplex (c : ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ c}

/-- I(F) = ∫ F^2 over R^k. -/
noncomputable def integralI {k : ℕ} (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ t : Fin k → ℝ, (F t) ^ 2

/-- J_{i,1-ε}(F): integrate F in coordinate i, square, integrate over
    the (1-ε)-dilated simplex in the remaining coordinates. -/
noncomputable def integralJ {k : ℕ} (ε : ℝ) (i : Fin k) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ t : Fin k → ℝ,
    if (∀ j : Fin k, j ≠ i → 0 ≤ t j) ∧ (∑ j ∈ Finset.univ.erase i, t j) ≤ 1 - ε then
      (∫ s : ℝ, F (Function.update t i s)) ^ 2 else 0

/-- M_{k,ε}: the supremum of Σ_i J_{i,1-ε}(F) / I(F) over nonzero
    square-integrable F supported on (1+ε)·R_k. -/
noncomputable def M (k : ℕ) (ε : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ F : (Fin k → ℝ) → ℝ,
    (∀ t, t ∉ simplex (1 + ε) k → F t = 0) ∧ integralI F ≠ 0 ∧
    r = (∑ i : Fin k, integralJ ε i F) / integralI F}

end BoundedPrimeGap


