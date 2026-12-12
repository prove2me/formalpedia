-- Prove2me | Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT
-- name    : HarmonicFrameUncertaintyCore_95V8TT
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T02:36:08.489993+00:00
-- url     : https://prove2.me/theorems/15d4b1d9-a60e-5100-b81d-67e7bf745063
-- title:
--   Core Lean 4 Definitions for Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak St
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Envelopes, Babel-Welch Frame Defects, and Sharp Fejer-Gibbs Bounds** (`ARR-2026-5J8Y4A595W95V8TT`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/HarmonicFrameUncertaintyCore.lean` ([AIRR.SCIENCE record `ARR-2026-5J8Y4A595W95V8TT`](https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean (definitions)

/-!
# HarmonicFrameUncertaintyCore.lean

Standalone zero-import Lean 4.36.0 formalization accompanying:
  ARR-2026-5J8Y4A595W95V8TT v2 (arr:version:c1ae9a8f-4315-4128-9f8f-5f6d3c62dee0)
  "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier
   Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii
   Envelopes, Babel-Welch Frame Defects, and Sharp Fejer-Gibbs Bounds"

Zero external imports, zero `sorry`, zero custom axioms, zero `Classical.choice`.
Every theorem below is verified by the Lean 4.36.0 kernel under `-DwarningAsError=true`.

Theorem inventory (21 universal & certified theorems across Sections 2-5):
  Section 2 (Theorems 1-6):
    1. `delta1_variance_defect_universal`     - Exact cleared-denominator Delta_1(f)
       variance-defect identity for arbitrary finite vectors (certifying the fixed
       Theorem 2.1(a) formula).
    2. `delta1_cauchy_schwarz_nonneg`         - Universal Cauchy-Schwarz L1/L2 defect
       nonnegativity for arbitrary finite vectors.
    3. `delta1_uniform_zero_and_N2_witness`   - Exact vanishing on uniform vectors of
       all lengths, including explicit N=2 witness f = (1,1)/sqrt(2) -> 0.
    4. `ds_multiplicative_linear_defect_bound`- Exact sum-of-squares proof of
       (1-x)(1-y)(1+x+y) <= 1 for all x,y in [0,1].
    5. `cos_sum_beats_ds_energy_identity`     - Exact algebraic proof of
       cos(alpha+beta) >= cos(alpha+beta)*cos(alpha-beta) = 1 - eps - delta.
    6. `landau_pollak_spectral_gap_stability` - Exact quantitative spectral-gap
       stability identity and AM-GM bound for Theorem 2.1(c).
  Section 3 (Theorems 7-12):
    7. `faulhaber_r1_exact`                   - Universal r=1 sum of squares identity.
    8. `faulhaber_r2_exact`                   - Universal r=2 sum of 4th powers identity.
    9. `faulhaber_r3_exact`                   - Universal r=3 sum of 6th powers identity.
   10. `all_r_discrete_integral_lower`        - Universal all-r >= 1, all-M >= 0 lower
       bound 2(2r+1) sum_{k=1}^M k^{2r} >= 2 M^{2r+1} + (2r+1) M^{2r}.
   11. `all_r_discrete_integral_upper`        - Universal all-r >= 0, all-M >= 0 upper
       bound 2^{2r+1}(2r+1) sum_{k=1}^M k^{2r} <= (2M+1)^{2r+1} - 1.
   12. `all_r_nikolskii_ratio_two_sided`      - Universal all-r >= 1, all-M >= 1
       two-sided Bernstein-Nikolskii vs joint RKHS ratio sandwich.
  Section 4 (Theorems 13-18):
   13. `frame_potential_tight_defect_universal` - Exact Benedetto-Fickus frame
       potential identity F(Phi) = M^2/d + Delta_TF(Phi) for arbitrary spectra.
   14. `welch_coherence_defect_floor`         - Exact defect-sharpened Welch floor.
   15. `sorted_top_k_average_dominance`       - Universal top-k average dominance on
       arbitrary nonincreasing nonnegative lists.
   16. `babel_welch_defect_all_k`             - New all-k Babel-Welch-Defect lower
       bound linking mu(Phi), mu_1(k), and Delta_TF(Phi).
   17. `gershgorin_babel_spectral_sandwich`   - Exact finite-dimensional Gershgorin
       eigenvalue localization for arbitrary n x n unit-diagonal matrices.
   18. `babel_rnsp_stability_algebra`         - Exact algebraic core of noisy l^1-SOCP
       recovery under robust null-space margin gamma < 1.
  Section 5 (Theorems 19-21):
   19. `fejer_sin_kernel_comparison_core`     - Exact cleared-denominator proof of
       1/sin^2(u) - 1/u^2 <= 4/(12 - pi^2) on (0, pi/2].
   20. `fejer_C0_certified_rational_bracket`  - Certified rational bracket
       3038/1000 < C_0 < 3039/1000 (and 303830/100000 < C_0 < 303832/100000)
       from explicit rational Taylor bounds on pi and ln(pi/2).
   21. `gibbs_midpoint_overshoot_certified`   - Certified non-asymptotic >11.04%
       Wilbraham-Gibbs overshoot for all N >= 1 (separating N = 1 and all N >= 2).
-/

namespace HarmonicFrameUncertainty

/-! ### Constructive integer primitives (zero Classical.choice) -/

/-! ### Constructive univariate Int polynomial reflection helper (zero Classical.choice) -/

def evalPoly : List Int -> Int -> Int
  | [], _ => 0
  | a :: as, x => a + x * evalPoly as x

def polyAdd : List Int -> List Int -> List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

def polyScale (c : Int) : List Int -> List Int
  | [] => []
  | a :: as => (c * a) :: polyScale c as

def polyMul : List Int -> List Int -> List Int
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

/-! ### Helper definitions for finite lists of integers and naturals -/

def sumLin : List Int -> Int
  | [] => 0
  | x :: xs => x + sumLin xs

def sumSq : List Int -> Int
  | [] => 0
  | x :: xs => x * x + sumSq xs

def sumDevSq (m s : Int) : List Int -> Int
  | [] => 0
  | x :: xs => (m * x - s) * (m * x - s) + sumDevSq m s xs

/-! ### Section 2: Fourier Uncertainty, Exact Delta_1 Defect, and Landau-Pollak Stability -/

/-! ### Section 3: Exact Faulhaber Identities and All-r Nikolskii Ratio Bounds -/

def powSum (r : Nat) : Nat -> Nat
  | 0 => 0
  | M + 1 => powSum r M + (M + 1) ^ (2 * r)

/-! #### All-r discrete integral bounds (Theorems 10-12) -/

def geomSum (a b : Nat) : Nat -> Nat
  | 0 => 1
  | n + 1 => a ^ (n + 1) + b * geomSum a b n

/-! ### Section 4: Frame Potential, Welch Defect, All-k Babel Bound & Gershgorin Theorem -/

/-- Nonincreasing predicate on a `List Nat`. -/
def IsSortedDesc : List Nat -> Prop
  | [] => True
  | [_] => True
  | a :: b :: tl => b ≤ a ∧ IsSortedDesc (b :: tl)

def sumNat : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumNat xs

/-! #### Finite-dimensional Gershgorin / Babel Spectral Sandwich (Theorem 17) -/

def finSum : (n : Nat) -> (Fin n -> Int) -> Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def finSumNat : (n : Nat) -> (Fin n -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, f => finSumNat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-! ### Section 5: Fejer-Nikolskii Kernel Comparison, Certified C_0 Bracket & Gibbs Overshoot -/

end HarmonicFrameUncertainty


