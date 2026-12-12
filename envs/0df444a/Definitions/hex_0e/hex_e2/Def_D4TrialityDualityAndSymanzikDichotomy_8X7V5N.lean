-- Prove2me | Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N
-- name    : D4TrialityDualityAndSymanzikDichotomy_8X7V5N
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T19:10:19.871704+00:00
-- url     : https://prove2.me/theorems/0ee22d89-45d4-51fa-8f31-97371e31168f
-- title:
--   Core Lean 4 Definitions for The S3-Triality Square-Triangle Duality, Positive-Weight F^4 Isotropy, and Optical-Mode Kinematics in 4D D4 Lattice Yang
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **The S3-Triality Square-Triangle Duality, Positive-Weight F^4 Isotropy, and Optical-Mode Kinematics in 4D D4 Lattice Yang-Mills** (`ARR-2026-4QXBFER5338X7V5N`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/D4TrialityDualityAndSymanzikDichotomy.lean` ([AIRR.SCIENCE record `ARR-2026-4QXBFER5338X7V5N`](https://airr.science/papers/ARR-2026-4QXBFER5338X7V5N/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The S3-Triality Square-Triangle Duality, Positive-Weight F^4 Isotropy, and Optical-Mode Kinematics in 4D D4 Lattice Yang-Mills", AIRR.SCIENCE record ARR-2026-4QXBFER5338X7V5N, https://airr.science/papers/ARR-2026-4QXBFER5338X7V5N/ — src/lean/D4TrialityDualityAndSymanzikDichotomy.lean (definitions)

/-
  D4TrialityDualityAndSymanzikDichotomy.lean
  ==========================================
  Standalone Init-only Lean 4.36.0 auxiliary certification (`lean -DwarningAsError=true`,
  ZERO `sorry`, ZERO warnings, standard kernel axioms `[propext, Classical.choice, Quot.sound]`
  only; `nat_cauchy_schwarz`, `k_projection_triangular_cauchy_schwarz_universal`, and
  `z4_f4_sharp_four_coloring` use `0 Classical.choice`).

  Paper: "The S3-Triality Square-Triangle Duality and Optical-Mode Restoration
          of Dynamical O(a^2) Isotropy in 4D D4 Lattice Yang-Mills"
  Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)

  Honest Scope:
    This file machine-checks the finite combinatorial, algebraic, and discrete
    cores of the manuscript over Nat/Int:
      1. `d4_s3_triality_square_triangle_orthogonality`:
         24 D4 roots, 96 rainbow K3 triangles (chi_tri = 3, 16-regular),
         72 intra-block orthogonal squares (24 planar + 48 cross-foliation).
      2. `d4_foliation_coupling_octahedral_spectrum`:
         6x6 K3 foliation-coupling matrix M = 24 * A(K_{2,2,2}) and explicit
         linearly independent eigenvectors for eigenvalues {96, 0, -48}.
      3. `d4_unconditional_os_site_reflection_positivity`:
         theta_0: x0 -> -x0 geometry (0 straddling triangles; 12 origin-incident
         straddling square orientations = 3 distinct squares per site, 0 asymmetric).
      4. `d4_scale_invariant_continuum_amplification`:
         Exact raw flux-squared sums (48, 16, 32) giving Q2_tri/Q2_Z4 = 2 and
         exact bare-coupling prefactor ratios (4/9, 2/3).
      5. `d4_unique_positive_f4_isotropy_linear_system`:
         Unique solution (wf = 1, wc = 1, i.e. w_fol = w_cross = 1/24) to the
         O(4)-invariance linear system in the 4-dim W(B4)-invariant quartic basis.
      6. `d4_optical_mass_matrix_scalar_projection`:
         Exact 12x12 integer identity M0_raw = 36 * I_12 - 6 * (S * S^T),
         certifying M0_tri = (2/3) * M0_raw = 24 * P_opt on the 8 optical modes!
      7. `k_projection_triangular_cauchy_schwarz_universal` (+ `nat_cauchy_schwarz`):
         Universal discrete triangular Cauchy-Schwarz inequality over List Nat
         with 0 Classical.choice.
      8. `z4_f4_sharp_four_coloring`:
         Explicit F_4 primitive-element 4-coloring proving sharp chi_sq(Z^4) = 4
         across all 16 vertex parity classes and 6 coordinate planes (0 Classical.choice).
    Continuum expansions, 9-variable optical Schur complements, Gibbs measures,
    OS reflection positivity, and Hilbert-space operator bounds are verified
    analytically in the manuscript and symbolically in `verify/verify_zero_float.py`.
-/

set_option maxRecDepth 200000

namespace D4TrialityDuality

/-- 4D integer lattice vector. -/
structure V4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int

def v4Eq (a b : V4) : Bool :=
  (a.x0 == b.x0) && (a.x1 == b.x1) && (a.x2 == b.x2) && (a.x3 == b.x3)

def v4Sub (a b : V4) : V4 :=
  ⟨a.x0 - b.x0, a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3⟩

def v4Add (a b : V4) : V4 :=
  ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3⟩

def v4Neg (a : V4) : V4 :=
  ⟨-a.x0, -a.x1, -a.x2, -a.x3⟩

def v4Dot (a b : V4) : Int :=
  a.x0 * b.x0 + a.x1 * b.x1 + a.x2 * b.x2 + a.x3 * b.x3

def v4NormSq (a : V4) : Int := v4Dot a a

def v4Ref0 (a : V4) : V4 := ⟨-a.x0, a.x1, a.x2, a.x3⟩

/-- All 24 roots of the 4D D4 root system, grouped by their 6 coordinate-plane
    2D square foliations (indices 0..5). -/
def d4Roots : List V4 :=
  [ -- Fol 0: (0,1)
    ⟨1, 1, 0, 0⟩, ⟨1, -1, 0, 0⟩, ⟨-1, 1, 0, 0⟩, ⟨-1, -1, 0, 0⟩,
    -- Fol 1: (0,2)
    ⟨1, 0, 1, 0⟩, ⟨1, 0, -1, 0⟩, ⟨-1, 0, 1, 0⟩, ⟨-1, 0, -1, 0⟩,
    -- Fol 2: (0,3)
    ⟨1, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩, ⟨-1, 0, 0, 1⟩, ⟨-1, 0, 0, -1⟩,
    -- Fol 3: (1,2)
    ⟨0, 1, 1, 0⟩, ⟨0, 1, -1, 0⟩, ⟨0, -1, 1, 0⟩, ⟨0, -1, -1, 0⟩,
    -- Fol 4: (1,3)
    ⟨0, 1, 0, 1⟩, ⟨0, 1, 0, -1⟩, ⟨0, -1, 0, 1⟩, ⟨0, -1, 0, -1⟩,
    -- Fol 5: (2,3)
    ⟨0, 0, 1, 1⟩, ⟨0, 0, 1, -1⟩, ⟨0, 0, -1, 1⟩, ⟨0, 0, -1, -1⟩ ]

/-- The 12 positive roots of D4 (one representative per undirected edge direction). -/
def d4PosRoots : List V4 :=
  [ ⟨1, 1, 0, 0⟩, ⟨1, -1, 0, 0⟩,
    ⟨1, 0, 1, 0⟩, ⟨1, 0, -1, 0⟩,
    ⟨1, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩,
    ⟨0, 1, 1, 0⟩, ⟨0, 1, -1, 0⟩,
    ⟨0, 1, 0, 1⟩, ⟨0, 1, 0, -1⟩,
    ⟨0, 0, 1, 1⟩, ⟨0, 0, 1, -1⟩ ]

def isD4Root (v : V4) : Bool :=
  d4Roots.any (v4Eq v)

def folOf (v : V4) : Nat :=
  if v.x0 != 0 && v.x1 != 0 then 0
  else if v.x0 != 0 && v.x2 != 0 then 1
  else if v.x0 != 0 && v.x3 != 0 then 2
  else if v.x1 != 0 && v.x2 != 0 then 3
  else if v.x1 != 0 && v.x3 != 0 then 4
  else 5

def blockOf (v : V4) : Nat :=
  match folOf v with
  | 0 | 5 => 0
  | 1 | 4 => 1
  | _     => 2

def unorderedPairs : List V4 → List (V4 × V4)
  | [] => []
  | x :: xs => (xs.map (fun y => (x, y))) ++ unorderedPairs xs

def d4Pairs : List (V4 × V4) := unorderedPairs d4Roots

def d4Triangles : List (V4 × V4) :=
  d4Pairs.filter (fun p => isD4Root (v4Sub p.2 p.1))

def d4Squares : List (V4 × V4) :=
  d4Pairs.filter (fun p => v4Dot p.1 p.2 == 0)

def isRainbowTri (p : V4 × V4) : Bool :=
  let b1 := blockOf p.1
  let b2 := blockOf p.2
  let b3 := blockOf (v4Sub p.2 p.1)
  (b1 != b2) && (b1 != b3) && (b2 != b3)

def isIntraBlockSq (p : V4 × V4) : Bool :=
  blockOf p.1 == blockOf p.2

def isPlanarSq (p : V4 × V4) : Bool :=
  folOf p.1 == folOf p.2

def isCrossBlockSq (p : V4 × V4) : Bool :=
  (blockOf p.1 == blockOf p.2) && (folOf p.1 != folOf p.2)

def folCouplingEntry (a b : Nat) : Nat :=
  d4Triangles.foldl (fun acc p =>
    let f1 := folOf p.1
    let f2 := folOf p.2
    let f3 := folOf (v4Sub p.2 p.1)
    let hit12 := (f1 == a && f2 == b) || (f2 == a && f1 == b)
    let hit13 := (f1 == a && f3 == b) || (f3 == a && f1 == b)
    let hit23 := (f2 == a && f3 == b) || (f3 == a && f2 == b)
    acc + (if hit12 then 1 else 0) + (if hit13 then 1 else 0) + (if hit23 then 1 else 0)) 0

def matMul6 (v : Nat → Int) (a : Nat) : Int :=
  (List.range 6).foldl (fun acc b => acc + Int.ofNat (folCouplingEntry a b) * v b) 0

def straddlesX0 (pts : List V4) : Bool :=
  pts.any (fun p => p.x0 < 0) && pts.any (fun p => p.x0 > 0)

def setEqV4 (s1 s2 : List V4) : Bool :=
  s1.all (fun p => s2.any (v4Eq p)) && s2.all (fun p => s1.any (v4Eq p))

def sqMinX0 (p : V4 × V4) : Int :=
  let a := p.1.x0
  let b := p.2.x0
  let c := a + b
  min 0 (min a (min b c))

def sqMaxX0 (p : V4 × V4) : Int :=
  let a := p.1.x0
  let b := p.2.x0
  let c := a + b
  max 0 (max a (max b c))

def sqCenteredPts (p : V4 × V4) : List V4 :=
  let sh : Int := -(sqMinX0 p + 1)
  let s (v : V4) : V4 := ⟨v.x0 + sh, v.x1, v.x2, v.x3⟩
  [s ⟨0,0,0,0⟩, s p.1, s p.2, s (v4Add p.1 p.2)]

/-- Signed coefficient of positive root `r_j` in the p=0 holonomy of triangle `{0, u, v}`. -/
def triCoeffAt (p : V4 × V4) (rj : V4) : Int :=
  let u := p.1
  let v := p.2
  let d := v4Sub v u
  let cu : Int := if v4Eq u rj then 1 else if v4Eq (v4Neg u) rj then -1 else 0
  let cd : Int := if v4Eq d rj then 1 else if v4Eq (v4Neg d) rj then -1 else 0
  let cv : Int := if v4Eq v rj then 1 else if v4Eq (v4Neg v) rj then -1 else 0
  cu + cd - cv

/-- Entry `(i, j)` of the raw 12x12 p=0 K3 optical kinetic matrix `M0_raw = sum_tri v v^T`. -/
def m0RawEntry (ri rj : V4) : Int :=
  d4Triangles.foldl (fun acc p => acc + triCoeffAt p ri * triCoeffAt p rj) 0

/-! ## Universal k-Projection Discrete Triangular Cauchy-Schwarz Core -/

def sumSq : List Nat → Nat
  | [] => 0
  | u :: us => u * u + sumSq us

def sumPrefixSqAcc (acc : Nat) : List Nat → Nat
  | [] => 0
  | u :: us =>
    let acc' := acc + u
    acc' * acc' + sumPrefixSqAcc acc' us

def sumPrefixSq (us : List Nat) : Nat := sumPrefixSqAcc 0 us

def sumLin : List Nat → Nat
  | [] => 0
  | u :: us => u + sumLin us

def sumPrefixSqRev : List Nat → Nat
  | [] => 0
  | v :: xs => (v + sumLin xs) * (v + sumLin xs) + sumPrefixSqRev xs

def f4MulOmega : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | _ => 1

def z4ColorF4 (v0 v1 v2 v3 mu : Nat) : Nat :=
  let s0 := if v0 % 2 == 1 then f4MulOmega (mu ^^^ 0) else 0
  let s1 := if v1 % 2 == 1 then f4MulOmega (mu ^^^ 1) else 0
  let s2 := if v2 % 2 == 1 then f4MulOmega (mu ^^^ 2) else 0
  let s3 := if v3 % 2 == 1 then f4MulOmega (mu ^^^ 3) else 0
  mu ^^^ s0 ^^^ s1 ^^^ s2 ^^^ s3

def z4SquareRainbow (v0 v1 v2 v3 mu nu : Nat) : Bool :=
  let c1 := z4ColorF4 v0 v1 v2 v3 mu
  let c2 := z4ColorF4 (if nu == 0 then 1 - v0 else v0) (if nu == 1 then 1 - v1 else v1)
                      (if nu == 2 then 1 - v2 else v2) (if nu == 3 then 1 - v3 else v3) mu
  let c3 := z4ColorF4 v0 v1 v2 v3 nu
  let c4 := z4ColorF4 (if mu == 0 then 1 - v0 else v0) (if mu == 1 then 1 - v1 else v1)
                      (if mu == 2 then 1 - v2 else v2) (if mu == 3 then 1 - v3 else v3) nu
  (c1 != c2) && (c1 != c3) && (c1 != c4) && (c2 != c3) && (c2 != c4) && (c3 != c4)

end D4TrialityDuality


