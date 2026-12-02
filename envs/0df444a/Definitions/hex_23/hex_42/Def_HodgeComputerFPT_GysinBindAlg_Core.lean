-- Prove2me | Definitions.hex_23.hex_42.Def_HodgeComputerFPT_GysinBindAlg_Core
-- name    : HodgeComputerFPT_GysinBindAlg_Core
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:17:55.978252+00:00
-- url     : https://prove2.me/theorems/23421e48-43f4-5656-adb2-cc07cfd5e574
-- title:
--   # Part 1: Five-Variable Weighted Exterior Algebra Definitions -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindAlg_Core` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindAlg.lean

import Definitions.hex_77.hex_f4.Def_HodgeComputerFPT_GysinAlg_Alt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

set_option autoImplicit false

noncomputable section

namespace FptGysinBindAlg

open HodgeComputer.CechDeRham FptCech

universe u v

/-! ## Part 1: Five-Variable Weighted Exterior Algebra Definitions -/

section WeightedExt5Defs

def eps5 (y : Fin 5 → Fin 5) : ℤ :=
  if h : Function.Bijective y then (Equiv.Perm.sign (Equiv.ofBijective y h) : ℤ) else 0

variable {K : Type u} [Field K]
variable {A : Type v} [CommRing A] [Algebra K A]

def sumPairsVal (c : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) : DeRhamAlg K A :=
  ∑ a : Fin 5, ∑ b : Fin 5,
    if a < b then c a b • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b)) else 0

/-- Ordered 3-form sum `∑_{p < q < r} c(p,q,r) • (ι ω_p * ι ω_q * ι ω_r)` in `DeRhamAlg K A`. -/
def sumTriplesVal (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    DeRhamAlg K A :=
  ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
    if p < q ∧ q < r then
      c p q r • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r))
    else 0

/-- Ordered 4-form sum `∑_{a < b < c < d} C(a,b,c,d) • (ι ω_a * ι ω_b * ι ω_c * ι ω_d)`. -/
def sumQuadsVal (C : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    DeRhamAlg K A :=
  ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
    if a < b ∧ b < c ∧ c < d then
      C a b c d •
        (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) *
          ExteriorAlgebra.ι A (ω c) * ExteriorAlgebra.ι A (ω d))
    else 0

/-- Weighted horizontal 3-form `Φ_r(v, ω) ∈ DeRhamAlg K A` (matches `FptCechOmegaLift.PhiForm`). -/
def phiFormVal (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) : DeRhamAlg K A :=
  sumTriplesVal (fun p q s => ∑ m : Fin 5, v m * (eps5 ![m, r, p, q, s] : A)) ω

/-- Weighted horizontal 2-form `Θ_{ij}(v, ω) ∈ DeRhamAlg K A` (matches `FptCechOmegaLift.ThetaForm`). -/
def thetaFormVal (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5) :
    DeRhamAlg K A :=
  sumPairsVal (fun a b => ∑ m : Fin 5, v m * (eps5 ![m, i, j, a, b] : A)) ω

/-- Euler-contracted 4-form `ι_E(vol₅) = ∑_{a<b<c<d} (∑_m v_m ε(m,a,b,c,d)) ω_a ω_b ω_c ω_d`. -/
def vol4EVal (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) : DeRhamAlg K A :=
  sumQuadsVal (fun a b c d => ∑ m : Fin 5, v m * (eps5 ![m, a, b, c, d] : A)) ω

/-- Coordinate-contracted 4-form `ι_{∂_r}(vol₅) = ∑_{a<b<c<d} ε(r,a,b,c,d) ω_a ω_b ω_c ω_d`. -/
def vol4RVal (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) : DeRhamAlg K A :=
  sumQuadsVal (fun a b c d => (eps5 ![r, a, b, c, d] : A)) ω

end WeightedExt5Defs

/-! ## Part 2: Covariant Contraction & `cGysinA` Definitions -/

section GysinContractionDefs

open scoped Classical

variable {K : Type u} [Field K]
variable {A : Type v} [CommRing A] [Algebra K A]

def covT (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x xt f4t : A) : A :=
  xt - ((m : K) / 4) • (x * u4.unit⁻¹.1 * f4t)

/-- Covariant `z_s`-derivative `∂_s x - (m/4) (x / f4) ∂_s f4`. -/
def covS (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) (xz f4z : Fin 5 → A) (s : Fin 5) : A :=
  xz s - ((m : K) / 4) • (x * u4.unit⁻¹.1 * f4z s)

/-- `dt ∧ dz_s` coefficient of `covDer f4 u4 a x * covDer f4 u4 b y`. -/
def wedgeTS (f4 : A) (u4 : IsUnit f4) (a : ℤ) (x xt : A) (xz : Fin 5 → A)
    (b : ℤ) (y yt : A) (yz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A) (s : Fin 5) : A :=
  covT (K := K) f4 u4 a x xt f4t * covS (K := K) f4 u4 b y yz f4z s -
  covT (K := K) f4 u4 b y yt f4t * covS (K := K) f4 u4 a x xz f4z s

def rawCA013 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (s : Fin 5) : A :=
  u0.unit⁻¹.1 * u1.unit⁻¹.1 *
    wedgeTS (K := K) (f 3) u3 2 (f 0) (ft 0) (fz 0) 3 (f 1) (ft 1) (fz 1) (ft 3) (fz 3) s

def rawCA023 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u0 : IsUnit (f 0)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (s : Fin 5) : A :=
  -(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) *
    wedgeTS (K := K) (f 3) u3 2 (f 0) (ft 0) (fz 0) 3 (f 1) (ft 1) (fz 1) (ft 3) (fz 3) s

def rawCA123 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (s : Fin 5) : A :=
  (f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) *
    wedgeTS (K := K) (f 3) u3 2 (f 0) (ft 0) (fz 0) 3 (f 1) (ft 1) (fz 1) (ft 3) (fz 3) s

def rawCA124 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u4 : IsUnit (f 4)) (s : Fin 5) : A :=
  -rawCA013 (K := K) (swapF f) (swapF ft) (swapF fz) u2 u1 u4 s

def rawCA024 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u0 : IsUnit (f 0)) (u2 : IsUnit (f 2)) (u4 : IsUnit (f 4)) (s : Fin 5) : A :=
  -rawCA023 (K := K) (swapF f) (swapF ft) (swapF fz) u2 u0 u4 s

def rawCA014 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u4 : IsUnit (f 4)) (s : Fin 5) : A :=
  -rawCA123 (K := K) (swapF f) (swapF ft) (swapF fz) u1 u0 u4 s

def rawCA134 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) (s : Fin 5) : A :=
  (-(1 / 2 : K)) • (u1.unit⁻¹.1 * u3.unit⁻¹.1 *
    wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s)

def rawCA034 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u0 : IsUnit (f 0)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) (s : Fin 5) : A :=
  (3 / 4 : K) • (u0.unit⁻¹.1 * u3.unit⁻¹.1 *
      wedgeTS (K := K) (f 4) u4 2 (f 0) (ft 0) (fz 0) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s) +
  (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) *
      wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s -
  (u0.unit⁻¹.1 * u4.unit⁻¹.1) *
      wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 3 (f 5) (ft 5) (fz 5) (ft 4) (fz 4) s

def rawCA234 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) (s : Fin 5) : A :=
  -rawCA034 (K := K) (swapF f) (swapF ft) (swapF fz) u2 u4 u3 s

/-- Ordered `dt ∧ dz_s` contraction of `gysinAOrd`. -/
def cGysinAOrd (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k : Fin 5) (s : Fin 5) : A :=
  match i.1, j.1, k.1 with
  | 0, 1, 3 => if h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 3) then
      rawCA013 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | 0, 2, 3 => if h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3) then
      rawCA023 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | 1, 2, 3 => if h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3) then
      rawCA123 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | 1, 2, 4 => if h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 4) then
      rawCA124 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | 0, 1, 4 => if h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4) then
      rawCA014 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | 0, 2, 4 => if h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 4) then
      rawCA024 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | 1, 3, 4 => if h : IsUnit (f 1) ∧ IsUnit (f 3) ∧ IsUnit (f 4) then
      rawCA134 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | 0, 3, 4 => if h : IsUnit (f 0) ∧ IsUnit (f 3) ∧ IsUnit (f 4) then
      rawCA034 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | 2, 3, 4 => if h : IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4) then
      rawCA234 (K := K) f ft fz h.1 h.2.1 h.2.2 s else 0
  | _, _, _ => 0

/-- Fully alternating `dt ∧ dz_s` contraction of `gysinA`. -/
def cGysinA (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k : Fin 5) (s : Fin 5) : A :=
  if i < j ∧ j < k then cGysinAOrd (K := K) f ft fz i j k s
  else if i < k ∧ k < j then -cGysinAOrd (K := K) f ft fz i k j s
  else if j < i ∧ i < k then -cGysinAOrd (K := K) f ft fz j i k s
  else if j < k ∧ k < i then cGysinAOrd (K := K) f ft fz j k i s
  else if k < i ∧ i < j then cGysinAOrd (K := K) f ft fz k i j s
  else if k < j ∧ j < i then -cGysinAOrd (K := K) f ft fz k j i s
  else 0

end GysinContractionDefs

/-! ## Part 3 & 4: `alt4`, `lambda3`, `mu2`, and Six-Open `bridge6` Definitions -/

section AmbientBridgeDefs

open scoped Classical

def alt4 {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) : M :=
  ∑ σ : Equiv.Perm (Fin 4),
    let t := ![i, j, k, l] ∘ σ
    if t 0 < t 1 ∧ t 1 < t 2 ∧ t 2 < t 3 then
      (Equiv.Perm.sign σ : ℤ) • F (t 0) (t 1) (t 2) (t 3)
    else 0

variable {K : Type u} [Field K]
variable {A : Type v} [CommRing A] [Algebra K A]

def lambda3Ord (f ft : Fin 6 → A) (i j k l : Fin 5) : A :=
  match i.1, j.1, k.1, l.1 with
  | 0, 1, 3, 4 =>
    if h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4) then
      ft 1 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 -
      (3 / 4 : K) • (ft 4 * h.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 ^ 2)
    else 0
  | 1, 2, 3, 4 =>
    if h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3) then
      ft 1 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 -
      (3 / 4 : K) • (ft 3 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 ^ 2)
    else 0
  | 0, 2, 3, 4 =>
    if h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4) then
      (-(ft 1 * f 5)) * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1 -
      (3 / 4 : K) • (ft 4 * h.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1 ^ 2) -
      (3 / 4 : K) • (ft 3 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 ^ 2)
    else 0
  | _, _, _, _ => 0

/-- Fully alternating ambient 3-cocycle `lambda3` on `Fin 5`. -/
def lambda3 (f ft : Fin 6 → A) (i j k l : Fin 5) : A :=
  alt4 (lambda3Ord (K := K) f ft) i j k l

/-- Ordered 2-cochain `μ_{ijk}` on `Fin 5` canceling all `∂_t f₃, ∂_t f₄` terms in `lambda3`. -/
def mu2Ord (f ft : Fin 6 → A) (i j k : Fin 5) : A :=
  match i.1, j.1, k.1 with
  | 0, 3, 4 =>
    if h : IsUnit (f 0) ∧ IsUnit (f 4) then
      -(3 / 4 : K) • (ft 4 * h.1.unit⁻¹.1 * h.2.unit⁻¹.1 ^ 2)
    else 0
  | 2, 3, 4 =>
    if h : IsUnit (f 2) ∧ IsUnit (f 3) then
      (3 / 4 : K) • (ft 3 * h.1.unit⁻¹.1 * h.2.unit⁻¹.1 ^ 2)
    else 0
  | _, _, _ => 0

/-- Fully alternating 2-cochain `mu2` on `Fin 5`. -/
def mu2 (f ft : Fin 6 → A) (i j k : Fin 5) : A :=
  if i < j ∧ j < k then mu2Ord (K := K) f ft i j k
  else if i < k ∧ k < j then -mu2Ord (K := K) f ft i k j
  else if j < i ∧ i < k then -mu2Ord (K := K) f ft j i k
  else if j < k ∧ k < i then mu2Ord (K := K) f ft j k i
  else if k < i ∧ i < j then mu2Ord (K := K) f ft k i j
  else if k < j ∧ j < i then -mu2Ord (K := K) f ft k j i
  else 0

def cov6Gen (f : Fin 6 → A) (q5 : A) : Fin 6 → A :=
  ![f 0, f 1, f 2, f 3, f 4, q5]

/-- Ordered 6-open Artinian bridge `C_{ijkl}` (8 nonzero entries, homogeneous weight `-9`). -/
def bridge6Ord (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6) : A :=
  match i.1, j.1, k.1, l.1 with
  | 0, 1, 3, 4 =>
    if h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4) then
      h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1
    else 0
  | 1, 2, 3, 4 =>
    if h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3) then
      h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1
    else 0
  | 0, 2, 3, 4 =>
    if h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4) then
      (-f 5) * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1
    else 0
  | 1, 2, 4, 5 =>
    if h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit q5 then
      -(h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1)
    else 0
  | 1, 3, 4, 5 =>
    if h : IsUnit (f 1) ∧ IsUnit (f 3) ∧ IsUnit q5 then
      -(w_u * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1)
    else 0
  | 0, 2, 4, 5 =>
    if h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 4) ∧ IsUnit q5 then
      f 5 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1
    else 0
  | 0, 3, 4, 5 =>
    if h : IsUnit (f 0) ∧ IsUnit (f 3) ∧ IsUnit (f 4) ∧ IsUnit q5 then
      w_u * f 5 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1
    else 0
  | 0, 1, 4, 5 =>
    if h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4) ∧ IsUnit q5 then
      -(f 3 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1)
    else 0
  | _, _, _, _ => 0

/-- Fully alternating 6-open Artinian bridge `bridge6` on `Fin 6`. -/
def bridge6 (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6) : A :=
  alt4 (bridge6Ord f q5 w_u) i j k l

end AmbientBridgeDefs

/-! ## Bundled Theorem Specifications (`Prop` Structures) -/

structure GysinBindAlgExt5AlgBundle : Prop where
  eps5_of_not_injective :
    ∀ {y : Fin 5 → Fin 5}, ¬ Function.Injective y → eps5 y = 0
  eps5_eq_zero_of_eq :
    ∀ {y : Fin 5 → Fin 5} {a b : Fin 5}, a ≠ b → y a = y b → eps5 y = 0
  eps5_comp_perm :
    ∀ (y : Fin 5 → Fin 5) (σ : Equiv.Perm (Fin 5)),
      eps5 (y ∘ σ) = (Equiv.Perm.sign σ : ℤ) * eps5 y
  eps5_swap :
    ∀ (y : Fin 5 → Fin 5) {a b : Fin 5}, a ≠ b →
      eps5 (y ∘ Equiv.swap a b) = -eps5 y
  eps5_plucker6 :
    ∀ {A : Type v} [CommRing A] (u : Fin 5 → A) (a : Fin 6 → Fin 5),
      ∑ k : Fin 6, (-1 : ℤ) ^ (k : ℕ) • (u (a k) * (eps5 (a ∘ k.succAbove) : A)) = 0
  sumTriplesVal_smul :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (a : A) (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A),
      a • sumTriplesVal (K := K) c ω = sumTriplesVal (fun p q r => a * c p q r) ω
  sumTriplesVal_sub :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A),
      sumTriplesVal (K := K) c₁ ω - sumTriplesVal c₂ ω =
        sumTriplesVal (fun p q r => c₁ p q r - c₂ p q r) ω
  sumQuadsVal_smul :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (a : A) (C : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A),
      a • sumQuadsVal (K := K) C ω = sumQuadsVal (fun p q r s => a * C p q r s) ω
  sumQuadsVal_sub :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (C₁ C₂ : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A),
      sumQuadsVal (K := K) C₁ ω - sumQuadsVal C₂ ω =
        sumQuadsVal (fun p q r s => C₁ p q r s - C₂ p q r s) ω
  oneForm_mul_sumPairsVal :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (u : Fin 5 → A) (c : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A),
      (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * sumPairsVal (K := K) c ω =
        sumTriplesVal (fun p q r => u p * c q r - u q * c p r + u r * c p q) ω
  oneForm_mul_sumTriplesVal :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (u : Fin 5 → A) (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A),
      (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * sumTriplesVal (K := K) c ω =
        sumQuadsVal (fun p q r s =>
          u p * c q r s - u q * c p r s + u r * c p q s - u s * c p q r) ω
  oneForm_mul_thetaFormVal :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      {v u : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A},
      ∑ m : Fin 5, v m * u m = 0 → ∀ (i j : Fin 5),
      (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * thetaFormVal (K := K) v ω i j =
        u j • phiFormVal v ω i - u i • phiFormVal v ω j
  G_smul_phiFormVal_eq :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      {v G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A},
      ∑ m : Fin 5, v m * G m = 0 → ∑ s : Fin 5, G s • ω s = 0 → ∀ (i j : Fin 5),
      G i • phiFormVal (K := K) v ω j = G j • phiFormVal v ω i
  G_smul_oneForm_mul_thetaFormVal :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      {v G c : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A},
      ∑ m : Fin 5, v m * G m = 0 → ∑ m : Fin 5, v m * c m = 0 →
      ∑ s : Fin 5, G s • ω s = 0 → ∀ (i j r : Fin 5),
      G r • ((∑ s : Fin 5, c s • ExteriorAlgebra.ι A (ω s)) * thetaFormVal (K := K) v ω i j) =
        (G i * c j - G j * c i) • phiFormVal v ω r
  oneForm_mul_omegaFormVal :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      {v G c : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A},
      ∑ m : Fin 5, v m * G m = 0 → ∑ m : Fin 5, v m * c m = 0 →
      ∑ s : Fin 5, G s • ω s = 0 → ∀ (i j r : Fin 5) (R gi gj gr : A),
      gi * G i = 1 → gj * G j = 1 → gr * G r = 1 →
      (∑ s : Fin 5, c s • ExteriorAlgebra.ι A (ω s)) *
          ((-(R * gi * gj)) • thetaFormVal (K := K) v ω i j) =
        (R * c i * gi - R * c j * gj) • (gr • phiFormVal v ω r)
  oneForm_mul_phiFormVal :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (v u : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5),
      (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * phiFormVal (K := K) v ω r =
        u r • vol4EVal v ω - (∑ m : Fin 5, v m * u m) • vol4RVal ω r
  vol4EVal_eq_zero_of_unit :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      {v G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A},
      ∑ m : Fin 5, v m * G m = 0 → ∑ s : Fin 5, G s • ω s = 0 →
      ∀ (r : Fin 5) (gr : A), gr * G r = 1 → vol4EVal (K := K) v ω = 0
  oneForm_mul_phiFormVal_eq_zero :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      {v G c : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A},
      ∑ m : Fin 5, v m * G m = 0 → ∑ m : Fin 5, v m * c m = 0 →
      ∑ s : Fin 5, G s • ω s = 0 → ∀ (r : Fin 5) (gr : A), gr * G r = 1 →
      ∀ (s : Fin 5), (∑ m : Fin 5, c m • ExteriorAlgebra.ι A (ω m)) * phiFormVal (K := K) v ω s = 0
  twoForm_mul_thetaFormVal_eq_zero :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      {v G c₁ c₂ : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A},
      ∑ m : Fin 5, v m * G m = 0 → ∑ m : Fin 5, v m * c₁ m = 0 →
      ∑ m : Fin 5, v m * c₂ m = 0 → ∑ s : Fin 5, G s • ω s = 0 →
      ∀ (r : Fin 5) (gr : A), gr * G r = 1 → ∀ (i j : Fin 5),
      (∑ m : Fin 5, c₁ m • ExteriorAlgebra.ι A (ω m)) *
        (∑ m : Fin 5, c₂ m • ExteriorAlgebra.ι A (ω m)) *
        thetaFormVal (K := K) v ω i j = 0

structure GysinBindAlgExt5DiffBundle : Prop where
  totDiff_phiFormVal :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (wt : Fin 5 → ℕ) (z : Fin 5 → A) (r : Fin 5),
      deRhamTotalDiff K A (phiFormVal (fun m => (wt m : A) * z m)
          (fun s => KaehlerDifferential.D K A (z s)) r) =
        -((∑ m : Fin 5, (wt m : A)) - (wt r : A)) •
          vol4RVal (fun s => KaehlerDifferential.D K A (z s)) r
  totDiff_dt_smul_gr_phiFormVal :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (wt : Fin 5 → ℕ) (z G dGr fz : Fin 5 → A) (t f ft gr : A) (r : Fin 5),
      ∑ m : Fin 5, (wt m : A) * z m * G m = 0 →
      ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0 →
      gr * G r = 1 →
      KaehlerDifferential.D K A (G r) = ∑ s : Fin 5, dGr s • KaehlerDifferential.D K A (z s) →
      ∑ m : Fin 5, (wt m : A) * z m * dGr m = ((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * G r →
      KaehlerDifferential.D K A f =
        ft • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz s • KaehlerDifferential.D K A (z s) →
      ∑ m : Fin 5, (wt m : A) * z m * fz m = 0 →
      deRhamTotalDiff K A
        (dA (K := K) t *
          ((f * gr) • phiFormVal (fun m => (wt m : A) * z m)
            (fun s => KaehlerDifferential.D K A (z s)) r)) = 0

structure GysinBindAlgCovMulBundle : Prop where
  covS_euler :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      {v : Fin 5 → A} (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A) (xz f4z : Fin 5 → A),
      ∑ s : Fin 5, v s * xz s = (m : A) * x →
      ∑ s : Fin 5, v s * f4z s = (4 : A) * f4 →
      ∑ s : Fin 5, v s * covS (K := K) f4 u4 m x xz f4z s = 0
  covDer_eq_covT_add_covS :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      {t : A} {z : Fin 5 → A} (f4 : A) (u4 : IsUnit f4) (m : ℤ)
      (x xt f4t : A) (xz f4z : Fin 5 → A),
      KaehlerDifferential.D K A x =
        xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s) →
      KaehlerDifferential.D K A f4 =
        f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s) →
      covDer (K := K) f4 u4 m x =
        covT (K := K) f4 u4 m x xt f4t • dA (K := K) t +
          ∑ s : Fin 5, covS (K := K) f4 u4 m x xz f4z s • dA (K := K) (z s)
  wedgeTS_euler :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      {v : Fin 5 → A} (f4 : A) (u4 : IsUnit f4)
      (a : ℤ) (x xt : A) (xz : Fin 5 → A) (b : ℤ) (y yt : A) (yz : Fin 5 → A)
      (f4t : A) (f4z : Fin 5 → A),
      ∑ s : Fin 5, v s * xz s = (a : A) * x →
      ∑ s : Fin 5, v s * yz s = (b : A) * y →
      ∑ s : Fin 5, v s * f4z s = (4 : A) * f4 →
      ∑ s : Fin 5, v s * wedgeTS (K := K) f4 u4 a x xt xz b y yt yz f4t f4z s = 0
  covDer_mul_covDer_mul_thetaFormVal :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      {v G : Fin 5 → A} {t : A} {z : Fin 5 → A},
      ∑ m : Fin 5, v m * G m = 0 →
      ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0 →
      ∀ (r : Fin 5) (gr : A), gr * G r = 1 →
      ∀ (f4 : A) (u4 : IsUnit f4) (a : ℤ) (x xt : A) (xz : Fin 5 → A)
        (b : ℤ) (y yt : A) (yz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A),
      KaehlerDifferential.D K A x =
        xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s) →
      KaehlerDifferential.D K A y =
        yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s) →
      KaehlerDifferential.D K A f4 =
        f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s) →
      ∑ s : Fin 5, v s * xz s = (a : A) * x →
      ∑ s : Fin 5, v s * yz s = (b : A) * y →
      ∑ s : Fin 5, v s * f4z s = (4 : A) * f4 →
      ∀ (i j : Fin 5),
      covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y *
          thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) i j =
        dA (K := K) t *
          ((∑ s : Fin 5, wedgeTS (K := K) f4 u4 a x xt xz b y yt yz f4t f4z s •
              dA (K := K) (z s)) *
            thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) i j)
  covDer_mul_covDer_mul_phiFormVal_eq_zero :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      {v G : Fin 5 → A} {t : A} {z : Fin 5 → A},
      ∑ m : Fin 5, v m * G m = 0 →
      ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0 →
      ∀ (r : Fin 5) (gr : A), gr * G r = 1 →
      ∀ (f4 : A) (u4 : IsUnit f4) (a : ℤ) (x xt : A) (xz : Fin 5 → A)
        (b : ℤ) (y yt : A) (yz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A),
      KaehlerDifferential.D K A x =
        xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s) →
      KaehlerDifferential.D K A y =
        yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s) →
      KaehlerDifferential.D K A f4 =
        f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s) →
      ∑ s : Fin 5, v s * xz s = (a : A) * x →
      ∑ s : Fin 5, v s * yz s = (b : A) * y →
      ∑ s : Fin 5, v s * f4z s = (4 : A) * f4 →
      ∀ (q : Fin 5),
      covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y *
        phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0
  covDer_mul3_mul_thetaFormVal_eq_zero :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      {v G : Fin 5 → A} {t : A} {z : Fin 5 → A},
      ∑ m : Fin 5, v m * G m = 0 →
      ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0 →
      ∀ (r : Fin 5) (gr : A), gr * G r = 1 →
      ∀ (f4 : A) (u4 : IsUnit f4)
        (a : ℤ) (x xt : A) (xz : Fin 5 → A)
        (b : ℤ) (y yt : A) (yz : Fin 5 → A)
        (c : ℤ) (w wt : A) (wz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A),
      KaehlerDifferential.D K A x =
        xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s) →
      KaehlerDifferential.D K A y =
        yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s) →
      KaehlerDifferential.D K A w =
        wt • KaehlerDifferential.D K A t + ∑ s : Fin 5, wz s • KaehlerDifferential.D K A (z s) →
      KaehlerDifferential.D K A f4 =
        f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s) →
      ∑ s : Fin 5, v s * xz s = (a : A) * x →
      ∑ s : Fin 5, v s * yz s = (b : A) * y →
      ∑ s : Fin 5, v s * wz s = (c : A) * w →
      ∑ s : Fin 5, v s * f4z s = (4 : A) * f4 →
      ∀ (i j : Fin 5),
      covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y * covDer (K := K) f4 u4 c w *
        thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) i j = 0
  covDer_mul3_mul_phiFormVal_eq_zero :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      {v G : Fin 5 → A} {t : A} {z : Fin 5 → A},
      ∑ m : Fin 5, v m * G m = 0 →
      ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0 →
      ∀ (r : Fin 5) (gr : A), gr * G r = 1 →
      ∀ (f4 : A) (u4 : IsUnit f4)
        (a : ℤ) (x : A)
        (b : ℤ) (y yt : A) (yz : Fin 5 → A)
        (c : ℤ) (w wt : A) (wz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A),
      KaehlerDifferential.D K A y =
        yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s) →
      KaehlerDifferential.D K A w =
        wt • KaehlerDifferential.D K A t + ∑ s : Fin 5, wz s • KaehlerDifferential.D K A (z s) →
      KaehlerDifferential.D K A f4 =
        f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s) →
      ∑ s : Fin 5, v s * yz s = (b : A) * y →
      ∑ s : Fin 5, v s * wz s = (c : A) * w →
      ∑ s : Fin 5, v s * f4z s = (4 : A) * f4 →
      ∀ (q : Fin 5),
      covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y * covDer (K := K) f4 u4 c w *
        phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0
  cGysinA_swap01 :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k s : Fin 5),
      cGysinA (K := K) f ft fz i j k s = -cGysinA (K := K) f ft fz j i k s
  cGysinA_swap12 :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k s : Fin 5),
      cGysinA (K := K) f ft fz i j k s = -cGysinA (K := K) f ft fz i k j s
  cGysinA_diag01 :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i k s : Fin 5),
      cGysinA (K := K) f ft fz i i k s = 0
  cGysinA_euler :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      {v : Fin 5 → A} (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A),
      (∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k) →
      ∀ (i j k : Fin 5),
      ∑ s : Fin 5, v s * cGysinA (K := K) f ft fz i j k s = 0

structure GysinBindAlgGysinMulBundle : Prop where
  gysinA_mul_thetaFormVal :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      {v G : Fin 5 → A} {t : A} {z : Fin 5 → A},
      ∑ m : Fin 5, v m * G m = 0 →
      ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0 →
      ∀ (r : Fin 5) (gr : A), gr * G r = 1 →
      ∀ (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A),
      (∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
        ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s)) →
      (∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k) →
      ∀ (i j k a b : Fin 5),
      (gysinA (K := K) f i j k).1 *
          thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) a b =
        dA (K := K) t *
          ((∑ s : Fin 5, cGysinA (K := K) f ft fz i j k s • dA (K := K) (z s)) *
            thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) a b)
  gysinA_mul_omegaFormVal :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      {v G : Fin 5 → A} {t : A} {z : Fin 5 → A},
      ∑ m : Fin 5, v m * G m = 0 →
      ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0 →
      ∀ (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A),
      (∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
        ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s)) →
      (∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k) →
      ∀ (i j k a b r : Fin 5) (R ga gb gr : A),
      ga * G a = 1 → gb * G b = 1 → gr * G r = 1 →
      (gysinA (K := K) f i j k).1 *
          ((-(R * ga * gb)) • thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) a b) =
        dA (K := K) t *
          ((R * cGysinA (K := K) f ft fz i j k a * ga -
            R * cGysinA (K := K) f ft fz i j k b * gb) •
            (gr • phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) r))
  gysinA_mul_phiFormVal_eq_zero :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      {v G : Fin 5 → A} {t : A} {z : Fin 5 → A},
      ∑ m : Fin 5, v m * G m = 0 →
      ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0 →
      ∀ (r : Fin 5) (gr : A), gr * G r = 1 →
      ∀ (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A),
      (∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
        ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s)) →
      (∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k) →
      ∀ (i j k q : Fin 5),
      (gysinA (K := K) f i j k).1 *
        phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0
  gysinB_mul_thetaFormVal_eq_zero :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      {v G : Fin 5 → A} {t : A} {z : Fin 5 → A},
      ∑ m : Fin 5, v m * G m = 0 →
      ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0 →
      ∀ (r : Fin 5) (gr : A), gr * G r = 1 →
      ∀ (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A),
      (∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
        ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s)) →
      (∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k) →
      ∀ (i j a b : Fin 5),
      (gysinB (K := K) f i j).1 *
        thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) a b = 0
  gysinB_mul_phiFormVal_eq_zero :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      {v G : Fin 5 → A} {t : A} {z : Fin 5 → A},
      ∑ m : Fin 5, v m * G m = 0 →
      ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0 →
      ∀ (r : Fin 5) (gr : A), gr * G r = 1 →
      ∀ (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A),
      (∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
        ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s)) →
      (∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k) →
      ∀ (i j q : Fin 5),
      (gysinB (K := K) f i j).1 *
        phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0

structure GysinBindAlgAlt4Bundle : Prop where
  alt4_of_lt :
    ∀ {n : ℕ} {M : Type u} [AddCommGroup M]
      (F : Fin n → Fin n → Fin n → Fin n → M) {i j k l : Fin n},
      i < j → j < k → k < l → alt4 F i j k l = F i j k l
  alt4_swap01 :
    ∀ {n : ℕ} {M : Type u} [AddCommGroup M]
      (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n),
      alt4 F j i k l = -alt4 F i j k l
  alt4_swap12 :
    ∀ {n : ℕ} {M : Type u} [AddCommGroup M]
      (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n),
      alt4 F i k j l = -alt4 F i j k l
  alt4_swap23 :
    ∀ {n : ℕ} {M : Type u} [AddCommGroup M]
      (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n),
      alt4 F i j l k = -alt4 F i j k l
  alt4_eq_zero_of_eq :
    ∀ {n : ℕ} {M : Type u} [AddCommGroup M]
      (F : Fin n → Fin n → Fin n → Fin n → M) {i j k l : Fin n},
      (i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) → alt4 F i j k l = 0
  alt4_map :
    ∀ {n : ℕ} {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N]
      (φ : M →+ N) (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n),
      φ (alt4 F i j k l) = alt4 (fun a b c d => φ (F a b c d)) i j k l
  alt3_cech_eq_alt4 :
    ∀ {M : Type u} [AddCommGroup M]
      (α : Fin 5 → Fin 5 → Fin 5 → M) (β : Fin 5 → Fin 5 → Fin 5 → Fin 5 → M),
      (∀ i j k, α i j k = -α j i k) →
      (∀ i j k, α i j k = -α i k j) →
      (∀ i k, α i i k = 0) →
      (∀ i j k l, β j i k l = -β i j k l) →
      (∀ i j k l, β i k j l = -β i j k l) →
      (∀ i j k l, β i j l k = -β i j k l) →
      (∀ i j k l, (i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) → β i j k l = 0) →
      ∀ (P : Fin 5 → Prop),
      (P 0 → P 1 → P 2 → P 3 → α 1 2 3 - α 0 2 3 + α 0 1 3 - α 0 1 2 = β 0 1 2 3) →
      (P 0 → P 1 → P 2 → P 4 → α 1 2 4 - α 0 2 4 + α 0 1 4 - α 0 1 2 = β 0 1 2 4) →
      (P 0 → P 1 → P 3 → P 4 → α 1 3 4 - α 0 3 4 + α 0 1 4 - α 0 1 3 = β 0 1 3 4) →
      (P 1 → P 2 → P 3 → P 4 → α 2 3 4 - α 1 3 4 + α 1 2 4 - α 1 2 3 = β 1 2 3 4) →
      (P 0 → P 2 → P 3 → P 4 → α 2 3 4 - α 0 3 4 + α 0 2 4 - α 0 2 3 = β 0 2 3 4) →
      ∀ {i j k l : Fin 5}, P i → P j → P k → P l →
      α j k l - α i k l + α i j l - α i j k = β i j k l
  alt4_cech_eq_zero_fin6 :
    ∀ {M : Type u} [AddCommGroup M]
      (C : Fin 6 → Fin 6 → Fin 6 → Fin 6 → M),
      (∀ i j k l, C j i k l = -C i j k l) →
      (∀ i j k l, C i k j l = -C i j k l) →
      (∀ i j k l, C i j l k = -C i j k l) →
      (∀ i j k l, (i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) → C i j k l = 0) →
      ∀ (P : Fin 6 → Prop),
      (∀ a b c d e : Fin 6, a < b → b < c → c < d → d < e →
        P a → P b → P c → P d → P e →
        C b c d e - C a c d e + C a b d e - C a b c e + C a b c d = 0) →
      ∀ {a b c d e : Fin 6}, P a → P b → P c → P d → P e →
      C b c d e - C a c d e + C a b d e - C a b c e + C a b c d = 0

structure GysinBindAlgCechBundle : Prop where
  cGysinA_cech :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      {f ft : Fin 6 → A} {fz : Fin 6 → Fin 5 → A} {G : Fin 5 → A},
      f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0 →
      ft 2 * f 3 + f 2 * ft 3 + ft 0 * f 4 + f 0 * ft 4 + ft 1 * f 5 + f 1 * ft 5 = 0 →
      (∀ s : Fin 5,
        fz 2 s * f 3 + f 2 * fz 3 s + fz 0 s * f 4 + f 0 * fz 4 s + fz 1 s * f 5 + f 1 * fz 5 s = G s) →
      ∀ {i j k l : Fin 5},
      IsUnit (f i.castSucc) → IsUnit (f j.castSucc) →
      IsUnit (f k.castSucc) → IsUnit (f l.castSucc) → ∀ (s : Fin 5),
      cGysinA (K := K) f ft fz j k l s - cGysinA (K := K) f ft fz i k l s +
        cGysinA (K := K) f ft fz i j l s - cGysinA (K := K) f ft fz i j k s =
        lambda3 (K := K) f ft i j k l * G s

structure GysinBindAlgBridge6Bundle : Prop where
  mu2_swap01 :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (f ft : Fin 6 → A) (i j k : Fin 5),
      mu2 (K := K) f ft i j k = -mu2 (K := K) f ft j i k
  mu2_swap12 :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (f ft : Fin 6 → A) (i j k : Fin 5),
      mu2 (K := K) f ft i j k = -mu2 (K := K) f ft i k j
  mu2_diag01 :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (f ft : Fin 6 → A) (i k : Fin 5),
      mu2 (K := K) f ft i i k = 0
  bridge6_swap01 :
    ∀ {A : Type v} [CommRing A] (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6),
      bridge6 f q5 w_u j i k l = -bridge6 f q5 w_u i j k l
  bridge6_swap12 :
    ∀ {A : Type v} [CommRing A] (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6),
      bridge6 f q5 w_u i k j l = -bridge6 f q5 w_u i j k l
  bridge6_swap23 :
    ∀ {A : Type v} [CommRing A] (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6),
      bridge6 f q5 w_u i j l k = -bridge6 f q5 w_u i j k l
  bridge6_0154 :
    ∀ {A : Type v} [CommRing A] (f : Fin 6 → A) (q5 w_u : A)
      (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u4 : IsUnit (f 4)) (u5 : IsUnit q5),
      bridge6 f q5 w_u 0 1 5 4 =
        f 3 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 * u5.unit⁻¹.1
  lambda3_add_cech_mu2 :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (f ft : Fin 6 → A) (q5 w_u : A) {i j k l : Fin 5},
      IsUnit (f i.castSucc) → IsUnit (f j.castSucc) →
      IsUnit (f k.castSucc) → IsUnit (f l.castSucc) →
      lambda3 (K := K) f ft i j k l +
          (mu2 (K := K) f ft j k l - mu2 (K := K) f ft i k l +
            mu2 (K := K) f ft i j l - mu2 (K := K) f ft i j k) =
        ft 1 * bridge6 f q5 w_u i.castSucc j.castSucc k.castSucc l.castSucc
  bridge6_cech :
    ∀ {A : Type v} [CommRing A] {f : Fin 6 → A} {q5 w_u : A},
      f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0 →
      q5 = f 3 - f 2 * w_u →
      ∀ {a b c d e : Fin 6},
      IsUnit (cov6Gen f q5 a) → IsUnit (cov6Gen f q5 b) →
      IsUnit (cov6Gen f q5 c) → IsUnit (cov6Gen f q5 d) → IsUnit (cov6Gen f q5 e) →
      bridge6 f q5 w_u b c d e - bridge6 f q5 w_u a c d e + bridge6 f q5 w_u a b d e -
        bridge6 f q5 w_u a b c e + bridge6 f q5 w_u a b c d = 0

structure GysinBindAlgMapScaleBundle : Prop where
  cGysinA_map :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
      (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
      (i j k : Fin 5), IsUnit (f i.castSucc) → IsUnit (f j.castSucc) → IsUnit (f k.castSucc) →
      ∀ (s : Fin 5),
      φ (cGysinA (K := K) f ft fz i j k s) =
        cGysinA (K := K) (φ ∘ f) (φ ∘ ft) (fun m r => φ (fz m r)) i j k s
  lambda3_map :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
      (f ft : Fin 6 → A) {i j k l : Fin 5},
      IsUnit (f i.castSucc) → IsUnit (f j.castSucc) →
      IsUnit (f k.castSucc) → IsUnit (f l.castSucc) →
      φ (lambda3 (K := K) f ft i j k l) = lambda3 (K := K) (φ ∘ f) (φ ∘ ft) i j k l
  mu2_map :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
      (f ft : Fin 6 → A) {i j k : Fin 5},
      IsUnit (f i.castSucc) → IsUnit (f j.castSucc) → IsUnit (f k.castSucc) →
      φ (mu2 (K := K) f ft i j k) = mu2 (K := K) (φ ∘ f) (φ ∘ ft) i j k
  bridge6_map :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
      (f : Fin 6 → A) (q5 w_u : A) {i j k l : Fin 6},
      IsUnit (cov6Gen f q5 i) → IsUnit (cov6Gen f q5 j) →
      IsUnit (cov6Gen f q5 k) → IsUnit (cov6Gen f q5 l) →
      φ (bridge6 f q5 w_u i j k l) = bridge6 (φ ∘ f) (φ q5) (φ w_u) i j k l
  lambda3_scale :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (L : Aˣ) (f ft : Fin 6 → A) (i j k l : Fin 5),
      lambda3 (K := K) (fun m => L.1 ^ gysinWt m * f m) (fun m => L.1 ^ gysinWt m * ft m) i j k l =
        (L⁻¹.1) ^ 6 * lambda3 (K := K) f ft i j k l
  mu2_scale :
    ∀ {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
      (L : Aˣ) (f ft : Fin 6 → A) (i j k : Fin 5),
      mu2 (K := K) (fun m => L.1 ^ gysinWt m * f m) (fun m => L.1 ^ gysinWt m * ft m) i j k =
        (L⁻¹.1) ^ 6 * mu2 (K := K) f ft i j k
  bridge6_scale :
    ∀ {A : Type v} [CommRing A] (L : Aˣ) (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6),
      bridge6 (fun m => L.1 ^ gysinWt m * f m) (L.1 ^ 4 * q5) (L.1 ^ 2 * w_u) i j k l =
        (L⁻¹.1) ^ 9 * bridge6 f q5 w_u i j k l

end FptGysinBindAlg


