-- Prove2me | Definitions.hex_df.hex_d8.Def_RNotes_P2M_PartI_entry_1_7_2_lattice
-- name    : RNotes_P2M_PartI_entry_1_7_2_lattice
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T15:39:28.975885+00:00
-- url     : https://prove2.me/theorems/dfd8c129-ea2c-578a-b1ce-d4d688f73227
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_7_2_lattice
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_7_2_lattice` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 51 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_7_2_lattice of the rnote repository at latest.

import Definitions.hex_1b.hex_0b.Def_RNotes_P2M_PartI_entry_1_4_1_aux
import Definitions.hex_ad.hex_70.Def_RNotes_PartI_Chapter02_Euler251Lattice
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# The twisted lattice dissection for Entry 1.7.2

The identity (L3.6 in `.goedel/route-1_7_2.md`):
`f(-ζq,-ζ^4 q) * f(ζ^2 q,ζ^3 q) = f(q^5,q^5) f(-q^5,-q^5)
   + α q f(q,q^9) f(-q^3,-q^7) - β q f(q^3,q^7) f(-q,-q^9)`.

The product is the double sum `Σ_{m,n} (-1)^m ζ^{m+2n} q^{m²+n²}`; we split ℤ² into the
five classes `m+2n ≡ r (mod 5)`, with class `r` parameterized by
`(a,b) ↦ rep_r + a·(2,-1) + b·(1,2)`.
-/
namespace RamanujanLostNotebook.PartI
open Filter Topology RNotes
open RNotes.PartI.Chapter02.Euler251Lattice
open scoped BigOperators

/-- The class representatives `(r₁,r₂)` for the lattice `m+2n ≡ r (mod 5)`. -/
def latRep : Fin 5 → ℤ × ℤ := ![(0,0), (1,0), (0,1), (0,-1), (-1,0)]

/-- The lattice map `(r,a,b) ↦ (r₁ + 2a + b, r₂ - a + 2b)`. -/
def latMap (x : Fin 5 × (ℤ × ℤ)) : ℤ × ℤ :=
  ((latRep x.1).1 + 2*x.2.1 + x.2.2, (latRep x.1).2 - x.2.1 + 2*x.2.2)

/-- The class of `(m,n)` is `(m+2n) mod 5`. -/
def latRes (p : ℤ × ℤ) : Fin 5 :=
  ⟨((p.1 + 2*p.2) % 5).toNat, by
    have h0 := Int.emod_nonneg (p.1 + 2*p.2) (by norm_num : (5:ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos (p.1 + 2*p.2) (by norm_num : (0:ℤ) < 5)
    omega⟩

/-- The inverse of `latMap`. -/
def latInv (p : ℤ × ℤ) : Fin 5 × (ℤ × ℤ) :=
  let r := latRes p
  (r, ((2*p.1 - p.2 + (latRep r).2 - 2*(latRep r).1) / 5,
       (p.1 + 2*p.2 - (latRep r).1 - 2*(latRep r).2) / 5))

lemma latRep_val (r : Fin 5) :
    (latRep r).1 + 2*(latRep r).2 = (r.val : ℤ) - 5 * (if r.val ≥ 3 then 1 else 0) := by
  fin_cases r <;> simp [latRep]

/-- `latMap` is injective. -/
lemma latMap_injective : Function.Injective latMap := by
  rintro ⟨r, a, b⟩ ⟨r', a', b'⟩ h
  have h1 : (latRep r).1 + 2*a + b = (latRep r').1 + 2*a' + b' := by
    simpa [latMap] using congrArg Prod.fst h
  have h2 : (latRep r).2 - a + 2*b = (latRep r').2 - a' + 2*b' := by
    simpa [latMap] using congrArg Prod.snd h
  have hc : (latRep r).1 + 2*(latRep r).2 + 5*b =
      (latRep r').1 + 2*(latRep r').2 + 5*b' := by linarith
  have hc' : ((r.val : ℤ) - 5 * (if r.val ≥ 3 then 1 else 0)) + 5*b =
      ((r'.val : ℤ) - 5 * (if r'.val ≥ 3 then 1 else 0)) + 5*b' := by
    rw [← latRep_val r, ← latRep_val r']; exact hc
  have hr : r = r' := by
    have hlt : r.val < 5 := r.isLt
    have hlt' : r'.val < 5 := r'.isLt
    omega
  cases hr
  simp only [Prod.mk.injEq, eq_self_iff_true, true_and]
  constructor <;> omega

/-- `latMap` is surjective. -/
lemma latMap_surjective : Function.Surjective latMap := by
  intro p
  refine ⟨latInv p, ?_⟩
  rcases p with ⟨m, n⟩
  have h0 : 0 ≤ (m + 2*n) % 5 := Int.emod_nonneg _ (by norm_num)
  have hm : (m + 2*n) % 5 = ((latRes (m,n)).val : ℤ) := by
    rw [show (latRes (m,n)).val = ((m + 2*n) % 5).toNat from rfl,
      Int.toNat_of_nonneg h0]
  generalize h : latRes (m,n) = r
  fin_cases r
  · have hm0 : (m + 2*n) % 5 = 0 := by simp [hm, h]
    simp only [latMap, latInv, h, latRep, Prod.mk.injEq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] at hm0 ⊢
    constructor <;> norm_num <;> omega
  · have hm1 : (m + 2*n) % 5 = 1 := by simp [hm, h]
    simp only [latMap, latInv, h, latRep, Prod.mk.injEq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] at hm1 ⊢
    constructor <;> norm_num <;> omega
  · have hm2 : (m + 2*n) % 5 = 2 := by simp [hm, h]
    simp only [latMap, latInv, h, latRep, Prod.mk.injEq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] at hm2 ⊢
    constructor <;> norm_num <;> omega
  · have hm3 : (m + 2*n) % 5 = 3 := by simp [hm, h]
    simp only [latMap, latInv, h, latRep, Prod.mk.injEq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] at hm3 ⊢
    constructor <;> norm_num <;> omega
  · have hm4 : (m + 2*n) % 5 = 4 := by simp [hm, h]
    simp only [latMap, latInv, h, latRep, Prod.mk.injEq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] at hm4 ⊢
    constructor <;> norm_num <;> omega

/-- The twisted lattice equivalence. -/
noncomputable def latEquiv : (Fin 5 × (ℤ × ℤ)) ≃ (ℤ × ℤ) :=
  Equiv.ofBijective latMap ⟨latMap_injective, latMap_surjective⟩

/-- The twisted weight `(-1)^m ζ^{m+2n} q^{m²+n²}`. -/
noncomputable def tw (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  (-1:ℂ)^p.1 * zeta^(p.1 + 2*p.2) * q^(p.1^2 + p.2^2)

/-- The sum over the class `m+2n ≡ r (mod 5)`. -/
noncomputable def classSum (q : ℂ) (r : Fin 5) : ℂ :=
  ∑' ab : ℤ × ℤ, tw q (latMap (r, ab))

lemma tw_class0 (q : ℂ) (a b : ℤ) :
    tw q (latMap (0, (a,b))) = (-1:ℂ)^b * q^(5*a^2 + 5*b^2) := by
  simp only [tw, latMap, latRep, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
  have h1 : (-1:ℂ)^(0 + 2*a + b) = (-1)^b := by
    rw [show (0 + 2*a + b : ℤ) = 2*a + b by ring]
    rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
    rw [show (2*a : ℤ) = 2 * a by ring, zpow_mul]
    norm_num
  have h2 : zeta^(0 + 2*a + b + 2*(0 - a + 2*b)) = 1 := by
    rw [show (0 + 2*a + b + 2*(0 - a + 2*b) : ℤ) = 5*b by ring]
    rw [show (5*b : ℤ) = 5 * b by ring, zpow_mul]
    simp [show zeta^5 = 1 from zeta_primitive.pow_eq_one]
  have h3 : (0 + 2*a + b)^2 + (0 - a + 2*b)^2 = 5*a^2 + 5*b^2 := by ring
  rw [h1, h2, h3]
  ring

lemma sum_exp (m : ℤ) :
    thetaForwardInteger m + thetaBackwardInteger m = m^2 := by
  nlinarith [two_mul_thetaForwardInteger m, two_mul_thetaBackwardInteger m]

lemma zeta_exp1 (m : ℤ) :
    thetaForwardInteger m + 4*thetaBackwardInteger m = m + 5*(m*(m-1)/2) := by
  have h1 := two_mul_thetaForwardInteger m
  have h2 := two_mul_thetaBackwardInteger m
  have h3 : 2*(m*(m-1)/2) = m*(m-1) := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel (by
      simpa [mul_comm] using Int.two_dvd_mul_add_one (m-1))
  nlinarith


lemma zeta_ne_zero : zeta ≠ 0 := by
  exact zeta_primitive.ne_zero (by norm_num : (5:ℕ) ≠ 0)

lemma thetaTerm1 (q : ℂ) (hq : q ≠ 0) (m : ℤ) :
    ramanujanThetaTerm (-zeta*q) (-zeta^4*q) m =
      (-1:ℂ)^m * zeta^m * q^(m^2) := by
  rw [ramanujanThetaTerm]
  rw [← zpow_natCast (-zeta*q) (thetaForwardExponent m),
      ← zpow_natCast (-zeta^4*q) (thetaBackwardExponent m)]
  have hF : (-zeta*q)^((thetaForwardExponent m : ℕ) : ℤ) =
      (-1:ℂ)^((thetaForwardExponent m : ℕ) : ℤ) * zeta^((thetaForwardExponent m : ℕ) : ℤ) *
        q^((thetaForwardExponent m : ℕ) : ℤ) := by
    rw [show -zeta*q = (-1) * (zeta * q) by ring, mul_zpow, mul_zpow]
    ring
  have hB : (-zeta^4*q)^((thetaBackwardExponent m : ℕ) : ℤ) =
      (-1:ℂ)^((thetaBackwardExponent m : ℕ) : ℤ) * (zeta^4)^((thetaBackwardExponent m : ℕ) : ℤ) *
        q^((thetaBackwardExponent m : ℕ) : ℤ) := by
    rw [show -zeta^4*q = (-1) * (zeta^4 * q) by ring, mul_zpow, mul_zpow]
    ring
  rw [hF, hB]
  have hsign : (-1:ℂ)^((thetaForwardExponent m : ℕ) : ℤ) *
      (-1:ℂ)^((thetaBackwardExponent m : ℕ) : ℤ) = (-1)^m := by
    rw [← zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
    have hsum : ((thetaForwardExponent m : ℕ) : ℤ) + ((thetaBackwardExponent m : ℕ) : ℤ) = m^2 := by
      rw [thetaForwardExponent_cast, thetaBackwardExponent_cast, sum_exp]
    rw [hsum]
    have hsq : m^2 = m + 2*(m*(m-1)/2) := by
      have h2 : 2*(m*(m-1)/2) = m*(m-1) := by
        rw [mul_comm]
        exact Int.ediv_mul_cancel (by
          simpa [mul_comm] using Int.two_dvd_mul_add_one (m-1))
      rw [h2]; ring
    rw [hsq]
    exact sign_even m (m*(m-1)/2)
  have hzeta : zeta^((thetaForwardExponent m : ℕ) : ℤ) *
      (zeta^4)^((thetaBackwardExponent m : ℕ) : ℤ) = zeta^m := by
    rw [show (zeta^4)^((thetaBackwardExponent m : ℕ) : ℤ) = zeta^(4*((thetaBackwardExponent m : ℕ) : ℤ)) by
      rw [show (zeta^4 : ℂ) = zeta^(4:ℤ) from (zpow_natCast zeta 4).symm]
      rw [← zpow_mul]]
    rw [← zpow_add₀ zeta_ne_zero]
    have hsum : ((thetaForwardExponent m : ℕ) : ℤ) + 4*((thetaBackwardExponent m : ℕ) : ℤ) =
        m + 5*(m*(m-1)/2) := by
      rw [thetaForwardExponent_cast, thetaBackwardExponent_cast, zeta_exp1]
    rw [hsum]
    rw [zpow_add₀ zeta_ne_zero]
    rw [show (5*(m*(m-1)/2) : ℤ) = 5 * (m*(m-1)/2) by ring, zpow_mul]
    have hz5 : zeta ^ (5:ℤ) = 1 := by
      rw [show (5:ℤ) = ((5:ℕ):ℤ) by norm_num, zpow_natCast]
      exact zeta_primitive.pow_eq_one
    simp [hz5]
  have hqpow : q^((thetaForwardExponent m : ℕ) : ℤ) * q^((thetaBackwardExponent m : ℕ) : ℤ) = q^(m^2) := by
    rw [← zpow_add₀ hq]
    have hsum : ((thetaForwardExponent m : ℕ) : ℤ) + ((thetaBackwardExponent m : ℕ) : ℤ) = m^2 := by
      rw [thetaForwardExponent_cast, thetaBackwardExponent_cast, sum_exp]
    rw [hsum]
  calc
    (-1:ℂ)^((thetaForwardExponent m : ℕ) : ℤ) * zeta^((thetaForwardExponent m : ℕ) : ℤ) *
        q^((thetaForwardExponent m : ℕ) : ℤ) *
      ((-1:ℂ)^((thetaBackwardExponent m : ℕ) : ℤ) * (zeta^4)^((thetaBackwardExponent m : ℕ) : ℤ) *
        q^((thetaBackwardExponent m : ℕ) : ℤ))
        = ((-1)^((thetaForwardExponent m : ℕ) : ℤ) * (-1)^((thetaBackwardExponent m : ℕ) : ℤ)) *
          (zeta^((thetaForwardExponent m : ℕ) : ℤ) * (zeta^4)^((thetaBackwardExponent m : ℕ) : ℤ)) *
          (q^((thetaForwardExponent m : ℕ) : ℤ) * q^((thetaBackwardExponent m : ℕ) : ℤ)) := by ring
    _ = (-1)^m * zeta^m * q^(m^2) := by rw [hsign, hzeta, hqpow]

lemma zeta_exp2 (n : ℤ) :
    2*thetaForwardInteger n + 3*thetaBackwardInteger n = 2*n + 5*(n*(n-1)/2) := by
  have h1 := two_mul_thetaForwardInteger n
  have h2 := two_mul_thetaBackwardInteger n
  have h3 : 2*(n*(n-1)/2) = n*(n-1) := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel (by
      simpa [mul_comm] using Int.two_dvd_mul_add_one (n-1))
  nlinarith

lemma thetaTerm2 (q : ℂ) (hq : q ≠ 0) (n : ℤ) :
    ramanujanThetaTerm (zeta^2*q) (zeta^3*q) n =
      zeta^(2*n) * q^(n^2) := by
  rw [ramanujanThetaTerm]
  rw [← zpow_natCast (zeta^2*q) (thetaForwardExponent n),
      ← zpow_natCast (zeta^3*q) (thetaBackwardExponent n)]
  have hF : (zeta^2*q)^((thetaForwardExponent n : ℕ) : ℤ) =
      zeta^(2*((thetaForwardExponent n : ℕ) : ℤ)) * q^((thetaForwardExponent n : ℕ) : ℤ) := by
    rw [show zeta^2*q = (zeta^2) * q by ring, mul_zpow]
    rw [show (zeta^2)^((thetaForwardExponent n : ℕ) : ℤ) = zeta^(2*((thetaForwardExponent n : ℕ) : ℤ)) by
      rw [show (zeta^2 : ℂ) = zeta^(2:ℤ) from (zpow_natCast zeta 2).symm]
      rw [← zpow_mul]]
  have hB : (zeta^3*q)^((thetaBackwardExponent n : ℕ) : ℤ) =
      zeta^(3*((thetaBackwardExponent n : ℕ) : ℤ)) * q^((thetaBackwardExponent n : ℕ) : ℤ) := by
    rw [show zeta^3*q = (zeta^3) * q by ring, mul_zpow]
    rw [show (zeta^3)^((thetaBackwardExponent n : ℕ) : ℤ) = zeta^(3*((thetaBackwardExponent n : ℕ) : ℤ)) by
      rw [show (zeta^3 : ℂ) = zeta^(3:ℤ) from (zpow_natCast zeta 3).symm]
      rw [← zpow_mul]]
  rw [hF, hB]
  have hzeta : zeta^(2*((thetaForwardExponent n : ℕ) : ℤ)) *
      zeta^(3*((thetaBackwardExponent n : ℕ) : ℤ)) = zeta^(2*n) := by
    rw [← zpow_add₀ zeta_ne_zero]
    have hsum : 2*((thetaForwardExponent n : ℕ) : ℤ) + 3*((thetaBackwardExponent n : ℕ) : ℤ) =
        2*n + 5*(n*(n-1)/2) := by
      rw [thetaForwardExponent_cast, thetaBackwardExponent_cast, zeta_exp2]
    rw [hsum, zpow_add₀ zeta_ne_zero]
    have hz5 : zeta ^ (5:ℤ) = 1 := by
      rw [show (5:ℤ) = ((5:ℕ):ℤ) by norm_num, zpow_natCast]
      exact zeta_primitive.pow_eq_one
    have hz5k : zeta ^ (5*(n*(n-1)/2)) = 1 := by
      rw [show (5*(n*(n-1)/2) : ℤ) = 5 * (n*(n-1)/2) by ring, zpow_mul, hz5, one_zpow]
    rw [hz5k, mul_one]
  have hqpow : q^((thetaForwardExponent n : ℕ) : ℤ) * q^((thetaBackwardExponent n : ℕ) : ℤ) = q^(n^2) := by
    rw [← zpow_add₀ hq]
    have hsum : ((thetaForwardExponent n : ℕ) : ℤ) + ((thetaBackwardExponent n : ℕ) : ℤ) = n^2 := by
      rw [thetaForwardExponent_cast, thetaBackwardExponent_cast, sum_exp]
    rw [hsum]
  calc
    zeta^(2*((thetaForwardExponent n : ℕ) : ℤ)) * q^((thetaForwardExponent n : ℕ) : ℤ) *
      (zeta^(3*((thetaBackwardExponent n : ℕ) : ℤ)) * q^((thetaBackwardExponent n : ℕ) : ℤ))
        = (zeta^(2*((thetaForwardExponent n : ℕ) : ℤ)) *
            zeta^(3*((thetaBackwardExponent n : ℕ) : ℤ))) *
          (q^((thetaForwardExponent n : ℕ) : ℤ) * q^((thetaBackwardExponent n : ℕ) : ℤ)) := by ring
    _ = zeta^(2*n) * q^(n^2) := by rw [hzeta, hqpow]


lemma tw_class1 (q : ℂ) (a b : ℤ) :
    tw q (latMap (1, (a,b))) = -((-1:ℂ)^b) * zeta * q^(5*a^2 + 5*b^2 + 4*a + 2*b + 1) := by
  simp [tw, latMap, latRep]
  have h1 : (-1:ℂ)^(1 + 2*a + b) = -((-1)^b) := by
    rw [show (1 + 2*a + b : ℤ) = 1 + (2*a + b) by ring]
    rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
    rw [zpow_one]
    have h2 : (-1:ℂ)^(2*a + b) = (-1)^b := by
      rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
      rw [show (2*a : ℤ) = 2 * a by ring, zpow_mul]
      norm_num
    rw [h2]
    ring
  have h2 : zeta^(1 + 2*a + b + 2*(-a + 2*b)) = zeta := by
    rw [show (1 + 2*a + b + 2*(-a + 2*b) : ℤ) = 1 + 5*b by ring]
    rw [zpow_add₀ zeta_ne_zero]
    rw [show (5*b : ℤ) = 5 * b by ring, zpow_mul]
    have hz5 : zeta ^ (5:ℤ) = 1 := by
      rw [show (5:ℤ) = ((5:ℕ):ℤ) by norm_num, zpow_natCast]
      exact zeta_primitive.pow_eq_one
    simp [hz5]
  have h3 : (1 + 2*a + b)^2 + (-a + 2*b)^2 = 5*a^2 + 5*b^2 + 4*a + 2*b + 1 := by ring
  rw [h1, h2, h3]
  ring

lemma tw_class2 (q : ℂ) (a b : ℤ) :
    tw q (latMap (2, (a,b))) = ((-1:ℂ)^b) * zeta^2 * q^(5*a^2 + 5*b^2 - 2*a + 4*b + 1) := by
  simp [tw, latMap, latRep]
  have h1 : (-1:ℂ)^(2*a + b) = (-1)^b := by
    rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
    rw [show (2*a : ℤ) = 2 * a by ring, zpow_mul]
    norm_num
  have h2 : zeta^(2*a + b + 2*(1 - a + 2*b)) = zeta^2 := by
    rw [show (2*a + b + 2*(1 - a + 2*b) : ℤ) = 2 + 5*b by ring]
    rw [zpow_add₀ zeta_ne_zero]
    rw [show (5*b : ℤ) = 5 * b by ring, zpow_mul]
    have hz5 : zeta ^ (5:ℤ) = 1 := by
      rw [show (5:ℤ) = ((5:ℕ):ℤ) by norm_num, zpow_natCast]
      exact zeta_primitive.pow_eq_one
    simp [hz5]
  have h3 : (2*a + b)^2 + (1 - a + 2*b)^2 = 5*a^2 + 5*b^2 - 2*a + 4*b + 1 := by ring
  rw [h1, h2, h3]

lemma tw_class3 (q : ℂ) (a b : ℤ) :
    tw q (latMap (3, (a,b))) = ((-1:ℂ)^b) * zeta^3 * q^(5*a^2 + 5*b^2 + 2*a - 4*b + 1) := by
  simp [tw, latMap, latRep]
  have h1 : (-1:ℂ)^(2*a + b) = (-1)^b := by
    rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
    rw [show (2*a : ℤ) = 2 * a by ring, zpow_mul]
    norm_num
  have h2 : zeta^(2*a + b + 2*(-1 - a + 2*b)) = zeta^3 := by
    rw [show (2*a + b + 2*(-1 - a + 2*b) : ℤ) = -2 + 5*b by ring]
    rw [show (-2 + 5*b : ℤ) = 3 + 5*(b-1) by ring]
    rw [zpow_add₀ zeta_ne_zero]
    rw [show (5*(b-1) : ℤ) = 5 * (b-1) by ring, zpow_mul]
    have hz5 : zeta ^ (5:ℤ) = 1 := by
      rw [show (5:ℤ) = ((5:ℕ):ℤ) by norm_num, zpow_natCast]
      exact zeta_primitive.pow_eq_one
    simp [hz5]
  have h3 : (2*a + b)^2 + (-1 - a + 2*b)^2 = 5*a^2 + 5*b^2 + 2*a - 4*b + 1 := by ring
  rw [h1, h2, h3]

lemma tw_class4 (q : ℂ) (a b : ℤ) :
    tw q (latMap (4, (a,b))) = -((-1:ℂ)^b) * zeta^4 * q^(5*a^2 + 5*b^2 - 4*a - 2*b + 1) := by
  simp [tw, latMap, latRep]
  have h1 : (-1:ℂ)^(-1 + 2*a + b) = -((-1)^b) := by
    rw [show (-1 + 2*a + b : ℤ) = -1 + (2*a + b) by ring]
    rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
    rw [show (-1:ℤ) = (-(1:ℤ)) by ring, zpow_neg]
    rw [zpow_one]
    have h2 : (-1:ℂ)^(2*a + b) = (-1)^b := by
      rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
      rw [show (2*a : ℤ) = 2 * a by ring, zpow_mul]
      norm_num
    rw [h2]
    ring
  have h2 : zeta^(-1 + 2*a + b + 2*(-a + 2*b)) = zeta^4 := by
    rw [show (-1 + 2*a + b + 2*(-a + 2*b) : ℤ) = -1 + 5*b by ring]
    rw [show (-1 + 5*b : ℤ) = 4 + 5*(b-1) by ring]
    rw [zpow_add₀ zeta_ne_zero]
    rw [show (5*(b-1) : ℤ) = 5 * (b-1) by ring, zpow_mul]
    have hz5 : zeta ^ (5:ℤ) = 1 := by
      rw [show (5:ℤ) = ((5:ℕ):ℤ) by norm_num, zpow_natCast]
      exact zeta_primitive.pow_eq_one
    simp [hz5]
  have h3 : (-1 + 2*a + b)^2 + (-a + 2*b)^2 = 5*a^2 + 5*b^2 - 4*a - 2*b + 1 := by ring
  rw [h1, h2, h3]
  ring

lemma prod_tsum (f g : ℤ → ℂ) (hf : Summable f) (hg : Summable g) :
    (∑' p : ℤ × ℤ, f p.1 * g p.2) = (∑' s, f s) * (∑' t, g t) :=
  (tsum_mul_tsum_of_summable_norm hf.norm hg.norm).symm

lemma zpow_eq_of_exp_eq {q : ℂ} {e1 e2 : ℤ} (h : e1 = e2) : q^e1 = q^e2 := by rw [h]

lemma mul_zpow_eq_of_exp_eq {a q : ℂ} {e1 e2 : ℤ} (h : e1 = e2) : a * q^e1 = a * q^e2 := by
  rw [h]

lemma lane_one (q : ℂ) (N L : ℤ) (n : ℤ) :
    lane q 1 N L n = q^(N*n^2+L*n) := by
  simp [lane]

lemma lane_neg_one (q : ℂ) (N L : ℤ) (n : ℤ) :
    lane q (-1) N L n = (-1:ℂ)^n * q^(N*n^2+L*n) := rfl

lemma classSum_zero (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    classSum q 0 = S q 1 5 0 * S q (-1) 5 0 := by
  have hA : Summable (fun a : ℤ => q^(5*a^2)) := by
    have h := lane_summable q 1 hq0 hq (Or.inl rfl) 5 0 5 5 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun a => by simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring))
  have hB : Summable (fun b : ℤ => (-1:ℂ)^b * q^(5*b^2)) := by
    have h := lane_summable q (-1) hq0 hq (Or.inr rfl) 5 0 5 5 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun b => by simp only [lane] <;> (congr 2 <;> ring))
  have hS1 : S q 1 5 0 = ∑' a : ℤ, q^(5*a^2) := by
    unfold S; apply tsum_congr; intro a; simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring)
  have hS2 : S q (-1) 5 0 = ∑' b : ℤ, (-1:ℂ)^b * q^(5*b^2) := by
    unfold S; apply tsum_congr; intro b; simp only [lane] <;> (congr 2 <;> ring)
  rw [hS1, hS2, ← prod_tsum _ _ hA hB]
  unfold classSum
  apply tsum_congr
  rintro ⟨a,b⟩
  rw [tw_class0, zpow_add₀ hq0]
  ring

lemma classSum_one (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    classSum q 1 = (-zeta * q) * (S q 1 5 4 * S q (-1) 5 2) := by
  have hA : Summable (fun a : ℤ => q^(5*a^2+4*a)) := by
    have h := lane_summable q 1 hq0 hq (Or.inl rfl) 5 4 9 1 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun a => by simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring))
  have hB : Summable (fun b : ℤ => (-1:ℂ)^b * q^(5*b^2+2*b)) := by
    have h := lane_summable q (-1) hq0 hq (Or.inr rfl) 5 2 7 3 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun b => by simp only [lane] <;> (congr 2 <;> ring))
  have hS1 : S q 1 5 4 = ∑' a : ℤ, q^(5*a^2+4*a) := by
    unfold S; apply tsum_congr; intro a; simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring)
  have hS2 : S q (-1) 5 2 = ∑' b : ℤ, (-1:ℂ)^b * q^(5*b^2+2*b) := by
    unfold S; apply tsum_congr; intro b; simp only [lane] <;> (congr 2 <;> ring)
  rw [hS1, hS2, ← prod_tsum _ _ hA hB, ← tsum_mul_left]
  unfold classSum
  apply tsum_congr
  rintro ⟨a,b⟩
  rw [tw_class1]
  have hqpow : q^(5*a^2+5*b^2+4*a+2*b+1) = q^(5*a^2+4*a) * q^(5*b^2+2*b) * q := by
    rw [show (5*a^2+5*b^2+4*a+2*b+1 : ℤ) = (5*a^2+4*a) + (5*b^2+2*b) + 1 by ring]
    rw [zpow_add₀ hq0, zpow_add₀ hq0, zpow_one]
  rw [hqpow]
  ring

lemma classSum_two (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    classSum q 2 = (zeta^2 * q) * (S q 1 5 (-2) * S q (-1) 5 4) := by
  have hA : Summable (fun a : ℤ => q^(5*a^2-2*a)) := by
    have h := lane_summable q 1 hq0 hq (Or.inl rfl) 5 (-2) 3 7 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun a => by simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring))
  have hB : Summable (fun b : ℤ => (-1:ℂ)^b * q^(5*b^2+4*b)) := by
    have h := lane_summable q (-1) hq0 hq (Or.inr rfl) 5 4 9 1 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun b => by simp only [lane] <;> (congr 2 <;> ring))
  have hS1 : S q 1 5 (-2) = ∑' a : ℤ, q^(5*a^2-2*a) := by
    unfold S; apply tsum_congr; intro a; simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring)
  have hS2 : S q (-1) 5 4 = ∑' b : ℤ, (-1:ℂ)^b * q^(5*b^2+4*b) := by
    unfold S; apply tsum_congr; intro b; simp only [lane] <;> (congr 2 <;> ring)
  rw [hS1, hS2, ← prod_tsum _ _ hA hB, ← tsum_mul_left]
  unfold classSum
  apply tsum_congr
  rintro ⟨a,b⟩
  rw [tw_class2]
  have hqpow : q^(5*a^2+5*b^2-2*a+4*b+1) = q^(5*a^2-2*a) * q^(5*b^2+4*b) * q := by
    rw [show (5*a^2+5*b^2-2*a+4*b+1 : ℤ) = (5*a^2-2*a) + (5*b^2+4*b) + 1 by ring]
    rw [zpow_add₀ hq0, zpow_add₀ hq0, zpow_one]
  rw [hqpow]
  ring

lemma classSum_three (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    classSum q 3 = (zeta^3 * q) * (S q 1 5 2 * S q (-1) 5 (-4)) := by
  have hA : Summable (fun a : ℤ => q^(5*a^2+2*a)) := by
    have h := lane_summable q 1 hq0 hq (Or.inl rfl) 5 2 7 3 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun a => by simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring))
  have hB : Summable (fun b : ℤ => (-1:ℂ)^b * q^(5*b^2-4*b)) := by
    have h := lane_summable q (-1) hq0 hq (Or.inr rfl) 5 (-4) 1 9 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun b => by simp only [lane] <;> (congr 2 <;> ring))
  have hS1 : S q 1 5 2 = ∑' a : ℤ, q^(5*a^2+2*a) := by
    unfold S; apply tsum_congr; intro a; simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring)
  have hS2 : S q (-1) 5 (-4) = ∑' b : ℤ, (-1:ℂ)^b * q^(5*b^2-4*b) := by
    unfold S; apply tsum_congr; intro b; simp only [lane] <;> (congr 2 <;> ring)
  rw [hS1, hS2, ← prod_tsum _ _ hA hB, ← tsum_mul_left]
  unfold classSum
  apply tsum_congr
  rintro ⟨a,b⟩
  rw [tw_class3]
  have hqpow : q^(5*a^2+5*b^2+2*a-4*b+1) = q^(5*a^2+2*a) * q^(5*b^2-4*b) * q := by
    rw [show (5*a^2+5*b^2+2*a-4*b+1 : ℤ) = (5*a^2+2*a) + (5*b^2-4*b) + 1 by ring]
    rw [zpow_add₀ hq0, zpow_add₀ hq0, zpow_one]
  rw [hqpow]
  ring

lemma classSum_four (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    classSum q 4 = (-zeta^4 * q) * (S q 1 5 (-4) * S q (-1) 5 (-2)) := by
  have hA : Summable (fun a : ℤ => q^(5*a^2-4*a)) := by
    have h := lane_summable q 1 hq0 hq (Or.inl rfl) 5 (-4) 1 9 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun a => by simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring))
  have hB : Summable (fun b : ℤ => (-1:ℂ)^b * q^(5*b^2-2*b)) := by
    have h := lane_summable q (-1) hq0 hq (Or.inr rfl) 5 (-2) 3 7 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun b => by simp only [lane] <;> (congr 2 <;> ring))
  have hS1 : S q 1 5 (-4) = ∑' a : ℤ, q^(5*a^2-4*a) := by
    unfold S; apply tsum_congr; intro a; simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring)
  have hS2 : S q (-1) 5 (-2) = ∑' b : ℤ, (-1:ℂ)^b * q^(5*b^2-2*b) := by
    unfold S; apply tsum_congr; intro b; simp only [lane] <;> (congr 2 <;> ring)
  rw [hS1, hS2, ← prod_tsum _ _ hA hB, ← tsum_mul_left]
  unfold classSum
  apply tsum_congr
  rintro ⟨a,b⟩
  rw [tw_class4]
  have hqpow : q^(5*a^2+5*b^2-4*a-2*b+1) = q^(5*a^2-4*a) * q^(5*b^2-2*b) * q := by
    rw [show (5*a^2+5*b^2-4*a-2*b+1 : ℤ) = (5*a^2-4*a) + (5*b^2-2*b) + 1 by ring]
    rw [zpow_add₀ hq0, zpow_add₀ hq0, zpow_one]
  rw [hqpow]
  ring

lemma norm_zeta : ‖zeta‖ = 1 := zeta_primitive.norm'_eq_one (by norm_num)

lemma norm_tw (q : ℂ) (p : ℤ × ℤ) :
    ‖tw q p‖ = ‖q‖^(p.1^2+p.2^2) := by
  unfold tw
  rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zpow, norm_zeta]
  norm_num

lemma thetaSummable_neg (q : ℂ) (hq : ‖q‖ < 1) :
    ThetaSummable (-zeta*q) (-zeta^4*q) := by
  apply thetaSummable_of_norm_mul_lt_one
  have h : (-zeta*q) * (-zeta^4*q) = q^2 := by
    calc
      (-zeta*q) * (-zeta^4*q) = zeta^5 * q^2 := by ring
      _ = q^2 := by rw [zeta_primitive.pow_eq_one, one_mul]
  rw [h, norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

lemma thetaSummable_pos (q : ℂ) (hq : ‖q‖ < 1) :
    ThetaSummable (zeta^2*q) (zeta^3*q) := by
  apply thetaSummable_of_norm_mul_lt_one
  have h : (zeta^2*q) * (zeta^3*q) = q^2 := by
    calc
      (zeta^2*q) * (zeta^3*q) = zeta^5 * q^2 := by ring
      _ = q^2 := by rw [zeta_primitive.pow_eq_one, one_mul]
  rw [h, norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

lemma tw_eq_mul (q : ℂ) (hq0 : q ≠ 0) (m n : ℤ) :
    tw q (m,n) =
      ramanujanThetaTerm (-zeta*q) (-zeta^4*q) m *
        ramanujanThetaTerm (zeta^2*q) (zeta^3*q) n := by
  rw [thetaTerm1 q hq0 m, thetaTerm2 q hq0 n, tw]
  rw [show (-1:ℂ)^m * zeta^m * q^(m^2) * (zeta^(2*n) * q^(n^2))
      = (-1)^m * (zeta^m * zeta^(2*n)) * (q^(m^2) * q^(n^2)) by ring]
  rw [← zpow_add₀ zeta_ne_zero, ← zpow_add₀ hq0]

lemma summable_tw (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable (tw q) := by
  have h1 : ThetaSummable (-zeta*q) (-zeta^4*q) := thetaSummable_neg q hq
  have h2 : ThetaSummable (zeta^2*q) (zeta^3*q) := thetaSummable_pos q hq
  have hprod : Summable (fun p : ℤ × ℤ =>
      ramanujanThetaTerm (-zeta*q) (-zeta^4*q) p.1 *
        ramanujanThetaTerm (zeta^2*q) (zeta^3*q) p.2) :=
    summable_mul_of_summable_norm h1.norm h2.norm
  exact hprod.congr (fun p => (tw_eq_mul q hq0 p.1 p.2).symm)

lemma total_tw (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' p : ℤ × ℤ, tw q p) =
      ramanujanTheta (-zeta*q) (-zeta^4*q) * ramanujanTheta (zeta^2*q) (zeta^3*q) := by
  have h1 : ThetaSummable (-zeta*q) (-zeta^4*q) := thetaSummable_neg q hq
  have h2 : ThetaSummable (zeta^2*q) (zeta^3*q) := thetaSummable_pos q hq
  rw [ramanujanTheta, ramanujanTheta]
  rw [tsum_mul_tsum_of_summable_norm h1.norm h2.norm]
  exact tsum_congr (fun z => by
    obtain ⟨m,n⟩ := z
    simpa using (tw_eq_mul q hq0 m n))

lemma total_eq (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' p : ℤ × ℤ, tw q p) = ∑' r : Fin 5, classSum q r := by
  have htw : Summable (tw q) := summable_tw q hq0 hq
  have hcomp : Summable (fun x : Fin 5 × (ℤ×ℤ) => tw q (latMap x)) :=
    (latEquiv.summable_iff (f := tw q)).mpr htw
  rw [← latEquiv.tsum_eq (tw q)]
  change (∑' x : Fin 5 × (ℤ×ℤ), tw q (latMap x)) = _
  rw [hcomp.tsum_prod]
  rfl

lemma total_classSum (q : ℂ) :
    (∑' r : Fin 5, classSum q r) =
      classSum q 0 + classSum q 1 + classSum q 2 + classSum q 3 + classSum q 4 := by
  rw [tsum_fintype]
  simp [Fin.sum_univ_succ]
  ring

/-! ## Identifying the theta lanes -/

lemma S1_0 (q : ℂ) (hq0 : q ≠ 0) :
    S q 1 5 0 = ramanujanTheta (q^5) (q^5) := by
  have h := S_eq_theta q 1 hq0 (Or.inl rfl) (5:ℤ) 0 5 5 (by norm_num) (by norm_num)
  simpa using h

lemma Sm1_0 (q : ℂ) (hq0 : q ≠ 0) :
    S q (-1) 5 0 = ramanujanTheta (-(q^5)) (-(q^5)) := by
  have h := S_eq_theta q (-1) hq0 (Or.inr rfl) (5:ℤ) 0 5 5 (by norm_num) (by norm_num)
  simpa using h

lemma S1_4 (q : ℂ) (hq0 : q ≠ 0) :
    S q 1 5 4 = ramanujanTheta (q^9) q := by
  have h := S_eq_theta q 1 hq0 (Or.inl rfl) (5:ℤ) 4 9 1 (by norm_num) (by norm_num)
  simpa using h

lemma Sm1_2 (q : ℂ) (hq0 : q ≠ 0) :
    S q (-1) 5 2 = ramanujanTheta (-(q^7)) (-(q^3)) := by
  have h := S_eq_theta q (-1) hq0 (Or.inr rfl) (5:ℤ) 2 7 3 (by norm_num) (by norm_num)
  simpa using h

lemma S1_m2 (q : ℂ) (hq0 : q ≠ 0) :
    S q 1 5 (-2) = ramanujanTheta (q^3) (q^7) := by
  have h := S_eq_theta q 1 hq0 (Or.inl rfl) (5:ℤ) (-2) 3 7 (by norm_num) (by norm_num)
  simpa using h

lemma Sm1_4 (q : ℂ) (hq0 : q ≠ 0) :
    S q (-1) 5 4 = ramanujanTheta (-(q^9)) (-q) := by
  have h := S_eq_theta q (-1) hq0 (Or.inr rfl) (5:ℤ) 4 9 1 (by norm_num) (by norm_num)
  simpa using h

lemma S1_2 (q : ℂ) (hq0 : q ≠ 0) :
    S q 1 5 2 = ramanujanTheta (q^7) (q^3) := by
  have h := S_eq_theta q 1 hq0 (Or.inl rfl) (5:ℤ) 2 7 3 (by norm_num) (by norm_num)
  simpa using h

lemma Sm1_m4 (q : ℂ) (hq0 : q ≠ 0) :
    S q (-1) 5 (-4) = ramanujanTheta (-q) (-(q^9)) := by
  have h := S_eq_theta q (-1) hq0 (Or.inr rfl) (5:ℤ) (-4) 1 9 (by norm_num) (by norm_num)
  simpa using h

lemma S1_m4 (q : ℂ) (hq0 : q ≠ 0) :
    S q 1 5 (-4) = ramanujanTheta q (q^9) := by
  have h := S_eq_theta q 1 hq0 (Or.inl rfl) (5:ℤ) (-4) 1 9 (by norm_num) (by norm_num)
  simpa using h

lemma Sm1_m2 (q : ℂ) (hq0 : q ≠ 0) :
    S q (-1) 5 (-2) = ramanujanTheta (-(q^3)) (-(q^7)) := by
  have h := S_eq_theta q (-1) hq0 (Or.inr rfl) (5:ℤ) (-2) 3 7 (by norm_num) (by norm_num)
  simpa using h

/-- The twisted lattice dissection (L3.6 of `.goedel/route-1_7_2.md`). -/
theorem lattice_dissection (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ramanujanTheta (-zeta*q) (-zeta^4*q) * ramanujanTheta (zeta^2*q) (zeta^3*q) =
      ramanujanTheta (q^5) (q^5) * ramanujanTheta (-(q^5)) (-(q^5))
      + alpha * q * ramanujanTheta q (q^9) * ramanujanTheta (-(q^3)) (-(q^7))
      - beta * q * ramanujanTheta (q^3) (q^7) * ramanujanTheta (-q) (-(q^9)) := by
  have h1 := total_tw q hq0 hq
  have h2 := total_eq q hq0 hq
  have h3 := total_classSum q
  rw [← h1, h2, h3]
  rw [classSum_zero q hq0 hq, classSum_one q hq0 hq, classSum_two q hq0 hq,
    classSum_three q hq0 hq, classSum_four q hq0 hq]
  rw [S1_0 q hq0, Sm1_0 q hq0, S1_4 q hq0, Sm1_2 q hq0, S1_m2 q hq0,
    Sm1_4 q hq0, S1_2 q hq0, Sm1_m4 q hq0, S1_m4 q hq0, Sm1_m2 q hq0]
  have hs1 : ramanujanTheta (q^9) q = ramanujanTheta q (q^9) :=
    RNotes.P2M.PartI.Lemma124.ramanujanTheta_swap' _ _
  have hs2 : ramanujanTheta (-(q^7)) (-(q^3)) = ramanujanTheta (-(q^3)) (-(q^7)) :=
    RNotes.P2M.PartI.Lemma124.ramanujanTheta_swap' _ _
  have hs3 : ramanujanTheta (q^7) (q^3) = ramanujanTheta (q^3) (q^7) :=
    RNotes.P2M.PartI.Lemma124.ramanujanTheta_swap' _ _
  have hs4 : ramanujanTheta (-q) (-(q^9)) = ramanujanTheta (-(q^9)) (-q) :=
    RNotes.P2M.PartI.Lemma124.ramanujanTheta_swap' _ _
  rw [hs1, hs2, hs3, hs4]
  have hz1 := zeta_sum_14
  have hz2 := zeta_sum_23
  linear_combination (-(q * (ramanujanTheta q (q^9) * ramanujanTheta (-(q^3)) (-(q^7))))) * hz1
    + (q * (ramanujanTheta (q^3) (q^7) * ramanujanTheta (-(q^9)) (-q))) * hz2

end RamanujanLostNotebook.PartI


