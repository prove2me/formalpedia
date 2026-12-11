-- Prove2me | Definitions.hex_1b.hex_27.Def_RNotes_P2M_PartI_entry_1_7_2_p01_aux
-- name    : RNotes_P2M_PartI_entry_1_7_2_p01_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T15:41:37.55452+00:00
-- url     : https://prove2.me/theorems/1b278d15-e206-526a-9a22-ce011ca82434
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_7_2_p01_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_7_2_p01_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 112 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_7_2_p01_aux of the rnote repository at latest.

import Definitions.hex_df.hex_d8.Def_RNotes_P2M_PartI_entry_1_7_2_lattice
import Definitions.hex_2c.hex_dd.Def_RNotes_PartII_Chapter02_Entry_2_3_4
import Definitions.hex_c8.hex_1f.Def_RNotes_P2M_PartI_entry_1_9_3_p01_aux
import Definitions.hex_3b.hex_fb.Def_RNotes_P2M_PartI_entry_1_7_2_p03_aux
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# The twisted lattice dissection for Entry 1.7.2, items (i) and (ii)

The product `f(-ξ q, -ξ^4 q) * f(ξ^2 q^2, ξ^3)` (ξ a primitive 5th root of unity) is the
double sum `Σ_{m,n} (-1)^m ξ^{m+2n} q^{m²+n²+n}`.  We split ℤ² into the five classes
`m+2n ≡ r (mod 5)` with class `r` parameterized by `(a,b) ↦ rep_r + a·(2,-1) + b·(1,2)`,
where the representatives are `(0,0), (1,0), (-1,-1), (0,-1), (-1,0)`.

The class sums are `W₀, ξ W₃, ξ² W₃, ξ³ W₀, ξ⁴ W₁` where
`W₀ = f(q⁴,q⁶) f(-q³,-q⁷)`, `W₃ = -q f(q²,q⁸) f(-q,-q⁹)` and
`W₁ = -2 q ψ(q¹⁰) φ(-q⁵)`.
-/
namespace RamanujanLostNotebook.PartI
open Filter Topology RNotes
open RNotes.PartI.Chapter02.Euler251Lattice
open scoped BigOperators

/-- The class representatives `(r₁,r₂)` for the lattice `m+2n ≡ r (mod 5)`. -/
def latRep2 : Fin 5 → ℤ × ℤ := ![(0,0), (1,0), (-1,-1), (0,-1), (-1,0)]

/-- The lattice map `(r,a,b) ↦ (r₁ + 2a + b, r₂ - a + 2b)`. -/
def latMap2 (x : Fin 5 × (ℤ × ℤ)) : ℤ × ℤ :=
  ((latRep2 x.1).1 + 2*x.2.1 + x.2.2, (latRep2 x.1).2 - x.2.1 + 2*x.2.2)

/-- The class of `(m,n)` is `(m+2n) mod 5`. -/
def latRes2 (p : ℤ × ℤ) : Fin 5 :=
  ⟨((p.1 + 2*p.2) % 5).toNat, by
    have h0 := Int.emod_nonneg (p.1 + 2*p.2) (by norm_num : (5:ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos (p.1 + 2*p.2) (by norm_num : (0:ℤ) < 5)
    omega⟩

/-- The inverse of `latMap2`. -/
def latInv2 (p : ℤ × ℤ) : Fin 5 × (ℤ × ℤ) :=
  let r := latRes2 p
  (r, ((2*p.1 - p.2 + (latRep2 r).2 - 2*(latRep2 r).1) / 5,
       (p.1 + 2*p.2 - (latRep2 r).1 - 2*(latRep2 r).2) / 5))

lemma latRep2_zero : latRep2 0 = (0,0) := by simp [latRep2]
lemma latRep2_one : latRep2 1 = (1,0) := by simp [latRep2]
lemma latRep2_two : latRep2 2 = (-1,-1) := by simp [latRep2]
lemma latRep2_three : latRep2 3 = (0,-1) := by simp [latRep2]
lemma latRep2_four : latRep2 4 = (-1,0) := by simp [latRep2]

lemma latRep2_val (r : Fin 5) :
    (latRep2 r).1 + 2*(latRep2 r).2 = (r.val : ℤ) - 5 * (if r.val ≥ 2 then 1 else 0) := by
  fin_cases r <;> simp [latRep2]

/-- `latMap2` is injective. -/
lemma latMap2_injective : Function.Injective latMap2 := by
  rintro ⟨r, a, b⟩ ⟨r', a', b'⟩ h
  have h1 : (latRep2 r).1 + 2*a + b = (latRep2 r').1 + 2*a' + b' := by
    simpa [latMap2] using congrArg Prod.fst h
  have h2 : (latRep2 r).2 - a + 2*b = (latRep2 r').2 - a' + 2*b' := by
    simpa [latMap2] using congrArg Prod.snd h
  have hc : (latRep2 r).1 + 2*(latRep2 r).2 + 5*b =
      (latRep2 r').1 + 2*(latRep2 r').2 + 5*b' := by linarith
  have hc' : ((r.val : ℤ) - 5 * (if r.val ≥ 2 then 1 else 0)) + 5*b =
      ((r'.val : ℤ) - 5 * (if r'.val ≥ 2 then 1 else 0)) + 5*b' := by
    rw [← latRep2_val r, ← latRep2_val r']; exact hc
  have hr : r = r' := by
    have hlt : r.val < 5 := r.isLt
    have hlt' : r'.val < 5 := r'.isLt
    omega
  cases hr
  simp only [Prod.mk.injEq, eq_self_iff_true, true_and]
  constructor <;> omega

/-- `latMap2` is surjective. -/
lemma latMap2_surjective : Function.Surjective latMap2 := by
  intro p
  refine ⟨latInv2 p, ?_⟩
  rcases p with ⟨m, n⟩
  have h0 : 0 ≤ (m + 2*n) % 5 := Int.emod_nonneg _ (by norm_num)
  have hm : (m + 2*n) % 5 = ((latRes2 (m,n)).val : ℤ) := by
    rw [show (latRes2 (m,n)).val = ((m + 2*n) % 5).toNat from rfl,
      Int.toNat_of_nonneg h0]
  generalize h : latRes2 (m,n) = r
  fin_cases r
  · have hm0 : (m + 2*n) % 5 = 0 := by simp [hm, h]
    simp only [latMap2, latInv2, h, latRep2, Prod.mk.injEq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] at hm0 ⊢
    constructor <;> norm_num <;> omega
  · have hm1 : (m + 2*n) % 5 = 1 := by simp [hm, h]
    simp only [latMap2, latInv2, h, latRep2, Prod.mk.injEq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] at hm1 ⊢
    constructor <;> norm_num <;> omega
  · have hm2 : (m + 2*n) % 5 = 2 := by simp [hm, h]
    simp only [latMap2, latInv2, h, latRep2, Prod.mk.injEq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] at hm2 ⊢
    constructor <;> norm_num <;> omega
  · have hm3 : (m + 2*n) % 5 = 3 := by simp [hm, h]
    simp only [latMap2, latInv2, h, latRep2, Prod.mk.injEq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] at hm3 ⊢
    constructor <;> norm_num <;> omega
  · have hm4 : (m + 2*n) % 5 = 4 := by simp [hm, h]
    simp only [latMap2, latInv2, h, latRep2, Prod.mk.injEq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] at hm4 ⊢
    constructor <;> norm_num <;> omega

/-- The twisted lattice equivalence. -/
noncomputable def latEquiv2 : (Fin 5 × (ℤ × ℤ)) ≃ (ℤ × ℤ) :=
  Equiv.ofBijective latMap2 ⟨latMap2_injective, latMap2_surjective⟩

/-- The twisted weight `(-1)^m ξ^{m+2n} q^{m²+n²+n}`. -/
noncomputable def tw2 (q ξ : ℂ) (p : ℤ × ℤ) : ℂ :=
  (-1:ℂ)^p.1 * ξ^(p.1 + 2*p.2) * q^(p.1^2 + p.2^2 + p.2)

/-- The sum over the class `m+2n ≡ r (mod 5)`. -/
noncomputable def classSum2 (q ξ : ℂ) (r : Fin 5) : ℂ :=
  ∑' ab : ℤ × ℤ, tw2 q ξ (latMap2 (r, ab))

lemma tw2_class0 (q ξ : ℂ) (hξ5 : ξ^5 = 1) (a b : ℤ) :
    tw2 q ξ (latMap2 (0, (a,b))) = (-1:ℂ)^b * q^(5*a^2 + 5*b^2 - a + 2*b) := by
  have hξ0 : ξ ≠ 0 := by rintro rfl; norm_num at hξ5
  have hz5 : ξ ^ (5:ℤ) = 1 := by
    rw [show (5:ℤ) = ((5:ℕ):ℤ) by norm_num, zpow_natCast]; exact hξ5
  have hm : latMap2 (0, (a,b)) = (2*a+b, -a+2*b) := by simp [latMap2, latRep2_zero]
  rw [hm]
  change (-1:ℂ)^(2*a+b) * ξ^(2*a+b + 2*(-a+2*b)) *
    q^((2*a+b)^2 + (-a+2*b)^2 + (-a+2*b)) = (-1:ℂ)^b * q^(5*a^2 + 5*b^2 - a + 2*b)
  have h1 : (-1:ℂ)^(2*a + b) = (-1)^b := by
    rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
    rw [show (2*a : ℤ) = 2 * a by ring, zpow_mul]
    norm_num
  have h2 : ξ^(2*a+b + 2*(-a+2*b)) = 1 := by
    rw [show (2*a+b + 2*(-a+2*b) : ℤ) = 5*b by ring]
    simp [show (5*b : ℤ) = 5 * b by ring, zpow_mul, hz5]
  have h3 : (2*a+b)^2 + (-a+2*b)^2 + (-a+2*b) = 5*a^2 + 5*b^2 - a + 2*b := by ring
  rw [h1, h2, h3]; simp

lemma tw2_class1 (q ξ : ℂ) (hξ5 : ξ^5 = 1) (a b : ℤ) :
    tw2 q ξ (latMap2 (1, (a,b))) =
      -((-1:ℂ)^b) * ξ * q^(5*a^2 + 5*b^2 + 3*a + 4*b + 1) := by
  have hξ0 : ξ ≠ 0 := by rintro rfl; norm_num at hξ5
  have hz5 : ξ ^ (5:ℤ) = 1 := by
    rw [show (5:ℤ) = ((5:ℕ):ℤ) by norm_num, zpow_natCast]; exact hξ5
  have hm : latMap2 (1, (a,b)) = (1+2*a+b, -a+2*b) := by simp [latMap2, latRep2_one]
  rw [hm]
  change (-1:ℂ)^(1+2*a+b) * ξ^(1+2*a+b + 2*(-a+2*b)) *
    q^((1+2*a+b)^2 + (-a+2*b)^2 + (-a+2*b)) =
      -((-1:ℂ)^b) * ξ * q^(5*a^2 + 5*b^2 + 3*a + 4*b + 1)
  have h1 : (-1:ℂ)^(1 + 2*a + b) = -((-1)^b) := by
    rw [show (1 + 2*a + b : ℤ) = 1 + (2*a + b) by ring]
    rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0), zpow_one]
    have h2 : (-1:ℂ)^(2*a + b) = (-1)^b := by
      rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
      rw [show (2*a : ℤ) = 2 * a by ring, zpow_mul]
      norm_num
    rw [h2]; ring
  have h2 : ξ^(1+2*a+b + 2*(-a+2*b)) = ξ := by
    rw [show (1+2*a+b + 2*(-a+2*b) : ℤ) = 1 + 5*b by ring, zpow_add₀ hξ0, zpow_one]
    simp [show (5*b : ℤ) = 5 * b by ring, zpow_mul, hz5]
  have h3 : (1+2*a+b)^2 + (-a+2*b)^2 + (-a+2*b) =
      5*a^2 + 5*b^2 + 3*a + 4*b + 1 := by ring
  rw [h1, h2, h3]

lemma tw2_class2 (q ξ : ℂ) (hξ5 : ξ^5 = 1) (a b : ℤ) :
    tw2 q ξ (latMap2 (2, (a,b))) =
      -((-1:ℂ)^b) * ξ^2 * q^(5*a^2 + 5*b^2 - 3*a - 4*b + 1) := by
  have hξ0 : ξ ≠ 0 := by rintro rfl; norm_num at hξ5
  have hz5 : ξ ^ (5:ℤ) = 1 := by
    rw [show (5:ℤ) = ((5:ℕ):ℤ) by norm_num, zpow_natCast]; exact hξ5
  have hm : latMap2 (2, (a,b)) = (-1+2*a+b, -1-a+2*b) := by simp [latMap2, latRep2_two]
  rw [hm]
  change (-1:ℂ)^(-1+2*a+b) * ξ^(-1+2*a+b + 2*(-1-a+2*b)) *
    q^((-1+2*a+b)^2 + (-1-a+2*b)^2 + (-1-a+2*b)) =
      -((-1:ℂ)^b) * ξ^2 * q^(5*a^2 + 5*b^2 - 3*a - 4*b + 1)
  have h1 : (-1:ℂ)^(-1 + 2*a + b) = -((-1)^b) := by
    rw [show (-1 + 2*a + b : ℤ) = -1 + (2*a + b) by ring]
    rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
    rw [show (-1:ℤ) = (-(1:ℤ)) by ring, zpow_neg, zpow_one]
    have h2 : (-1:ℂ)^(2*a + b) = (-1)^b := by
      rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
      rw [show (2*a : ℤ) = 2 * a by ring, zpow_mul]
      norm_num
    rw [h2]; ring
  have h2 : ξ^(-1+2*a+b + 2*(-1-a+2*b)) = ξ^2 := by
    rw [show (-1+2*a+b + 2*(-1-a+2*b) : ℤ) = 2 + 5*(b-1) by ring, zpow_add₀ hξ0]
    simp [show (5*(b-1) : ℤ) = 5 * (b-1) by ring, zpow_mul, hz5]
  have h3 : (-1+2*a+b)^2 + (-1-a+2*b)^2 + (-1-a+2*b) =
      5*a^2 + 5*b^2 - 3*a - 4*b + 1 := by ring
  rw [h1, h2, h3]

lemma tw2_class3 (q ξ : ℂ) (hξ5 : ξ^5 = 1) (a b : ℤ) :
    tw2 q ξ (latMap2 (3, (a,b))) =
      ((-1:ℂ)^b) * ξ^3 * q^(5*a^2 + 5*b^2 + a - 2*b) := by
  have hξ0 : ξ ≠ 0 := by rintro rfl; norm_num at hξ5
  have hz5 : ξ ^ (5:ℤ) = 1 := by
    rw [show (5:ℤ) = ((5:ℕ):ℤ) by norm_num, zpow_natCast]; exact hξ5
  have hm : latMap2 (3, (a,b)) = (2*a+b, -1-a+2*b) := by simp [latMap2, latRep2_three]
  rw [hm]
  change (-1:ℂ)^(2*a+b) * ξ^(2*a+b + 2*(-1-a+2*b)) *
    q^((2*a+b)^2 + (-1-a+2*b)^2 + (-1-a+2*b)) =
      ((-1:ℂ)^b) * ξ^3 * q^(5*a^2 + 5*b^2 + a - 2*b)
  have h1 : (-1:ℂ)^(2*a + b) = (-1)^b := by
    rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
    rw [show (2*a : ℤ) = 2 * a by ring, zpow_mul]
    norm_num
  have h2 : ξ^(2*a+b + 2*(-1-a+2*b)) = ξ^3 := by
    rw [show (2*a+b + 2*(-1-a+2*b) : ℤ) = 3 + 5*(b-1) by ring, zpow_add₀ hξ0]
    simp [show (5*(b-1) : ℤ) = 5 * (b-1) by ring, zpow_mul, hz5]
  have h3 : (2*a+b)^2 + (-1-a+2*b)^2 + (-1-a+2*b) =
      5*a^2 + 5*b^2 + a - 2*b := by ring
  rw [h1, h2, h3]

lemma tw2_class4 (q ξ : ℂ) (hξ5 : ξ^5 = 1) (a b : ℤ) :
    tw2 q ξ (latMap2 (4, (a,b))) =
      -((-1:ℂ)^b) * ξ^4 * q^(5*a^2 + 5*b^2 - 5*a + 1) := by
  have hξ0 : ξ ≠ 0 := by rintro rfl; norm_num at hξ5
  have hz5 : ξ ^ (5:ℤ) = 1 := by
    rw [show (5:ℤ) = ((5:ℕ):ℤ) by norm_num, zpow_natCast]; exact hξ5
  have hm : latMap2 (4, (a,b)) = (-1+2*a+b, -a+2*b) := by simp [latMap2, latRep2_four]
  rw [hm]
  change (-1:ℂ)^(-1+2*a+b) * ξ^(-1+2*a+b + 2*(-a+2*b)) *
    q^((-1+2*a+b)^2 + (-a+2*b)^2 + (-a+2*b)) =
      -((-1:ℂ)^b) * ξ^4 * q^(5*a^2 + 5*b^2 - 5*a + 1)
  have h1 : (-1:ℂ)^(-1 + 2*a + b) = -((-1)^b) := by
    rw [show (-1 + 2*a + b : ℤ) = -1 + (2*a + b) by ring]
    rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
    rw [show (-1:ℤ) = (-(1:ℤ)) by ring, zpow_neg, zpow_one]
    have h2 : (-1:ℂ)^(2*a + b) = (-1)^b := by
      rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
      rw [show (2*a : ℤ) = 2 * a by ring, zpow_mul]
      norm_num
    rw [h2]; ring
  have h2 : ξ^(-1+2*a+b + 2*(-a+2*b)) = ξ^4 := by
    rw [show (-1+2*a+b + 2*(-a+2*b) : ℤ) = 4 + 5*(b-1) by ring, zpow_add₀ hξ0]
    simp [show (5*(b-1) : ℤ) = 5 * (b-1) by ring, zpow_mul, hz5]
  have h3 : (-1+2*a+b)^2 + (-a+2*b)^2 + (-a+2*b) =
      5*a^2 + 5*b^2 - 5*a + 1 := by ring
  rw [h1, h2, h3]

/-! ## The class sums as products of one-dimensional lanes -/

lemma classSum2_zero (q ξ : ℂ) (hξ5 : ξ^5 = 1) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    classSum2 q ξ 0 = S q 1 5 (-1) * S q (-1) 5 2 := by
  have hA : Summable (fun a : ℤ => q^(5*a^2 - a)) := by
    have h := lane_summable q 1 hq0 hq (Or.inl rfl) 5 (-1) 4 6 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun a => by simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring))
  have hB : Summable (fun b : ℤ => (-1:ℂ)^b * q^(5*b^2 + 2*b)) := by
    have h := lane_summable q (-1) hq0 hq (Or.inr rfl) 5 2 7 3 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun b => by simp only [lane] <;> (congr 2 <;> ring))
  have hS1 : S q 1 5 (-1) = ∑' a : ℤ, q^(5*a^2 - a) := by
    unfold S; apply tsum_congr; intro a; simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring)
  have hS2 : S q (-1) 5 2 = ∑' b : ℤ, (-1:ℂ)^b * q^(5*b^2 + 2*b) := by
    unfold S; apply tsum_congr; intro b; simp only [lane] <;> (congr 2 <;> ring)
  rw [hS1, hS2, ← prod_tsum _ _ hA hB]
  unfold classSum2
  apply tsum_congr
  rintro ⟨a,b⟩
  rw [tw2_class0 q ξ hξ5,
    show (5*a^2 + 5*b^2 - a + 2*b : ℤ) = (5*a^2 - a) + (5*b^2 + 2*b) by ring,
    zpow_add₀ hq0]
  ring

lemma classSum2_one (q ξ : ℂ) (hξ5 : ξ^5 = 1) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    classSum2 q ξ 1 = (-ξ * q) * (S q 1 5 3 * S q (-1) 5 4) := by
  have hA : Summable (fun a : ℤ => q^(5*a^2 + 3*a)) := by
    have h := lane_summable q 1 hq0 hq (Or.inl rfl) 5 3 8 2 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun a => by simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring))
  have hB : Summable (fun b : ℤ => (-1:ℂ)^b * q^(5*b^2 + 4*b)) := by
    have h := lane_summable q (-1) hq0 hq (Or.inr rfl) 5 4 9 1 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun b => by simp only [lane] <;> (congr 2 <;> ring))
  have hS1 : S q 1 5 3 = ∑' a : ℤ, q^(5*a^2 + 3*a) := by
    unfold S; apply tsum_congr; intro a; simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring)
  have hS2 : S q (-1) 5 4 = ∑' b : ℤ, (-1:ℂ)^b * q^(5*b^2 + 4*b) := by
    unfold S; apply tsum_congr; intro b; simp only [lane] <;> (congr 2 <;> ring)
  rw [hS1, hS2, ← prod_tsum _ _ hA hB, ← tsum_mul_left]
  unfold classSum2
  apply tsum_congr
  rintro ⟨a,b⟩
  rw [tw2_class1 q ξ hξ5,
    show (5*a^2 + 5*b^2 + 3*a + 4*b + 1 : ℤ) = (5*a^2 + 3*a) + (5*b^2 + 4*b) + 1 by ring,
    zpow_add₀ hq0, zpow_add₀ hq0, zpow_one]
  ring

lemma classSum2_two (q ξ : ℂ) (hξ5 : ξ^5 = 1) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    classSum2 q ξ 2 = (-ξ^2 * q) * (S q 1 5 (-3) * S q (-1) 5 (-4)) := by
  have hA : Summable (fun a : ℤ => q^(5*a^2 - 3*a)) := by
    have h := lane_summable q 1 hq0 hq (Or.inl rfl) 5 (-3) 2 8 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun a => by simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring))
  have hB : Summable (fun b : ℤ => (-1:ℂ)^b * q^(5*b^2 - 4*b)) := by
    have h := lane_summable q (-1) hq0 hq (Or.inr rfl) 5 (-4) 1 9 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun b => by simp only [lane] <;> (congr 2 <;> ring))
  have hS1 : S q 1 5 (-3) = ∑' a : ℤ, q^(5*a^2 - 3*a) := by
    unfold S; apply tsum_congr; intro a; simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring)
  have hS2 : S q (-1) 5 (-4) = ∑' b : ℤ, (-1:ℂ)^b * q^(5*b^2 - 4*b) := by
    unfold S; apply tsum_congr; intro b; simp only [lane] <;> (congr 2 <;> ring)
  rw [hS1, hS2, ← prod_tsum _ _ hA hB, ← tsum_mul_left]
  unfold classSum2
  apply tsum_congr
  rintro ⟨a,b⟩
  rw [tw2_class2 q ξ hξ5,
    show (5*a^2 + 5*b^2 - 3*a - 4*b + 1 : ℤ) = (5*a^2 - 3*a) + (5*b^2 - 4*b) + 1 by ring,
    zpow_add₀ hq0, zpow_add₀ hq0, zpow_one]
  ring

lemma classSum2_three (q ξ : ℂ) (hξ5 : ξ^5 = 1) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    classSum2 q ξ 3 = ξ^3 * (S q 1 5 1 * S q (-1) 5 (-2)) := by
  have hA : Summable (fun a : ℤ => q^(5*a^2 + a)) := by
    have h := lane_summable q 1 hq0 hq (Or.inl rfl) 5 1 6 4 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun a => by simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring))
  have hB : Summable (fun b : ℤ => (-1:ℂ)^b * q^(5*b^2 - 2*b)) := by
    have h := lane_summable q (-1) hq0 hq (Or.inr rfl) 5 (-2) 3 7 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun b => by simp only [lane] <;> (congr 2 <;> ring))
  have hS1 : S q 1 5 1 = ∑' a : ℤ, q^(5*a^2 + a) := by
    unfold S; apply tsum_congr; intro a; simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring)
  have hS2 : S q (-1) 5 (-2) = ∑' b : ℤ, (-1:ℂ)^b * q^(5*b^2 - 2*b) := by
    unfold S; apply tsum_congr; intro b; simp only [lane] <;> (congr 2 <;> ring)
  rw [hS1, hS2, ← prod_tsum _ _ hA hB, ← tsum_mul_left]
  unfold classSum2
  apply tsum_congr
  rintro ⟨a,b⟩
  rw [tw2_class3 q ξ hξ5,
    show (5*a^2 + 5*b^2 + a - 2*b : ℤ) = (5*a^2 + a) + (5*b^2 - 2*b) by ring,
    zpow_add₀ hq0]
  ring

lemma classSum2_four (q ξ : ℂ) (hξ5 : ξ^5 = 1) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    classSum2 q ξ 4 = (-ξ^4 * q) * (S q 1 5 (-5) * S q (-1) 5 0) := by
  have hA : Summable (fun a : ℤ => q^(5*a^2 - 5*a)) := by
    have h := lane_summable q 1 hq0 hq (Or.inl rfl) 5 (-5) 0 10 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun a => by simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring))
  have hB : Summable (fun b : ℤ => (-1:ℂ)^b * q^(5*b^2)) := by
    have h := lane_summable q (-1) hq0 hq (Or.inr rfl) 5 0 5 5 (by norm_num) (by norm_num) (by decide)
    exact h.congr (fun b => by simp only [lane] <;> (congr 2 <;> ring))
  have hS1 : S q 1 5 (-5) = ∑' a : ℤ, q^(5*a^2 - 5*a) := by
    unfold S; apply tsum_congr; intro a; simp only [lane, one_zpow, one_mul] <;> (congr 1 <;> ring)
  have hS2 : S q (-1) 5 0 = ∑' b : ℤ, (-1:ℂ)^b * q^(5*b^2) := by
    unfold S; apply tsum_congr; intro b; simp only [lane] <;> (congr 2 <;> ring)
  rw [hS1, hS2, ← prod_tsum _ _ hA hB, ← tsum_mul_left]
  unfold classSum2
  apply tsum_congr
  rintro ⟨a,b⟩
  rw [tw2_class4 q ξ hξ5,
    show (5*a^2 + 5*b^2 - 5*a + 1 : ℤ) = (5*a^2 - 5*a) + (5*b^2) + 1 by ring,
    zpow_add₀ hq0, zpow_add₀ hq0, zpow_one]
  ring

/-! ## Identifying the theta lanes -/

lemma S2_1m1 (q : ℂ) (hq0 : q ≠ 0) :
    S q 1 5 (-1) = RNotes.ramanujanTheta (q^4) (q^6) := by
  have h := S_eq_theta q 1 hq0 (Or.inl rfl) (5:ℤ) (-1) 4 6 (by norm_num) (by norm_num)
  simpa using h

lemma S2_m1_2 (q : ℂ) (hq0 : q ≠ 0) :
    S q (-1) 5 2 = RNotes.ramanujanTheta (-(q^7)) (-(q^3)) := by
  have h := S_eq_theta q (-1) hq0 (Or.inr rfl) (5:ℤ) 2 7 3 (by norm_num) (by norm_num)
  simpa using h

lemma S2_1_3 (q : ℂ) (hq0 : q ≠ 0) :
    S q 1 5 3 = RNotes.ramanujanTheta (q^8) (q^2) := by
  have h := S_eq_theta q 1 hq0 (Or.inl rfl) (5:ℤ) 3 8 2 (by norm_num) (by norm_num)
  simpa using h

lemma S2_m1_4 (q : ℂ) (hq0 : q ≠ 0) :
    S q (-1) 5 4 = RNotes.ramanujanTheta (-(q^9)) (-q) := by
  have h := S_eq_theta q (-1) hq0 (Or.inr rfl) (5:ℤ) 4 9 1 (by norm_num) (by norm_num)
  simpa using h

lemma S2_1m3 (q : ℂ) (hq0 : q ≠ 0) :
    S q 1 5 (-3) = RNotes.ramanujanTheta (q^2) (q^8) := by
  have h := S_eq_theta q 1 hq0 (Or.inl rfl) (5:ℤ) (-3) 2 8 (by norm_num) (by norm_num)
  simpa using h

lemma S2_m1m4 (q : ℂ) (hq0 : q ≠ 0) :
    S q (-1) 5 (-4) = RNotes.ramanujanTheta (-q) (-(q^9)) := by
  have h := S_eq_theta q (-1) hq0 (Or.inr rfl) (5:ℤ) (-4) 1 9 (by norm_num) (by norm_num)
  simpa using h

lemma S2_1_1 (q : ℂ) (hq0 : q ≠ 0) :
    S q 1 5 1 = RNotes.ramanujanTheta (q^6) (q^4) := by
  have h := S_eq_theta q 1 hq0 (Or.inl rfl) (5:ℤ) 1 6 4 (by norm_num) (by norm_num)
  simpa using h

lemma S2_m1m2 (q : ℂ) (hq0 : q ≠ 0) :
    S q (-1) 5 (-2) = RNotes.ramanujanTheta (-(q^3)) (-(q^7)) := by
  have h := S_eq_theta q (-1) hq0 (Or.inr rfl) (5:ℤ) (-2) 3 7 (by norm_num) (by norm_num)
  simpa using h

lemma S2_1m5 (q : ℂ) (hq0 : q ≠ 0) :
    S q 1 5 (-5) = RNotes.ramanujanTheta (1 : ℂ) (q^10) := by
  have h := S_eq_theta q 1 hq0 (Or.inl rfl) (5:ℤ) (-5) 0 10 (by norm_num) (by norm_num)
  simpa using h

lemma S2_m1_0 (q : ℂ) (hq0 : q ≠ 0) :
    S q (-1) 5 0 = RNotes.ramanujanTheta (-(q^5)) (-(q^5)) := by
  have h := S_eq_theta q (-1) hq0 (Or.inr rfl) (5:ℤ) 0 5 5 (by norm_num) (by norm_num)
  simpa using h

/-! ## Termwise identification and summability -/

lemma two_mul_thetaForwardInteger' (n : ℤ) : 2 * thetaForwardInteger n = n^2 + n := by
  rw [thetaForwardInteger]
  have h : 2 * (n*(n+1)/2) = n*(n+1) := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel (by simpa [mul_comm] using Int.two_dvd_mul_add_one n)
  rw [h]; ring

lemma two_mul_thetaBackwardInteger' (n : ℤ) : 2 * thetaBackwardInteger n = n^2 - n := by
  rw [thetaBackwardInteger]
  have h : 2 * (n*(n-1)/2) = n*(n-1) := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel (by simpa [mul_comm] using Int.two_dvd_mul_add_one (n-1))
  rw [h]; ring

lemma thetaTerm1' (q ξ : ℂ) (hq : q ≠ 0) (hξ5 : ξ^5 = 1) (m : ℤ) :
    ramanujanThetaTerm (-ξ*q) (-ξ^4*q) m =
      (-1:ℂ)^m * ξ^m * q^(m^2) := by
  have hξ0 : ξ ≠ 0 := by rintro rfl; norm_num at hξ5
  have hz5 : ξ ^ (5:ℤ) = 1 := by
    rw [show (5:ℤ) = ((5:ℕ):ℤ) by norm_num, zpow_natCast]; exact hξ5
  rw [ramanujanThetaTerm]
  rw [← zpow_natCast (-ξ*q) (thetaForwardExponent m),
      ← zpow_natCast (-ξ^4*q) (thetaBackwardExponent m)]
  have hF : (-ξ*q)^((thetaForwardExponent m : ℕ) : ℤ) =
      (-1:ℂ)^((thetaForwardExponent m : ℕ) : ℤ) * ξ^((thetaForwardExponent m : ℕ) : ℤ) *
        q^((thetaForwardExponent m : ℕ) : ℤ) := by
    rw [show -ξ*q = (-1) * (ξ * q) by ring, mul_zpow, mul_zpow]
    ring
  have hB : (-ξ^4*q)^((thetaBackwardExponent m : ℕ) : ℤ) =
      (-1:ℂ)^((thetaBackwardExponent m : ℕ) : ℤ) * (ξ^4)^((thetaBackwardExponent m : ℕ) : ℤ) *
        q^((thetaBackwardExponent m : ℕ) : ℤ) := by
    rw [show -ξ^4*q = (-1) * (ξ^4 * q) by ring, mul_zpow, mul_zpow]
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
  have hzeta : ξ^((thetaForwardExponent m : ℕ) : ℤ) *
      (ξ^4)^((thetaBackwardExponent m : ℕ) : ℤ) = ξ^m := by
    rw [show (ξ^4)^((thetaBackwardExponent m : ℕ) : ℤ) = ξ^(4*((thetaBackwardExponent m : ℕ) : ℤ)) by
      rw [show (ξ^4 : ℂ) = ξ^(4:ℤ) from (zpow_natCast ξ 4).symm]
      rw [← zpow_mul]]
    rw [← zpow_add₀ hξ0]
    have hsum : ((thetaForwardExponent m : ℕ) : ℤ) + 4*((thetaBackwardExponent m : ℕ) : ℤ) =
        m + 5*(m*(m-1)/2) := by
      rw [thetaForwardExponent_cast, thetaBackwardExponent_cast, zeta_exp1]
    rw [hsum]
    rw [zpow_add₀ hξ0]
    rw [show (5*(m*(m-1)/2) : ℤ) = 5 * (m*(m-1)/2) by ring, zpow_mul]
    simp [hz5]
  have hqpow : q^((thetaForwardExponent m : ℕ) : ℤ) * q^((thetaBackwardExponent m : ℕ) : ℤ) = q^(m^2) := by
    rw [← zpow_add₀ hq]
    have hsum : ((thetaForwardExponent m : ℕ) : ℤ) + ((thetaBackwardExponent m : ℕ) : ℤ) = m^2 := by
      rw [thetaForwardExponent_cast, thetaBackwardExponent_cast, sum_exp]
    rw [hsum]
  calc
    (-1:ℂ)^((thetaForwardExponent m : ℕ) : ℤ) * ξ^((thetaForwardExponent m : ℕ) : ℤ) *
        q^((thetaForwardExponent m : ℕ) : ℤ) *
      ((-1:ℂ)^((thetaBackwardExponent m : ℕ) : ℤ) * (ξ^4)^((thetaBackwardExponent m : ℕ) : ℤ) *
        q^((thetaBackwardExponent m : ℕ) : ℤ))
        = ((-1)^((thetaForwardExponent m : ℕ) : ℤ) * (-1)^((thetaBackwardExponent m : ℕ) : ℤ)) *
          (ξ^((thetaForwardExponent m : ℕ) : ℤ) * (ξ^4)^((thetaBackwardExponent m : ℕ) : ℤ)) *
          (q^((thetaForwardExponent m : ℕ) : ℤ) * q^((thetaBackwardExponent m : ℕ) : ℤ)) := by ring
    _ = (-1)^m * ξ^m * q^(m^2) := by rw [hsign, hzeta, hqpow]

lemma thetaTerm2' (q ξ : ℂ) (hq : q ≠ 0) (hξ5 : ξ^5 = 1) (n : ℤ) :
    ramanujanThetaTerm (ξ^2*q^2) (ξ^3) n =
      ξ^(2*n + 5*(n*(n-1)/2)) * q^(n^2+n) := by
  have hξ0 : ξ ≠ 0 := by rintro rfl; norm_num at hξ5
  have hz5 : ξ ^ (5:ℤ) = 1 := by
    rw [show (5:ℤ) = ((5:ℕ):ℤ) by norm_num, zpow_natCast]; exact hξ5
  rw [ramanujanThetaTerm]
  rw [← zpow_natCast (ξ^2*q^2) (thetaForwardExponent n),
      ← zpow_natCast (ξ^3) (thetaBackwardExponent n)]
  have hF : (ξ^2*q^2)^((thetaForwardExponent n : ℕ) : ℤ) =
      ξ^(2*((thetaForwardExponent n : ℕ) : ℤ)) * q^(2*((thetaForwardExponent n : ℕ) : ℤ)) := by
    rw [show ξ^2*q^2 = (ξ^2) * (q^2) by ring, mul_zpow]
    rw [show (ξ^2)^((thetaForwardExponent n : ℕ) : ℤ) = ξ^(2*((thetaForwardExponent n : ℕ) : ℤ)) by
      rw [show (ξ^2 : ℂ) = ξ^(2:ℤ) from (zpow_natCast ξ 2).symm, ← zpow_mul]]
    rw [show (q^2)^((thetaForwardExponent n : ℕ) : ℤ) = q^(2*((thetaForwardExponent n : ℕ) : ℤ)) by
      rw [show (q^2 : ℂ) = q^(2:ℤ) from (zpow_natCast q 2).symm, ← zpow_mul]]
  have hB : (ξ^3)^((thetaBackwardExponent n : ℕ) : ℤ) =
      ξ^(3*((thetaBackwardExponent n : ℕ) : ℤ)) := by
    rw [show (ξ^3 : ℂ) = ξ^(3:ℤ) from (zpow_natCast ξ 3).symm]
    rw [← zpow_mul]
  rw [hF, hB]
  have hzeta : ξ^(2*((thetaForwardExponent n : ℕ) : ℤ)) *
      ξ^(3*((thetaBackwardExponent n : ℕ) : ℤ)) = ξ^(2*n + 5*(n*(n-1)/2)) := by
    rw [← zpow_add₀ hξ0]
    have hsum : 2*((thetaForwardExponent n : ℕ) : ℤ) + 3*((thetaBackwardExponent n : ℕ) : ℤ) =
        2*n + 5*(n*(n-1)/2) := by
      rw [thetaForwardExponent_cast, thetaBackwardExponent_cast, ← thetaBackwardInteger]
      nlinarith [two_mul_thetaForwardInteger' n, two_mul_thetaBackwardInteger' n]
    rw [hsum]
  have hqpow : q^(2*((thetaForwardExponent n : ℕ) : ℤ)) = q^(n^2+n) := by
    rw [thetaForwardExponent_cast]
    congr 1
    exact two_mul_thetaForwardInteger' n
  calc
    ξ^(2*((thetaForwardExponent n : ℕ) : ℤ)) * q^(2*((thetaForwardExponent n : ℕ) : ℤ)) *
      ξ^(3*((thetaBackwardExponent n : ℕ) : ℤ))
        = (ξ^(2*((thetaForwardExponent n : ℕ) : ℤ)) *
            ξ^(3*((thetaBackwardExponent n : ℕ) : ℤ))) *
          q^(2*((thetaForwardExponent n : ℕ) : ℤ)) := by ring
    _ = ξ^(2*n + 5*(n*(n-1)/2)) * q^(n^2+n) := by rw [hzeta, hqpow]

lemma tw2_eq_mul (q ξ : ℂ) (hq0 : q ≠ 0) (hξ5 : ξ^5 = 1) (m n : ℤ) :
    tw2 q ξ (m,n) =
      ramanujanThetaTerm (-ξ*q) (-ξ^4*q) m *
        ramanujanThetaTerm (ξ^2*q^2) (ξ^3) n := by
  have hξ0 : ξ ≠ 0 := by rintro rfl; norm_num at hξ5
  have hz5 : ξ ^ (5:ℤ) = 1 := by
    rw [show (5:ℤ) = ((5:ℕ):ℤ) by norm_num, zpow_natCast]; exact hξ5
  rw [thetaTerm1' q ξ hq0 hξ5 m, thetaTerm2' q ξ hq0 hξ5 n,
    show tw2 q ξ (m,n) = (-1:ℂ)^m * ξ^(m+2*n) * q^(m^2+n^2+n) from rfl]
  have hB1 : ξ^(5 * (n*(n-1)/2)) = 1 := by
    rw [zpow_mul, hz5, one_zpow]
  have hξ : ξ^(2*n) = ξ^(2*n + 5*(n*(n-1)/2)) := by
    rw [zpow_add₀ hξ0, hB1, mul_one]
  have hξ1 : ξ^(m+2*n) = ξ^m * ξ^(2*n) := zpow_add₀ hξ0 _ _
  have hq1 : q^(m^2+n^2+n) = q^(m^2) * q^(n^2+n) := by
    have h : m^2+n^2+n = m^2 + (n^2+n) := by ring
    conv_lhs => rw [h, zpow_add₀ hq0]
  rw [hξ1, hq1, hξ]
  ring

lemma thetaSummable_neg2 (q ξ : ℂ) (hξnorm : ‖ξ‖ = 1) (hq : ‖q‖ < 1) :
    ThetaSummable (-ξ*q) (-ξ^4*q) := by
  apply thetaSummable_of_norm_mul_lt_one
  have h : (-ξ*q) * (-ξ^4*q) = ξ^5 * q^2 := by ring
  rw [h]
  simp only [norm_mul, norm_pow, hξnorm, one_pow, one_mul, norm_pow]
  simpa using pow_lt_one₀ (norm_nonneg q) hq (by norm_num : (2:ℕ) ≠ 0)

lemma thetaSummable_pos2 (q ξ : ℂ) (hξnorm : ‖ξ‖ = 1) (hq : ‖q‖ < 1) :
    ThetaSummable (ξ^2*q^2) (ξ^3) := by
  apply thetaSummable_of_norm_mul_lt_one
  have h : (ξ^2*q^2) * (ξ^3) = ξ^5 * q^2 := by ring
  rw [h]
  simp only [norm_mul, norm_pow, hξnorm, one_pow, one_mul, norm_pow]
  simpa using pow_lt_one₀ (norm_nonneg q) hq (by norm_num : (2:ℕ) ≠ 0)

lemma summable_tw2 (q ξ : ℂ) (hq0 : q ≠ 0) (hξ5 : ξ^5 = 1)
    (hξnorm : ‖ξ‖ = 1) (hq : ‖q‖ < 1) :
    Summable (tw2 q ξ) := by
  have h1 : ThetaSummable (-ξ*q) (-ξ^4*q) := thetaSummable_neg2 q ξ hξnorm hq
  have h2 : ThetaSummable (ξ^2*q^2) (ξ^3) := thetaSummable_pos2 q ξ hξnorm hq
  have hprod : Summable (fun p : ℤ × ℤ =>
      ramanujanThetaTerm (-ξ*q) (-ξ^4*q) p.1 *
        ramanujanThetaTerm (ξ^2*q^2) (ξ^3) p.2) :=
    summable_mul_of_summable_norm h1.norm h2.norm
  exact hprod.congr (fun p => (tw2_eq_mul q ξ hq0 hξ5 p.1 p.2).symm)

lemma total_tw2 (q ξ : ℂ) (hq0 : q ≠ 0) (hξ5 : ξ^5 = 1)
    (hξnorm : ‖ξ‖ = 1) (hq : ‖q‖ < 1) :
    (∑' p : ℤ × ℤ, tw2 q ξ p) =
      RNotes.ramanujanTheta (-ξ*q) (-ξ^4*q) * RNotes.ramanujanTheta (ξ^2*q^2) (ξ^3) := by
  have h1 : ThetaSummable (-ξ*q) (-ξ^4*q) := thetaSummable_neg2 q ξ hξnorm hq
  have h2 : ThetaSummable (ξ^2*q^2) (ξ^3) := thetaSummable_pos2 q ξ hξnorm hq
  rw [RNotes.ramanujanTheta, RNotes.ramanujanTheta]
  rw [tsum_mul_tsum_of_summable_norm h1.norm h2.norm]
  exact tsum_congr (fun z => by
    obtain ⟨m,n⟩ := z
    simpa using (tw2_eq_mul q ξ hq0 hξ5 m n))

lemma total_eq2 (q ξ : ℂ) (hξ5 : ξ^5 = 1) (hξnorm : ‖ξ‖ = 1)
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' p : ℤ × ℤ, tw2 q ξ p) = ∑' r : Fin 5, classSum2 q ξ r := by
  have htw : Summable (tw2 q ξ) := summable_tw2 q ξ hq0 hξ5 hξnorm hq
  have hcomp : Summable (fun x : Fin 5 × (ℤ×ℤ) => tw2 q ξ (latMap2 x)) :=
    (latEquiv2.summable_iff (f := tw2 q ξ)).mpr htw
  rw [← latEquiv2.tsum_eq (tw2 q ξ)]
  change (∑' x : Fin 5 × (ℤ×ℤ), tw2 q ξ (latMap2 x)) = _
  rw [hcomp.tsum_prod]
  rfl

lemma total_classSum2 (q ξ : ℂ) :
    (∑' r : Fin 5, classSum2 q ξ r) =
      classSum2 q ξ 0 + classSum2 q ξ 1 + classSum2 q ξ 2 +
        classSum2 q ξ 3 + classSum2 q ξ 4 := by
  rw [tsum_fintype]
  simp [Fin.sum_univ_succ]
  ring


/-! ## Abbreviations for Entry 1.7.2 (i) and (ii) -/

/-- `E₂ = (q²;q²)_∞`. -/
noncomputable def E2q (q : ℂ) : ℂ := qPochhammerInfinity (q^2) (q^2)

/-- `D₁(ξ) = (ξq, ξ⁴q, −ξ²q², −ξ³q²; q²)_∞`. -/
noncomputable def D1q (q ξ : ℂ) : ℂ :=
  qPochhammerInfinity (ξ*q) (q^2) * qPochhammerInfinity (ξ^4*q) (q^2) *
    qPochhammerInfinity (-(ξ^2*q^2)) (q^2) * qPochhammerInfinity (-(ξ^3*q^2)) (q^2)

/-- `W₀ = f(q⁴,q⁶) f(−q³,−q⁷)`. -/
noncomputable def W0 (q : ℂ) : ℂ :=
  RNotes.ramanujanTheta (q^4) (q^6) * RNotes.ramanujanTheta (-(q^3)) (-(q^7))

/-- `W₁ = −2q ψ(q¹⁰) φ(−q⁵)`. -/
noncomputable def W1 (q : ℂ) : ℂ :=
  -2 * q * RNotes.ramanujanTheta (q^10) (q^30) * RNotes.ramanujanTheta (-(q^5)) (-(q^5))

/-- `W₃ = −q f(q²,q⁸) f(−q,−q⁹)`. -/
noncomputable def W3 (q : ℂ) : ℂ :=
  -q * RNotes.ramanujanTheta (q^2) (q^8) * RNotes.ramanujanTheta (-q) (-(q^9))

/-- `X = W₀ − W₃`. -/
noncomputable def Xq (q : ℂ) : ℂ := W0 q - W3 q

/-- `Y = W₁ − W₃`. -/
noncomputable def Yq (q : ℂ) : ℂ := W1 q - W3 q

/-! ## L1.2: the JTP factorisation -/

lemma JTP_D1 (q ξ : ℂ) (hq0 : q ≠ 0) (hξ5 : ξ^5 = 1) (hq : ‖q‖ < 1) :
    RNotes.ramanujanTheta (-(ξ*q)) (-(ξ^4*q)) * RNotes.ramanujanTheta (ξ^2*q^2) (ξ^3) =
      (1 + ξ^3) * E2q q ^ 2 * D1q q ξ := by
  have hξ0 : ξ ≠ 0 := by rintro rfl; norm_num at hξ5
  have hq2 : ‖q^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hprod1 : (-(ξ*q)) * (-(ξ^4*q)) = q^2 := by
    rw [show (-(ξ*q)) * (-(ξ^4*q)) = ξ^5 * q^2 by ring, hξ5, one_mul]
  have hprod2 : (ξ^2*q^2) * ξ^3 = q^2 := by
    rw [show (ξ^2*q^2) * ξ^3 = ξ^5 * q^2 by ring, hξ5, one_mul]
  have ha1 : -(ξ*q) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hξ0 hq0)
  have hb1 : -(ξ^4*q) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 hξ0) hq0)
  have ha2 : ξ^2*q^2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hξ0) (pow_ne_zero 2 hq0)
  have hb2 : ξ^3 ≠ 0 := pow_ne_zero 3 hξ0
  have hab1 : ‖(-(ξ*q)) * (-(ξ^4*q))‖ < 1 := by rw [hprod1]; exact hq2
  have hab2 : ‖(ξ^2*q^2) * ξ^3‖ < 1 := by rw [hprod2]; exact hq2
  rw [RNotes.ramanujanTheta_eq_thetaProduct (-(ξ*q)) (-(ξ^4*q)) ha1 hb1 hab1,
    RNotes.ramanujanTheta_eq_thetaProduct (ξ^2*q^2) (ξ^3) ha2 hb2 hab2]
  simp only [ramanujanThetaProduct, neg_neg]
  rw [show (-(ξ*q)) * (-(ξ^4*q)) = q^2 by
        rw [show (-(ξ*q)) * (-(ξ^4*q)) = ξ^5 * q^2 by ring, hξ5, one_mul],
    show ξ^2*q^2*ξ^3 = q^2 by
        rw [show ξ^2*q^2*ξ^3 = ξ^5 * q^2 by ring, hξ5, one_mul]]
  rw [qPochhammerInfinity_mul_q (-ξ^3) (q^2) hq2,
    show -ξ^3 * q^2 = -(ξ^3 * q^2) by ring]
  unfold E2q D1q
  ring

/-! ## The even dissection at `a = 1` -/

/-- `f(1,q^{10}) = 2 ψ(q^{10})`. -/
lemma theta_one_ten (q : ℂ) (hq : ‖q‖ < 1) :
    RNotes.ramanujanTheta 1 (q^10) = 2 * RNotes.ramanujanTheta (q^10) (q^30) := by
  have hq10 : ‖q^10‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num : (10:ℕ) ≠ 0)
  have hdis := RNotes.PartII.Chapter02.Entry_2_3_4.theta_even_dissection 1 (q^10)
    (by simpa using hq10)
  have hzero := RNotes.ramanujanTheta_neg_one (-(q^10)) (by simpa using hq10)
  simp only [one_mul, one_pow] at hdis
  rw [hzero, add_zero] at hdis
  rw [show (q^10)^3 = q^30 by ring] at hdis
  exact hdis

/-! ## Class sums in terms of the `W` abbreviations -/

lemma classSum2_zero_W (q ξ : ℂ) (hξ5 : ξ^5 = 1) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    classSum2 q ξ 0 = W0 q := by
  rw [classSum2_zero q ξ hξ5 hq0 hq, S2_1m1 q hq0, S2_m1_2 q hq0,
    RNotes.P2M.PartI.Lemma124.ramanujanTheta_swap' (-(q^7)) (-(q^3))]
  rfl

lemma classSum2_one_W (q ξ : ℂ) (hξ5 : ξ^5 = 1) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    classSum2 q ξ 1 = ξ * W3 q := by
  rw [classSum2_one q ξ hξ5 hq0 hq, S2_1_3 q hq0, S2_m1_4 q hq0,
    RNotes.P2M.PartI.Lemma124.ramanujanTheta_swap' (q^8) (q^2), RNotes.P2M.PartI.Lemma124.ramanujanTheta_swap' (-(q^9)) (-q)]
  unfold W3
  ring

lemma classSum2_two_W (q ξ : ℂ) (hξ5 : ξ^5 = 1) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    classSum2 q ξ 2 = ξ^2 * W3 q := by
  rw [classSum2_two q ξ hξ5 hq0 hq, S2_1m3 q hq0, S2_m1m4 q hq0]
  unfold W3
  ring

lemma classSum2_three_W (q ξ : ℂ) (hξ5 : ξ^5 = 1) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    classSum2 q ξ 3 = ξ^3 * W0 q := by
  rw [classSum2_three q ξ hξ5 hq0 hq, S2_1_1 q hq0, S2_m1m2 q hq0,
    RNotes.P2M.PartI.Lemma124.ramanujanTheta_swap' (q^6) (q^4)]
  unfold W0
  ring

lemma classSum2_four_W (q ξ : ℂ) (hξ5 : ξ^5 = 1) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    classSum2 q ξ 4 = ξ^4 * W1 q := by
  rw [classSum2_four q ξ hξ5 hq0 hq, S2_1m5 q hq0, S2_m1_0 q hq0,
    theta_one_ten q hq]
  unfold W1
  ring

lemma total_W (q ξ : ℂ) (hξ5 : ξ^5 = 1) (hξnorm : ‖ξ‖ = 1)
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' p : ℤ × ℤ, tw2 q ξ p) =
      (1 + ξ^3) * W0 q + (ξ + ξ^2) * W3 q + ξ^4 * W1 q := by
  rw [total_eq2 q ξ hξ5 hξnorm hq0 hq, total_classSum2,
    classSum2_zero_W q ξ hξ5 hq0 hq, classSum2_one_W q ξ hξ5 hq0 hq,
    classSum2_two_W q ξ hξ5 hq0 hq, classSum2_three_W q ξ hξ5 hq0 hq,
    classSum2_four_W q ξ hξ5 hq0 hq]
  ring

/-! ## Cyclotomic identities -/

lemma cyclotomic_sum (ξ : ℂ) (hξ5 : ξ^5 = 1) (hξ1 : ξ ≠ 1) :
    1 + ξ + ξ^2 + ξ^3 + ξ^4 = 0 := by
  have h : (ξ - 1) * (1 + ξ + ξ^2 + ξ^3 + ξ^4) = ξ^5 - 1 := by ring
  rw [hξ5] at h
  have hz : (ξ - 1) * (1 + ξ + ξ^2 + ξ^3 + ξ^4) = 0 := by rw [h]; ring
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hξ1)

lemma xi_four (ξ : ℂ) (hξ5 : ξ^5 = 1) (hξ1 : ξ ≠ 1) :
    ξ^4 = -(ξ^2 + ξ^3) * (1 + ξ^3) := by
  have h := cyclotomic_sum ξ hξ5 hξ1
  have h5 : ξ^5 - 1 = 0 := sub_eq_zero.mpr hξ5
  linear_combination h + (1 + ξ) * h5

lemma xi_add (ξ : ℂ) (hξ5 : ξ^5 = 1) (hξ1 : ξ ≠ 1) :
    ξ + ξ^2 = -(1 + (-(ξ^2 + ξ^3))) * (1 + ξ^3) := by
  have h := cyclotomic_sum ξ hξ5 hξ1
  linear_combination (1 - ξ^2) * h

/-- The twisted lattice lemma: `E₂² D₁(ξ) = X + b Y` with `b = -(ξ²+ξ³)`. -/
lemma lattice_D1 (q ξ : ℂ) (hq0 : q ≠ 0) (hξ5 : ξ^5 = 1) (hξ1 : ξ ≠ 1)
    (hξnorm : ‖ξ‖ = 1) (hq : ‖q‖ < 1) :
    E2q q ^ 2 * D1q q ξ = Xq q + (-(ξ^2 + ξ^3)) * Yq q := by
  have hT := total_W q ξ hξ5 hξnorm hq0 hq
  rw [total_tw2 q ξ hq0 hξ5 hξnorm hq] at hT
  rw [show RNotes.ramanujanTheta (-ξ*q) (-ξ^4*q) * RNotes.ramanujanTheta (ξ^2*q^2) (ξ^3) =
      RNotes.ramanujanTheta (-(ξ*q)) (-(ξ^4*q)) * RNotes.ramanujanTheta (ξ^2*q^2) (ξ^3) by
    rw [show -ξ*q = -(ξ*q) by ring, show -ξ^4*q = -(ξ^4*q) by ring]] at hT
  rw [JTP_D1 q ξ hq0 hξ5 hq] at hT
  have h4 := xi_four ξ hξ5 hξ1
  have h2 := xi_add ξ hξ5 hξ1
  have h1 : 1 + ξ^3 ≠ 0 := by
    intro hz
    apply hξ1
    linear_combination (ξ^3 - 1) * hz - ξ * hξ5
  have hT' : (1 + ξ^3) * (E2q q ^ 2 * D1q q ξ) =
      (1 + ξ^3) * (W0 q - (1 + (-(ξ^2 + ξ^3))) * W3 q + (-(ξ^2 + ξ^3)) * W1 q) := by
    linear_combination hT + W3 q * h2 + W1 q * h4
  have hc := mul_left_cancel₀ h1 hT'
  unfold Xq Yq
  linear_combination hc

/-! ## Schröter instances (L1.4) -/

lemma schroeter_X (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    RNotes.ramanujanTheta q (-(q^4)) * RNotes.ramanujanTheta (-(q^2)) (q^3) =
      W0 q - W3 q := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hab : ‖q * (-(q^4))‖ < 1 := by
    rw [show q * (-(q^4)) = -(q^5) by ring, norm_neg]; exact hq5
  have hb : -(q^4) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 4 hq0)
  have hc : -(q^2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hq0)
  have hd : q^3 ≠ 0 := pow_ne_zero 3 hq0
  have hev := p71_schroeter q (-(q^4)) (-(q^2)) (q^3) hq0 hb hc hd (by ring) hab
  have hod := p93_schroeter_odd q (-(q^4)) (-(q^2)) (q^3) hq0 hb hc hd (by ring) hab
  have e1 : q * -q^2 = -(q^3) := by ring
  have e2 : -q^4 * q^3 = -(q^7) := by ring
  have e3 : q * q^3 = q^4 := by ring
  have e4 : -q^4 * -q^2 = q^6 := by ring
  have e5 : -q^4 / -q^2 = q^2 := by rw [div_eq_iff hc]; ring
  have e6 : q * (-q^2)^2 * q^3 = q^8 := by ring
  have e7 : -q^4 / q^3 = -q := by rw [div_eq_iff hd]; ring
  have e8 : q * -q^2 * (q^3)^2 = -(q^9) := by ring
  simp only [e1, e2, e3, e4, neg_neg] at hev
  simp only [e5, e6, e7, e8, neg_neg] at hod
  unfold W0 W3
  linear_combination (hev + hod) / 2

lemma schroeter_Xm (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    RNotes.ramanujanTheta (-q) (q^4) * RNotes.ramanujanTheta (q^2) (-(q^3)) =
      W0 q + W3 q := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hab : ‖q * (-(q^4))‖ < 1 := by
    rw [show q * (-(q^4)) = -(q^5) by ring, norm_neg]; exact hq5
  have hb : -(q^4) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 4 hq0)
  have hc : -(q^2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hq0)
  have hd : q^3 ≠ 0 := pow_ne_zero 3 hq0
  have hev := p71_schroeter q (-(q^4)) (-(q^2)) (q^3) hq0 hb hc hd (by ring) hab
  have hod := p93_schroeter_odd q (-(q^4)) (-(q^2)) (q^3) hq0 hb hc hd (by ring) hab
  have e1 : q * -q^2 = -(q^3) := by ring
  have e2 : -q^4 * q^3 = -(q^7) := by ring
  have e3 : q * q^3 = q^4 := by ring
  have e4 : -q^4 * -q^2 = q^6 := by ring
  have e5 : -q^4 / -q^2 = q^2 := by rw [div_eq_iff hc]; ring
  have e6 : q * (-q^2)^2 * q^3 = q^8 := by ring
  have e7 : -q^4 / q^3 = -q := by rw [div_eq_iff hd]; ring
  have e8 : q * -q^2 * (q^3)^2 = -(q^9) := by ring
  simp only [e1, e2, e3, e4, neg_neg] at hev
  simp only [e5, e6, e7, e8, neg_neg] at hod
  unfold W0 W3
  linear_combination (hev - hod) / 2


/-! ## Step-2 quadratic factorizations (start 2) -/

/-- `Q(-β;2,2) = (-ζ²z², -ζ³z²; z²)`. -/
lemma Qm2_eq_step2 (z : ℂ) (hz : ‖z^2‖ < 1) :
    ch1QuadraticProduct z (-beta) 2 2 =
      qPochhammerInfinity (-(zeta^2 * z^2)) (z^2) * qPochhammerInfinity (-(zeta^3 * z^2)) (z^2) := by
  have hfac2 : Multipliable (fun k : ℕ => 1 - (-(zeta^2 * z^2)) * (z^2)^k) :=
    (qPochhammer_converges (-(zeta^2 * z^2)) (z^2) hz).multipliable
  have hfac3 : Multipliable (fun k : ℕ => 1 - (-(zeta^3 * z^2)) * (z^2)^k) :=
    (qPochhammer_converges (-(zeta^3 * z^2)) (z^2) hz).multipliable
  have hpoch2 : qPochhammerInfinity (-(zeta^2 * z^2)) (z^2) = ∏' k : ℕ, (1 - (-(zeta^2 * z^2)) * (z^2)^k) := by
    rw [qPochhammerInfinity]
    apply tprod_congr
    intro k
    simp only [qPochhammerFactor]
  have hpoch3 : qPochhammerInfinity (-(zeta^3 * z^2)) (z^2) = ∏' k : ℕ, (1 - (-(zeta^3 * z^2)) * (z^2)^k) := by
    rw [qPochhammerInfinity]
    apply tprod_congr
    intro k
    simp only [qPochhammerFactor]
  rw [ch1QuadraticProduct, hpoch2, hpoch3]
  calc
    (∏' k : ℕ, (1 + (-beta) * z ^ (2 + 2*k) + z ^ (2 * (2 + 2*k))))
        = ∏' k : ℕ, ((1 - (-(zeta^2 * z^2)) * (z^2)^k) * (1 - (-(zeta^3 * z^2)) * (z^2)^k)) := by
          apply tprod_congr
          intro k
          have h := quadratic_beta (-(z^(2+2*k)))
          rw [show 1 + (-beta) * z ^ (2 + 2 * k) + z ^ (2 * (2 + 2 * k))
                = 1 + beta * (-(z^(2+2*k))) + (-(z^(2+2*k)))^2 by ring]
          rw [h]
          rw [show z ^ (2 + 2 * k) = z^2 * (z^2)^k by
                rw [pow_add, pow_mul]]
          ring
    _ = (∏' k : ℕ, (1 - (-(zeta^2 * z^2)) * (z^2)^k)) *
          ∏' k : ℕ, (1 - (-(zeta^3 * z^2)) * (z^2)^k) :=
          hfac2.tprod_mul hfac3

/-- `Q(-α;2,2) = (-ζz², -ζ⁴z²; z²)`. -/
lemma Qan2_eq_step2 (z : ℂ) (hz : ‖z^2‖ < 1) :
    ch1QuadraticProduct z (-alpha) 2 2 =
      qPochhammerInfinity (-(zeta * z^2)) (z^2) * qPochhammerInfinity (-(zeta^4 * z^2)) (z^2) := by
  have hfac1 : Multipliable (fun k : ℕ => 1 - (-(zeta * z^2)) * (z^2)^k) :=
    (qPochhammer_converges (-(zeta * z^2)) (z^2) hz).multipliable
  have hfac4 : Multipliable (fun k : ℕ => 1 - (-(zeta^4 * z^2)) * (z^2)^k) :=
    (qPochhammer_converges (-(zeta^4 * z^2)) (z^2) hz).multipliable
  have hpoch1 : qPochhammerInfinity (-(zeta * z^2)) (z^2) = ∏' k : ℕ, (1 - (-(zeta * z^2)) * (z^2)^k) := by
    rw [qPochhammerInfinity]
    apply tprod_congr
    intro k
    simp only [qPochhammerFactor]
  have hpoch4 : qPochhammerInfinity (-(zeta^4 * z^2)) (z^2) = ∏' k : ℕ, (1 - (-(zeta^4 * z^2)) * (z^2)^k) := by
    rw [qPochhammerInfinity]
    apply tprod_congr
    intro k
    simp only [qPochhammerFactor]
  rw [ch1QuadraticProduct, hpoch1, hpoch4]
  calc
    (∏' k : ℕ, (1 + (-alpha) * z ^ (2 + 2*k) + z ^ (2 * (2 + 2*k))))
        = ∏' k : ℕ, ((1 - (-(zeta * z^2)) * (z^2)^k) * (1 - (-(zeta^4 * z^2)) * (z^2)^k)) := by
          apply tprod_congr
          intro k
          have h := quadratic_alpha (-(z^(2+2*k)))
          rw [show 1 + (-alpha) * z ^ (2 + 2 * k) + z ^ (2 * (2 + 2 * k))
                = 1 + alpha * (-(z^(2+2*k))) + (-(z^(2+2*k)))^2 by ring]
          rw [h]
          rw [show z ^ (2 + 2 * k) = z^2 * (z^2)^k by
                rw [pow_add, pow_mul]]
          ring
    _ = (∏' k : ℕ, (1 - (-(zeta * z^2)) * (z^2)^k)) *
          ∏' k : ℕ, (1 - (-(zeta^4 * z^2)) * (z^2)^k) :=
          hfac1.tprod_mul hfac4

/-- `Q(β;2,1) = (ζ²z, ζ³z; z²)`. -/
lemma Qb1_eq_step2 (z : ℂ) (hz : ‖z^2‖ < 1) :
    ch1QuadraticProduct z beta 2 1 =
      qPochhammerInfinity (zeta^2 * z) (z^2) * qPochhammerInfinity (zeta^3 * z) (z^2) := by
  have hfac2 : Multipliable (fun k : ℕ => 1 - (zeta^2 * z) * (z^2)^k) :=
    (qPochhammer_converges (zeta^2 * z) (z^2) hz).multipliable
  have hfac3 : Multipliable (fun k : ℕ => 1 - (zeta^3 * z) * (z^2)^k) :=
    (qPochhammer_converges (zeta^3 * z) (z^2) hz).multipliable
  have hpoch2 : qPochhammerInfinity (zeta^2 * z) (z^2) = ∏' k : ℕ, (1 - (zeta^2 * z) * (z^2)^k) := by
    rw [qPochhammerInfinity]
    apply tprod_congr
    intro k
    simp only [qPochhammerFactor]
  have hpoch3 : qPochhammerInfinity (zeta^3 * z) (z^2) = ∏' k : ℕ, (1 - (zeta^3 * z) * (z^2)^k) := by
    rw [qPochhammerInfinity]
    apply tprod_congr
    intro k
    simp only [qPochhammerFactor]
  rw [ch1QuadraticProduct, hpoch2, hpoch3]
  calc
    (∏' k : ℕ, (1 + beta * z ^ (1 + 2*k) + z ^ (2 * (1 + 2*k))))
        = ∏' k : ℕ, ((1 - (zeta^2 * z) * (z^2)^k) * (1 - (zeta^3 * z) * (z^2)^k)) := by
          apply tprod_congr
          intro k
          have h := quadratic_beta (z^(1+2*k))
          rw [show 1 + beta * z ^ (1 + 2 * k) + z ^ (2 * (1 + 2 * k))
                = 1 + beta * z ^ (1 + 2 * k) + (z ^ (1 + 2 * k))^2 by
                rw [show 2*(1+2*k) = (1+2*k)*2 by ring, pow_mul]]
          rw [h]
          rw [show z ^ (1 + 2 * k) = z * (z^2)^k by
                rw [pow_add, pow_mul, pow_one]]
          ring
    _ = (∏' k : ℕ, (1 - (zeta^2 * z) * (z^2)^k)) *
          ∏' k : ℕ, (1 - (zeta^3 * z) * (z^2)^k) :=
          hfac2.tprod_mul hfac3

/-! ## eta-quotient abbreviations for Entry 1.7.2 (i), (ii) -/

noncomputable def E1q (q : ℂ) : ℂ := RNotes.qPochhammerInfinity q q

noncomputable def E5q (q : ℂ) : ℂ := RNotes.qPochhammerInfinity (q^5) (q^5)

noncomputable def E20q (q : ℂ) : ℂ := RNotes.qPochhammerInfinity (q^20) (q^20)

/-- `Π = E₂ D₁ D₁'`. -/
noncomputable def Pi172 (q : ℂ) : ℂ := E2q q * D1q q zeta * D1q q (zeta^2)

/-- `c = E₁ E₄ E₅ E₂₀ / (E₂² E₁₀²)`. -/
noncomputable def c172 (q : ℂ) : ℂ :=
  E1q q * C4172 q * E5q q * E20q q / (E2q q ^ 2 * E10172 q ^ 2)

noncomputable def Phi172 (q : ℂ) : ℂ := RNotes.ramanujanTheta q q
noncomputable def Phi5172 (q : ℂ) : ℂ := RNotes.ramanujanTheta (q^5) (q^5)
noncomputable def Psi10172 (q : ℂ) : ℂ := RNotes.ramanujanTheta (q^10) (q^30)
noncomputable def Phin5172 (q : ℂ) : ℂ := RNotes.ramanujanTheta (-(q^5)) (-(q^5))
noncomputable def F19172 (q : ℂ) : ℂ := RNotes.ramanujanTheta q (q^9)
noncomputable def F37172 (q : ℂ) : ℂ := RNotes.ramanujanTheta (q^3) (q^7)
noncomputable def Xm172 (q : ℂ) : ℂ := W0 q + W3 q

lemma E1q_ne (q : ℂ) (hq : ‖q‖ < 1) : E1q q ≠ 0 := by
  rw [E1q]; exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hq hq

lemma C4172_ne (q : ℂ) (hq : ‖q‖ < 1) : C4172 q ≠ 0 := by
  rw [C4172]
  exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
    (normPow172 q hq 4 (by norm_num)) (normPow172 q hq 4 (by norm_num))

lemma E5q_ne (q : ℂ) (hq : ‖q‖ < 1) : E5q q ≠ 0 := by
  rw [E5q]
  exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
    (normPow172 q hq 5 (by norm_num)) (normPow172 q hq 5 (by norm_num))

lemma E20q_ne (q : ℂ) (hq : ‖q‖ < 1) : E20q q ≠ 0 := by
  rw [E20q]
  exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
    (normPow172 q hq 20 (by norm_num)) (normPow172 q hq 20 (by norm_num))

lemma E2q_ne (q : ℂ) (hq : ‖q‖ < 1) : E2q q ≠ 0 := by
  rw [E2q]
  exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
    (normPow172 q hq 2 (by norm_num)) (normPow172 q hq 2 (by norm_num))

lemma E10172_ne (q : ℂ) (hq : ‖q‖ < 1) : E10172 q ≠ 0 := by
  rw [E10172]
  exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
    (normPow172 q hq 10 (by norm_num)) (normPow172 q hq 10 (by norm_num))

/-! ## Elementary eta identities -/

lemma eta_mul_neg_q (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q (q^2) * qPochhammerInfinity (-q) (q^2) =
      qPochhammerInfinity (q^2) (q^4) := by
  have hq2 : ‖q^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := qPochhammerInfinity_mul_neg q (q^2) hq2
  rwa [show (q^2)^2 = q^4 by ring] at h

lemma eta_even_odd_q (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q q = qPochhammerInfinity q (q^2) * qPochhammerInfinity (q^2) (q^2) := by
  have h := qPochhammerInfinity_even_odd q q hq
  rwa [show q * q = q^2 by ring] at h

lemma eta_even_odd_q2 (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (q^2) (q^2) =
      qPochhammerInfinity (q^2) (q^4) * qPochhammerInfinity (q^4) (q^4) := by
  have hq2 : ‖q^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := qPochhammerInfinity_even_odd (q^2) (q^2) hq2
  rw [show (q^2)^2 = q^4 by ring, show q^2 * q^2 = q^4 by ring] at h
  exact h

lemma eta_neg_q_q2 (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (-q) (q^2) = E2q q ^ 2 / (E1q q * C4172 q) := by
  have hE1 : E1q q = qPochhammerInfinity q (q^2) * E2q q := by
    rw [E1q, E2q]; exact eta_even_odd_q q hq
  have hE2 : E2q q = qPochhammerInfinity (q^2) (q^4) * C4172 q := by
    rw [E2q, C4172]; exact eta_even_odd_q2 q hq
  have hmul : qPochhammerInfinity q (q^2) * qPochhammerInfinity (-q) (q^2) =
      qPochhammerInfinity (q^2) (q^4) := eta_mul_neg_q q hq
  rw [eq_div_iff (mul_ne_zero (E1q_ne q hq) (C4172_ne q hq))]
  linear_combination (qPochhammerInfinity (-q) (q^2) * C4172 q) * hE1
    + (E2q q * C4172 q) * hmul - E2q q * hE2

lemma eta_neg_q5_q10 (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (-(q^5)) (q^10) = E10172 q ^ 2 / (E5q q * E20q q) := by
  have hq5 : ‖q^5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq10 : ‖q^10‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hE5 : E5q q = qPochhammerInfinity (q^5) (q^10) * E10172 q := by
    rw [E5q, E10172]
    have h := qPochhammerInfinity_even_odd (q^5) (q^5) hq5
    rwa [show (q^5)^2 = q^10 by ring, show q^5 * q^5 = q^10 by ring] at h
  have hE10 : E10172 q = qPochhammerInfinity (q^10) (q^20) * E20q q := by
    rw [E10172, E20q]
    have h := qPochhammerInfinity_even_odd (q^10) (q^10) hq10
    rwa [show (q^10)^2 = q^20 by ring, show q^10 * q^10 = q^20 by ring] at h
  have hmul : qPochhammerInfinity (q^5) (q^10) * qPochhammerInfinity (-(q^5)) (q^10) =
      qPochhammerInfinity (q^10) (q^20) := by
    have h := qPochhammerInfinity_mul_neg (q^5) (q^10) hq10
    rwa [show (q^5)^2 = q^10 by ring, show (q^10)^2 = q^20 by ring] at h
  rw [eq_div_iff (mul_ne_zero (E5q_ne q hq) (E20q_ne q hq))]
  linear_combination (qPochhammerInfinity (-(q^5)) (q^10) * E20q q) * hE5
    + (E10172 q * E20q q) * hmul - E10172 q * hE10

lemma eta_q_q2 (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q (q^2) = E1q q / E2q q := by
  rw [eq_div_iff (E2q_ne q hq), E1q, E2q]
  exact (eta_even_odd_q q hq).symm

lemma eta_q5_q10 (q : ℂ) (hq : ‖q‖ < 1) :
    E5q q = qPochhammerInfinity (q^5) (q^10) * E10172 q := by
  rw [E5q, E10172]
  have hq5 : ‖q^5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := qPochhammerInfinity_even_odd (q^5) (q^5) hq5
  rwa [show (q^5)^2 = q^10 by ring, show q^5 * q^5 = q^10 by ring] at h

lemma eta_q10_q20 (q : ℂ) (hq : ‖q‖ < 1) :
    E10172 q = qPochhammerInfinity (q^10) (q^20) * E20q q := by
  rw [E10172, E20q]
  have hq10 : ‖q^10‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := qPochhammerInfinity_even_odd (q^10) (q^10) hq10
  rwa [show (q^10)^2 = q^20 by ring, show q^10 * q^10 = q^20 by ring] at h

lemma eta_neg_q10_q10 (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (-(q^10)) (q^10) = E20q q / E10172 q := by
  have hq10 : ‖q^10‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hmul : qPochhammerInfinity (q^10) (q^10) * qPochhammerInfinity (-(q^10)) (q^10) =
      qPochhammerInfinity (q^20) (q^20) := by
    have h := qPochhammerInfinity_mul_neg (q^10) (q^10) hq10
    rwa [show (q^10)^2 = q^20 by ring] at h
  rw [eq_div_iff (E10172_ne q hq)]
  rw [mul_comm]
  exact hmul

lemma eta_neg_q2_q2 (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (-(q^2)) (q^2) = C4172 q / E2q q := by
  have hq2 : ‖q^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hmul : qPochhammerInfinity (q^2) (q^2) * qPochhammerInfinity (-(q^2)) (q^2) =
      qPochhammerInfinity (q^4) (q^4) := by
    have h := qPochhammerInfinity_mul_neg (q^2) (q^2) hq2
    rwa [show (q^2)^2 = q^4 by ring] at h
  rw [eq_div_iff (E2q_ne q hq)]
  rw [mul_comm]
  exact hmul

/-- `D₁(ζ²)` in normalized form. -/
lemma D1q_zeta_sq (q : ℂ) :
    D1q q (zeta^2) = qPochhammerInfinity (zeta^2*q) (q^2) *
      qPochhammerInfinity (zeta^3*q) (q^2) *
      qPochhammerInfinity (-(zeta^4*q^2)) (q^2) *
      qPochhammerInfinity (-(zeta*q^2)) (q^2) := by
  unfold D1q
  have h4 : (zeta^2)^4 = zeta^3 := by
    rw [show (zeta^2)^4 = zeta^8 by ring, zeta_pow_mod_five 8]
  have h2 : (zeta^2)^2 = zeta^4 := by rw [show (zeta^2)^2 = zeta^4 by ring]
  have h3 : (zeta^2)^3 = zeta := by
    rw [show (zeta^2)^3 = zeta^6 by ring, zeta_pow_mod_five 6]
    norm_num
  rw [h4, h2, h3]

/-- `Π = E₂³ E₅ E₂₀/(E₁ E₄ E₁₀²)`. -/
lemma Pi172_eta (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Pi172 q = E2q q ^ 3 * E5q q * E20q q / (E1q q * C4172 q * E10172 q ^ 2) := by
  have hq2 : ‖q^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hO1 : (∏ j ∈ Finset.range 5, qPochhammerInfinity (zeta^j * q) (q^2)) =
      qPochhammerInfinity (q^5) (q^10) := by
    have h := RNotes.P2M.PartI.Lemma124.qpoch_p_orbit zeta q (q^2) 5 (by norm_num) zeta_primitive hq2
    rwa [show (q^2)^5 = q^10 by ring] at h
  have hO2 : (∏ j ∈ Finset.range 5, qPochhammerInfinity (-(zeta^j * q^2)) (q^2)) =
      qPochhammerInfinity (-(q^10)) (q^10) := by
    have h := RNotes.P2M.PartI.Lemma124.qpoch_p_orbit zeta (-q^2) (q^2) 5 (by norm_num) zeta_primitive hq2
    simp_rw [show ∀ j : ℕ, zeta^j * (-q^2) = -(zeta^j * q^2) by intro j; ring] at h
    rw [show ((-q^2)^5) = -(q^10) by ring, show (q^2)^5 = q^10 by ring] at h
    exact h
  have hE1 : (∏ j ∈ Finset.range 5, qPochhammerInfinity (zeta^j * q) (q^2)) =
      qPochhammerInfinity q (q^2) * qPochhammerInfinity (zeta*q) (q^2) *
      qPochhammerInfinity (zeta^2*q) (q^2) * qPochhammerInfinity (zeta^3*q) (q^2) *
      qPochhammerInfinity (zeta^4*q) (q^2) := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    simp only [pow_zero, pow_one, one_mul]
  have hE2 : (∏ j ∈ Finset.range 5, qPochhammerInfinity (-(zeta^j * q^2)) (q^2)) =
      qPochhammerInfinity (-(q^2)) (q^2) * qPochhammerInfinity (-(zeta*q^2)) (q^2) *
      qPochhammerInfinity (-(zeta^2*q^2)) (q^2) * qPochhammerInfinity (-(zeta^3*q^2)) (q^2) *
      qPochhammerInfinity (-(zeta^4*q^2)) (q^2) := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    simp only [pow_zero, pow_one, one_mul]
  have hA0 : qPochhammerInfinity q (q^2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hq hq2
  have hB0 : qPochhammerInfinity (-(q^2)) (q^2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (by rw [norm_neg]; exact hq2) hq2
  have hP1 : qPochhammerInfinity (zeta*q) (q^2) * qPochhammerInfinity (zeta^2*q) (q^2) *
      qPochhammerInfinity (zeta^3*q) (q^2) * qPochhammerInfinity (zeta^4*q) (q^2) =
      qPochhammerInfinity (q^5) (q^10) / qPochhammerInfinity q (q^2) := by
    rw [hE1] at hO1
    rw [eq_div_iff hA0]
    linear_combination hO1
  have hP2 : qPochhammerInfinity (-(zeta*q^2)) (q^2) *
      qPochhammerInfinity (-(zeta^2*q^2)) (q^2) *
      qPochhammerInfinity (-(zeta^3*q^2)) (q^2) *
      qPochhammerInfinity (-(zeta^4*q^2)) (q^2) =
      qPochhammerInfinity (-(q^10)) (q^10) / qPochhammerInfinity (-(q^2)) (q^2) := by
    rw [hE2] at hO2
    rw [eq_div_iff hB0]
    linear_combination hO2
  rw [Pi172, D1q_zeta_sq]
  unfold D1q
  rw [show E2q q *
      (qPochhammerInfinity (zeta*q) (q^2) * qPochhammerInfinity (zeta^4*q) (q^2) *
        qPochhammerInfinity (-(zeta^2*q^2)) (q^2) * qPochhammerInfinity (-(zeta^3*q^2)) (q^2)) *
      (qPochhammerInfinity (zeta^2*q) (q^2) * qPochhammerInfinity (zeta^3*q) (q^2) *
        qPochhammerInfinity (-(zeta^4*q^2)) (q^2) * qPochhammerInfinity (-(zeta*q^2)) (q^2))
      = E2q q * ((qPochhammerInfinity (zeta*q) (q^2) * qPochhammerInfinity (zeta^2*q) (q^2) *
          qPochhammerInfinity (zeta^3*q) (q^2) * qPochhammerInfinity (zeta^4*q) (q^2)) *
        (qPochhammerInfinity (-(zeta*q^2)) (q^2) * qPochhammerInfinity (-(zeta^2*q^2)) (q^2) *
          qPochhammerInfinity (-(zeta^3*q^2)) (q^2) * qPochhammerInfinity (-(zeta^4*q^2)) (q^2))) by ring]
  rw [hP1, hP2, eta_q_q2 q hq, eta_q5_q10 q hq, eta_neg_q10_q10 q hq, eta_neg_q2_q2 q hq]
  field_simp [E1q_ne q hq, E2q_ne q hq, C4172_ne q hq, E5q_ne q hq, E10172_ne q hq, E20q_ne q hq]

/-- `φ(q) = E₂^5/(E₁² E₄²)`. -/
lemma Phi172_eta (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Phi172 q = E2q q ^ 5 / (E1q q ^ 2 * C4172 q ^ 2) := by
  have hq2 : ‖q^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hJTP : Phi172 q = qPochhammerInfinity (-q) (q^2) ^ 2 * E2q q := by
    rw [Phi172, RNotes.ramanujanTheta_eq_thetaProduct q q hq0 hq0
      (by rw [show q * q = q^2 by ring]; exact hq2)]
    simp only [RNotes.ramanujanThetaProduct, E2q]
    rw [show q * q = q^2 by ring]
    ring
  rw [hJTP, eta_neg_q_q2 q hq]
  field_simp [E1q_ne q hq, C4172_ne q hq, E2q_ne q hq]

/-- `φ(q⁵) = E₁₀^5/(E₅² E₂₀²)`. -/
lemma Phi5172_eta (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Phi5172 q = E10172 q ^ 5 / (E5q q ^ 2 * E20q q ^ 2) := by
  have hq5 : ‖q^5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq10 : ‖q^10‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hJTP : Phi5172 q = qPochhammerInfinity (-(q^5)) (q^10) ^ 2 * E10172 q := by
    rw [Phi5172, RNotes.ramanujanTheta_eq_thetaProduct (q^5) (q^5)
      (pow_ne_zero 5 hq0) (pow_ne_zero 5 hq0)
      (by rw [show q^5 * q^5 = q^10 by ring]; exact hq10)]
    simp only [RNotes.ramanujanThetaProduct, E10172]
    rw [show q^5 * q^5 = q^10 by ring]
    ring
  rw [hJTP, eta_neg_q5_q10 q hq]
  field_simp [E5q_ne q hq, E20q_ne q hq, E10172_ne q hq]

/-- `X = E₂³ E₁₀³/(E₁ E₄ E₅ E₂₀)`. -/
lemma Xq_eta (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Xq q = E2q q ^ 3 * E10172 q ^ 3 / (E1q q * C4172 q * E5q q * E20q q) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℂ, ∀ j, qPochhammerInfinity (q ^ j) (q ^ 20) = X j :=
    ⟨_, fun _ => rfl⟩
  have hXne : ∀ j, 0 < j → X j ≠ 0 := fun j hj => by
    rw [← hX]; exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq j hj) (p71_normPow q hq 20 (by norm_num))
  have hb10 : ∀ j, qPochhammerInfinity (q ^ j) (q ^ 10) = X j * X (j + 10) := fun j => by
    rw [p71_splitPow q hq j 10 2 (by norm_num) (by norm_num)]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_zero, add_zero,
      mul_one, Nat.reduceMul, hX]
  have hM : ∀ j, 0 < j → qPochhammerInfinity (-(q ^ j)) (q ^ 10) =
      X (2 * j) / (X j * X (j + 10)) := fun j hj => by
    rw [eq_div_iff (mul_ne_zero (hXne j hj) (hXne _ (by omega))), ← hX, ← hX, ← hX]
    exact p71_negAtom q hq j
  have hM1 : qPochhammerInfinity (-q) (q ^ 10) = X 2 / (X 1 * X 11) := by
    simpa [pow_one] using hM 1 (by norm_num)
  have hjtp1 : RNotes.ramanujanTheta q (-(q^4)) =
      qPochhammerInfinity (-q) (q^10) * qPochhammerInfinity (q^6) (q^10) *
      qPochhammerInfinity (q^4) (q^10) * qPochhammerInfinity (-(q^9)) (q^10) *
      qPochhammerInfinity (-(q^5)) (q^10) * qPochhammerInfinity (q^10) (q^10) := by
    have hq5 : ‖q^5‖ < 1 := normPow172 q hq 5 (by norm_num)
    have hab : ‖q * (-(q^4))‖ < 1 := by
      rw [show q * (-(q^4)) = -(q^5) by ring, norm_neg]; exact hq5
    rw [RNotes.ramanujanTheta_eq_thetaProduct q (-(q^4)) hq0
      (neg_ne_zero.mpr (pow_ne_zero 4 hq0)) hab]
    simp only [RNotes.ramanujanThetaProduct]
    rw [show q * (-(q^4)) = -(q^5) by ring]
    simp only [neg_neg]
    have hq5n : ‖-(q^5)‖ < 1 := by rw [norm_neg]; exact hq5
    rw [qPochhammerInfinity_even_odd (-q) (-(q^5)) hq5n,
      qPochhammerInfinity_even_odd (q^4) (-(q^5)) hq5n,
      qPochhammerInfinity_even_odd (-(q^5)) (-(q^5)) hq5n]
    rw [show (-(q^5))^2 = q^10 by ring,
      show (-q) * (-(q^5)) = q^6 by ring,
      show q^4 * (-(q^5)) = -(q^9) by ring,
      show (-(q^5)) * (-(q^5)) = q^10 by ring]
    ring
  have hjtp2 : RNotes.ramanujanTheta (-(q^2)) (q^3) =
      qPochhammerInfinity (q^2) (q^10) * qPochhammerInfinity (-(q^7)) (q^10) *
      qPochhammerInfinity (-(q^3)) (q^10) * qPochhammerInfinity (q^8) (q^10) *
      qPochhammerInfinity (-(q^5)) (q^10) * qPochhammerInfinity (q^10) (q^10) := by
    have hq5 : ‖q^5‖ < 1 := normPow172 q hq 5 (by norm_num)
    have hab : ‖(-(q^2)) * (q^3)‖ < 1 := by
      rw [show (-(q^2)) * (q^3) = -(q^5) by ring, norm_neg]; exact hq5
    rw [RNotes.ramanujanTheta_eq_thetaProduct (-(q^2)) (q^3)
      (neg_ne_zero.mpr (pow_ne_zero 2 hq0)) (pow_ne_zero 3 hq0) hab]
    simp only [RNotes.ramanujanThetaProduct]
    rw [show (-(q^2)) * (q^3) = -(q^5) by ring]
    simp only [neg_neg]
    have hq5n : ‖-(q^5)‖ < 1 := by rw [norm_neg]; exact hq5
    rw [qPochhammerInfinity_even_odd (q^2) (-(q^5)) hq5n,
      qPochhammerInfinity_even_odd (-(q^3)) (-(q^5)) hq5n,
      qPochhammerInfinity_even_odd (-(q^5)) (-(q^5)) hq5n]
    rw [show (-(q^5))^2 = q^10 by ring,
      show q^2 * (-(q^5)) = -(q^7) by ring,
      show (-(q^3)) * (-(q^5)) = q^8 by ring,
      show (-(q^5)) * (-(q^5)) = q^10 by ring]
    ring
  have e1 : E1q q = X 1 * X 2 * X 3 * X 4 * X 5 * X 6 * X 7 * X 8 * X 9 * X 10 *
      X 11 * X 12 * X 13 * X 14 * X 15 * X 16 * X 17 * X 18 * X 19 * X 20 := by
    rw [E1q]
    have e := p71_splitPow q hq 1 1 20 (by norm_num) (by norm_num)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] at e
    rw [pow_one] at e
    exact e
  have e2 : E2q q = X 2 * X 4 * X 6 * X 8 * X 10 * X 12 * X 14 * X 16 * X 18 * X 20 := by
    rw [E2q]
    have e := p71_splitPow q hq 2 2 10 (by norm_num) (by norm_num)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] at e
    exact e
  have e4 : C4172 q = X 4 * X 8 * X 12 * X 16 * X 20 := by
    rw [C4172]
    have e := p71_splitPow q hq 4 4 5 (by norm_num) (by norm_num)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] at e
    exact e
  have e5 : E5q q = X 5 * X 10 * X 15 * X 20 := by
    rw [E5q]
    have e := p71_splitPow q hq 5 5 4 (by norm_num) (by norm_num)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] at e
    exact e
  have e10 : E10172 q = X 10 * X 20 := by
    rw [E10172]
    have e := p71_splitPow q hq 10 10 2 (by norm_num) (by norm_num)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] at e
    exact e
  have e20 : E20q q = X 20 := by
    rw [E20q]
    simpa only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] using p71_splitPow q hq 20 20 1 (by norm_num) (by norm_num)
  unfold Xq
  rw [← schroeter_X q hq0 hq, hjtp1, hjtp2]
  rw [hM1, hb10 6, hb10 4, hM 9 (by norm_num), hM 5 (by norm_num), hb10 10,
    hb10 2, hM 7 (by norm_num), hM 3 (by norm_num), hb10 8,
    e1, e2, e4, e5, e10, e20]
  field_simp [hXne 1 (by norm_num), hXne 2 (by norm_num), hXne 3 (by norm_num),
    hXne 4 (by norm_num), hXne 5 (by norm_num), hXne 6 (by norm_num),
    hXne 7 (by norm_num), hXne 8 (by norm_num), hXne 9 (by norm_num),
    hXne 10 (by norm_num), hXne 11 (by norm_num), hXne 12 (by norm_num),
    hXne 13 (by norm_num), hXne 14 (by norm_num), hXne 15 (by norm_num),
    hXne 16 (by norm_num), hXne 17 (by norm_num), hXne 18 (by norm_num),
    hXne 19 (by norm_num), hXne 20 (by norm_num)]

/-- `Xm = E₁ E₄ E₁₀^8/(E₂² E₅³ E₂₀³)`. -/
lemma Xm172_eta (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Xm172 q = E1q q * C4172 q * E10172 q ^ 8 / (E2q q ^ 2 * E5q q ^ 3 * E20q q ^ 3) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℂ, ∀ j, qPochhammerInfinity (q ^ j) (q ^ 20) = X j :=
    ⟨_, fun _ => rfl⟩
  have hXne : ∀ j, 0 < j → X j ≠ 0 := fun j hj => by
    rw [← hX]; exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq j hj) (p71_normPow q hq 20 (by norm_num))
  have hb10 : ∀ j, qPochhammerInfinity (q ^ j) (q ^ 10) = X j * X (j + 10) := fun j => by
    rw [p71_splitPow q hq j 10 2 (by norm_num) (by norm_num)]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_zero, add_zero,
      mul_one, Nat.reduceMul, hX]
  have hb101 : qPochhammerInfinity q (q ^ 10) = X 1 * X 11 := by
    simpa [pow_one] using hb10 1
  have hM : ∀ j, 0 < j → qPochhammerInfinity (-(q ^ j)) (q ^ 10) =
      X (2 * j) / (X j * X (j + 10)) := fun j hj => by
    rw [eq_div_iff (mul_ne_zero (hXne j hj) (hXne _ (by omega))), ← hX, ← hX, ← hX]
    exact p71_negAtom q hq j
  have hjtp1 : RNotes.ramanujanTheta (-q) (q^4) =
      qPochhammerInfinity q (q^10) * qPochhammerInfinity (-(q^6)) (q^10) *
      qPochhammerInfinity (-(q^4)) (q^10) * qPochhammerInfinity (q^9) (q^10) *
      qPochhammerInfinity (-(q^5)) (q^10) * qPochhammerInfinity (q^10) (q^10) := by
    have hq5 : ‖q^5‖ < 1 := normPow172 q hq 5 (by norm_num)
    have hab : ‖(-q) * (q^4)‖ < 1 := by
      rw [show (-q) * (q^4) = -(q^5) by ring, norm_neg]; exact hq5
    rw [RNotes.ramanujanTheta_eq_thetaProduct (-q) (q^4) (neg_ne_zero.mpr hq0)
      (pow_ne_zero 4 hq0) hab]
    simp only [RNotes.ramanujanThetaProduct]
    rw [show (-q) * (q^4) = -(q^5) by ring]
    simp only [neg_neg]
    have hq5n : ‖-(q^5)‖ < 1 := by rw [norm_neg]; exact hq5
    rw [qPochhammerInfinity_even_odd q (-(q^5)) hq5n,
      qPochhammerInfinity_even_odd (-(q^4)) (-(q^5)) hq5n,
      qPochhammerInfinity_even_odd (-(q^5)) (-(q^5)) hq5n]
    rw [show (-(q^5))^2 = q^10 by ring,
      show q * (-(q^5)) = -(q^6) by ring,
      show (-(q^4)) * (-(q^5)) = q^9 by ring,
      show (-(q^5)) * (-(q^5)) = q^10 by ring]
    ring
  have hjtp2 : RNotes.ramanujanTheta (q^2) (-(q^3)) =
      qPochhammerInfinity (-(q^2)) (q^10) * qPochhammerInfinity (q^7) (q^10) *
      qPochhammerInfinity (q^3) (q^10) * qPochhammerInfinity (-(q^8)) (q^10) *
      qPochhammerInfinity (-(q^5)) (q^10) * qPochhammerInfinity (q^10) (q^10) := by
    have hq5 : ‖q^5‖ < 1 := normPow172 q hq 5 (by norm_num)
    have hab : ‖(q^2) * (-(q^3))‖ < 1 := by
      rw [show (q^2) * (-(q^3)) = -(q^5) by ring, norm_neg]; exact hq5
    rw [RNotes.ramanujanTheta_eq_thetaProduct (q^2) (-(q^3)) (pow_ne_zero 2 hq0)
      (neg_ne_zero.mpr (pow_ne_zero 3 hq0)) hab]
    simp only [RNotes.ramanujanThetaProduct]
    rw [show (q^2) * (-(q^3)) = -(q^5) by ring]
    simp only [neg_neg]
    have hq5n : ‖-(q^5)‖ < 1 := by rw [norm_neg]; exact hq5
    rw [qPochhammerInfinity_even_odd (-(q^2)) (-(q^5)) hq5n,
      qPochhammerInfinity_even_odd (q^3) (-(q^5)) hq5n,
      qPochhammerInfinity_even_odd (-(q^5)) (-(q^5)) hq5n]
    rw [show (-(q^5))^2 = q^10 by ring,
      show (-(q^2)) * (-(q^5)) = q^7 by ring,
      show q^3 * (-(q^5)) = -(q^8) by ring,
      show (-(q^5)) * (-(q^5)) = q^10 by ring]
    ring
  have e1 : E1q q = X 1 * X 2 * X 3 * X 4 * X 5 * X 6 * X 7 * X 8 * X 9 * X 10 *
      X 11 * X 12 * X 13 * X 14 * X 15 * X 16 * X 17 * X 18 * X 19 * X 20 := by
    rw [E1q]
    have e := p71_splitPow q hq 1 1 20 (by norm_num) (by norm_num)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] at e
    rw [pow_one] at e
    exact e
  have e2 : E2q q = X 2 * X 4 * X 6 * X 8 * X 10 * X 12 * X 14 * X 16 * X 18 * X 20 := by
    rw [E2q]
    have e := p71_splitPow q hq 2 2 10 (by norm_num) (by norm_num)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] at e
    exact e
  have e4 : C4172 q = X 4 * X 8 * X 12 * X 16 * X 20 := by
    rw [C4172]
    have e := p71_splitPow q hq 4 4 5 (by norm_num) (by norm_num)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] at e
    exact e
  have e5 : E5q q = X 5 * X 10 * X 15 * X 20 := by
    rw [E5q]
    have e := p71_splitPow q hq 5 5 4 (by norm_num) (by norm_num)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] at e
    exact e
  have e10 : E10172 q = X 10 * X 20 := by
    rw [E10172]
    have e := p71_splitPow q hq 10 10 2 (by norm_num) (by norm_num)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] at e
    exact e
  have e20 : E20q q = X 20 := by
    rw [E20q]
    simpa only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] using p71_splitPow q hq 20 20 1 (by norm_num) (by norm_num)
  unfold Xm172
  rw [← schroeter_Xm q hq0 hq, hjtp1, hjtp2]
  rw [hb101, hM 6 (by norm_num), hM 4 (by norm_num), hb10 9, hM 5 (by norm_num), hb10 10,
    hM 2 (by norm_num), hb10 7, hb10 3, hM 8 (by norm_num),
    e1, e2, e4, e5, e10, e20]
  field_simp [hXne 1 (by norm_num), hXne 2 (by norm_num), hXne 3 (by norm_num),
    hXne 4 (by norm_num), hXne 5 (by norm_num), hXne 6 (by norm_num),
    hXne 7 (by norm_num), hXne 8 (by norm_num), hXne 9 (by norm_num),
    hXne 10 (by norm_num), hXne 11 (by norm_num), hXne 12 (by norm_num),
    hXne 13 (by norm_num), hXne 14 (by norm_num), hXne 15 (by norm_num),
    hXne 16 (by norm_num), hXne 17 (by norm_num), hXne 18 (by norm_num),
    hXne 19 (by norm_num), hXne 20 (by norm_num)]

/-- `c · f(q,q⁹) f(q³,q⁷) = ψ(q¹⁰) φ(−q⁵)`. -/
lemma F19F37172_eta (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    c172 q * (F19172 q * F37172 q) = Psi10172 q * Phin5172 q := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℂ, ∀ j, qPochhammerInfinity (q ^ j) (q ^ 20) = X j :=
    ⟨_, fun _ => rfl⟩
  have hXne : ∀ j, 0 < j → X j ≠ 0 := fun j hj => by
    rw [← hX]; exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq j hj) (p71_normPow q hq 20 (by norm_num))
  have hb10 : ∀ j, qPochhammerInfinity (q ^ j) (q ^ 10) = X j * X (j + 10) := fun j => by
    rw [p71_splitPow q hq j 10 2 (by norm_num) (by norm_num)]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_zero, add_zero,
      mul_one, Nat.reduceMul, hX]
  have hM : ∀ j, 0 < j → qPochhammerInfinity (-(q ^ j)) (q ^ 10) =
      X (2 * j) / (X j * X (j + 10)) := fun j hj => by
    rw [eq_div_iff (mul_ne_zero (hXne j hj) (hXne _ (by omega))), ← hX, ← hX, ← hX]
    exact p71_negAtom q hq j
  have hM1 : qPochhammerInfinity (-q) (q ^ 10) = X 2 / (X 1 * X 11) := by
    simpa [pow_one] using hM 1 (by norm_num)
  have hF19 : F19172 q = X 2 * X 18 * X 10 * X 20 / (X 1 * X 11 * X 9 * X 19) := by
    have h1 : F19172 q = qPochhammerInfinity (-q) (q^10) *
        qPochhammerInfinity (-(q^9)) (q^10) * qPochhammerInfinity (q^10) (q^10) := by
      rw [F19172]
      simpa only [Nat.reduceAdd, pow_one] using p71_jtpPos q hq0 hq 1 9 (by norm_num)
    rw [h1, hM1, hM 9 (by norm_num), hb10 10]
    ring
  have hF37 : F37172 q = X 6 * X 14 * X 10 * X 20 / (X 3 * X 13 * X 7 * X 17) := by
    have h1 : F37172 q = qPochhammerInfinity (-(q^3)) (q^10) *
        qPochhammerInfinity (-(q^7)) (q^10) * qPochhammerInfinity (q^10) (q^10) := by
      rw [F37172]
      simpa only [Nat.reduceAdd] using p71_jtpPos q hq0 hq 3 7 (by norm_num)
    rw [h1, hM 3 (by norm_num), hM 7 (by norm_num), hb10 10]
    ring
  have hPhin : Phin5172 q = X 5 ^ 2 * X 15 ^ 2 * X 10 * X 20 := by
    have h1 : Phin5172 q = qPochhammerInfinity (q^5) (q^10) *
        qPochhammerInfinity (q^5) (q^10) * qPochhammerInfinity (q^10) (q^10) := by
      rw [Phin5172]
      simpa only [Nat.reduceAdd] using p71_jtpNeg q hq0 hq 5 5 (by norm_num)
    rw [h1, hb10 5, hb10 10]
    ring
  have hPsi : Psi10172 q = X 20 / X 10 := by
    have hpsi : thetaPsi (q^10) = RNotes.ramanujanTheta (q^10) (q^30) :=
      mul_left_cancel₀ hq0 (p71_psi_ten q)
    have h := psi_ten_mul_S q hq
    have hS : S172 q = X 10 := by rw [S172, hX 10]
    have hW : W172 q = X 20 := by rw [W172, hX 20]
    rw [hpsi, hS, hW] at h
    rw [Psi10172, eq_div_iff (hXne 10 (by norm_num))]
    exact h
  have e1 : E1q q = X 1 * X 2 * X 3 * X 4 * X 5 * X 6 * X 7 * X 8 * X 9 * X 10 *
      X 11 * X 12 * X 13 * X 14 * X 15 * X 16 * X 17 * X 18 * X 19 * X 20 := by
    rw [E1q]
    have e := p71_splitPow q hq 1 1 20 (by norm_num) (by norm_num)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] at e
    rw [pow_one] at e
    exact e
  have e2 : E2q q = X 2 * X 4 * X 6 * X 8 * X 10 * X 12 * X 14 * X 16 * X 18 * X 20 := by
    rw [E2q]
    have e := p71_splitPow q hq 2 2 10 (by norm_num) (by norm_num)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] at e
    exact e
  have e4 : C4172 q = X 4 * X 8 * X 12 * X 16 * X 20 := by
    rw [C4172]
    have e := p71_splitPow q hq 4 4 5 (by norm_num) (by norm_num)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] at e
    exact e
  have e5 : E5q q = X 5 * X 10 * X 15 * X 20 := by
    rw [E5q]
    have e := p71_splitPow q hq 5 5 4 (by norm_num) (by norm_num)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] at e
    exact e
  have e10 : E10172 q = X 10 * X 20 := by
    rw [E10172]
    have e := p71_splitPow q hq 10 10 2 (by norm_num) (by norm_num)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] at e
    exact e
  have e20 : E20q q = X 20 := by
    rw [E20q]
    simpa only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceMul,
      Nat.reduceAdd, hX] using p71_splitPow q hq 20 20 1 (by norm_num) (by norm_num)
  have hc : c172 q = X 1 * X 3 * X 5 ^ 2 * X 7 * X 9 * X 11 * X 13 * X 15 ^ 2 * X 17 * X 19 /
      (X 2 * X 6 * X 10 ^ 2 * X 14 * X 18) := by
    rw [c172, e1, e2, e4, e5, e10, e20]
    field_simp [hXne 1 (by norm_num), hXne 2 (by norm_num), hXne 3 (by norm_num),
      hXne 4 (by norm_num), hXne 5 (by norm_num), hXne 6 (by norm_num),
      hXne 7 (by norm_num), hXne 8 (by norm_num), hXne 9 (by norm_num),
      hXne 10 (by norm_num), hXne 11 (by norm_num), hXne 12 (by norm_num),
      hXne 13 (by norm_num), hXne 14 (by norm_num), hXne 15 (by norm_num),
      hXne 16 (by norm_num), hXne 17 (by norm_num), hXne 18 (by norm_num),
      hXne 19 (by norm_num), hXne 20 (by norm_num)]
  rw [hc, hF19, hF37, hPsi, hPhin]
  field_simp [hXne 1 (by norm_num), hXne 2 (by norm_num), hXne 3 (by norm_num),
    hXne 4 (by norm_num), hXne 5 (by norm_num), hXne 6 (by norm_num),
    hXne 7 (by norm_num), hXne 8 (by norm_num), hXne 9 (by norm_num),
    hXne 10 (by norm_num), hXne 11 (by norm_num), hXne 12 (by norm_num),
    hXne 13 (by norm_num), hXne 14 (by norm_num), hXne 15 (by norm_num),
    hXne 16 (by norm_num), hXne 17 (by norm_num), hXne 18 (by norm_num),
    hXne 19 (by norm_num), hXne 20 (by norm_num)]

/-- `φ(q)² − φ(q⁵)² = 4q f(q,q⁹) f(q³,q⁷)`. -/
lemma sqDiff172 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Phi172 q ^ 2 - Phi5172 q ^ 2 = 4 * q * F19172 q * F37172 q := by
  unfold Phi172 Phi5172 F19172 F37172
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  have h := RNotes.PartI.Chapter02.Euler251Lattice.minus_lanes (-q) (neg_ne_zero.2 hq0) hq'
  rw [RNotes.PartI.Chapter02.Euler251Lattice.S_eq_theta (-q) (-1) (neg_ne_zero.2 hq0) (Or.inr rfl) 1 0 1 1
        (by norm_num) (by norm_num),
      RNotes.PartI.Chapter02.Euler251Lattice.S_eq_theta (-q) (-1) (neg_ne_zero.2 hq0) (Or.inr rfl) 5 0 5 5
        (by norm_num) (by norm_num),
      RNotes.PartI.Chapter02.Euler251Lattice.S_eq_theta (-q) (-1) (neg_ne_zero.2 hq0) (Or.inr rfl) 5 4 9 1
        (by norm_num) (by norm_num),
      RNotes.PartI.Chapter02.Euler251Lattice.S_eq_theta (-q) (-1) (neg_ne_zero.2 hq0) (Or.inr rfl) 5 (-2) 3 7
        (by norm_num) (by norm_num)] at h
  have h1 : (-1 : ℂ) * (-q) ^ 1 = q := by ring
  have h3 : (-1 : ℂ) * (-q) ^ 3 = q ^ 3 := by ring
  have h5 : (-1 : ℂ) * (-q) ^ 5 = q ^ 5 := by ring
  have h7 : (-1 : ℂ) * (-q) ^ 7 = q ^ 7 := by ring
  have h9 : (-1 : ℂ) * (-q) ^ 9 = q ^ 9 := by ring
  rw [h1, h3, h5, h7, h9] at h
  simp only [neg_mul_neg, neg_neg] at h
  rw [RNotes.Entry_1_2_2_Probe.ramanujanTheta_swap (q ^ 9) q] at h
  convert h using 1 <;> ring

/-! ## The product identities -/

lemma Xq_eq_phi5_Pi (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Xq q = Phi5172 q * Pi172 q := by
  have hX := Xq_eta q hq hq0
  have hp5 := Phi5172_eta q hq hq0
  have hP := Pi172_eta q hq hq0
  rw [hX, hp5, hP]
  field_simp [E1q_ne q hq, C4172_ne q hq, E5q_ne q hq, E20q_ne q hq,
    E2q_ne q hq, E10172_ne q hq] <;> ring

lemma Xm172_eq (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Xm172 q = c172 q * Phi5172 q ^ 2 := by
  have hXm := Xm172_eta q hq hq0
  have hp5 := Phi5172_eta q hq hq0
  rw [hXm, hp5]
  unfold c172
  field_simp [E1q_ne q hq, C4172_ne q hq, E5q_ne q hq, E20q_ne q hq,
    E2q_ne q hq, E10172_ne q hq] <;> ring

lemma Phi172_Pi_eq (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Phi172 q * Pi172 q = c172 q * Phi172 q ^ 2 := by
  have hphi := Phi172_eta q hq hq0
  have hP := Pi172_eta q hq hq0
  rw [hphi, hP]
  unfold c172
  field_simp [E1q_ne q hq, C4172_ne q hq, E5q_ne q hq, E20q_ne q hq,
    E2q_ne q hq, E10172_ne q hq] <;> ring

lemma Yq_eq (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Yq q = -(Phi172 q - Phi5172 q) * Pi172 q / 2 := by
  have hX := Xq_eq_phi5_Pi q hq hq0
  have hXm := Xm172_eq q hq hq0
  have hPhi := Phi172_Pi_eq q hq hq0
  have hsq := sqDiff172 q hq hq0
  have hF := F19F37172_eta q hq hq0
  have hW3 : W3 q = (Xm172 q - Xq q) / 2 := by
    unfold Xm172 Xq; ring
  have hW1 : W1 q = -2 * q * Psi10172 q * Phin5172 q := by
    unfold W1 Psi10172 Phin5172; ring
  unfold Yq
  rw [hW1, hW3]
  linear_combination (c172 q / 2) * hsq + (2 * q) * hF - (1/2) * hXm + (1/2) * hX + (1/2) * hPhi

/-- The p01 core identity: `(φ(q) + √5 φ(q⁵)) D₁ = (1+√5) E₂`. -/
lemma p01_core (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (Phi172 q + ((Real.sqrt 5 : ℝ) : ℂ) * Phi5172 q) * D1q q zeta =
      (1 + ((Real.sqrt 5 : ℝ) : ℂ)) * E2q q := by
  have hzeta5 : zeta ^ 5 = 1 := zeta_primitive.pow_eq_one
  have hzeta_norm : ‖zeta‖ = 1 := by rw [zeta, Complex.norm_exp]; simp
  have hzeta2_prim : IsPrimitiveRoot (zeta^2) 5 :=
    zeta_primitive.pow_of_coprime 2 (by norm_num)
  have hzeta2_5 : (zeta^2)^5 = 1 := hzeta2_prim.pow_eq_one
  have hzeta2_1 : zeta^2 ≠ 1 := hzeta2_prim.ne_one (by norm_num)
  have hzeta2_norm : ‖zeta^2‖ = 1 := by rw [norm_pow, hzeta_norm]; norm_num
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hD1ne : D1q q (zeta^2) ≠ 0 := by
    have h1 : ‖zeta^2 * q‖ < 1 := by rw [norm_mul, hzeta2_norm, one_mul]; exact hq
    have h2 : ‖(zeta^2)^4 * q‖ < 1 := by
      rw [norm_mul, norm_pow, hzeta2_norm, one_pow, one_mul]; exact hq
    have h3 : ‖-((zeta^2)^2 * q^2)‖ < 1 := by
      rw [norm_neg, norm_mul, norm_pow, hzeta2_norm, one_pow, one_mul]; exact hq2
    have h4 : ‖-((zeta^2)^3 * q^2)‖ < 1 := by
      rw [norm_neg, norm_mul, norm_pow, hzeta2_norm, one_pow, one_mul]; exact hq2
    unfold D1q
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h1 hq2)
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h2 hq2))
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h3 hq2))
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h4 hq2)
  have halpha : -((zeta^2)^2 + (zeta^2)^3) = alpha := by
    have h6 : zeta^6 = zeta := by
      rw [show zeta^6 = zeta^5 * zeta by ring, hzeta5, one_mul]
    rw [show (zeta^2)^2 = zeta^4 by ring, show (zeta^2)^3 = zeta^6 by ring, h6,
      show zeta^4 + zeta = zeta + zeta^4 by ring, zeta_sum_14]
    ring
  have hLat := lattice_D1 q (zeta^2) hq0 hzeta2_5 hzeta2_1 hzeta2_norm hq
  rw [halpha] at hLat
  have hX := Xq_eq_phi5_Pi q hq hq0
  have hY := Yq_eq q hq hq0
  have hPi : Pi172 q = E2q q * D1q q zeta * D1q q (zeta^2) := rfl
  have hmain : E2q q = D1q q zeta * ((2 + alpha) * Phi5172 q - alpha * Phi172 q) / 2 := by
    have hsub : E2q q ^ 2 * D1q q (zeta^2) =
        E2q q * D1q q zeta * D1q q (zeta^2) *
          (Phi5172 q - alpha * (Phi172 q - Phi5172 q) / 2) := by
      rw [hLat, hX, hY, hPi]
      ring
    have hsub2 : (E2q q * D1q q (zeta^2)) * E2q q =
        (E2q q * D1q q (zeta^2)) *
          (D1q q zeta * (Phi5172 q - alpha * (Phi172 q - Phi5172 q) / 2)) := by
      rw [show (E2q q * D1q q (zeta^2)) * E2q q = E2q q ^ 2 * D1q q (zeta^2) by ring]
      rw [hsub]
      ring
    have hfac : E2q q * D1q q (zeta^2) ≠ 0 := mul_ne_zero (E2q_ne q hq) hD1ne
    have hcancel := mul_left_cancel₀ hfac hsub2
    rw [hcancel]
    ring
  rw [hmain]
  have hr2 : ((Real.sqrt 5 : ℝ) : ℂ)^2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    norm_num
  have halpharel : alpha = (1 - ((Real.sqrt 5 : ℝ) : ℂ)) / 2 := by
    rw [alpha]; push_cast; ring
  rw [halpharel]
  linear_combination ((Phi5172 q - Phi172 q) * D1q q zeta / 4) * hr2

/-- The p02 core identity: `(φ(q) - √5 φ(q⁵)) D₁' = (1-√5) E₂`. -/
lemma p02_core (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (Phi172 q - ((Real.sqrt 5 : ℝ) : ℂ) * Phi5172 q) * D1q q (zeta^2) =
      (1 - ((Real.sqrt 5 : ℝ) : ℂ)) * E2q q := by
  have hzeta5 : zeta ^ 5 = 1 := zeta_primitive.pow_eq_one
  have hzeta1 : zeta ≠ 1 := zeta_primitive.ne_one (by norm_num)
  have hzeta_norm : ‖zeta‖ = 1 := by rw [zeta, Complex.norm_exp]; simp
  have hzeta2_norm : ‖zeta^2‖ = 1 := by rw [norm_pow, hzeta_norm]; norm_num
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hD1ne : D1q q zeta ≠ 0 := by
    have h1 : ‖zeta * q‖ < 1 := by rw [norm_mul, hzeta_norm, one_mul]; exact hq
    have h2 : ‖zeta^4 * q‖ < 1 := by
      rw [norm_mul, norm_pow, hzeta_norm, one_pow, one_mul]; exact hq
    have h3 : ‖-(zeta^2 * q^2)‖ < 1 := by
      rw [norm_neg, norm_mul, norm_pow, hzeta_norm, one_pow, one_mul]; exact hq2
    have h4 : ‖-(zeta^3 * q^2)‖ < 1 := by
      rw [norm_neg, norm_mul, norm_pow, hzeta_norm, one_pow, one_mul]; exact hq2
    unfold D1q
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h1 hq2)
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h2 hq2))
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h3 hq2))
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h4 hq2)
  have hbeta : -(zeta^2 + zeta^3) = beta := by
    rw [zeta_sum_23]; ring
  have hLat := lattice_D1 q zeta hq0 hzeta5 hzeta1 hzeta_norm hq
  rw [hbeta] at hLat
  have hX := Xq_eq_phi5_Pi q hq hq0
  have hY := Yq_eq q hq hq0
  have hPi : Pi172 q = E2q q * D1q q zeta * D1q q (zeta^2) := rfl
  have hmain : E2q q = D1q q (zeta^2) * ((2 + beta) * Phi5172 q - beta * Phi172 q) / 2 := by
    have hsub : E2q q ^ 2 * D1q q zeta =
        E2q q * D1q q zeta * D1q q (zeta^2) *
          (Phi5172 q - beta * (Phi172 q - Phi5172 q) / 2) := by
      rw [hLat, hX, hY, hPi]
      ring
    have hsub2 : (E2q q * D1q q zeta) * E2q q =
        (E2q q * D1q q zeta) *
          (D1q q (zeta^2) * (Phi5172 q - beta * (Phi172 q - Phi5172 q) / 2)) := by
      rw [show (E2q q * D1q q zeta) * E2q q = E2q q ^ 2 * D1q q zeta by ring]
      rw [hsub]
      ring
    have hfac : E2q q * D1q q zeta ≠ 0 := mul_ne_zero (E2q_ne q hq) hD1ne
    have hcancel := mul_left_cancel₀ hfac hsub2
    rw [hcancel]
    ring
  rw [hmain]
  have hr2 : ((Real.sqrt 5 : ℝ) : ℂ)^2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    norm_num
  have habetarel : beta = (1 + ((Real.sqrt 5 : ℝ) : ℂ)) / 2 := by
    rw [beta]; push_cast; ring
  rw [habetarel]
  linear_combination ((Phi5172 q - Phi172 q) * D1q q (zeta^2) / 4) * hr2

end RamanujanLostNotebook.PartI


