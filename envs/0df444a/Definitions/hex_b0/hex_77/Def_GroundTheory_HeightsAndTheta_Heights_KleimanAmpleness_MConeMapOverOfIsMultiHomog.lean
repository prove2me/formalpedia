-- Prove2me | Definitions.hex_b0.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MConeMapOverOfIsMultiHomog
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MConeMapOverOfIsMultiHomog
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:25:57.588129+00:00
-- url     : https://prove2.me/theorems/b077c191-56d8-4dda-a645-2b56bd3ee810
-- title:
--   MCone Map Over Of Is Multi Homog
-- statement:
--   Definitions and structural lemmas for MCone Map Over Of Is Multi Homog, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MConeMapOverOfIsMultiHomog.lean

import Mathlib
import Definitions.hex_9a.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestTail
import Definitions.hex_56.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsMonomialNotMem
import Theorems.hex_d9.hex_34.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_isMultiHomog_X_410350c0267f
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_85.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_X
import Theorems.hex_39.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_add
import Theorems.hex_fc.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_mul
import Theorems.hex_c0.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
open ReciprocityTheory.ChartRestriction.G.AI.I1 (isMultiHomog_mul isMultiHomog_add isMultiHomog_X isMultiHomog_one)
namespace ResidueMap
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [Fintype K] in

theorem isMultiHomog_sub {f g : MRingOver F ι} {a : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g a) :
    IsMultiHomog (f - g) a := by
  classical
  intro m hm k
  rcases Finset.mem_union.mp (MvPolynomial.support_sub _ f g hm) with h | h
  exacts [hf m h k, hg m h k]
omit [Fintype K] in

theorem isMultiHomog_C (r : F) : IsMultiHomog (C r : MRingOver F ι) 0 := by
  classical
  intro m hm k
  have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm0
  simp
variable {Ω : Type} [Field Ω] [Algebra F Ω]
theorem mConeMapOver_of_isMultiHomog (y : (Σ k, ι k) → Ω) {g : MRingOver F ι} {d : K → ℕ}
    (hg : IsMultiHomog g d) :
    mConeMapOver F y g = MvPolynomial.C (aeval y g) * ∏ k, (MvPolynomial.X k : MvPolynomial K Ω) ^ d k := by
  classical
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hX : ∏ p : (Σ k, ι k), (MvPolynomial.X p.1 : MvPolynomial K Ω) ^ m p = ∏ k, MvPolynomial.X k ^ d k := by
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun k _ => ?_
    show ∏ i, (MvPolynomial.X k : MvPolynomial K Ω) ^ m ⟨k, i⟩ = _
    rw [Finset.prod_pow_eq_pow_sum, hg m hm k]
  simp only [mConeMapOver, aeval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun i => by simp), Finsupp.prod_fintype _ _ (fun i => by simp)]
  simp only [mul_pow, Finset.prod_mul_distrib, hX, map_mul, map_prod, map_pow,
    MvPolynomial.algebraMap_apply]
  ring
theorem mem_mIdealOver_iff (y : (Σ k, ι k) → Ω) {g : MRingOver F ι} {d : K → ℕ} (hg : IsMultiHomog g d) :
    g ∈ mIdealOver F y ↔ aeval y g = 0 := by
  rw [mIdealOver, RingHom.mem_ker, mConeMapOver_of_isMultiHomog y hg]
  have hP : (∏ k, (MvPolynomial.X k : MvPolynomial K Ω) ^ d k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (MvPolynomial.X_ne_zero k)
  rw [mul_eq_zero, or_iff_left hP, MvPolynomial.C_eq_zero]
variable {K' : Type} [Field K'] [Algebra F K']
theorem vanish {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι k) → K'} (hle : mIdealOver F y ≤ mIdealOver F y')
    {g : MRingOver F ι} {d : K → ℕ} (hg : IsMultiHomog g d) (h : aeval y g = 0) : aeval y' g = 0 :=
  (mem_mIdealOver_iff y' hg).mp (hle ((mem_mIdealOver_iff y hg).mpr h))
theorem ne_zero_of {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι k) → K'} (hle : mIdealOver F y ≤ mIdealOver F y')
    {g : MRingOver F ι} {d : K → ℕ} (hg : IsMultiHomog g d) (hg' : aeval y' g ≠ 0) : aeval y g ≠ 0 :=
  fun h => hg' (vanish hle hg h)
theorem wd {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι k) → K'} (hle : mIdealOver F y ≤ mIdealOver F y')
    {f g f₂ g₂ : MRingOver F ι} {n n₂ : K → ℕ} (hf : IsMultiHomog f n) (hg : IsMultiHomog g n)
    (hf₂ : IsMultiHomog f₂ n₂) (hg₂ : IsMultiHomog g₂ n₂) (hg' : aeval y' g ≠ 0) (hg₂' : aeval y' g₂ ≠ 0)
    (h : aeval y f / aeval y g = aeval y f₂ / aeval y g₂) :
    aeval y' f / aeval y' g = aeval y' f₂ / aeval y' g₂ := by
  rw [div_eq_div_iff (ne_zero_of hle hg hg') (ne_zero_of hle hg₂ hg₂')] at h
  rw [div_eq_div_iff hg' hg₂']
  have h2 : IsMultiHomog (f₂ * g) (n + n₂) := by
    rw [add_comm]; exact isMultiHomog_mul hf₂ hg
  have hp := isMultiHomog_sub (isMultiHomog_mul hf hg₂) h2
  have h0 := vanish hle hp (by rw [map_sub, map_mul, map_mul, h, sub_self])
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
  exact h0
variable (F) in

def fracSet (y : (Σ k, ι k) → Ω) (y' : (Σ k, ι k) → K') : Set Ω :=
  {x | ∃ (f g : MRingOver F ι) (n : K → ℕ), IsMultiHomog f n ∧ IsMultiHomog g n ∧ aeval y' g ≠ 0 ∧
    x = aeval y f / aeval y g}
def locR {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι k) → K'} (hle : mIdealOver F y ≤ mIdealOver F y') :
    Subalgebra F Ω where
  carrier := fracSet F y y'
  mul_mem' := by
    rintro _ _ ⟨f, g, n, hf, hg, hg', rfl⟩ ⟨f₂, g₂, n₂, hf₂, hg₂, hg₂', rfl⟩
    exact ⟨f * f₂, g * g₂, n + n₂, isMultiHomog_mul hf hf₂, isMultiHomog_mul hg hg₂,
      by rw [map_mul]; exact mul_ne_zero hg' hg₂', by rw [map_mul, map_mul, div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨f, g, n, hf, hg, hg', rfl⟩ ⟨f₂, g₂, n₂, hf₂, hg₂, hg₂', rfl⟩
    have h2 : IsMultiHomog (f₂ * g) (n + n₂) := by
      rw [add_comm]; exact isMultiHomog_mul hf₂ hg
    refine ⟨f * g₂ + f₂ * g, g * g₂, n + n₂, isMultiHomog_add (isMultiHomog_mul hf hg₂) h2,
      isMultiHomog_mul hg hg₂, by rw [map_mul]; exact mul_ne_zero hg' hg₂', ?_⟩
    rw [div_add_div _ _ (ne_zero_of hle hg hg') (ne_zero_of hle hg₂ hg₂'), map_add, map_mul, map_mul, map_mul]
    ring
  algebraMap_mem' r := ⟨C r, 1, 0, isMultiHomog_C r, isMultiHomog_one, by simp, by simp⟩
theorem exists_of_mem {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι k) → K'} {hle : mIdealOver F y ≤ mIdealOver F y'}
    {x : Ω} (hx : x ∈ locR hle) :
    ∃ (f g : MRingOver F ι) (n : K → ℕ), IsMultiHomog f n ∧ IsMultiHomog g n ∧ aeval y' g ≠ 0 ∧
      x = aeval y f / aeval y g := hx
def sigmaFun {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι k) → K'} (hle : mIdealOver F y ≤ mIdealOver F y')
    (x : locR hle) : K' :=
  aeval y' (exists_of_mem x.2).choose / aeval y' (exists_of_mem x.2).choose_spec.choose
theorem sigmaFun_eq {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι k) → K'} (hle : mIdealOver F y ≤ mIdealOver F y')
    (x : locR hle) {f g : MRingOver F ι} {n : K → ℕ} (hf : IsMultiHomog f n) (hg : IsMultiHomog g n)
    (hg' : aeval y' g ≠ 0) (hx : (x : Ω) = aeval y f / aeval y g) :
    sigmaFun hle x = aeval y' f / aeval y' g := by
  obtain ⟨hf0, hg0, hg0', hx0⟩ := (exists_of_mem x.2).choose_spec.choose_spec.choose_spec
  exact wd hle hf0 hg0 hf hg hg0' hg' (hx0.symm.trans hx)
def sigma {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι k) → K'} (hle : mIdealOver F y ≤ mIdealOver F y') :
    locR hle →ₐ[F] K' where
  toFun := sigmaFun hle
  map_one' := by
    rw [sigmaFun_eq hle 1 isMultiHomog_one isMultiHomog_one (by simp) (by simp)]; simp
  map_zero' := by
    rw [sigmaFun_eq hle 0 (isMultiHomog_C (0 : F)) isMultiHomog_one (by simp) (by simp)]; simp
  map_mul' x x' := by
    obtain ⟨f, g, n, hf, hg, hg', hx⟩ := exists_of_mem x.2
    obtain ⟨f₂, g₂, n₂, hf₂, hg₂, hg₂', hx₂⟩ := exists_of_mem x'.2
    rw [sigmaFun_eq hle x hf hg hg' hx, sigmaFun_eq hle x' hf₂ hg₂ hg₂' hx₂,
      sigmaFun_eq hle (x * x') (isMultiHomog_mul hf hf₂) (isMultiHomog_mul hg hg₂)
        (by rw [map_mul]; exact mul_ne_zero hg' hg₂')
        (by rw [Subalgebra.coe_mul, hx, hx₂, map_mul, map_mul, div_mul_div_comm]),
      map_mul, map_mul, div_mul_div_comm]
  map_add' x x' := by
    obtain ⟨f, g, n, hf, hg, hg', hx⟩ := exists_of_mem x.2
    obtain ⟨f₂, g₂, n₂, hf₂, hg₂, hg₂', hx₂⟩ := exists_of_mem x'.2
    have h2 : IsMultiHomog (f₂ * g) (n + n₂) := by
      rw [add_comm]; exact isMultiHomog_mul hf₂ hg
    rw [sigmaFun_eq hle x hf hg hg' hx, sigmaFun_eq hle x' hf₂ hg₂ hg₂' hx₂,
      sigmaFun_eq hle (x + x') (isMultiHomog_add (isMultiHomog_mul hf hg₂) h2) (isMultiHomog_mul hg hg₂)
        (by rw [map_mul]; exact mul_ne_zero hg' hg₂')
        (by rw [Subalgebra.coe_add, hx, hx₂, div_add_div _ _ (ne_zero_of hle hg hg') (ne_zero_of hle hg₂ hg₂'),
              map_add, map_mul, map_mul, map_mul]; ring),
      div_add_div _ _ hg' hg₂', map_add, map_mul, map_mul, map_mul]
    ring
  commutes' r := by
    show sigmaFun hle (algebraMap F (locR hle) r) = _
    rw [sigmaFun_eq hle _ (isMultiHomog_C r) isMultiHomog_one (by simp) (by simp)]; simp
end ResidueMap
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


