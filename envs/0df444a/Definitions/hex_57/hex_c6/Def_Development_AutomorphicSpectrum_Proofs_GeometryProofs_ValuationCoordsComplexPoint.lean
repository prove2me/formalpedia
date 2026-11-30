-- Prove2me | Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:38:40.78811+00:00
-- url     : https://prove2.me/theorems/57c65530-c84c-50cb-ae96-b2fa4bbf855f
-- title:
--   Valuation Coords Complex Point
-- statement:
--   Definitions and structural lemmas for Valuation Coords Complex Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuationCoordsComplexPoint.lean

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.LocVal
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
theorem homog_mul {f g : MRing ι} {a b : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g b) :
    IsMultiHomog (f * g) (a + b) := by
  classical
  intro m hm k
  obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, Pi.add_apply, hf m1 hm1 k, hg m2 hm2 k]
theorem homog_one : IsMultiHomog (1 : MRing ι) (0 : K → ℕ) := by
  classical
  intro m hm k
  rw [MvPolynomial.support_one, Finset.mem_singleton] at hm
  subst hm
  simp
theorem homog_zero (a : K → ℕ) : IsMultiHomog (0 : MRing ι) a := by
  intro m hm
  simp at hm
theorem homog_add {f g : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g a) :
    IsMultiHomog (f + g) a := by
  classical
  intro m hm k
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hf m h k
  · exact hg m h k
theorem homog_neg {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) : IsMultiHomog (-f) a := by
  intro m hm k
  exact hf m (by simpa [MvPolynomial.support_neg] using hm) k
theorem aeval_scale {A : Type} [CommRing A] [Algebra ℤ A] {g : MRing ι} {a : K → ℕ} (hg : IsMultiHomog g a)
    (c : K → A) (z : (Σ k, ι k) → A) :
    aeval (fun p => c p.1 * z p) g = (∏ k, c k ^ a k) * aeval z g := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∏ p, (c p.1 * z p) ^ d p = (∏ p, c p.1 ^ d p) * ∏ p, z p ^ d p := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [mul_pow]
  have h2 : ∏ p : (Σ k, ι k), c p.1 ^ d p = ∏ k, c k ^ a k := by
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun k _ => ?_
    show ∏ y, c k ^ d ⟨k, y⟩ = _
    rw [Finset.prod_pow_eq_pow_sum, hg d hd k]
  rw [h1, h2]
  ring
theorem mem_mCoordIdeal_of_aeval_eq_zero (y : (Σ k, ι k) → Ω) {f : MRing ι} {d : K → ℕ}
    (hf : IsMultiHomog f d) (h0 : aeval y f = 0) : f ∈ mCoordIdeal y := by
  rw [mCoordIdeal, RingHom.mem_ker]
  show aeval (fun p => MvPolynomial.C (y p) * MvPolynomial.X p.1) f = 0
  have e : (fun p : (Σ k, ι k) => (MvPolynomial.C (y p) * MvPolynomial.X p.1 : MvPolynomial K Ω)) =
      fun p => MvPolynomial.X p.1 * MvPolynomial.C (y p) := by
    funext p
    exact mul_comm _ _
  rw [e, aeval_scale hf]
  have e2 : aeval (fun p => (MvPolynomial.C (y p) : MvPolynomial K Ω)) f =
      (MvPolynomial.C : Ω →+* MvPolynomial K Ω).toIntAlgHom (aeval y f) := by
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  rw [e2, h0, map_zero, mul_zero]
variable (y : (Σ k, ι k) → Ω) (w : (Σ k, ι k) → ℂ)
def IsVal (a : Ω) (v : ℂ) : Prop :=
  ∃ (d : K → ℕ) (g h : MRing ι), IsMultiHomog g d ∧ IsMultiHomog h d ∧ aeval w h ≠ 0 ∧
    aeval y g = a * aeval y h ∧ aeval w g = v * aeval w h
variable {y w}
theorem aeval_eq_zero_of (hw : w ∈ Small.ptsOver ℂ (mCoordIdeal y)) {f : MRing ι} {d : K → ℕ}
    (hf : IsMultiHomog f d) (h0 : aeval y f = 0) : aeval w f = 0 :=
  hw.2 f (mem_mCoordIdeal_of_aeval_eq_zero y hf h0)
theorem IsVal.unique (hw : w ∈ Small.ptsOver ℂ (mCoordIdeal y)) {a : Ω} {v v' : ℂ}
    (h1 : IsVal y w a v) (h2 : IsVal y w a v') : v = v' := by
  obtain ⟨d, g, h, hg, hh, hn, hy, hv⟩ := h1
  obtain ⟨d', g', h', hg', hh', hn', hy', hv'⟩ := h2
  have hF : IsMultiHomog (g * h' + -(g' * h)) (d + d') :=
    homog_add (homog_mul hg hh') (by
      have := homog_neg (homog_mul hg' hh)
      rwa [add_comm d' d] at this)
  have h0 := aeval_eq_zero_of hw hF (by
    simp only [map_add, map_neg, map_mul, hy, hy']
    ring)
  simp only [map_add, map_neg, map_mul, hv, hv'] at h0
  have : (v - v') * (aeval w h * aeval w h') = 0 := by linear_combination h0
  rcases mul_eq_zero.mp this with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h (mul_ne_zero hn hn')
theorem IsVal.add {a b : Ω} {v u : ℂ} (h1 : IsVal y w a v) (h2 : IsVal y w b u) :
    IsVal y w (a + b) (v + u) := by
  obtain ⟨d, g, h, hg, hh, hn, hy, hv⟩ := h1
  obtain ⟨d', g', h', hg', hh', hn', hy', hv'⟩ := h2
  refine ⟨d + d', g * h' + g' * h, h * h', homog_add (homog_mul hg hh') ?_, homog_mul hh hh',
    ?_, ?_, ?_⟩
  · have := homog_mul hg' hh
    rwa [add_comm d' d] at this
  · rw [map_mul]; exact mul_ne_zero hn hn'
  · simp only [map_add, map_mul, hy, hy']; ring
  · simp only [map_add, map_mul, hv, hv']; ring
theorem IsVal.mul {a b : Ω} {v u : ℂ} (h1 : IsVal y w a v) (h2 : IsVal y w b u) :
    IsVal y w (a * b) (v * u) := by
  obtain ⟨d, g, h, hg, hh, hn, hy, hv⟩ := h1
  obtain ⟨d', g', h', hg', hh', hn', hy', hv'⟩ := h2
  refine ⟨d + d', g * g', h * h', homog_mul hg hg', homog_mul hh hh', ?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hn hn'
  · simp only [map_mul, hy, hy']; ring
  · simp only [map_mul, hv, hv']; ring
theorem IsVal.neg {a : Ω} {v : ℂ} (h1 : IsVal y w a v) : IsVal y w (-a) (-v) := by
  obtain ⟨d, g, h, hg, hh, hn, hy, hv⟩ := h1
  refine ⟨d, -g, h, homog_neg hg, hh, hn, ?_, ?_⟩
  · simp only [map_neg, hy]; ring
  · simp only [map_neg, hv]; ring
theorem isVal_one : IsVal y w 1 1 :=
  ⟨0, 1, 1, homog_one, homog_one, by simp, by simp, by simp⟩
theorem isVal_zero : IsVal y w 0 0 :=
  ⟨0, 0, 1, homog_zero 0, homog_one, by simp, by simp, by simp⟩
def locRing (y : (Σ k, ι k) → Ω) (w : (Σ k, ι k) → ℂ) : Subring Ω where
  carrier := {a | ∃ v, IsVal y w a v}
  mul_mem' := fun ⟨v, hv⟩ ⟨u, hu⟩ => ⟨_, hv.mul hu⟩
  one_mem' := ⟨1, isVal_one⟩
  add_mem' := fun ⟨v, hv⟩ ⟨u, hu⟩ => ⟨_, hv.add hu⟩
  zero_mem' := ⟨0, isVal_zero⟩
  neg_mem' := fun ⟨v, hv⟩ => ⟨_, hv.neg⟩
def locVal (a : locRing y w) : ℂ := Classical.choose a.2
theorem isVal_locVal (a : locRing y w) : IsVal y w a (locVal a) := Classical.choose_spec a.2
theorem locVal_eq (hw : w ∈ Small.ptsOver ℂ (mCoordIdeal y)) {a : locRing y w} {v : ℂ}
    (h : IsVal y w a v) : locVal a = v :=
  (isVal_locVal a).unique hw h
def locHom (hw : w ∈ Small.ptsOver ℂ (mCoordIdeal y)) : locRing y w →+* ℂ where
  toFun := locVal
  map_one' := locVal_eq hw isVal_one
  map_mul' a b := locVal_eq hw ((isVal_locVal a).mul (isVal_locVal b))
  map_zero' := locVal_eq hw isVal_zero
  map_add' a b := locVal_eq hw ((isVal_locVal a).add (isVal_locVal b))
end GlobalTheory.CompanionTheory.Ar.LocVal


