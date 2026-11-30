-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_tt_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:31:03.060077+00:00
-- url     : https://prove2.me/submissions/5acea216-26ec-4891-8335-21e2907b171f

import Definitions.hex_4d.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_FmodConst
import Definitions.hex_7a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_LimJMemSmulTop
import Theorems.hex_58.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_mk_eq_iff
import Theorems.hex_5b.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_tt_eq_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
namespace ReciprocityTheory.ChartRestriction.G.Pdiv.TL
section Jets
variable {T : Type} [CommRing T]
private theorem vzero_lemma {ρ : Type*} {e : ρ →₀ ℕ} (h : e.degree = 0) : e = 0 := by
  first
  | exact (Finsupp.degree_eq_zero_iff _).mp h
  | exact Finsupp.degree_eq_zero_iff.mp h
private theorem vmul_lemma_2 {ρ K : Type*} [CommRing K] {P Q : MvPowerSeries ρ K} {m n : ℕ}
    (hP : ∀ e : ρ →₀ ℕ, e.degree < m → coeff e P = 0)
    (hQ : ∀ e : ρ →₀ ℕ, e.degree < n → coeff e Q = 0) :
    ∀ e : ρ →₀ ℕ, e.degree < m + n → coeff e (P * Q) = 0 := by
  classical
  intro e he
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hdeg : (x.1 + x.2).degree = x.1.degree + x.2.degree := by
    first
    | exact Finsupp.degree_add _ _
    | exact map_add _ _ _
  rw [hx'] at hdeg
  by_cases h1 : x.1.degree < m
  · rw [hP _ h1, zero_mul]
  · rw [hQ _ (by omega), mul_zero]
private theorem vpow_lemma_3 {ρ K : Type*} [CommRing K] {A : MvPowerSeries ρ K}
    (hA : constantCoeff A = 0) (k : ℕ) :
    ∀ e : ρ →₀ ℕ, e.degree < k → coeff e (A ^ k) = 0 := by
  induction k with
  | zero => intro e he; omega
  | succ k ih =>
    rw [pow_succ]
    refine vmul_lemma_2 ih ?_
    intro e he
    have h0 : e = 0 := vzero_lemma (by omega)
    rw [h0, coeff_zero_eq_constantCoeff_apply, hA]
private theorem vprod_lemma_4 {ι ρ K : Type*} [CommRing K] {A : ι → MvPowerSeries ρ K}
    (hA : ∀ s, constantCoeff (A s) = 0) (d : ι →₀ ℕ) (S : Finset ι) :
    ∀ e : ρ →₀ ℕ, e.degree < ∑ s ∈ S, d s → coeff e (∏ s ∈ S, A s ^ d s) = 0 := by
  classical
  refine Finset.induction_on S (fun e he => by simp at he) (fun a S ha ih => ?_)
  rw [Finset.prod_insert ha, Finset.sum_insert ha]
  exact vmul_lemma_2 (vpow_lemma_3 (hA a) (d a)) ih
private theorem hs_lemma_5 {ρ τ K : Type*} [CommRing K] [Finite ρ] {a : ρ → MvPowerSeries τ K}
    (ha : ∀ s, constantCoeff (a s) = 0) : HasSubst a := by
  first
  | exact HasSubst.of_constantCoeff_zero ha
  | exact hasSubst_of_constantCoeff_zero ha
private theorem osub_lemma_6 {ρ τ K : Type*} [CommRing K] [Finite ρ] {a : ρ → MvPowerSeries τ K}
    (ha0 : ∀ s, constantCoeff (a s) = 0) {N : MvPowerSeries ρ K} {m : ℕ}
    (hN : ∀ d : ρ →₀ ℕ, d.degree < m → coeff d N = 0) :
    ∀ e : τ →₀ ℕ, e.degree < m → coeff e (MvPowerSeries.subst a N) = 0 := by
  intro e he
  rw [MvPowerSeries.coeff_subst (hs_lemma_5 ha0) N e]
  refine (finsum_congr fun d => ?_).trans finsum_zero
  by_cases hd : d.degree < m
  · rw [hN d hd, zero_smul]
  · have hz : coeff e (d.prod fun s n => a s ^ n) = 0 :=
      vprod_lemma_4 ha0 d d.support e (by show e.degree < d.degree; omega)
    rw [hz, smul_zero]
end Jets
section Limits
variable {O : Type} [CommRing O] (p : ℕ) [IsAdicComplete (Ideal.span {(p : O)}) O]
end Limits
end ReciprocityTheory.ChartRestriction.G.Pdiv.TL
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Pdiv.TL
variable {T : Type} [CommRing T]
namespace ReciprocityTheory.ChartRestriction.G.Pdiv.TL
theorem _root_.solution {σ τ : Type} [Finite σ] [Finite τ] (k : ℕ) (a : σ → MvPowerSeries τ T)
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ T) :
    truncTotalAlgHom τ T (k + 1) (MvPowerSeries.subst (R := T) (S := T) a f) =
      MvPolynomial.aeval (fun i => truncTotalAlgHom τ T (k + 1) (a i)) (truncTotal (k + 1) f) := by
  have has : HasSubst a := hs_lemma_5 ha
  have hpoly : ∀ P : MvPolynomial σ T,
      truncTotalAlgHom τ T (k + 1) (MvPowerSeries.subst (R := T) (S := T) a (P : MvPowerSeries σ T)) =
        MvPolynomial.aeval (fun i => truncTotalAlgHom τ T (k + 1) (a i)) P := by
    intro P
    induction P using MvPolynomial.induction_on
    next c =>
      rw [MvPolynomial.coe_C, ← MvPowerSeries.coe_substAlgHom has, MvPowerSeries.c_eq_algebraMap,
        AlgHom.commutes, MvPolynomial.aeval_C, MvPowerSeries.truncTotalAlgHom_apply,
        ← MvPowerSeries.c_eq_algebraMap, ← Ideal.Quotient.mk_algebraMap,
        MvPolynomial.algebraMap_eq]
      refine (limJ_mk_eq_iff k _ _).mpr fun x hx => ?_
      classical
      rw [MvPowerSeries.coeff_truncTotal _ hx, MvPolynomial.coeff_C, MvPowerSeries.coeff_C]
      split_ifs with h1 h2 h2 <;>
        first | rfl | (exfalso; exact h2 h1.symm) | (exfalso; exact h1 h2.symm)
    next p q hp hq =>
      rw [MvPolynomial.coe_add, ← MvPowerSeries.coe_substAlgHom has]
      simp only [map_add]
      rw [MvPowerSeries.coe_substAlgHom has, hp, hq]
    next p n hp =>
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, ← MvPowerSeries.coe_substAlgHom has]
      simp only [map_mul, MvPowerSeries.substAlgHom_X, MvPolynomial.aeval_X]
      rw [MvPowerSeries.coe_substAlgHom has, hp]
  rw [← hpoly, limJ_tt_eq_iff]
  intro x hx
  rw [← sub_eq_zero, ← map_sub, ← MvPowerSeries.coe_substAlgHom has, ← map_sub,
    MvPowerSeries.coe_substAlgHom has]
  refine osub_lemma_6 ha (fun d hd => ?_) x hx
  rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hd, sub_self]
end ReciprocityTheory.ChartRestriction.G.Pdiv.TL
