-- Prove2me | solution 1 for GlobalTheory.PhiGam.Close.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:01:47.896476+00:00
-- url     : https://prove2.me/submissions/c480de97-3e8d-4cc9-a2a3-b41167d60f5b

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_00.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CloseVectorNeZero
import Theorems.hex_da.hex_a2.Thm_GlobalTheory_PhiGam_vv_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.PhiGam.Close
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
open scoped LaurentSeries PowerSeries in
variable {k : Type} [Field k] in
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] in
private lemma laurentSeriesVariableV_pow_eq_ofPowerSeries_lemma (n : ℕ) :
    _root_.GlobalTheory.PhiGam.vv k ^ n = HahnSeries.ofPowerSeries ℤ k (PowerSeries.X ^ n) := by
  rw [_root_.GlobalTheory.PhiGam.vv_eq_coe_X, map_pow]
open scoped LaurentSeries PowerSeries in
variable {k : Type} [Field k] in
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] in
private lemma exists_laurentVariable_pow_mul_eq_ofPowerSeries_lemma_2 (c : k⸨X⸩) :
    ∃ (b : ℕ) (p : k⟦X⟧), _root_.GlobalTheory.PhiGam.vv k ^ b * c = HahnSeries.ofPowerSeries ℤ k p := by
  have e := c.single_order_mul_powerSeriesPart
  generalize c.order = t at e ⊢
  generalize c.powerSeriesPart = p at e
  subst e
  refine ⟨(-t).toNat, PowerSeries.X ^ (t + (-t).toNat).toNat * p, ?_⟩
  rw [map_mul, laurentSeriesVariableV_pow_eq_ofPowerSeries_lemma, HahnSeries.ofPowerSeries_X_pow,
    HahnSeries.ofPowerSeries_X_pow, ← mul_assoc, HahnSeries.single_mul_single, one_mul]
  have h : (((t + ((-t).toNat : ℤ)).toNat : ℕ) : ℤ) = ((-t).toNat : ℤ) + t := by omega
  rw [h]
open scoped LaurentSeries PowerSeries in
variable {k : Type} [Field k] in
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] in
private lemma laurentVariable_pow_mul_mem_of_frobenius_lemma_3 {l : ℕ} (hl : 0 < l) (R : _root_.GlobalTheory.PhiGam.RingPG k l) (m : ℕ) (c : k⸨X⸩)
    (hc : _root_.GlobalTheory.PhiGam.vv k ^ m * R.φ c ∈ Set.range (HahnSeries.ofPowerSeries ℤ k)) :
    _root_.GlobalTheory.PhiGam.vv k ^ (m / l) * c ∈ Set.range (HahnSeries.ofPowerSeries ℤ k) := by
  have hq := Nat.lt_mul_div_succ m hl
  generalize m / l = q at hq ⊢
  by_cases hc0 : c = 0
  · exact ⟨0, by simp [hc0]⟩
  have hp0 : PowerSeries.constantCoeff c.powerSeriesPart ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff]
    simpa using (mt HahnSeries.coeff_order_eq_zero.mp hc0)
  have e := c.single_order_mul_powerSeriesPart
  generalize c.order = t at e
  generalize c.powerSeriesPart = p at e hp0
  subst e
  by_cases ht : -(q : ℤ) ≤ t
  · refine ⟨PowerSeries.X ^ ((q : ℤ) + t).toNat * p, ?_⟩
    rw [map_mul, HahnSeries.ofPowerSeries_X_pow, laurentSeriesVariableV_pow_eq_ofPowerSeries_lemma,
      HahnSeries.ofPowerSeries_X_pow, ← mul_assoc, HahnSeries.single_mul_single, one_mul]
    have h : ((((q : ℤ) + t).toNat : ℕ) : ℤ) = (q : ℤ) + t := by omega
    rw [h]
  exfalso
  push_neg at ht
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = -t := ⟨(-t).toNat, by omega⟩
  have hms : m < l * s := lt_of_lt_of_le hq (Nat.mul_le_mul_left l (by omega))
  obtain ⟨b, hb⟩ := R.φ_int p
  obtain ⟨b', hb'⟩ := R.φ_int p⁻¹
  have hbb : b * b' = 1 := (HahnSeries.ofPowerSeries_injective :
      Function.Injective (HahnSeries.ofPowerSeries ℤ k)) (by
    rw [map_mul, ← hb, ← hb', ← map_mul, ← map_mul, PowerSeries.mul_inv_cancel _ hp0, map_one, map_one])
  have hb0 : PowerSeries.constantCoeff b ≠ 0 := fun h0 => by
    have := congrArg PowerSeries.constantCoeff hbb
    simp [h0] at this
  obtain ⟨u, hu⟩ := R.φ_v
  obtain ⟨q', hq'⟩ := hc
  have e1 : _root_.GlobalTheory.PhiGam.vv k ^ s * ((HahnSeries.single t) 1 * (HahnSeries.ofPowerSeries ℤ k) p) =
      HahnSeries.ofPowerSeries ℤ k p := by
    rw [laurentSeriesVariableV_pow_eq_ofPowerSeries_lemma, HahnSeries.ofPowerSeries_X_pow, ← mul_assoc,
      HahnSeries.single_mul_single, one_mul, hs, neg_add_cancel]
    exact one_mul _
  have e2 : (HahnSeries.ofPowerSeries ℤ k (u : k⟦X⟧) * _root_.GlobalTheory.PhiGam.vv k ^ l) ^ s *
      R.φ ((HahnSeries.single t) 1 * (HahnSeries.ofPowerSeries ℤ k) p) =
      HahnSeries.ofPowerSeries ℤ k b := by
    rw [← hu, ← map_pow, ← map_mul, e1, hb]
  have rhs : HahnSeries.ofPowerSeries ℤ k ((u : k⟦X⟧) ^ s * PowerSeries.X ^ (l * s - m) * q') =
      (HahnSeries.ofPowerSeries ℤ k (u : k⟦X⟧)) ^ s * _root_.GlobalTheory.PhiGam.vv k ^ (l * s - m) *
        HahnSeries.ofPowerSeries ℤ k q' := by
    rw [laurentSeriesVariableV_pow_eq_ofPowerSeries_lemma, map_mul, map_mul, map_pow]
  have split : _root_.GlobalTheory.PhiGam.vv k ^ (l * s) =
      _root_.GlobalTheory.PhiGam.vv k ^ (l * s - m) * _root_.GlobalTheory.PhiGam.vv k ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hms.le]
  have e3 : HahnSeries.ofPowerSeries ℤ k b =
      HahnSeries.ofPowerSeries ℤ k ((u : k⟦X⟧) ^ s * PowerSeries.X ^ (l * s - m) * q') := by
    rw [← e2, rhs, hq', mul_pow, ← pow_mul, split]
    ring
  have e4 := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective e3)
  have hpos : 0 < l * s - m := by omega
  simp [PowerSeries.constantCoeff_X, zero_pow hpos.ne'] at e4
  exact hb0 e4
end GlobalTheory.PhiGam.Close
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Close
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
namespace GlobalTheory.PhiGam.Close
namespace _root_.GlobalTheory.PhiGam.Close
theorem _root_.solution {l : ℕ} (hl : 0 < l)
    (R : _root_.GlobalTheory.PhiGam.RingPG k l) [FiniteDimensional k⸨X⸩ V] (f : V →ₗ[k] V)
    (hf : _root_.GlobalTheory.PhiGam.Semi R.φ f)
    (het : Submodule.span k⸨X⸩ (Set.range f) = ⊤) (N : Submodule k⟦X⟧ V)
    (hN : _root_.GlobalTheory.PhiGam.IsLat N) (m : ℕ) (x : V)
    (h : _root_.GlobalTheory.PhiGam.vv k ^ m • f x ∈ _root_.GlobalTheory.PhiGam.pull f N) :
    _root_.GlobalTheory.PhiGam.vv k ^ (m / l) • x ∈ N := by
  obtain ⟨hfg, hspan⟩ := hN
  have hf' : ∀ (a : k⸨X⸩) (y : V), f (a • y) = R.φ a • f y := hf
  have smul_eq : ∀ (p : k⟦X⟧) (y : V), p • y = HahnSeries.ofPowerSeries ℤ k p • y := fun p y => by
    rw [← LaurentSeries.coe_algebraMap, algebraMap_smul]
  haveI : Module.Finite k⟦X⟧ N := Module.Finite.iff_fg.mpr hfg
  haveI : Module.IsTorsionFree k⟦X⟧ N := ⟨fun p hp y z hyz => by
    have hp0 : HahnSeries.ofPowerSeries ℤ k p ≠ 0 := fun h0 =>
      hp.ne_zero ((HahnSeries.ofPowerSeries_injective :
        Function.Injective (HahnSeries.ofPowerSeries ℤ k)) (h0.trans (map_zero _).symm))
    have h1 := congrArg Subtype.val hyz
    simp only [Submodule.coe_smul] at h1
    rw [smul_eq, smul_eq] at h1
    exact Subtype.ext (smul_right_injective V hp0 h1)⟩
  haveI : Module.Free k⟦X⟧ N := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis k⟦X⟧ N
  let e : Module.Free.ChooseBasisIndex k⟦X⟧ N → V := fun i => (b i : V)
  have mem_N : ∀ y ∈ N, ∃ g : Module.Free.ChooseBasisIndex k⟦X⟧ N → k⟦X⟧,
      y = ∑ i, HahnSeries.ofPowerSeries ℤ k (g i) • e i := by
    intro y hy
    refine ⟨fun i => b.repr ⟨y, hy⟩ i, ?_⟩
    have := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    simp only [e, ← smul_eq]
    exact this.symm
  have espan : ⊤ ≤ Submodule.span k⸨X⸩ (Set.range e) := by
    rw [← hspan]
    refine Submodule.span_le.mpr fun y hy => ?_
    obtain ⟨g, rfl⟩ := mem_N y hy
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have eindep : LinearIndependent k⸨X⸩ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hex := fun i => exists_laurentVariable_pow_mul_eq_ofPowerSeries_lemma_2 (k := k) (g i)
    choose a r hr using hex
    set A := Finset.univ.sup a
    have hA : ∀ i, _root_.GlobalTheory.PhiGam.vv k ^ A * g i =
        HahnSeries.ofPowerSeries ℤ k (PowerSeries.X ^ (A - a i) * r i) := by
      intro i
      rw [map_mul, ← laurentSeriesVariableV_pow_eq_ofPowerSeries_lemma, ← hr, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (Finset.le_sup (f := a) (Finset.mem_univ i))]
    have hsum : ∑ i, (PowerSeries.X ^ (A - a i) * r i) • b i = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
      simp only [smul_eq, ← hA, ← smul_smul]
      rw [← Finset.smul_sum]
      simp only [e] at hg
      rw [hg, smul_zero]
    have hz := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum
    intro i
    have h0 : _root_.GlobalTheory.PhiGam.vv k ^ A * g i = 0 := by rw [hA, hz i, map_zero]
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (_root_.GlobalTheory.PhiGam.vv_ne_zero k))
  let eB := Module.Basis.mk eindep espan
  have f_sum : ∀ c : Module.Free.ChooseBasisIndex k⟦X⟧ N → k⸨X⸩,
      f (∑ i, c i • e i) = ∑ i, R.φ (c i) • f (e i) := by
    intro c
    rw [map_sum]
    simp only [hf']
  have fespan : ⊤ ≤ Submodule.span k⸨X⸩ (Set.range (fun i => f (e i))) := by
    rw [← het]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, rfl⟩
    have hy : ∑ i, eB.repr y i • e i = y := by
      simpa only [eB, Module.Basis.mk_apply] using eB.sum_repr y
    rw [← hy, f_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have findep : LinearIndependent k⸨X⸩ (fun i => f (e i)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank fespan (Module.finrank_eq_card_basis eB).symm
  let fB := Module.Basis.mk findep fespan
  have fB_repr : ∀ c : Module.Free.ChooseBasisIndex k⟦X⟧ N → k⸨X⸩,
      fB.repr (∑ i, c i • f (e i)) = c := by
    intro c
    have := fB.repr_sum_self c
    simp only [fB, Module.Basis.mk_apply] at this
    exact this
  let P : Submodule k⟦X⟧ V :=
    { carrier := {y | ∀ i, fB.repr y i ∈ Set.range (HahnSeries.ofPowerSeries ℤ k)}
      add_mem' := by
        rintro y z hy hz i
        obtain ⟨p, hp⟩ := hy i
        obtain ⟨p', hp'⟩ := hz i
        exact ⟨p + p', by simp [hp, hp']⟩
      zero_mem' := fun i => ⟨0, by simp⟩
      smul_mem' := by
        rintro p y hy i
        obtain ⟨p', hp'⟩ := hy i
        refine ⟨p * p', ?_⟩
        rw [smul_eq, map_smul, Finsupp.smul_apply, smul_eq_mul, ← hp', map_mul] }
  have span_le : _root_.GlobalTheory.PhiGam.pull f N ≤ P := by
    unfold _root_.GlobalTheory.PhiGam.pull
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, hy, rfl⟩ i
    obtain ⟨g, rfl⟩ := mem_N y hy
    rw [f_sum, fB_repr]
    obtain ⟨c, hc⟩ := R.φ_int (g i)
    exact ⟨c, hc.symm⟩
  have hx : ∑ i, eB.repr x i • e i = x := by
    simpa only [eB, Module.Basis.mk_apply] using eB.sum_repr x
  have hP := span_le h
  rw [← hx, f_sum, Finset.smul_sum] at hP
  simp only [smul_smul] at hP
  have hcoef : ∀ i, _root_.GlobalTheory.PhiGam.vv k ^ (m / l) * eB.repr x i ∈
      Set.range (HahnSeries.ofPowerSeries ℤ k) := by
    intro i
    have := hP i
    rw [fB_repr] at this
    exact laurentVariable_pow_mul_mem_of_frobenius_lemma_3 hl R m _ this
  choose r hr using hcoef
  rw [← hx, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_smul, ← hr i, ← smul_eq]
  exact Submodule.smul_mem _ _ (b i).2
end _root_.GlobalTheory.PhiGam.Close
end GlobalTheory.PhiGam.Close
