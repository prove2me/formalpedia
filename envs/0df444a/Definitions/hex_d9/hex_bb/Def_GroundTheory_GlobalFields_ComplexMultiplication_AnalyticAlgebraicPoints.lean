-- Prove2me | Definitions.hex_d9.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicPoints
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicPoints
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:55:10.678275+00:00
-- url     : https://prove2.me/theorems/d9bb9811-ef1a-5409-b5c8-6b7caa4ef7f1
-- title:
--   Analytic Algebraic Points
-- statement:
--   Definitions and structural lemmas for Analytic Algebraic Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicPoints.lean

import Mathlib
import Definitions.hex_e0.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicGerm
import Definitions.hex_71.hex_5e.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationGroup
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_11.hex_af.Thm_GroundTheory_Global_Elliptic_equation_weierstrassP
import Theorems.hex_00.hex_0d.Thm_GroundTheory_Global_Elliptic_eventually_codiscrete_eval_weierstrassP_ne_zero
import Theorems.hex_16.hex_4d.Thm_GroundTheory_Global_Elliptic_germ_eq_zero_iff
import Theorems.hex_56.hex_ba.Thm_GroundTheory_Global_Elliptic_nonempty_of_mem_codiscrete
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.Global.Elliptic.torusEquivPoint_mk


set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
namespace GroundTheory.Global
namespace Elliptic
theorem mem_meroSubalgebra {f : ℂ → ℂ} : f ∈ meroSubalgebra ↔ Meromorphic f := Iff.rfl
def mero (f : ℂ → ℂ) (hf : Meromorphic f) : meroSubalgebra := ⟨f, mem_meroSubalgebra.2 hf⟩
@[simp] theorem coe_mero (f : ℂ → ℂ) (hf : Meromorphic f) : (mero f hf : ℂ → ℂ) = f := rfl
theorem mkₐ_eq_germ {f : ℂ → ℂ} (hf : Meromorphic f) :
    Ideal.Quotient.mkₐ ℂ meroNull (mero f hf) = germ f :=
  (germ_of hf).symm
theorem mkₐ_eq_zero_iff (a : meroSubalgebra) :
    Ideal.Quotient.mkₐ ℂ meroNull a = 0 ↔ (a : ℂ → ℂ) =ᶠ[codiscrete ℂ] 0 := by
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  rfl
theorem preimage_affine_mem_codiscrete {S : Set ℂ} (hS : S ∈ codiscrete ℂ) {t : ℂ} (ht : t ≠ 0)
    (s : ℂ) : (fun z ↦ t * z + s) ⁻¹' S ∈ codiscrete ℂ := by
  have h := mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hS
  rw [codiscrete, mem_codiscreteWithin_iff_forall_mem_nhdsNE]
  intro x _
  have hc : Continuous fun z : ℂ ↦ t * z + s := by fun_prop
  have hmaps : MapsTo (fun z : ℂ ↦ t * z + s) {x}ᶜ {t * x + s}ᶜ := fun z hz hz' ↦ hz (by
    simp only [mem_singleton_iff, add_left_inj] at hz' ⊢
    exact mul_left_cancel₀ ht hz')
  have := (hc.continuousAt.continuousWithinAt.tendsto_nhdsWithin hmaps) (h _ (mem_univ _))
  rw [compl_univ, union_empty] at this ⊢
  exact this
theorem eventually_affine {p : ℂ → Prop} (h : ∀ᶠ z in codiscrete ℂ, p z) {t : ℂ} (ht : t ≠ 0)
    (s : ℂ) : ∀ᶠ z in codiscrete ℂ, p (t * z + s) :=
  preimage_affine_mem_codiscrete h ht s
theorem eventually_notMem_lattice (L : PeriodPair) : ∀ᶠ z in codiscrete ℂ, z ∉ L.lattice := by
  filter_upwards [eventually_analyticAt L.meromorphic_weierstrassP] with z hz hzL
  have h := hz.meromorphicOrderAt_nonneg
  rw [L.order_weierstrassP z hzL] at h
  exact absurd h (by decide)
theorem meromorphic_eval_comp {f : ℂ → ℂ} (hf : Meromorphic f) (p : ℂ[X]) :
    Meromorphic fun z ↦ p.eval (f z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact fun x ↦ (hp x).add (hq x)
  | monomial n a =>
    simp only [eval_monomial]
    exact fun x ↦ (MeromorphicAt.const a x).mul ((hf x).pow n)
theorem germ_aeval {f : ℂ → ℂ} (hf : Meromorphic f) (p : ℂ[X]) :
    aeval (germ f) p = germ fun z ↦ p.eval (f z) := by
  have hp := meromorphic_eval_comp hf p
  rw [← mkₐ_eq_germ hf, ← mkₐ_eq_germ hp, Polynomial.aeval_algHom_apply]
  congr 1
  apply Subtype.ext
  rw [← Subalgebra.aeval_coe]
  funext z
  rw [Polynomial.aeval_fn_apply]
  simp [Polynomial.aeval_def, Polynomial.eval₂_id]
section Points
variable {W : WeierstrassCurve ℂ}
theorem equation_germ {x y : ℂ → ℂ} (hx : Meromorphic x) (hy : Meromorphic y)
    (h : ∀ᶠ z in codiscrete ℂ, W.toAffine.Equation (x z) (y z)) :
    (W.baseChange MeroField).toAffine.Equation (germ x) (germ y) := by
  set X : meroSubalgebra := mero x hx
  set Y : meroSubalgebra := mero y hy
  have key : Ideal.Quotient.mkₐ ℂ meroNull (Y ^ 2 + algebraMap ℂ _ W.a₁ * X * Y +
      algebraMap ℂ _ W.a₃ * Y - (X ^ 3 + algebraMap ℂ _ W.a₂ * X ^ 2 + algebraMap ℂ _ W.a₄ * X +
      algebraMap ℂ _ W.a₆)) = 0 := by
    rw [mkₐ_eq_zero_iff]
    filter_upwards [h] with z hz
    rw [equation_iff] at hz
    simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow,
      Subalgebra.coe_algebraMap, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
      Pi.zero_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, X, Y, coe_mero]
    linear_combination hz
  rw [← mkₐ_eq_germ hx, ← mkₐ_eq_germ hy, equation_iff]
  simp only [map_sub, map_add, map_mul, map_pow, AlgHom.commutes] at key
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
  linear_combination key
end Points
section Lattice
variable (L : PeriodPair)
theorem meromorphic_weierstrassP_affine (t s : ℂ) : Meromorphic fun z ↦ ℘[L] (t * z + s) :=
  meromorphic_comp_affine L.meromorphic_weierstrassP t s
theorem meromorphic_derivWeierstrassP_half : Meromorphic fun z ↦ ℘'[L] z / 2 :=
  fun x ↦ (L.meromorphic_derivWeierstrassP x).div (MeromorphicAt.const 2 x)
theorem meromorphic_derivWeierstrassP_half_affine (t s : ℂ) :
    Meromorphic fun z ↦ ℘'[L] (t * z + s) / 2 :=
  meromorphic_comp_affine (meromorphic_derivWeierstrassP_half L) t s
theorem equation_affine (t s : ℂ) (ht : t ≠ 0) :
    ((weierstrassCurve L).baseChange MeroField).toAffine.Equation
      (germ fun z ↦ ℘[L] (t * z + s)) (germ fun z ↦ ℘'[L] (t * z + s) / 2) :=
  equation_germ (meromorphic_weierstrassP_affine L t s)
    (meromorphic_derivWeierstrassP_half_affine L t s) (by
      filter_upwards [eventually_affine (eventually_notMem_lattice L) ht s] with z hz
      exact equation_weierstrassP L hz)
theorem equation_base :
    ((weierstrassCurve L).baseChange MeroField).toAffine.Equation
      (germ ℘[L]) (germ fun z ↦ ℘'[L] z / 2) := by
  have h := equation_affine L 1 0 one_ne_zero
  simp only [one_mul, add_zero] at h
  exact h
def basePoint : ((weierstrassCurve L).baseChange MeroField).toAffine.Point :=
  .some _ _ (equation_iff_nonsingular.1 (equation_base L))
def affinePoint (t s : ℂ) (ht : t ≠ 0) : ((weierstrassCurve L).baseChange MeroField).toAffine.Point :=
  .some _ _ (equation_iff_nonsingular.1 (equation_affine L t s ht))
theorem transcendental_germ_weierstrassP : Transcendental ℂ (germ ℘[L]) := by
  rintro ⟨p, hp0, hp⟩
  rw [germ_aeval L.meromorphic_weierstrassP,
    germ_eq_zero_iff (meromorphic_eval_comp L.meromorphic_weierstrassP p)] at hp
  obtain ⟨z, h1, h2⟩ := nonempty_of_mem_codiscrete
    (hp.and (eventually_codiscrete_eval_weierstrassP_ne_zero (L := L) hp0))
  exact h2 (by simpa using h1)
def ellEval : (weierstrassCurve L).toAffine.FunctionField →ₐ[ℂ] MeroField :=
  liftPoint (weierstrassCurve L) (equation_base L) (transcendental_germ_weierstrassP L)
end Lattice
end Elliptic
end GroundTheory.Global


