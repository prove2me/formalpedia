-- Prove2me | Definitions.hex_4e.hex_4d.Def_PNT_ZeroFree_433_0264_parallel1_1
-- name    : PNT_ZeroFree_433_0264_parallel1_1
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-11T12:36:07.028325+00:00
-- url     : https://prove2.me/theorems/4e4d47d7-efd2-4a1f-8e35-3f56fbcfc98f
-- title:
--   Zero-free region foundations: GaussSum.FiniteTranslations [0264_parallel1_1]
-- statement:
--   Definitions and proved supporting lemmas from the following source modules:
--
--   - OAI.NumberTheory.DirichletL.GaussSum.FiniteTranslations
--
--   These declarations form part of the analytic and arithmetic foundations of the Dirichlet L-function nonvanishing argument in the half-plane Re(s) > 7/8. The original namespaces and hypotheses are retained. The code is ported to Lean 4.33.1 and the pinned Mathlib environment; every included lemma has a complete proof.
-- source:
--   https://github.com/OpenAI/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/OAI/NumberTheory/DirichletL/GaussSum/FiniteTranslations.lean#L83-L324

import Definitions.hex_ef.hex_09.Def_PNT_ZeroFree_433_0004
import Definitions.hex_00.hex_8b.Def_PNT_ZeroFree_433_0007
import Definitions.hex_fd.hex_3b.Def_PNT_ZeroFree_433_0009
import Definitions.hex_1c.hex_ca.Def_PNT_ZeroFree_433_0013
import Definitions.hex_08.hex_59.Def_PNT_ZeroFree_433_0040
import Definitions.hex_0f.hex_23.Def_PNT_ZeroFree_433_0046_1_1
import Definitions.hex_f1.hex_66.Def_PNT_ZeroFree_433_0067
import Definitions.hex_0b.hex_f8.Def_PNT_ZeroFree_433_0068_1
import Definitions.hex_bb.hex_a0.Def_PNT_ZeroFree_433_0071
import Definitions.hex_77.hex_bf.Def_PNT_ZeroFree_433_0075
import Definitions.hex_c2.hex_11.Def_PNT_ZeroFree_433_0085
import Definitions.hex_79.hex_23.Def_PNT_ZeroFree_433_0111
import Definitions.hex_a6.hex_6e.Def_PNT_ZeroFree_433_0148
import Definitions.hex_5e.hex_6e.Def_PNT_ZeroFree_433_0173_parallel1
import Definitions.hex_32.hex_0e.Def_PNT_ZeroFree_433_0190_parallel1
import Definitions.hex_3c.hex_b4.Def_PNT_ZeroFree_433_0229_parallel1
import Definitions.hex_8a.hex_73.Def_PNT_ZeroFree_433_0240_parallel1
import Definitions.hex_32.hex_cc.Def_PNT_ZeroFree_433_0241
import Definitions.hex_20.hex_0c.Def_PNT_ZeroFree_433_0242_parallel2
import Definitions.hex_1b.hex_98.Def_PNT_ZeroFree_433_0260_parallel2
import Definitions.hex_6e.hex_66.Def_PNT_ZeroFree_433_0274_parallel1
import Definitions.hex_d0.hex_f2.Def_PNT_ZeroFree_433_0275_parallel1

/- Supporting zero-free-region estimates, split at Lean command boundaries.
Uniquely named private helpers in the first part are promoted
so the remaining estimates can use them across the module boundary.
https://github.com/OpenAI/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/OAI/NumberTheory/DirichletL/GaussSum/FiniteTranslations.lean
-/
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section
namespace OAI

noncomputable section

open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter
open MulChar AddChar
open MulChar AddChar
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics Ideal NumberField
open Filter
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open scoped BigOperators
open scoped BigOperators Classical
open scoped BigOperators Classical
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical

namespace CompletedGauss
open Filter MeasureTheory
open scoped Classical BigOperators Topology ContDiff

open CubicEisenstein

lemma positive_cpow_comp_continuous (r : ℝ) (hr : 0<r)
    (f : ℝ→ℂ) (hf : Continuous f) : Continuous (fun t=>(r:ℂ)^(f t)) := by
  let : NeZero (r:ℂ) := ⟨Complex.ofReal_ne_zero.mpr hr.ne'⟩
  exact (_root_.continuous_const_cpow (r:ℂ)).comp hf


end CompletedGauss

namespace CubicEisenstein

section
open scoped BigOperators Classical
open MeasureTheory
open Finset AddChar MulChar EisensteinEmbedding

section
local notation "Eis" => ActualEisensteinCubic.O

def finiteTranslationMultiplier {ι : Type*} [Fintype ι]
    (shift weight : ι→ℂ) (h : Eis) : ℂ :=
  ∑i,weight i*ShortDraftTrace.breveE (cuspFrequency h*shift i)

lemma finiteTranslationMultiplier_norm {ι : Type*} [Fintype ι]
    (shift weight : ι→ℂ) (h : Eis) :
    ‖finiteTranslationMultiplier shift weight h‖≤∑i,‖weight i‖ := by
  unfold finiteTranslationMultiplier
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,breveE_norm,mul_one]


end

section
local notation "Eis" => ActualEisensteinCubic.O

def finiteAdditiveFourierCoeff {R : Type*} [CommRing R] [Fintype R]
    (ψ : AddChar R ℂ) (φ : R→ℂ) (h : R) : ℂ :=
  (∑x,φ x*ψ (-h*x))/(Fintype.card R:ℂ)

lemma finiteAdditiveFourier_inversion {R : Type*} [CommRing R] [Fintype R]
    (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (φ : R→ℂ) (x : R) :
    (∑h,finiteAdditiveFourierCoeff ψ φ h*ψ (h*x))=φ x := by
  have hN : (Fintype.card R:ℂ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (∑h,∑y,φ y*ψ (-h*y)*ψ (h*x))/(Fintype.card R:ℂ) := by
      simp only [finiteAdditiveFourierCoeff,div_mul_eq_mul_div,Finset.sum_mul,Finset.sum_div]
    _ = (∑y,φ y*∑h,ψ (h*(x-y)))/(Fintype.card R:ℂ) := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      rw [mul_assoc,←AddChar.map_add_eq_mul]
      congr 2
      ring
    _ = (∑y,φ y*(if x-y=0 then (Fintype.card R:ℂ) else 0))/(Fintype.card R:ℂ) := by
      simp only [AddChar.sum_mulShift _ hψ,apply_ite,Nat.cast_zero]
    _ = φ x := by
      have he : (∑y,φ y*(if x-y=0 then (Fintype.card R:ℂ) else 0))=
          φ x*(Fintype.card R:ℂ) := by
        simp [sub_eq_zero]
      rw [he,mul_div_cancel_right₀ _ hN]

lemma finiteAdditiveFourierCoeff_norm {R : Type*} [CommRing R] [Fintype R]
    (ψ : AddChar R ℂ) (φ : R→ℂ) (hφ : ∀x,‖φ x‖≤1) (h : R) :
    ‖finiteAdditiveFourierCoeff ψ φ h‖≤1 := by
  have hN : (0:ℝ)<Fintype.card R:=by exact_mod_cast Fintype.card_pos
  rw [finiteAdditiveFourierCoeff,norm_div,Complex.norm_natCast]
  apply (div_le_one hN).mpr
  calc
    _ ≤ ∑x,‖φ x*ψ (-h*x)‖ := norm_sum_le _ _
    _ ≤ ∑_x : R,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      simpa only [norm_mul,AddChar.norm_apply,mul_one] using hφ x
    _ = _ := by simp

def thetaFourierTranslation (c : Eis) (h : Eis⧸Ideal.span {c}) : ℂ :=
  ConcreteTraceCRT.eisLam^2*ConcreteTraceCRT.eisEmbedding (Quotient.out h)/
    ConcreteTraceCRT.eisEmbedding c

lemma thetaFourierTranslation_phase (c : Eis) (hc : c≠0)
    (h : Eis⧸Ideal.span {c}) (x : Eis) :
    ShortDraftTrace.breveE (-cuspFrequency x*thetaFourierTranslation c h)=
      quotientTrace c hc (h*Ideal.Quotient.mk _ x) := by
  have hm : h*Ideal.Quotient.mk _ x=Ideal.Quotient.mk _ (Quotient.out h*x) := by
    rw [map_mul,Ideal.Quotient.mk_out]
  rw [hm]
  simp only [quotientTrace,ConcreteTraceCRT.eisTraceModChar,IdealGaussCRT.traceModChar_mk]
  congr 1
  unfold cuspFrequency thetaFourierTranslation
  rw [map_mul]
  have hc0:=ConcreteTraceCRT.eisEmbedding_ne_zero hc
  have hl:=ConcreteTraceCRT.eisLam_ne_zero
  field_simp
  linear_combination -(ConcreteTraceCRT.eisEmbedding x*
    ConcreteTraceCRT.eisEmbedding (Quotient.out h))*TraceLambdaPhase.eisLam_sq


end


end


end CubicEisenstein

end

end OAI

end


