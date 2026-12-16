-- Prove2me | Definitions.hex_06.hex_cc.Def_Chemotaxis_Paper3_StaticWAParityProjection
-- name    : Chemotaxis_Paper3_StaticWAParityProjection
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:06:05.471235+00:00
-- url     : https://prove2.me/theorems/06cce038-c560-5422-b03b-7c684c078e9d
-- title:
--   Projection onto odd purely imaginary Wiener coefficients
-- statement:
--   For every $r\in\mathbb N$, reflection of the Fourier index and conjugation of each coefficient define real-linear isometries of the bilateral weighted Wiener space. The continuous real-linear projection $P$ formed from these maps acts by
--   $$
--   (Pa)_n=\frac14\left(a_n-a_{-n}-\overline{a_n}+\overline{a_{-n}}\right),\qquad n\in\mathbb Z.
--   $$
--   Its output satisfies $(Pa)_{-n}=-(Pa)_n$ and $\operatorname{Re}(Pa)_n=0$. It acts as the identity on sequences satisfying both conditions.
--
--   The projection extracts the component that changes sign under both index reflection and coefficient conjugation.
-- source:
--   Chemotaxis/Paper3/StaticWAParityProjection.lean, lines 21-133, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f5.hex_eb.Def_Chemotaxis_Paper3_StaticWASymmetry
import Mathlib

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
def waReflRLM (r : ℕ) : WA r →ₗ[ℝ] WA r where
  toFun := waRefl
  map_add' := waRefl_add
  map_smul' c a := by
    apply WA.ext
    funext n
    rfl
theorem norm_waRefl {r : ℕ} (a : WA r) : ‖waRefl a‖ = ‖a‖ := by
  change wNorm r (fun n => a.toFun (-n)) = wNorm r a.toFun
  rw [wNorm]
  rw [← (Equiv.neg ℤ).tsum_eq
    (fun n => wWeight r n * ‖a.toFun (-n)‖)]
  apply tsum_congr
  intro n
  simp only [Equiv.neg_apply, neg_neg]
  rw [show wWeight r (-n) = wWeight r n by simp [wWeight, abs_neg]]
def waReflRCLM (r : ℕ) : WA r →L[ℝ] WA r :=
  (waReflRLM r).mkContinuous 1 (fun a => by
    rw [one_mul]
    change ‖waRefl a‖ ≤ ‖a‖
    rw [norm_waRefl])
def waConjRLM (r : ℕ) : WA r →ₗ[ℝ] WA r where
  toFun := waConj
  map_add' := waConj_add
  map_smul' c a := by
    apply WA.ext
    funext n
    change star ((c : ℂ) * a.toFun n) =
      (c : ℂ) * star (a.toFun n)
    simp
theorem norm_waConj {r : ℕ} (a : WA r) : ‖waConj a‖ = ‖a‖ := by
  change wNorm r (fun n => star (a.toFun n)) = wNorm r a.toFun
  apply tsum_congr
  intro n
  rw [norm_star]
def waConjRCLM (r : ℕ) : WA r →L[ℝ] WA r :=
  (waConjRLM r).mkContinuous 1 (fun a => by
    rw [one_mul]
    change ‖waConj a‖ ≤ ‖a‖
    rw [norm_waConj])
@[simp]
theorem waConjRCLM_apply (r : ℕ) (a : WA r) :
    waConjRCLM r a = waConj a :=
  rfl
/-- Ambient projector onto coefficients anti-fixed by both reflection and
coefficient conjugation. -/
def oddImagAmbientProjectionCLM (r : ℕ) : WA r →L[ℝ] WA r :=
  (1 / 4 : ℝ) •
    (ContinuousLinearMap.id ℝ (WA r) - waReflRCLM r -
      waConjRCLM r + (waConjRCLM r).comp (waReflRCLM r))
@[simp]
theorem oddImagAmbientProjection_coeff (r : ℕ) (a : WA r) (n : ℤ) :
    (oddImagAmbientProjectionCLM r a).toFun n =
      (1 / 4 : ℝ) •
        (a.toFun n - a.toFun (-n) - star (a.toFun n) +
          star (a.toFun (-n))) := by
  rfl
theorem oddImagAmbientProjection_mem (r : ℕ) (a : WA r) :
    oddImagAmbientProjectionCLM r a ∈ oddImagSubmodule r := by
  rw [mem_oddImagSubmodule_iff]
  constructor
  · intro n
    rw [oddImagAmbientProjection_coeff]
    simp only [Complex.real_smul]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re]
    ring
  · intro n
    rw [oddImagAmbientProjection_coeff, oddImagAmbientProjection_coeff]
    simp only [neg_neg]
    module
/-- Continuous projection from ambient Wiener coefficients onto the
odd-imaginary parity subspace. -/
def oddImagProjectionCLM (r : ℕ) : WA r →L[ℝ] OddImagWA r :=
  (oddImagAmbientProjectionCLM r).codRestrict
    (oddImagSubmodule r) (oddImagAmbientProjection_mem r)
@[simp]
theorem oddImagProjectionCLM_coe (r : ℕ) (a : WA r) :
    (oddImagProjectionCLM r a : WA r) =
      oddImagAmbientProjectionCLM r a :=
  rfl
@[simp]
theorem oddImagProjection_eq_self {r : ℕ} (a : OddImagWA r) :
    oddImagProjectionCLM r a.1 = a := by
  apply Subtype.ext
  rw [oddImagProjectionCLM_coe]
  have ha := (oddImag_iff_antifixed a.1).mp a.2
  have hboth : waConj (waRefl a.1) = a.1 := by
    rw [ha.1]
    change waConjRCLM r (-a.1) = a.1
    rw [map_neg, waConjRCLM_apply, ha.2, neg_neg]
  change
    (1 / 4 : ℝ) •
        (a.1 - waRefl a.1 - waConj a.1 + waConj (waRefl a.1)) =
      a.1
  rw [hboth, ha.1, ha.2]
  module
end Chemotaxis.M3Counterexample
end
end


