-- Prove2me | Definitions.hex_02.hex_d2.Def_WeilConjectures_PoincareDuality_TraceFKChartNormFraction
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormFraction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:42.26356+00:00
-- url     : https://prove2.me/theorems/02d293fc-a82a-5b2d-aa09-cd6ce56d34da
-- title:
--   The norm of a finite free extension of domains computed on fraction fields
-- statement:
--   Let $A\to B$ be an injective map of domains with fraction fields $F$ and $L$, compatible. Then $L$ is the localization of $B$ at the nonzero elements of $A$, and $L=F\otimes_AB$ (pushout). If $B$ is finite free over $A$, the norm $N_{L/F}(b)$ of $b\in B$ is the image of $N_{B/A}(b)$.
-- source:
--   Stacks Project, Tag 02RT (localization of an integral extension at the nonzero elements of the base), as cited in the source file; not checked in the PDF in this pass. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.NormTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The norm of a finite free extension of domains computed on fraction fields -/

noncomputable section

open scoped nonZeroDivisors

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B F L : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
  [Algebra A B] [FaithfulSMul A B] [Algebra.IsIntegral A B]

theorem chartFraction_isLocalization [Field L] [Algebra B L] [IsFractionRing B L] :
    IsLocalization (Algebra.algebraMapSubmonoid B A⁰) L := by
  let M := Algebra.algebraMapSubmonoid B A⁰
  have hM : M ≤ B⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro hz
    exact (mem_nonZeroDivisors_iff_ne_zero.mp (show a ∈ A⁰ from ha))
      (FaithfulSMul.algebraMap_injective A B (hz.trans (map_zero _).symm))
  refine (IsLocalization.iff_of_le_of_exists_dvd (S := L) M B⁰ hM ?_).mpr
    (inferInstanceAs (IsLocalization B⁰ L))
  intro b hb
  let I := Ideal.span ({b} : Set B)
  have hb' := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hi : b ∈ I := Ideal.subset_span (Set.mem_singleton b)
  have hc : I.comap (algebraMap A B) ≠ ⊥ :=
    Ideal.comap_ne_bot_of_integral_mem hb' hi (Algebra.IsIntegral.isIntegral b)
  obtain ⟨a, ha, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  exact ⟨algebraMap A B a, ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr hne, rfl⟩,
    Ideal.mem_span_singleton.mp ha⟩

theorem chartFraction_isPushout [Field F] [Algebra A F] [IsFractionRing A F]
    [Field L] [Algebra B L] [Algebra F L] [Algebra A L]
    [IsScalarTower A B L] [IsScalarTower A F L] [IsFractionRing B L] :
    Algebra.IsPushout A B F L := by
  have : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) L :=
    chartFraction_isLocalization (A := A)
  exact Algebra.isPushout_of_isLocalization A⁰ F B L

theorem chartNorm_fraction [Module.Free A B] [Module.Finite A B]
    [Field F] [Algebra A F] [IsFractionRing A F] [Field L] [Algebra B L] [Algebra F L]
    [Algebra A L] [IsScalarTower A B L] [IsScalarTower A F L] [IsFractionRing B L] (b : B) :
    Algebra.norm F (algebraMap B L b) = algebraMap A F (Algebra.norm A b) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) L :=
    chartFraction_isLocalization (A := A)
  exact Algebra.norm_localization A A⁰ b

end WeilConjectures.PoincareDuality.TraceFK


