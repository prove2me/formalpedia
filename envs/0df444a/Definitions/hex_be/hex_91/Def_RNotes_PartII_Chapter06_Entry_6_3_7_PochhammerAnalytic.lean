-- Prove2me | Definitions.hex_be.hex_91.Def_RNotes_PartII_Chapter06_Entry_6_3_7_PochhammerAnalytic
-- name    : RNotes_PartII_Chapter06_Entry_6_3_7_PochhammerAnalytic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:39:23.308013+00:00
-- url     : https://prove2.me/theorems/be91b8b6-6c8c-5d23-82f2-ae104ea409dc
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_7_PochhammerAnalytic
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_7_PochhammerAnalytic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_7_PochhammerAnalytic of the rnote repository at 10f18208.

import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Reuses the source-reviewed 212 first-parameter
q-Pochhammer holomorphy proof, in a standalone Part II module. -/

namespace RNotes.PartII.Chapter06.ClearedSeed637
open Filter
open scoped Topology BigOperators

noncomputable def pochFinite637 (Q : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∏ n ∈ Finset.range N, (1 - z * Q ^ n)

theorem poch_multipliableLocallyUniformlyOn637 (Q : ℂ) (hQ : ‖Q‖ < 1) :
    MultipliableLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) => 1 - z * Q ^ n) Set.univ := by
  use fun z => ∏' n : ℕ, (1 - z * Q ^ n)
  simp_rw [sub_eq_add_neg]
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K hK hcK
  by_cases hN : K.Nonempty
  · obtain ⟨z₀, hz₀, _, HB⟩ := hcK.exists_sSup_image_eq_and_ge hN
      (show ContinuousOn (fun z : ℂ => ‖z‖) K by fun_prop)
    have hs : Summable (fun n : ℕ => ‖z₀‖ * ‖Q‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left ‖z₀‖
    apply hs.hasProdUniformlyOn_nat_one_add hcK
    · filter_upwards with n z hz
      simpa only [norm_neg, norm_mul, norm_pow] using
        mul_le_mul_of_nonneg_right (HB z hz) (pow_nonneg (norm_nonneg Q) n)
    · intro n
      fun_prop
  · rw [hasProdUniformlyOn_iff_tendstoUniformlyOn]
    simpa [Set.not_nonempty_iff_eq_empty.mp hN] using tendstoUniformlyOn_empty

theorem pochFinite_tendstoLocallyUniformlyOn637 (Q : ℂ) (hQ : ‖Q‖ < 1) :
    TendstoLocallyUniformlyOn (pochFinite637 Q) (fun z => RNotes.qPochhammerInfinity z Q)
      atTop Set.univ := by
  exact (poch_multipliableLocallyUniformlyOn637 Q hQ).hasProdLocallyUniformlyOn
    |>.tendstoLocallyUniformlyOn_finsetRange

theorem poch_differentiable637 (Q : ℂ) (hQ : ‖Q‖ < 1) :
    Differentiable ℂ (fun z => RNotes.qPochhammerInfinity z Q) := by
  have hf (N : ℕ) : DifferentiableOn ℂ (pochFinite637 Q N) Set.univ := by
    unfold pochFinite637
    simpa only [Finset.prod_fn] using
      DifferentiableOn.finset_prod (fun (n : ℕ) (_ : n ∈ Finset.range N) =>
        (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => 1 - z * Q ^ n) Set.univ))
  exact differentiableOn_univ.mp <|
    (pochFinite_tendstoLocallyUniformlyOn637 Q hQ).differentiableOn
      (Filter.Eventually.of_forall hf) isOpen_univ

end RNotes.PartII.Chapter06.ClearedSeed637


