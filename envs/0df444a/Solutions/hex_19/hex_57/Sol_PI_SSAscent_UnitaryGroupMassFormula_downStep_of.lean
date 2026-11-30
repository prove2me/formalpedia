-- Prove2me | solution 1 for PI.SSAscent.UnitaryGroupMassFormula.downStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:37:01.50218+00:00
-- url     : https://prove2.me/submissions/da5494af-c1d8-4f6c-b2ef-7bd0330b06c0

import Mathlib
import Definitions.hex_8c.hex_80.Def_Formalism_PeriodIntegrals_SSAscent
import Definitions.hex_96.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_TraceNilStep
import Definitions.hex_a3.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_IsSemisimpleOfIsSSRep
import Definitions.hex_a6.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_SemisimpleOfTraceFormNondegenerate
import Theorems.hex_cf.hex_e3.Thm_PI_SSAscent_UnitaryGroupMassFormula_isSemisimple_of_isSSRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace PI.SSAscent.UnitaryGroupMassFormula
open PI.SSAscent
open Matrix
private theorem isSemisimpleModule_self_of_vectors {k : Type} [Field k] {a : ℕ}
    (A : Subalgebra k (Matrix (Fin a) (Fin a) k)) [IsSemisimpleModule A (Fin a → k)] :
    IsSemisimpleModule A A := by
  refine IsSemisimpleModule.of_injective
    (LinearMap.pi fun j : Fin a => LinearMap.toSpanSingleton A (Fin a → k) (Pi.single j 1)) ?_
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  apply Subtype.ext
  ext i j
  have h1 := congrFun (congrFun hx j) i
  simp only [LinearMap.pi_apply, LinearMap.toSpanSingleton_apply, smul_sub_def,
    Pi.zero_apply] at h1
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1
private theorem eq_zero_of_trace_mul_eq_zero' {K : Type} [Field K] [CharZero K] {a : ℕ}
    (hT : TraceNilStep) (A : Subalgebra K (Matrix (Fin a) (Fin a) K))
    [IsSemisimpleModule A A] (x : A)
    (hx : ∀ y ∈ A, Matrix.trace ((x : Matrix (Fin a) (Fin a) K) * y) = 0) : x = 0 := by
  have hnil : ∀ z : A, (∀ y ∈ A, Matrix.trace ((z : Matrix (Fin a) (Fin a) K) * y) = 0) →
      IsNilpotent z := by
    intro z hz
    have hM : IsNilpotent (z : Matrix (Fin a) (Fin a) K) := by
      refine hT K a _ fun m hm => ?_
      cases m with
      | zero => exact absurd hm (lt_irrefl 0)
      | succ m =>
        rw [pow_succ']
        exact hz _ (pow_mem z.2 m)
    obtain ⟨n, hn⟩ := hM
    exact ⟨n, Subtype.ext (by simpa using hn)⟩
  have hspan : ∀ e ∈ Ideal.span ({x} : Set A), IsNilpotent e := by
    intro e he
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp he
    apply hnil
    intro y hy
    have hc : ((c * x : A) : Matrix (Fin a) (Fin a) K) =
        (c : Matrix (Fin a) (Fin a) K) * (x : Matrix (Fin a) (Fin a) K) := rfl
    rw [hc, mul_assoc, Matrix.trace_mul_comm, mul_assoc]
    exact hx _ (A.mul_mem hy c.2)
  obtain ⟨L, hc⟩ := exists_isCompl (Ideal.span ({x} : Set A))
  have h1 : (1 : A) ∈ Ideal.span ({x} : Set A) ⊔ L := by
    rw [hc.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp h1
  have hdis := Submodule.disjoint_def.mp hc.disjoint
  have hee : e * e = e := by
    have h2 : e - e * e ∈ Ideal.span ({x} : Set A) := sub_mem he (Ideal.mul_mem_left _ e he)
    have h3 : e - e * e ∈ L := by
      have h4 : e - e * e = e * f := by
        calc e - e * e = e * (e + f) - e * e := by rw [hef, mul_one]
          _ = e * f := by rw [mul_add]; abel
      rw [h4]
      exact Ideal.mul_mem_left _ e hf
    exact (sub_eq_zero.mp (hdis _ h2 h3)).symm
  have he0 : e = 0 := by
    obtain ⟨n, hn⟩ := hspan e he
    have key : ∀ m : ℕ, e ^ (m + 1) = e := by
      intro m
      induction m with
      | zero => rw [zero_add, pow_one]
      | succ m ih => rw [pow_succ, ih, hee]
    rw [← key n, pow_succ, hn, zero_mul]
  have hxf : x = x * f := by
    calc x = x * (e + f) := by rw [hef, mul_one]
      _ = x * f := by rw [he0, zero_add]
  refine hdis x (Ideal.subset_span (Set.mem_singleton x)) ?_
  rw [hxf]
  exact Ideal.mul_mem_left _ x hf
end PI.SSAscent.UnitaryGroupMassFormula
end

set_option autoImplicit false
open PI PI.SSAscent PI.SSAscent.UnitaryGroupMassFormula
open PI.SSAscent
open Matrix
namespace PI.SSAscent.UnitaryGroupMassFormula
theorem _root_.solution (hT : TraceNilStep) : DownStep := by
  intro K _ _ Γ _ a ρ hρ
  haveI := isSemisimple_of_isSSRep ρ hρ
  haveI := isSemisimpleModule_self_of_vectors (imAlg ρ)
  intro x hx hxy
  have h := eq_zero_of_trace_mul_eq_zero' hT (imAlg ρ) ⟨x, hx⟩ hxy
  simpa using congrArg Subtype.val h
end PI.SSAscent.UnitaryGroupMassFormula
