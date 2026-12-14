-- Prove2me | solution 1 for NoLowDegTest.fact_5_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T05:53:20.402114+00:00
-- url     : https://prove2.me/submissions/9f93dc83-2700-49c1-8678-1af256e768d3

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

theorem solution {m q : ℕ} [Fact q.Prime] (d : ℕ) (A : Set (Fin m → ZMod q)) :
    hdim m q d A = Module.finrank (ZMod q) (Submodule.span (ZMod q) (evalE m q d '' A)) := by
  have hker : LinearMap.ker (punc m q d A) =
      (Submodule.span (ZMod q) (evalE m q d '' A)).dualCoannihilator := by
    ext f
    simp only [LinearMap.mem_ker, Submodule.mem_dualCoannihilator]
    constructor
    · intro h φ hφ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
      · rintro _ ⟨a, ha, rfl⟩
        have := congrFun (congrArg (fun g => (g : A → ZMod q)) h) ⟨a, ha⟩
        simpa [punc] using this
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro c x _ hx; simp [hx]
    · intro h
      funext a
      exact h _ (Submodule.subset_span ⟨a, a.2, rfl⟩)
  have h1 := LinearMap.finrank_range_add_finrank_ker (punc m q d A)
  have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (Submodule.span (ZMod q) (evalE m q d '' A))
  rw [hker] at h1
  unfold hdim
  omega

