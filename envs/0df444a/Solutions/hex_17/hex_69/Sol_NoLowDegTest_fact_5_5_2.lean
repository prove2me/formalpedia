-- Prove2me | solution 2 for NoLowDegTest.fact_5_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:44:11.941748+00:00
-- url     : https://prove2.me/submissions/6020d9f2-e576-4826-bc92-30e7401c0b73

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

namespace P2M_1769956e

theorem vanIdeal_eq {m q : ℕ} [Fact q.Prime] (d : ℤ) (A : Set (Fin m → ZMod q)) :
    vanIdeal m q d A = (Submodule.span (ZMod q) (evalE m q d '' A)).dualCoannihilator := by
  apply SetLike.ext'
  rw [Submodule.coe_dualCoannihilator_span]
  ext f
  simp only [vanIdeal, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_ofPred_eq, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro hf a ha
    have := congrFun hf ⟨a, ha⟩
    simpa [punc] using this
  · intro hf
    funext ⟨a, ha⟩
    simpa [punc] using hf a ha

end P2M_1769956e

theorem solution {m q : ℕ} [Fact q.Prime] (d : ℕ) (A : Set (Fin m → ZMod q)) :
    hdim m q d A = Module.finrank (ZMod q) (Submodule.span (ZMod q) (evalE m q d '' A)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (punc m q d A)
  have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (Submodule.span (ZMod q) (evalE m q d '' A))
  rw [← P2M_1769956e.vanIdeal_eq] at h2
  unfold hdim
  unfold vanIdeal at h2
  omega

