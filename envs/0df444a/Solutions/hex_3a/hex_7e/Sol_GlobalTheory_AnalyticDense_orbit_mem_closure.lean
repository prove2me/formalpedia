-- Prove2me | solution 1 for GlobalTheory.AnalyticDense.orbit_mem_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:39:37.072364+00:00
-- url     : https://prove2.me/submissions/1ab2e022-9228-40f1-a180-ca9799489a3b

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_ad.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFactorialBound
import Definitions.hex_64.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverUpqClosureExpTopAndCartanStatement
import Definitions.hex_c0.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DenseRangeFiniteVectorsDiscreteSeries
import Theorems.hex_92.hex_71.Thm_GlobalTheory_AnalyticDense_inner_orbit_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
noncomputable section
open GlobalTheory GlobalTheory.AnalyticDense
open GlobalTheory.FockTensor
namespace GlobalTheory.AnalyticDense
theorem _root_.solution {p q : ℕ} {T : GrpData p q} (D : DSRep T) {Y : Mat p q}
    (hY : Y ∈ upq p q)
    (hb : ∀ y, ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧
      ∀ k : ℕ, ‖D.ι ((D.HK.act Y ^ k) y)‖ ≤ C * ρ ^ k * (k.factorial : ℝ))
    (t : ℝ) (x : D.U.H) (hx : x ∈ (LinearMap.range D.ι).topologicalClosure) :
    D.U.π (T.expt (t • Y)) x ∈ (LinearMap.range D.ι).topologicalClosure := by

  have hsub : LinearMap.range D.ι ≤ (LinearMap.range D.ι).topologicalClosure.comap
      ((D.U.π (T.expt (t • Y)) : D.U.H →L[ℂ] D.U.H) : D.U.H →ₗ[ℂ] D.U.H) := by
    intro z hz
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hz
    obtain ⟨C, ρ, hC, hρ, hk⟩ := hb v
    rw [Submodule.mem_comap, ← Submodule.orthogonal_orthogonal_eq_closure,
      Submodule.mem_orthogonal]
    intro u hu
    rw [ContinuousLinearMap.coe_coe]
    exact inner_orbit_eq_zero D hY v hC hρ hk u
      (fun z => (Submodule.mem_orthogonal' _ _).1 hu _ (LinearMap.mem_range_self _ z)) t
  have hcl : IsClosed (((LinearMap.range D.ι).topologicalClosure.comap
      ((D.U.π (T.expt (t • Y)) : D.U.H →L[ℂ] D.U.H) : D.U.H →ₗ[ℂ] D.U.H) :
        Submodule ℂ D.U.H) : Set D.U.H) :=
    (Submodule.isClosed_topologicalClosure _).preimage (D.U.π _).continuous
  exact Submodule.topologicalClosure_minimal _ hsub hcl hx
end GlobalTheory.AnalyticDense
