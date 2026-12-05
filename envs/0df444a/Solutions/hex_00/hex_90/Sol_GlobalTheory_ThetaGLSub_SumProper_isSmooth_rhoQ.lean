-- Prove2me | solution 1 for GlobalTheory.ThetaGLSub.SumProper.isSmooth_rhoQ
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:11:59.639105+00:00
-- url     : https://prove2.me/submissions/e07f6d32-3aff-484b-a661-67a3b23168e4

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_81.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleChainBoundedStatement
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_cc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleSupNeTop
import Theorems.hex_b8.hex_43.Thm_GlobalTheory_SmGL_isSmooth_of_nhds
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_SplitWeil_Model_om_one
import Theorems.hex_fa.hex_ab.Thm_GlobalTheory_SplitWeil_om_isSmoothRepresentation
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_ThetaGLSub_SumProper_rhoQ_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.ThetaGLSub
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaGLSub GlobalTheory.ThetaGLSub.SumProper
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}
variable {χ : GL (Fin n) k →* ℂˣ}
theorem solution (M : Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ))
    (hM : ∀ g : GL (Fin m) k, ∀ Φ ∈ M, om 1 g (1 : GL (Fin n) k) Φ ∈ M) : IsSmooth (rhoQ M hM) := by
  refine isSmooth_of_nhds fun v => ?_
  obtain ⟨Φ, rfl⟩ := Submodule.mkQ_surjective (res M) v
  have h1 : IsOpen ((1 : kˣ →* ℂˣ).ker : Set kˣ) := by simp
  have hO := (om_isSmoothRepresentation k (Fin m) (Fin n) 1 h1).2.2.2.2 Φ.1 Φ.2
  have hU : IsOpen {g : GL (Fin m) k | om 1 g (1 : GL (Fin n) k) (Φ : Matrix (Fin n) (Fin m) k → ℂ) = Φ} :=
    hO.preimage (continuous_id.prodMk continuous_const)
  refine Filter.mem_of_superset (hU.mem_nhds (Model.om_one 1 _)) fun g hg => ?_
  show rhoQ M hM g ((res M).mkQ Φ) = (res M).mkQ Φ
  rw [rhoQ_mk]
  congr 1
  exact Subtype.ext hg
