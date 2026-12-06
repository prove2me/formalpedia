-- Prove2me | solution 2 for GlobalTheory.SelfDualFinite.BR_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:45:16.590957+00:00
-- url     : https://prove2.me/submissions/ecf03229-35fb-4371-8097-8d9ec6f418dd

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_f9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacterStatement
import Definitions.hex_4a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSelfDualOfDualSubgroups
import Definitions.hex_df.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmallDualLattices
import Definitions.hex_8a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExists
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_0c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualMeasuresFinitePlace
import Theorems.hex_8d.hex_fc.Thm_GlobalTheory_SelfDualFinite_sigR_hR
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_97.hex_71.Thm_GlobalTheory_FockCompare_SymplVal_trace_tensor
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_39.hex_67.Thm_GlobalTheory_SelfDualLatticeCompare_trace_tensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx Filter
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.SelfDualFinite
open GlobalTheory.SelfDualLatticeCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (R : Type) [Field R] [Algebra F R] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
variable {σ J}
namespace GlobalTheory.SelfDualFinite
theorem _root_.solution (h : IsCMExt F E σ) (hJ : IsHermND σ J) {n : ℕ} (x y : Fin n → Fin M → R ⊗[F] E) :
    BR R σ J x y = BR R σ J y x := by
  refine Finset.sum_congr rfl fun a _ => (algebraMap R (R ⊗[F] E)).injective ?_
  rw [trace_tensor R h, trace_tensor R h, sigR_hR R h hJ, sigR_hR R h hJ, add_comm]
end GlobalTheory.SelfDualFinite
