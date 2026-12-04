-- Prove2me | solution 1 for GlobalTheory.KFinSmoothModel.smoothVec_of_kFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:13:02.952888+00:00
-- url     : https://prove2.me/submissions/301200b6-b9f5-407a-b2f5-247143092e4b

import Mathlib
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteVectorsSmooth
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectors
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_3f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedRepConjMaxCompactIntertwinesStatement
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_1c.hex_8b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteVectorsSmoothHypDet
import Theorems.hex_69.hex_d4.Thm_GlobalTheory_KFinSmoothModel_exists_smooth_ext
import Theorems.hex_45.hex_6a.Thm_GlobalTheory_KFinSmoothModel_contDiff_entry
import Theorems.hex_ca.hex_d6.Thm_CompanionTheory_D_gk_admitted_Gard_contDiff_entry
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_a9.hex_f7.Thm_GlobalTheory_GardingVec_exp_mem
import Theorems.hex_cf.hex_38.Thm_GlobalTheory_GardingVec_list_prod_mem
import Theorems.hex_80.hex_da.Thm_GlobalTheory_KFinDual_decomp
import Theorems.hex_83.hex_48.Thm_GlobalTheory_KFinDual_exists_finset
import Theorems.hex_28.hex_be.Thm_GlobalTheory_KFinDual_finiteDimensional_kIso
import Theorems.hex_5c.hex_3f.Thm_GlobalTheory_KFinDual_isURepOn_K
import Theorems.hex_19.hex_5b.Thm_GlobalTheory_KFinDual_map_kIso_le
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_99.hex_15.Thm_GlobalTheory_T_maxCompact_irreducible_has_highest_weight_and_iso
import Theorems.hex_94.hex_2d.Thm_GlobalTheory_UnitaryHighestWeight_exp_mem
import Theorems.hex_33.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_S7_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Set Filter
open scoped ContDiff
open GlobalTheory GlobalTheory.KFinSmoothModel
open Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.KFinSmoothModel
theorem _root_.solution (h : IsAdmRep ε π) {v : H} (hv : IsKFin ε π v) : SmoothVec (lieSet ε) π v := by
  have hd : ∀ v, IsKFin ε π v → v ∈ ⨆ Λ, GlobalTheory.KFinDual.kIso ε π Λ :=
    GlobalTheory.KFinDual.decomp n ε H π (GlobalTheory.KFinDual.isURepOn_K h) (GlobalTheory.T.maxCompact_irreducible_has_highest_weight_and_iso n ε H π h.1 h.2.1 h.2.2.1).1
  haveI : ∀ Λ, FiniteDimensional ℂ (GlobalTheory.KFinDual.kIso ε π Λ) := GlobalTheory.KFinDual.finiteDimensional_kIso h
  obtain ⟨s, hs⟩ := GlobalTheory.KFinDual.exists_finset hd v hv
  intro k Xs hX
  refine exists_smooth_ext h.1 h.2.1 (s.sup (GlobalTheory.KFinDual.kIso ε π)) (fun T hT y hy => ?_) hs _
    (contDiff_entry Xs) fun t => ?_
  · have : (s.sup (GlobalTheory.KFinDual.kIso ε π)).map (T : H →ₗ[ℂ] H) ≤ s.sup (GlobalTheory.KFinDual.kIso ε π) := by
      rw [Submodule.map_le_iff_le_comap]
      refine Finset.sup_le fun Λ hΛ => ?_
      rw [← Submodule.map_le_iff_le_comap]
      exact (GlobalTheory.KFinDual.map_kIso_le (fun k hk y _ => hT k hk y) Λ).trans (Finset.le_sup hΛ)
    exact this ⟨y, hy, rfl⟩
  · refine GlobalTheory.GardingVec.list_prod_mem _ fun g hg => ?_
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hg
    exact GlobalTheory.GardingVec.exp_mem (IsUnit.of_mul_eq_one _ (Jm_mul_self ε)) (hX i) _
end GlobalTheory.KFinSmoothModel
