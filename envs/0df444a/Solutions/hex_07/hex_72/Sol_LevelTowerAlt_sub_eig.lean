-- Prove2me | solution 1 for LevelTowerAlt.sub_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:00:33.402521+00:00
-- url     : https://prove2.me/submissions/3d5aa208-f629-429e-88ef-d3ac1475bb50

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
import Definitions.hex_a4.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherFurther
import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Theorems.hex_b1.hex_66.Thm_LevelTowerAlt_exists_smul_mem_of_mem_span
import Theorems.hex_6e.hex_1c.Thm_LevelTowerAlt_Sub_of_fg
import Theorems.hex_3b.hex_7d.Thm_LevelTowerAlt_eig_fg
import Theorems.hex_bd.hex_39.Thm_LevelTowerAlt_exists_smul_mem_eig
import Theorems.hex_d4.hex_da.Thm_UpperTheory_Reformulated_B_Qo3_exists_smul_mem_of_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
open scoped Pointwise
set_option linter.unusedSectionVars false
variable {L V : Type} [Field L] [NumberField L] [AddCommGroup V] [Module L V] [Module (𝓞 L) V]
  [IsScalarTower (𝓞 L) L V]
variable {E Ψ : Type} [Field E] [NumberField E] (A : LinPt E L Ψ V)
namespace LevelTowerAlt
theorem _root_.solution {s : Ψ ⊕ Ψ} {n : ℕ} {b : Fin n → V} (hb : Submodule.span L (Set.range b) = eigSp A.ρ (A.σ s)) :
    Sub (A.eig s) (Submodule.span (𝓞 L) (Set.range b)) ∧ Sub (Submodule.span (𝓞 L) (Set.range b)) (A.eig s) := by
  refine ⟨Sub.of_fg (eig_fg A s) fun x hx => ?_, Sub.of_fg (Submodule.fg_span (Set.finite_range b)) fun x hx => ?_⟩
  · refine exists_smul_mem_of_mem_span _ (fun y hy => Submodule.subset_span hy) ?_
    rw [hb]
    exact hx.2
  · refine exists_smul_mem_eig A s ?_
    rw [← hb]
    exact Submodule.span_le_restrictScalars (𝓞 L) L _ hx
end LevelTowerAlt
