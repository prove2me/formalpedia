-- Prove2me | solution 1 for LevelTowerAlt.logIdx_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:48:40.274226+00:00
-- url     : https://prove2.me/submissions/90afe732-8038-4a94-8934-9de7cd3979a5

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
import Definitions.hex_a4.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherFurther
import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Theorems.hex_ba.hex_86.Thm_LevelTowerAlt_Sub_trans
import Theorems.hex_c7.hex_e4.Thm_LevelTowerAlt_Sub_of_smul_le
import Theorems.hex_fe.hex_b2.Thm_LevelTowerAlt_relIndex_smul
import Theorems.hex_19.hex_9b.Thm_LevelTowerAlt_logIdx_of_le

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
namespace LevelTowerAlt
theorem _root_.solution {n : ℕ} {b : Fin n → V} (hb : LinearIndependent L b) (𝔞 : Ideal (𝓞 L)) (h𝔞 : 𝔞 ≠ ⊥)
    {M F : Submodule (𝓞 L) V} (h1 : Sub M (Submodule.span (𝓞 L) (Set.range b)))
    (h2 : Sub (Submodule.span (𝓞 L) (Set.range b)) M) (h3 : Sub F (Submodule.span (𝓞 L) (Set.range b)))
    (h : 𝔞 • M ≤ F) : logIdx M b - logIdx F b ≤ n * Real.log (Ideal.absNorm 𝔞) := by
  have h4 : Sub (Submodule.span (𝓞 L) (Set.range b)) (𝔞 • M) := h2.trans (Sub.of_smul_le h𝔞 le_rfl)
  have e1 := logIdx_of_le hb (Submodule.smul_le_right (I := 𝔞) (N := M)) h1 h4
  have e2 := logIdx_of_le hb h h3 h4
  obtain ⟨h5, h6⟩ := relIndex_smul hb 𝔞 h𝔞 h1 h2
  have h7 : Real.log (((𝔞 • M).toAddSubgroup.relIndex M.toAddSubgroup : ℕ) : ℝ) ≤ n * Real.log (Ideal.absNorm 𝔞) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h5) (by exact_mod_cast h6)
  have h8 := Real.log_natCast_nonneg ((𝔞 • M).toAddSubgroup.relIndex F.toAddSubgroup)
  linarith
end LevelTowerAlt
