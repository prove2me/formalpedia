-- Prove2me | solution 1 for LevelTowerAlt.logIdx_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:28:25.078988+00:00
-- url     : https://prove2.me/submissions/790ec340-1872-437e-b92e-8d760faa40c7

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
import Definitions.hex_a4.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherFurther
import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Theorems.hex_ba.hex_86.Thm_LevelTowerAlt_Sub_trans
import Theorems.hex_cb.hex_19.Thm_LevelTowerAlt_Sub_of_le
import Theorems.hex_94.hex_5b.Thm_LevelTowerAlt_relIndex_ne_zero
import Theorems.hex_de.hex_7d.Thm_LevelTowerAlt_log_relIndex_sub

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
theorem _root_.solution {n : ℕ} {b : Fin n → V} (hb : LinearIndependent L b) {X Y : Submodule (𝓞 L) V} (hYX : Y ≤ X)
    (h1 : Sub X (Submodule.span (𝓞 L) (Set.range b))) (h2 : Sub (Submodule.span (𝓞 L) (Set.range b)) Y) :
    logIdx X b = logIdx Y b + Real.log (Y.toAddSubgroup.relIndex X.toAddSubgroup : ℕ) := by
  have hY := (Sub.of_le hYX).trans h1
  refine log_relIndex_sub _ _ _ (fun x hx => hYX hx) (relIndex_ne_zero hb hY h2 hY)
    (relIndex_ne_zero hb (Sub.of_le le_rfl) (Sub.of_le le_rfl) h2)
    (relIndex_ne_zero hb h1 (h2.trans (Sub.of_le hYX)) (h1.trans h2))
end LevelTowerAlt
