-- Prove2me | Definitions.hex_53.hex_50.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInjA
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_LocInjA
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T10:07:15.551657+00:00
-- url     : https://prove2.me/theorems/5350d3eb-0ab7-546c-9577-beac0a95c8bd
-- title:
--   Loc Inj A
-- statement:
--   Definitions and structural lemmas for Loc Inj A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/LocInjA.lean

import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_a3.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousHermitianMatrixFamily
import Definitions.hex_fa.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsometryPreservesHermitianAndAction
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_43.hex_71.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_add_left__df567e8fc027
import Theorems.hex_b2.hex_6d.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_ip_add_right__fae43973839c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
noncomputable section
namespace SheetDecomposition
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
def reForm (R : RiemLat E g Λ) : Λ →+ Λ →+ ℝ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => (R.ip (R.P x) (R.P y)).re) fun y y' => by
    simp only [map_add, PeriodIso.ip_add_right', Complex.add_re]) fun x x' => by
    ext y
    simp only [map_add, PeriodIso.ip_add_left', Complex.add_re, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
end SheetDecomposition


