-- Prove2me | solution 1 for PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose.invT_mem_KOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:48:19.896071+00:00
-- url     : https://prove2.me/submissions/647f3df5-3d62-43f7-85fc-95d989a7ee60

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_1c.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
import Definitions.hex_62.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_SuperDiagUSingle
import Definitions.hex_41.hex_d5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_WhittakerSupportTildeOf
import Theorems.hex_b4.hex_0b.Thm_P2M_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_WhittakerInverseTranspose_invT_map__8ccf3a969e22
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Whittaker
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.LocalParametersCuspidal PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option linter.unusedSectionVars false
open PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose
namespace PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose
theorem _root_.solution {N : ℕ} {g : GL (Fin N) k} (hg : g ∈ KOne k (Fin N)) :
    GlobalTheory.CuspRep.invT N k g ∈ KOne k (Fin N) := by
  obtain ⟨x, hx, rfl⟩ := hg
  refine ⟨GlobalTheory.CuspRep.invT N _ x, ?_, invT_map' _ _ x⟩
  have hx' : GeneralLinearGroup.map (IsLocalRing.residue _) x = 1 := hx
  show GeneralLinearGroup.map (IsLocalRing.residue _) (GlobalTheory.CuspRep.invT N _ x) = 1
  rw [invT_map', hx', map_one]
end PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose
