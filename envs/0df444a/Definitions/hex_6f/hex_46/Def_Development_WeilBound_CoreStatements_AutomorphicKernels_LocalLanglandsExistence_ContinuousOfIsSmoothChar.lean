-- Prove2me | Definitions.hex_6f.hex_46.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ContinuousOfIsSmoothChar
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ContinuousOfIsSmoothChar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:28:50.741074+00:00
-- url     : https://prove2.me/theorems/6f465210-856f-505c-a9b1-95360d3e0467
-- title:
--   Continuous Of Is Smooth Char
-- statement:
--   Definitions and structural lemmas for Continuous Of Is Smooth Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/ContinuousOfIsSmoothChar.lean

import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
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
namespace PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
section Bridge
open ValuativeRel GroundTheory.LocalField
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Bridge
end PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
end
noncomputable section
namespace PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
section Shell
open ValuativeRel GroundTheory.LocalField
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def shellPt (m : ℤ) {a : ℕ} (t : unitsModFiltration k a) : kˣ := unifUnit k ^ m * unitsModRep t
end Shell
end PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
end
noncomputable section
namespace PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
section Main
open ValuativeRel GroundTheory.LocalField
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]
end Main
end PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
end
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Pf1.LocalLanglands.KernelCondition
section Local
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
end Local
end PositivityTheory.Pf1.LocalLanglands.KernelCondition


