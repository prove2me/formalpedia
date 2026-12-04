-- Prove2me | Definitions.hex_62.hex_3e.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictMod
-- name    : Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictMod
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T03:27:28.615564+00:00
-- url     : https://prove2.me/theorems/623e3547-8cc0-5859-a4d9-af09c41f4458
-- title:
--   Pf Dict Mod
-- statement:
--   Definitions and structural lemmas for Pf Dict Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfDictMod.lean

import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictDef
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_73.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_IntegrablePair
import Definitions.hex_f1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_CyclicAndLine
import Definitions.hex_5b.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ExistsInvariantForm
import Definitions.hex_32.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DualNumberGraphFiltrationIsotropicOfSkew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.WeilM MeasureTheory Filter Topology ValuativeRel
namespace PositivityTheory.KCo
namespace Mod
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Invertible (2 : k)]
  {κ μ : Type} [Fintype κ] [Fintype μ] {ψ : AddChar k ℂ}
end Mod
end PositivityTheory.KCo


