-- Prove2me | Definitions.hex_97.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvGen
-- name    : Development_DiscreteGroups_GlobalIrreducibility_LConvGen
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:27:22.522237+00:00
-- url     : https://prove2.me/theorems/97e640a9-62a1-5158-b6cc-a3986049b0c1
-- title:
--   LConv Gen
-- statement:
--   Definitions and structural lemmas for LConv Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvGen.lean

import Definitions.hex_73.hex_4f.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsColChar
import Definitions.hex_d2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnipRadStdBlocksTwoNeBotStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix DiscreteGroups.sglob.LConvGenM DiscreteGroups.sglob.LConvGenF
namespace DiscreteGroups.sglob.LConvGenR
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ (GL (Fin n) k) V) (ψ : AddChar k Circle)
end DiscreteGroups.sglob.LConvGenR
namespace DiscreteGroups.sglob.LConv
open DiscreteGroups.sglob.LConvGenR
end DiscreteGroups.sglob.LConv


