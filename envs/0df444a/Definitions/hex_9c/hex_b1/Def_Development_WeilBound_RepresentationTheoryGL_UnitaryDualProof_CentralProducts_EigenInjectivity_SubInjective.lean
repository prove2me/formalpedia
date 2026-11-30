-- Prove2me | Definitions.hex_9c.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_EigenInjectivity_SubInjective
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_EigenInjectivity_SubInjective
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:25:45.011044+00:00
-- url     : https://prove2.me/theorems/9cb13588-5973-5260-9040-53cfd4dabf1e
-- title:
--   Sub Injective
-- statement:
--   Definitions and structural lemmas for Sub Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/EigenInjectivity/SubInjective.lean

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_4e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralCharacterEqProdSupercuspidalSupport
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir.Leib
open scoped TensorProduct
namespace PositivityTheory.RgUd.Prod.Eig
section Lin
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
end Lin
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end PositivityTheory.RgUd.Prod.Eig


