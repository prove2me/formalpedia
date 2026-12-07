-- Prove2me | Definitions.hex_39.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TendstoUnitaryAdelicPointsAgreeOnGrowingFinset
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TendstoUnitaryAdelicPointsAgreeOnGrowingFinset
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T20:55:06.86788+00:00
-- url     : https://prove2.me/theorems/399717e8-b86c-5cbe-b9dc-19c5400739d4
-- title:
--   Tendsto Unitary Adelic Points Agree On Growing Finset
-- statement:
--   Definitions and structural lemmas for Tendsto Unitary Adelic Points Agree On Growing Finset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TendstoUnitaryAdelicPointsAgreeOnGrowingFinset.lean

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology IsDedekindDomain NumberField
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.AdelicLimit
section Basis
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
end Basis
section Fin
variable {F : Type} [Field F] [NumberField F]
end Fin
section Entry
variable {D : D7}
end Entry
end GlobalTheory.AdelicLimit


