-- Prove2me | Definitions.hex_db.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitLocalSupportedScalarComponent
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitLocalSupportedScalarComponent
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T21:58:32.981158+00:00
-- url     : https://prove2.me/theorems/dbe15580-61d0-5f9e-907e-dae5d48044f0
-- title:
--   Exists Split Local Supported Scalar Component
-- statement:
--   Definitions and structural lemmas for Exists Split Local Supported Scalar Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSplitLocalSupportedScalarComponent.lean

import Definitions.hex_2f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LawLoc
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.LocOm
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocScalar
end GlobalTheory.LocScalar


