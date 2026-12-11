-- Prove2me | Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SameCouplingCosetInvariantFrameCongruentOne
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SameCouplingCosetInvariantFrameCongruentOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T21:32:51.862937+00:00
-- url     : https://prove2.me/theorems/0adb6fba-02ef-5cc2-967c-339b6de9c80c
-- title:
--   Same Coupling Coset Invariant Frame Congruent One
-- statement:
--   Definitions and structural lemmas for Same Coupling Coset Invariant Frame Congruent One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SameCouplingCosetInvariantFrameCongruentOne.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CosetLoc
section Local
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Local
end GlobalTheory.CosetLoc
namespace GlobalTheory.CosetLoc
end GlobalTheory.CosetLoc


