-- Prove2me | Definitions.hex_59.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumPairClassesExplicit
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumPairClassesExplicit
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T22:14:12.621989+00:00
-- url     : https://prove2.me/theorems/5950d564-10b0-5e6a-bdc4-351134beb21c
-- title:
--   Finite Datum Pair Classes Explicit
-- statement:
--   Definitions and structural lemmas for Finite Datum Pair Classes Explicit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumPairClassesExplicit.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalIsometryOrthonormalMatrixUnitaryStatement
import Definitions.hex_e9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeTranslateEqImageClassLatticeStatement
import Definitions.hex_eb.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumRationalTranslatesVsClassesStatement
import Definitions.hex_29.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumLevelPreservedUnitaryLatticeChangesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TwV
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TwV
end


