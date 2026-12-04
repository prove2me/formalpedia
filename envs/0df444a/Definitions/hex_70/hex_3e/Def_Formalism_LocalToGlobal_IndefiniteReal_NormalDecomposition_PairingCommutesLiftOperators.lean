-- Prove2me | Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
-- name    : Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T13:49:21.113635+00:00
-- url     : https://prove2.me/theorems/703e1552-5aa4-5559-a2d8-7214d7d07958
-- title:
--   Pairing Commutes Lift Operators
-- statement:
--   Definitions and structural lemmas for Pairing Commutes Lift Operators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/NormalDecomposition/PairingCommutesLiftOperators.lean

import Mathlib
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_3b.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_MajAtEqZeroOfMemQpOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped InnerProductSpace
noncomputable section
namespace Formalism.IndefR.U2
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col Formalism.IndefR.Cx Formalism.IndefR.CxPass
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
section Lemmas
variable {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3}
end Lemmas
end Formalism.IndefR.U2


