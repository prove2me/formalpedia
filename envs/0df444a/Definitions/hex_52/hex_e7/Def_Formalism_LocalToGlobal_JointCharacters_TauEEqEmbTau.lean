-- Prove2me | Definitions.hex_52.hex_e7.Def_Formalism_LocalToGlobal_JointCharacters_TauEEqEmbTau
-- name    : Formalism_LocalToGlobal_JointCharacters_TauEEqEmbTau
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:25:01.526026+00:00
-- url     : https://prove2.me/theorems/52e7dd85-22db-5fe4-a3b5-efdbe0b2e3b2
-- title:
--   Tau EEq Emb Tau
-- statement:
--   Definitions and structural lemmas for Tau EEq Emb Tau, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/JointCharacters/TauEEqEmbTau.lean

import Definitions.hex_c0.hex_85.Def_Formalism_LocalToGlobal_JointCharacters_SameChr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField ReciprocityTheory.Neutral.Bridge.HCFR
open scoped TensorProduct
namespace Formalism.L2.JoinChr
open Formalism.L2.Theta Formalism.L2.Host
variable {D : D7} {X : ThetaX D} {C : CharFrame D} {nch : NChoice D} {Tp : TupTied D C nch}
end Formalism.L2.JoinChr
end


