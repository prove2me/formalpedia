-- Prove2me | Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:48:26.629224+00:00
-- url     : https://prove2.me/theorems/26b72727-cccc-5805-bdcf-c71864bf0aeb
-- title:
--   Char Lem
-- statement:
--   Definitions and structural lemmas for Char Lem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/CharLem.lean

import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_6d.hex_17.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisThA
import Definitions.hex_61.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_StdCharExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Matrix
open scoped TensorProduct
namespace Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (S T : HSp D)
abbrev MO : Type := Matrix (Fin T.rank) (Fin S.rank) (AE D)
def hOM (x y : MO S T) : Matrix (Fin S.rank) (Fin S.rank) (AE D) :=
  HMul.hMul (HMul.hMul (HMul.hMul (Brg.GI S) (y.map (cA D))ᵀ) (Brg.GG T)) x
end Formalism.IndefR.Fin
end


