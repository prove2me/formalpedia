-- Prove2me | Definitions.hex_2f.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymAll
-- name    : Formalism_LocalToGlobal_HermitianForms_TiedTwSymAll
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T11:38:23.393244+00:00
-- url     : https://prove2.me/theorems/2f5b12a7-fd2a-5dfc-9e4c-e4307387b051
-- title:
--   Tied Tw Sym All
-- statement:
--   Definitions and structural lemmas for Tied Tw Sym All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTwSymAll.lean

import Definitions.hex_f8.hex_d0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymP
import Definitions.hex_d0.hex_96.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQCHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
namespace Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
structure SymmetricTwistedColumnsCompatible {D : D7} {cf : Formalism.L2.Host.CharFrame D} {nch : NChoice D} (tp : Formalism.L2.Host.TupTied D cf nch)
    (cols : ColsTiedSym D) (Tw : TwForms D) where
  ch : Formalism.L2.Herm.TwistedCharacterData tp
  chJ : Formalism.L2.Herm.TwChJointS ch cols.herm.base
  chM : Formalism.L2.Herm.TwChMu0 ch
  forms : TwFormsTiedS D Tw ch chJ cols.forms
  lv : SymmetricTwistedLevelData forms

  same : TwLvSameS forms

  lvJ : SymmetricTwistedJointForms ch cols.forms
structure SymmetricTwistedColumnsAtPrimes {D : D7} {cf : Formalism.L2.Host.CharFrame D} {nch : NChoice D} (tp : Formalism.L2.Host.TupTied D cf nch)
    (cols : ColsTiedSym D) (Tw : TwForms D) extends SymmetricTwistedColumnsCompatible tp cols Tw where

  pt : TwPTiedS lv

  ptG : TwPAtGS pt

  ptE : TwPEvzS pt
end Formalism.L2.Forms
end


