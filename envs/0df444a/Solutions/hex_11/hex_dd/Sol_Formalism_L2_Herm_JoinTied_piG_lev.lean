-- Prove2me | solution 1 for Formalism.L2.Herm.JoinTied.piG_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:35:26.831418+00:00
-- url     : https://prove2.me/submissions/6191b43f-60cc-4f37-a6f7-84f46caa419e

import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Theorems.hex_81.hex_e7.Thm_Formalism_L2_Herm_piGLevel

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
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Herm
namespace JoinTied
theorem _root_.solution {D : D7} {X : FullTied D} {lev : LevelData D} {eX : ErrX D} {Gt : GatTies D}
    (J : JoinTied X lev eX Gt) : PiGLevel D lev eX := by
  obtain ⟨h1, h2, _⟩ := J
  subst h1
  subst h2
  exact piGLevel X
end JoinTied
end Formalism.L2.Herm
