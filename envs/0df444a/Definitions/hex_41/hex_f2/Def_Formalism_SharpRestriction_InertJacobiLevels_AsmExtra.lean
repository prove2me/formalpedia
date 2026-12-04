-- Prove2me | Definitions.hex_41.hex_f2.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmExtra
-- name    : Formalism_SharpRestriction_InertJacobiLevels_AsmExtra
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T06:18:26.369481+00:00
-- url     : https://prove2.me/theorems/41f259b1-ae5b-5730-856a-f599225315fc
-- title:
--   Asm Extra
-- statement:
--   Definitions and structural lemmas for Asm Extra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/AsmExtra.lean

import Definitions.hex_83.hex_53.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmPoint
import Definitions.hex_77.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_GaugeExists
import Definitions.hex_1e.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraZero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
structure RecExtra (D : D7) (ep : ℕ → ℕ) where
  shape : Shape D
  ties : Ties D
  X : DivX D
  mjH : ∀ j, Subsingleton (X.MjH j).V
  kapR : X.kapR D.what₂.embLL = 1
  ep_tie : ∀ u w hg, (D.gat u w hg).e = ep (D.what₂.places.resChar w)
  kap_def : DV.KapDef D
  duStar_def : ∀ u, ((D.mem u).A.duStar : ℝ) = StandardLattice.duStarU D u
  Dstar_def : D.what₂.Dstar = StandardLattice.DstarD D
  cover : NTw.TwCover D.ntw
  le : LevErr D
  served : ∀ u w (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
    ServedEmb D u w h
  gauge : GaugeExists D.host D.sp
end Formalism.MainNotions.Inhab
end


