-- Prove2me | Definitions.hex_d7.hex_f4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_GamConIff
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_GamConIff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T00:36:36.345231+00:00
-- url     : https://prove2.me/theorems/d7f430b7-91cd-50e2-a8e2-75f32d76b1eb
-- title:
--   Gam Con Iff
-- statement:
--   Definitions and structural lemmas for Gam Con Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/GamConIff.lean

import Definitions.hex_e7.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScPhiSymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
section ScaleA6
variable {E : Type} [CommRing E] {O : Subring E} {cj : E →+* E} {qi : E} {r : ℕ} {T T' α : E}
def psiD (α : E) (cj : E →+* E) (x : E × E) : E × E := (cj α * x.1, cj α * x.2)
variable (q : E)
def scTr (h : ScHyp O cj qi T T' α) (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    DDg O cj qi Zh T T' × DDg O cj qi Zh T T' × (E × E) × (E × E) →
      DDg O cj qi (Zh * dlast r α) T T' × DDg O cj qi (Zh * dlast r α) T T' × (E × E) × (E × E) :=
  fun p => (scBar h Zh p.1, scBar h Zh p.2.1, p.2.2.1, psiD α cj p.2.2.2)
end ScaleA6
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork


