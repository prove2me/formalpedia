-- Prove2me | Definitions.hex_b3.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_FormCOfRel
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_FormCOfRel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T22:20:27.494255+00:00
-- url     : https://prove2.me/theorems/b3d46b5a-89d7-5535-957a-dda35b2b648e
-- title:
--   Form COf Rel
-- statement:
--   Definitions and structural lemmas for Form COf Rel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/FormCOfRel.lean

import Definitions.hex_c8.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_SumGramInr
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
namespace Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
def cvec (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : E) (Y : Ix r → O) : Ix r → E :=
  Sum.elim
    (fun a => (∑ j, cj (Z⁻¹ j a) * (Y (Sum.inr j) : E)) +
      T' * lamC Z (fun j => (Y (Sum.inl j) : E)) * cj (Z⁻¹ (Fin.last r) a))
    (fun b => (Z⁻¹.mulVec (fun j => (Y (Sum.inl j) : E))) b +
      T * lamStarC cj Z (fun j => (Y (Sum.inr j) : E)) * Z⁻¹ b (Fin.last r))
end Formalism.L2.SG.LocalCountModules.LocCnt0LAlg


