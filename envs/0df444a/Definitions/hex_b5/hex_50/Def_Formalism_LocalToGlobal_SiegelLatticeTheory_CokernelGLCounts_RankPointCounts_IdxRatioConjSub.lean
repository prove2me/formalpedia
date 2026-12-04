-- Prove2me | Definitions.hex_b5.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjSub
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjSub
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T04:14:34.604486+00:00
-- url     : https://prove2.me/theorems/b5504e5e-8172-5840-9729-9dc9e914e6b1
-- title:
--   Idx Ratio Conj Sub
-- statement:
--   Definitions and structural lemmas for Idx Ratio Conj Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IdxRatioConjSub.lean

import Mathlib
import Definitions.hex_c5.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_IdxCocycle
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.Pf.ProdEP2Core
open Formalism.L2.SG.Pf.IndexCocycleOrbits
section Conj
variable {G : Type} [Group G]
def cj (s : G) (X : Subgroup G) : Subgroup G := X.map (MulAut.conj s⁻¹).toMonoidHom
end Conj
section Dc
variable {K : Type} [Group K] (A : Subgroup K) (π : K →* A) (H : Subgroup K)
def dcMap (k : K) : A ⧸ H.map π := QuotientGroup.mk (π k)
end Dc
end Formalism.L2.SG.Pf.ProdEP2Core


