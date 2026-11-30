-- Prove2me | Definitions.hex_cc.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittAlg
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittAlg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:56:08.359609+00:00
-- url     : https://prove2.me/theorems/cc872190-6e1a-51f4-a24d-6482148baaa9
-- title:
--   Nc XInt Witt Alg
-- statement:
--   Definitions and structural lemmas for Nc XInt Witt Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXIntWittAlg.lean

import Mathlib
import Definitions.hex_9a.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.Pf.NcX.IntWittAlg
open Matrix Formalism.UG
section Form
variable {S : Type} [CommRing S] (s : S →+* S) {n : ℕ} (J : Matrix (Fin n) (Fin n) S)
def rT (u : Fin n → S) (ci lam : S) : Matrix (Fin n) (Fin n) S :=
  s lam • (1 - ci • vecMulVec u (vecMul (fun i => s (u i)) J))
def pM {a : ℕ} (t : Finset (Fin a)) (y : Fin a → Fin n → S) (β' : Fin a → S) : Matrix (Fin n) (Fin n) S :=
  ∑ i ∈ t, β' i • vecMulVec (y i) (vecMul (fun k => s (y i k)) J)
end Form
section Int
variable {S : Type} [CommRing S] (O : Subring S)
variable (s : S →+* S) (hsO : ∀ z ∈ O, s z ∈ O)
include hsO
end Int
end Formalism.L2.SG.Pf.NcX.IntWittAlg


