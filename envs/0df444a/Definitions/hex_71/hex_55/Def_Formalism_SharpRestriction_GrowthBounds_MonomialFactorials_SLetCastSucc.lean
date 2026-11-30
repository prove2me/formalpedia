-- Prove2me | Definitions.hex_71.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SLetCastSucc
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SLetCastSucc
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T18:41:36.542153+00:00
-- url     : https://prove2.me/theorems/71556b04-ab8a-50fd-83c4-0deea25d22f8
-- title:
--   SLet Cast Succ
-- statement:
--   Definitions and structural lemmas for SLet Cast Succ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SLetCastSucc.lean

import Definitions.hex_98.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfValuationBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.GM Formalism.GM.M
section Hom
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : M.BlockData N)
def zLet : Fin (G.T.t + 1) → Fin (N + 1) :=
  Fin.lastCases (Fin.castSucc G.uPos) (fun i => M.finPos N (G.T.pos i))
def sLet : Fin (G.T.t + 1) → Fin (N + 1) :=
  Fin.lastCases (Fin.last N) (fun i => M.finPos N (G.T.pos i + 1))
def wL (a : Fin (N + 1)) : M.BVar N r G.T.t → ℕ
  | Sum.inl (a', _) => if a' = a then 1 else 0
  | Sum.inr (i, false) => if zLet G i = a then 1 else 0
  | Sum.inr (i, true) => if sLet G i = a then 1 else 0
def chDeg (LL : M.Letters N) (a : Fin (N + 1)) : ℕ := ∑ a0 : Fin N, if Fin.castSucc a0 = a then LL.deg a0 else 0
def dLvl (j : Fin G.T.t → ℕ) (jp : ℕ) (a : Fin (N + 1)) : ℕ :=
  (∑ i, j i • ((if M.finPos N (G.T.pos i) = a then 1 else 0) + (if M.finPos N (G.T.pos i + 1) = a then 1 else 0))) +
    jp • ((if Fin.castSucc G.uPos = a then 1 else 0) + (if Fin.last N = a then 1 else 0)) +
    (∑ i, G.T.z i • (if M.finPos N (G.T.pos i) = a then 1 else 0)) +
    G.zPlus • (if Fin.castSucc G.uPos = a then 1 else 0) + chDeg (G.lettersAt j jp) a +
    (if Fin.last N = a then G.B - jp else 0)
end Hom
end Formalism.MainNotions.G.SymmetricFormBlocks
end


