-- Prove2me | Definitions.hex_eb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemEndLatticeOfTraceDual
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemEndLatticeOfTraceDual
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:50:31.819051+00:00
-- url     : https://prove2.me/theorems/ebadad2b-aba2-43c9-b6e1-d6cadb7ae4db
-- title:
--   Mem End Lattice Of Trace Dual
-- statement:
--   Definitions and structural lemmas for Mem End Lattice Of Trace Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemEndLatticeOfTraceDual.lean

import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
namespace GlobalTheory.LieDisc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
noncomputable def rankOneHerm (G : Matrix (Fin r) (Fin r) E) (l y : Fin r → E) : Matrix (Fin r) (Fin r) E :=
  Matrix.of fun a b => l a * ∑ k, G b k * cc (y k)
end GlobalTheory.LieDisc


