-- Prove2me | Definitions.hex_7d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DropHom
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DropHom
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T05:10:58.827804+00:00
-- url     : https://prove2.me/theorems/7d6ede2a-ad86-58ff-b047-bb65c8665c30
-- title:
--   Drop Hom
-- statement:
--   Definitions and structural lemmas for Drop Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DropHom.lean

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL
namespace GlobalTheory.CompanionTheory.FineProd
variable {k : Type} [Field k]
def dropHom {r r' : ℕ} (d : Fin r → ℕ) (o : Fin r' → Fin r) :
    Levi k (fun j => Fin (d j)) →* Levi k (fun a => Fin (d (o a))) where
  toFun g a := g (o a)
  map_one' := rfl
  map_mul' _ _ := rfl
end GlobalTheory.CompanionTheory.FineProd
end


