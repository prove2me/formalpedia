-- Prove2me | Definitions.hex_b7.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalIndexAtSinglePlace
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalIndexAtSinglePlace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:05:57.131763+00:00
-- url     : https://prove2.me/theorems/b77f59e6-138c-540c-9946-a53d68e1a447
-- title:
--   Local Index At Single Place
-- statement:
--   Definitions and structural lemmas for Local Index At Single Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalIndexAtSinglePlace.lean

import Mathlib
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocIndex
variable {L : Type} [Field L] [NumberField L] {W : Type} [AddCommGroup W] [Module (𝓞 L) W]
def cond (A B : Submodule (𝓞 L) W) : Ideal (𝓞 L) where
  carrier := {u | ∀ x ∈ A, u • x ∈ B}
  add_mem' := fun {a b} ha hb x hx => by
    rw [add_smul]; exact B.add_mem (ha x hx) (hb x hx)
  zero_mem' := fun x _ => by rw [zero_smul]; exact B.zero_mem
  smul_mem' := fun c u hu x hx => by
    rw [smul_eq_mul, mul_smul]; exact B.smul_mem c (hu x hx)
end GlobalTheory.CompanionTheory.Ar.Cusp.LocIndex


