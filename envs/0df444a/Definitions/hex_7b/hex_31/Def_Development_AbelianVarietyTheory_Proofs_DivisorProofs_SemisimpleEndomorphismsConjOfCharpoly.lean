-- Prove2me | Definitions.hex_7b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleEndomorphismsConjOfCharpoly
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleEndomorphismsConjOfCharpoly
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:41:34.695425+00:00
-- url     : https://prove2.me/theorems/7b314673-3130-4f61-bc3c-08212fd4496d
-- title:
--   Semisimple Endomorphisms Conj Of Charpoly
-- statement:
--   Definitions and structural lemmas for Semisimple Endomorphisms Conj Of Charpoly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemisimpleEndomorphismsConjOfCharpoly.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
namespace GlobalTheory.SemisimpleConj
variable {K : Type} [Field K]
noncomputable def actX (K : Type) [Field K] (M : Type) [AddCommGroup M] [Module K[X] M] [Module K M]
    [IsScalarTower K K[X] M] : Module.End K M :=
  Algebra.lsmul K K M (X : K[X])
section
variable {M : Type} [AddCommGroup M] [Module K[X] M] [Module K M] [IsScalarTower K K[X] M]
instance finiteDimensional_submodule [FiniteDimensional K M] (S : Submodule K[X] M) :
    FiniteDimensional K S :=
  FiniteDimensional.of_injective ((S.subtype).restrictScalars K) Subtype.val_injective
end
section
variable {M N : Type} [AddCommGroup M] [Module K[X] M] [Module K M] [IsScalarTower K K[X] M]
  [AddCommGroup N] [Module K[X] N] [Module K N] [IsScalarTower K K[X] N]
end
end GlobalTheory.SemisimpleConj


