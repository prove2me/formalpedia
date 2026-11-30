-- Prove2me | Definitions.hex_c5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionEmbeddingBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionEmbeddingBaseChange
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:47:30.478571+00:00
-- url     : https://prove2.me/theorems/c5ff7d0a-d85e-5aa9-81a1-491f75346968
-- title:
--   Torsion Embedding Base Change
-- statement:
--   Definitions and structural lemmas for Torsion Embedding Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionEmbeddingBaseChange.lean

import Mathlib
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Classical
namespace GlobalTheory.CentProd
open GlobalTheory.LKRes
noncomputable def incl {R S : Type} [CommRing R] [CommRing S] (d n : ℕ) (e : R ≃+* (Fin (d + 1) → S))
    (i : Fin (d + 1)) : GL (Fin n) S →* GL (Fin n) R :=
  (glPiEquiv d n e).symm.toMonoidHom.comp (MonoidHom.mulSingle (fun _ => GL (Fin n) S) i)
end GlobalTheory.CentProd


