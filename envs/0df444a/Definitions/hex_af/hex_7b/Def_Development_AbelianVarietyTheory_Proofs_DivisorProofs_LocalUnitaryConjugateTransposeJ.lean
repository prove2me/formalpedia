-- Prove2me | Definitions.hex_af.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryConjugateTransposeJ
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryConjugateTransposeJ
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T18:58:54.536749+00:00
-- url     : https://prove2.me/theorems/af7b15f3-b84f-56e4-916c-9e15a4040c38
-- title:
--   Local Unitary Conjugate Transpose J
-- statement:
--   Definitions and structural lemmas for Local Unitary Conjugate Transpose J, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryConjugateTransposeJ.lean

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
namespace GlobalTheory.TamOne
section Frame
variable {A : Type} [CommRing A] {r : ℕ}
variable (S : Subring A) (P : (Fin r → A) → Prop) (h : GL (Fin r) A)
variable (I : Ideal S) (Q : (Fin r → A) → Prop)
end Frame
end GlobalTheory.TamOne


