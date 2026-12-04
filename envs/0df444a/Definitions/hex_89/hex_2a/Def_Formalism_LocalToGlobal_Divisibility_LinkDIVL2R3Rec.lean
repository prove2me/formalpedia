-- Prove2me | Definitions.hex_89.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Rec
-- name    : Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Rec
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T14:06:00.291151+00:00
-- url     : https://prove2.me/theorems/892a02fc-777b-5cfc-8cbc-37d6c6e93fa0
-- title:
--   Link DIVL2 R3 Rec
-- statement:
--   Definitions and structural lemmas for Link DIVL2 R3 Rec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/LinkDIVL2R3Rec.lean

import Mathlib
import Definitions.hex_9c.hex_33.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Col
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions Formalism.L2.Col
section ConcreteCol3
variable {X : Fields} {Pr : Primes X} {Rk : Ranks} {W : Wts X Pr.Word Rk} {Ch : Chars X Pr Rk.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {Sg : Set ℕ}
  {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
end ConcreteCol3
end Formalism.L2.DIV


