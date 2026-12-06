-- Prove2me | Definitions.hex_b8.hex_b1.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsQdetEqPowAddSumCoeffMemSpan
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ExistsQdetEqPowAddSumCoeffMemSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:24:01.665401+00:00
-- url     : https://prove2.me/theorems/b8b1c30f-ff69-55ea-81a1-86690c197311
-- title:
--   Exists Qdet Eq Pow Add Sum Coeff Mem Span
-- statement:
--   Definitions and structural lemmas for Exists Qdet Eq Pow Add Sum Coeff Mem Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsQdetEqPowAddSumCoeffMemSpan.lean

import Mathlib
import Definitions.hex_59.hex_76.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ULieDefs
import Definitions.hex_33.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QdetTopThreeOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ULie
open scoped TensorProduct
noncomputable def UpperTheory.prodComplLinearPoly (n : ℕ) (S : Finset (Fin n)) : Polynomial ℂ :=
  ∏ k ∈ Sᶜ, (Polynomial.X - Polynomial.C (k : ℂ))


