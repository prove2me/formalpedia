-- Prove2me | Definitions.hex_19.hex_21.Def_Formalism_LocalToGlobal_Columns_TiedXpX
-- name    : Formalism_LocalToGlobal_Columns_TiedXpX
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T13:02:09.984851+00:00
-- url     : https://prove2.me/theorems/1921cd4f-1e74-56f6-b3d9-b93cc64f0128
-- title:
--   Tied Xp X
-- statement:
--   Definitions and structural lemmas for Tied Xp X, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpX.lean

import Definitions.hex_7d.hex_41.Def_Formalism_LocalToGlobal_Columns_TiedXpW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Gen
section GenQ
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
end GenQ
section Rec
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d) (hQ : PtSurj d)
end Rec
end Formalism.L2.Col


