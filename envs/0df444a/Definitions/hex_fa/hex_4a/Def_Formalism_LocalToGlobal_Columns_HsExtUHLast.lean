-- Prove2me | Definitions.hex_fa.hex_4a.Def_Formalism_LocalToGlobal_Columns_HsExtUHLast
-- name    : Formalism_LocalToGlobal_Columns_HsExtUHLast
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T14:39:16.050811+00:00
-- url     : https://prove2.me/theorems/fa4a438a-74e2-56f1-806a-8df9319cc08f
-- title:
--   Hs Ext UHLast
-- statement:
--   Definitions and structural lemmas for Hs Ext UHLast, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HsExtUHLast.lean

import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualAuxiliary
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {F : Type} [Field F] [NumberField F] [Algebra F E]
end Gen
section GenL
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
  (c₀ : DiaG X.E (Pr.vT u)) (s : DecoCl n (Pr.vT u) Pr.vGs Λ.grp → DecoSet X.E n (Pr.vT u) Pr.vGs)
end GenL
section Rec
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d) (hQ : PtSurj d) (hK : LocalLevelIsKOneEverywhere d)
  (S : GSplit (Pr := d.Pr) d.sp.cm) (hI : IwAll d S)
end Rec
end Formalism.L2.Col


