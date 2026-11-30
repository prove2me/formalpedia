-- Prove2me | Definitions.hex_89.hex_fb.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_StaircaseDeterminants_AlternatingJacobiTrudiOfRelation
-- name    : Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_StaircaseDeterminants_AlternatingJacobiTrudiOfRelation
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T15:32:58.167076+00:00
-- url     : https://prove2.me/theorems/89fb0ef7-45d6-5cc4-abc9-51528e8a344e
-- title:
--   Alternating Jacobi Trudi Of Relation
-- statement:
--   Definitions and structural lemmas for Alternating Jacobi Trudi Of Relation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/StaircaseDeterminants/AlternatingJacobiTrudiOfRelation.lean

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
namespace PositivityTheory.RgJS
namespace SkewJacobiTrudiStaircase
variable {m : ℕ}
def eM (α : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i k => (-1 : ℂ) ^ (k.rev : ℕ) * eEx α i (k.rev : ℕ)
def hM (α : Fin m → ℂ) (μ : Fin m → ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun k j => hZ ((μ j : ℤ) - (k.rev : ℕ)) α
end SkewJacobiTrudiStaircase
end PositivityTheory.RgJS


