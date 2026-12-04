-- Prove2me | Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:49:45.308892+00:00
-- url     : https://prove2.me/theorems/57b0449b-c72d-5635-9360-aec2139f5f9b
-- title:
--   Tup Lift
-- statement:
--   Definitions and structural lemmas for Tup Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupLift.lean

import Mathlib
import Definitions.hex_04.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOrb
import Definitions.hex_41.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupGlob
import Definitions.hex_94.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_DiffIdealNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Pf.TupLift
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Pf.TupOrb
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end Gen
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def NLamOnto : Prop :=
  ∀ (D : D7) (w : D.what₂.Word) (G : FlagG (VS D) D.R.rS ((Tu D w : ℕ) : D.host.E))
    (Λ : Submodule (𝓞 D.host.E) (VS D).V),
    IsRowLat D G Λ → Tu D w ≠ 0 → ∀ U : PairVal.MatR D, IsUpUni U → TupGlob.IntFr U →
      ∃ ν ∈ NLam Λ (lf D G), ∀ b, ν (frame (lf D G) b) = ∑ c, U c b • frame (lf D G) c
variable {D : D7}
end D7
end Formalism.L2.SG.Pf.TupLift


