-- Prove2me | Definitions.hex_d1.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ResMIncl
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ResMIncl
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T14:58:53.671145+00:00
-- url     : https://prove2.me/theorems/d1775c61-df2b-58e2-bd9c-c378e45f4771
-- title:
--   Res MIncl
-- statement:
--   Definitions and structural lemmas for Res MIncl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/ResMIncl.lean

import Mathlib
import Definitions.hex_00.hex_a7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsDlogFirstChernClass
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
namespace CrystallineSemistableComparison.HT
open Pb
section Gen
variable {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L))
def resM (r r' : ℤ) : CH.Mor (sq (thFil L r) (thFil L r')) (sq (sFil Q r) (sFil Q r')) (RingHom.id b.R) where
  G := Q.ι
  τ _ := LinearMap.id
  nat _ _ := rfl
end Gen
section K
variable {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
def resH (Q : ObjectProperty (Thick (smFun X q))) (a n : ℕ) : Hdg q a n →ₗ[K] HQ Q (a : ℤ) ((a : ℤ) + 1) n :=
  (resM Q (a : ℤ) ((a : ℤ) + 1)).pull n
end K
end CrystallineSemistableComparison.HT


