-- Prove2me | Definitions.hex_6a.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_At0HomApply
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_At0HomApply
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T08:09:34.695237+00:00
-- url     : https://prove2.me/theorems/6afa42af-3672-570e-9067-1d8018b460ae
-- title:
--   At0 Hom Apply
-- statement:
--   Definitions and structural lemmas for At0 Hom Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/At0HomApply.lean

import Mathlib
import Definitions.hex_1e.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_GCoordProp
import Theorems.hex_b7.hex_03.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ShB_evalZero_C
import Theorems.hex_8b.hex_1e.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ShB_evalZero_mul
import Theorems.hex_2d.hex_44.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ShB_evaluation_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.GCoord
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
def at0Hom (W : LocWach PD LL O v n) (hz : PowerSeries.constantCoeff W.π₀₁ = 0) :
    PowerSeries O →+* LetA O n where
  toFun := Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W
  map_one' := by
    have := Formalism.MainNotions.RamifiedCoefficientChains.S9.ShB.evalZero_C W (1 : O)
    rw [map_one, map_one] at this
    exact this
  map_mul' := Formalism.MainNotions.RamifiedCoefficientChains.S9.ShB.evalZero_mul W hz
  map_zero' := by
    have := Formalism.MainNotions.RamifiedCoefficientChains.S9.ShB.evalZero_C W (0 : O)
    rw [map_zero, map_zero] at this
    exact this
  map_add' := Formalism.MainNotions.RamifiedCoefficientChains.S9.ShB.evaluation_add W hz
end Formalism.MainNotions.RamifiedCoefficientChains.S9.GCoord


