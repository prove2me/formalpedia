-- Prove2me | solution 1 for P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_extDataOne____cancel_782a0644ce35
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:51:33.768553+00:00
-- url     : https://prove2.me/submissions/b73b7d1d-c8fd-4f5e-b1d0-8fea72e41ead

import Definitions.hex_01.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusMemPullbackOfInvariant
import Definitions.hex_5e.hex_4d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtDataOneMapSmulO
import Theorems.hex_5f.hex_0c.Thm_Formalism_MainNotions_LiftingTheory_liftb_unit_bij


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.LiftingTheory Formalism.MainNotions.CrystallineLiftingInputs
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh
theorem _root_.solution (W : LocWach PD LL O v n) (R : lifta_Ring W) {T : LocLat G Qp LL O}
    (x : W.DD T) (h : W.π₀ • x = 0) : x = 0 := by
  apply (liftb_unit_bij W T W.π₀ R.πU).1
  change W.π₀ • x = W.π₀ • (0 : W.DD T)
  rw [smul_zero]
  exact h
end Formalism.MainNotions.RamifiedCoefficientChains.Sh
