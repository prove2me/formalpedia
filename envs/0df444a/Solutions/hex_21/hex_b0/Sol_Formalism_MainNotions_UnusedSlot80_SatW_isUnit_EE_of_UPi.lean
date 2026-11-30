-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.SatW.isUnit_EE_of_UPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:11:15.217746+00:00
-- url     : https://prove2.me/submissions/52aecbfe-1689-413d-b60c-130ba126b08f

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Theorems.hex_0c.hex_87.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_mul
import Theorems.hex_61.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_pow
import Theorems.hex_0d.hex_63.Thm_Formalism_MainNotions_UnusedSlot80_SatW_isUnit_one_add_p
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.UnusedSlot80.SatW
theorem _root_.solution (W : LocWach PD LL O v n) {g : LetA O n} (hg : UPi PD.p g) :
    IsUnit (algebraMap (LetA O n) W.EE g) := by
  obtain ⟨u, m, r, rfl⟩ := hg
  have hU : IsUnit (algebraMap (LetA O n) W.EE ((u : LetA O n) * letπ ^ m)) := by
    rw [map_mul, map_pow]
    exact (u.isUnit.map _).mul (W.EE_π.pow m)
  obtain ⟨U, hU'⟩ := hU
  have key : (U : W.EE) * ((↑U⁻¹ : W.EE) * algebraMap (LetA O n) W.EE r) =
      algebraMap (LetA O n) W.EE r := Units.mul_inv_cancel_left U _
  have e : algebraMap (LetA O n) W.EE ((u : LetA O n) * letπ ^ m + ((PD.p : ℕ) : LetA O n) * r) =
      (U : W.EE) * (1 + ((PD.p : ℕ) : W.EE) * ((↑U⁻¹ : W.EE) * algebraMap (LetA O n) W.EE r)) := by
    rw [map_add, ← hU', map_mul, map_natCast, mul_add, mul_one, mul_left_comm (U : W.EE), key]
  rw [e]
  exact U.isUnit.mul (isUnit_one_add_p W _)
end Formalism.MainNotions.UnusedSlot80.SatW
