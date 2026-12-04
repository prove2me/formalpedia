-- Prove2me | solution 1 for GroundTheory.ProfCoh.natCard_groupCohomology_two_galUnits_of_isCyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:32:18.877646+00:00
-- url     : https://prove2.me/submissions/b1c0212e-bd7a-4170-af02-8e42387fa74c

import Mathlib
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_1f.hex_35.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Brauer
import Definitions.hex_40.hex_6a.Def_GroundTheory_TateCohomology_Herbrand
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
import Definitions.hex_a4.hex_eb.Def_GroundTheory_LocalFields_HerbrandLocal
import Definitions.hex_f8.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderCyclic
import Theorems.hex_ba.hex_2b.Thm_GroundTheory_LocalField_natCard_tateZero_units
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {K L : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution [IsCyclic Gal(L/K)] :
    Nat.card (groupCohomology (galUnits.{u} K L) 2) = Module.finrank K L := by
  classical
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  let e : groupCohomology (galUnits.{u} K L) 2 ≅
      (GroundTheory.GroupCoh.tateZeroFunctor (ULift.{u} ℤ) Gal(L/K)).obj (galUnits.{u} K L) :=
    ((TateCohomology.isoGroupCohomology 2).app (galUnits.{u} K L)).symm ≪≫
      GroundTheory.GroupCoh.tateCohomologyPeriodicIso (galUnits.{u} K L) hσ 0 ≪≫
      (GroundTheory.GroupCoh.tateCohomologyZeroIso (ULift.{u} ℤ) Gal(L/K)).app (galUnits.{u} K L)
  rw [Nat.card_congr e.toLinearEquiv.toEquiv]
  rw [← GroundTheory.LocalField.natCard_tateZero_units (K := K) (L := L)]
  exact Nat.card_congr (tateZeroGalUnitsEquiv K L)
end GroundTheory.ProfCoh
