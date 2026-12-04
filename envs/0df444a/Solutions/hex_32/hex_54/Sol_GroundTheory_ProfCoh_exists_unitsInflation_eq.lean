-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_unitsInflation_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:38:56.879936+00:00
-- url     : https://prove2.me/submissions/68863b6a-751e-4812-865c-e425a09b8566

import Mathlib
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_1f.hex_35.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Brauer
import Theorems.hex_35.hex_b9.Thm_GroundTheory_ProfCoh_inflation_galUnits_eq
import Theorems.hex_ff.hex_a9.Thm_GroundTheory_ProfCoh_exists_inflation_eq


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
open CategoryTheory groupCohomology IntermediateField
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) (x : cohomology (galUnits.{u} K L) n) :
    ∃ (E : FiniteGaloisIntermediateField K L)
      (y : groupCohomology (galUnits.{u} K E.toIntermediateField) n),
      (unitsInflation E.toIntermediateField n).hom y = x := by
  obtain ⟨U, y, rfl⟩ := exists_inflation_eq (galUnits.{u} K L) n x
  refine ⟨fixedFiniteGalois U, (groupCohomologyQuotientGalUnitsIso U n).hom.hom y, ?_⟩
  rw [inflation_galUnits_eq]
  rfl
end GroundTheory.ProfCoh
