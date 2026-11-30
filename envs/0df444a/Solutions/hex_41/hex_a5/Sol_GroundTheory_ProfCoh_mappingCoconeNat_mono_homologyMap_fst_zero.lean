-- Prove2me | solution 1 for GroundTheory.ProfCoh.mappingCoconeNat.mono_homologyMap_fst_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:04:59.692927+00:00
-- url     : https://prove2.me/submissions/740a3594-0798-4dc5-8102-90f3fca8d725

import Mathlib
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_b0.hex_6e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ShiftNegOneHomologyIsoSymmHom
import Theorems.hex_39.hex_d8.Thm_P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology_exact__a689aa106523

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
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.mappingCoconeNat
variable {K L : CochainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ L)
namespace GroundTheory.ProfCoh.mappingCoconeNat
theorem _root_.solution : Mono (HomologicalComplex.homologyMap (fst f) 0) := by
  have hz : IsZero ((shiftNegOne L).homology 0) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ (ModuleCat.isZero_of_subsingleton
      (ModuleCat.of k PUnit))
  exact ((shortExact f).homology_exact₂ 0).mono_g (hz.eq_of_src _ _)
end GroundTheory.ProfCoh.mappingCoconeNat
