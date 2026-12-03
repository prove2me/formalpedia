-- Prove2me | solution 1 for GroundTheory.ProfCoh.mappingCoconeNat.f_fst_eq_zero_of_d_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T23:57:36.222272+00:00
-- url     : https://prove2.me/submissions/47dc94bc-3ccf-4755-8bc1-c544d1ffd1a9

import Mathlib
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing
import Definitions.hex_bb.hex_d8.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConeHomotopy
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.mappingCoconeNat
variable {K L : CochainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ L)
namespace GroundTheory.ProfCoh.mappingCoconeNat
theorem _root_.solution (p : (mappingCoconeNat f).X 0)
    (hp : ((mappingCoconeNat f).d 0 1).hom p = 0) :
    (f.f 0).hom p.1 = 0 := by
  rw [mappingCoconeNat_d] at hp
  have h2 := congrArg Prod.snd hp
  change ((f.f 0).hom p.1 : L.X 0) + 0 = 0 at h2
  rwa [add_zero] at h2
end GroundTheory.ProfCoh.mappingCoconeNat
