-- Prove2me | solution 1 for GroundTheory.ProfCoh.revLC_cupPairingCochains
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T00:51:16.960826+00:00
-- url     : https://prove2.me/submissions/c4659df4-402a-4d3a-a960-33aee44739dd

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
import Theorems.hex_09.hex_eb.Thm_GroundTheory_ProfCoh_cochainOf_revLC
import Theorems.hex_70.hex_30.Thm_GroundTheory_ProfCoh_revCochain_hom
import Theorems.hex_d4.hex_54.Thm_GroundTheory_GroupCoh_revCochain_cupCochain
import Theorems.hex_da.hex_25.Thm_GroundTheory_ProfCoh_cochainOf_cupPairingCochains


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
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
namespace GroundTheory.ProfCoh
theorem _root_.solution (μ : A ⊗ B ⟶ C) {p q n : ℕ} (h : p + q = n) (h' : q + p = n)
    (x : (cochainsComplex A).X p) (z : (cochainsComplex B).X q) :
    ((revLC C).f n).hom (cupPairingCochains μ h x z) =
      (-1 : k) ^ (p * q) • cupPairingCochains ((β_ B A).hom ≫ μ) h' (((revLC B).f q).hom z)
        (((revLC A).f p).hom x) := by
  apply cochainOf_injective
  funext σ
  rw [cochainOf_revLC, cochainOf_smul, cochainOf_cupPairingCochains, Pi.smul_apply,
    cochainOf_cupPairingCochains, cochainOf_revLC, cochainOf_revLC, revCochain_hom,
    revCochain_cupCochain h h', map_smul]
  rfl
end GroundTheory.ProfCoh
