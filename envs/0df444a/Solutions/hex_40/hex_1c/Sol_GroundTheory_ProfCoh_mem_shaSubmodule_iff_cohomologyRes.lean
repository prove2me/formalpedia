-- Prove2me | solution 1 for GroundTheory.ProfCoh.mem_shaSubmodule_iff_cohomologyRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:24.944565+00:00
-- url     : https://prove2.me/submissions/cefebe41-644b-4fda-bcb7-692d761123a9

import Mathlib
import Definitions.hex_09.hex_97.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_CompactSupport
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_bd.hex_ce.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Descent
import Definitions.hex_29.hex_2e.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero
import Definitions.hex_46.hex_9f.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_DescentMaps
import Definitions.hex_de.hex_75.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShaDescent
import Theorems.hex_1a.hex_bb.Thm_GroundTheory_ProfCoh_bijective_nsmul_of_dvd
import Theorems.hex_db.hex_1d.Thm_GroundTheory_ProfCoh_cohomologyMap_mackeyTranslateMor_injective
import Theorems.hex_ba.hex_68.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_mackeyFamily_cohomologyRes
import Theorems.hex_4a.hex_27.Thm_GroundTheory_ProfCoh_index_mackeySubgroup_dvd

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
noncomputable section
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
  (V : OpenSubgroup G) (A : Rep.{u} k G) [IsDiscreteRep A]
variable [(V : Subgroup G).Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (hA : Function.Bijective fun a : A => (V : Subgroup G).index • a)
    (n : ℕ) (y : cohomology A n) :
    y ∈ shaSubmodule φ A n ↔
      (cohomologyRes A (V : Subgroup G) n).hom y ∈
        shaSubmodule (mackeyFamily V φ) (Rep.res (V : Subgroup G).subtype A) n := by
  constructor
  · intro hy p
    rw [cohomologyMapAlong_mackeyFamily_cohomologyRes, hy p.1, map_zero, map_zero]
  · intro hy v
    let p : MackeyIndex V φ := ⟨v, DoubleCoset.mk (V : Subgroup G) (φ v).toMonoidHom.range 1⟩
    have h0 := hy p
    rw [cohomologyMapAlong_mackeyFamily_cohomologyRes] at h0
    have h1 := cohomologyMap_mackeyTranslateMor_injective φ V A p n (h0.trans (map_zero _).symm)
    have hB : Function.Bijective fun a : Rep.res (φ p.1).toMonoidHom A =>
        ((mackeyOpenSubgroup V (continuous_toMonoidHom (φ p.1)) p.2.out : OpenSubgroup (Hv p.1)) :
          Subgroup (Hv p.1)).index • a :=
      bijective_nsmul_of_dvd (index_mackeySubgroup_dvd V (φ p.1).toMonoidHom p.2.out) hA
    exact cohomologyRes_injective_of_bijective (mackeyOpenSubgroup V (continuous_toMonoidHom (φ p.1)) p.2.out)
      (Rep.res (φ p.1).toMonoidHom A) hB n (h1.trans (map_zero _).symm)
end GroundTheory.ProfCoh
