-- Prove2me | solution 1 for GroundTheory.ProfCoh.tateCompactDualityMap_cohomologyMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:09:09.311926+00:00
-- url     : https://prove2.me/submissions/509cbd4d-3abf-4159-8604-e0e35445662d

import Mathlib
import Definitions.hex_2f.hex_e3.Def_GroundTheory_ProfiniteCohomology_RealPlaces_DevissageDefs
import Definitions.hex_d7.hex_02.Def_GroundTheory_ProfiniteCohomology_RealPlaces_DevissageNatural
import Theorems.hex_d7.hex_ef.Thm_GroundTheory_ProfCoh_tateCompactCupRes_tateCompactCohomologyResMap
import Theorems.hex_7c.hex_f5.Thm_GroundTheory_ProfCoh_tateCompactDualityMap_apply
import Theorems.hex_e1.hex_a2.Thm_GroundTheory_ProfCoh_tensorHom_dualEvalPairing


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
open CategoryTheory MonoidalCategory Limits GroundTheory.GroupCoh
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
  (D : Rep.{u} k G) [IsDiscreteRep D] {n m r s : ℕ} (h : r + s = m)
  (t : tateCompactCohomologyRes φ ψ D m →+ ZMod n)
namespace GroundTheory.ProfCoh
theorem _root_.solution {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
    [IsDiscreteRep (dualRep D A)] [IsDiscreteRep (dualRep D B)] (f : A ⟶ B)
    (x : cohomology A r) (y : tateCompactCohomologyRes φ ψ (dualRep D B) s) :
    tateCompactDualityMap φ ψ D h t B ((cohomologyMap f r).hom x) y =
      tateCompactDualityMap φ ψ D h t A x ((tateCompactCohomologyResMap φ ψ (dualMap D f) s).hom y) := by
  rw [tateCompactDualityMap_apply, tateCompactDualityMap_apply,
    tateCompactCupRes_tateCompactCohomologyResMap φ ψ (dualEvalPairing D A) (dualEvalPairing D B)
      (dualMap D f) f (tensorHom_dualEvalPairing D f)]
end GroundTheory.ProfCoh
