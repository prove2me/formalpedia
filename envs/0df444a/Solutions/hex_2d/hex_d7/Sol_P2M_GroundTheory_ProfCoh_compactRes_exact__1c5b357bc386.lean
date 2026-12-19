-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_compactRes_exact__1c5b357bc386
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T23:56:00.631558+00:00
-- url     : https://prove2.me/submissions/8d70c59d-df0a-4422-95f2-1145851a190f

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Theorems.hex_ea.hex_49.Thm_P2M_GroundTheory_ProfCoh_compactCohomology_exact__e515d0df2740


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
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
  {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂] [IsDiscreteRep S.X₃]
variable (hS : S.ShortExact)
namespace GroundTheory.ProfCoh
private theorem p2mOriginalCandidate (n : ℕ) :
    (ShortComplex.mk (compactδRes φ hS n) (compactCohomologyResMap φ S.f (n + 1))
      ((compactCochains_shortExact φ (Sᵥ := fun v => S.map (Rep.resFunctor (φ v).toMonoidHom))
        (fun _ => 𝟙 _) hS (fun v => (Rep.shortExact_res (φ v).toMonoidHom).2 hS)).δ_comp n
          (n + 1) rfl)).Exact :=
  compactCohomology_exact₁ φ (Sᵥ := fun v => S.map (Rep.resFunctor (φ v).toMonoidHom))
    (fun _ => 𝟙 _) hS (fun v => (Rep.shortExact_res (φ v).toMonoidHom).2 hS) n

private abbrev p2mClaim : Prop := type_of% (@p2mOriginalCandidate.{u})
theorem _root_.solution : @p2mClaim.{u} := @p2mOriginalCandidate.{u}

end GroundTheory.ProfCoh
