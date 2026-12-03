-- Prove2me | solution 1 for GroundTheory.ProfCoh.compactMkSucc_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T00:51:11.494165+00:00
-- url     : https://prove2.me/submissions/3d85231a-a653-4ba4-b638-7a54bd51d337

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
import Theorems.hex_94.hex_c7.Thm_GroundTheory_ProfCoh_coconeMkSucc_smul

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
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
namespace GroundTheory.ProfCoh
theorem _root_.solution {D : Rep.{u} k G} [IsDiscreteRep D] {n : ℕ} (c : k)
    (x : (cochainsComplex D).X (n + 1))
    (y : (piComplex fun v => cochainsComplex (Rep.res (φ v).toMonoidHom D)).X n) :
    c • compactMkSucc φ D (fun v => Rep.res (φ v).toMonoidHom D) (fun _ => 𝟙 _) x y =
      compactMkSucc φ D (fun v => Rep.res (φ v).toMonoidHom D) (fun _ => 𝟙 _) (c • x) (c • y) :=
  coconeMkSucc_smul _ c x y
end GroundTheory.ProfCoh
