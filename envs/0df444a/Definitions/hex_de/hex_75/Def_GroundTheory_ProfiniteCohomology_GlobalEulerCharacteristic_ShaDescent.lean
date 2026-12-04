-- Prove2me | Definitions.hex_de.hex_75.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShaDescent
-- name    : GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShaDescent
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:54:35.928349+00:00
-- url     : https://prove2.me/theorems/de75d80b-08e9-59ce-9996-149e9111051e
-- title:
--   Sha Descent
-- statement:
--   Definitions and structural lemmas for Sha Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/ShaDescent.lean

import Mathlib
import Definitions.hex_09.hex_97.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_CompactSupport
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_bd.hex_ce.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Descent
import Definitions.hex_29.hex_2e.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero
import Definitions.hex_46.hex_9f.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_DescentMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory
universe u
noncomputable section
section Sha
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
def shaSubmodule (A : Rep.{u} k G) [IsDiscreteRep A] (n : ℕ) : Submodule k (cohomology A n) where
  carrier := {x | ∀ v, (cohomologyMapAlong (φ v).toMonoidHom (continuous_toMonoidHom (φ v)) (𝟙 _) n).hom x = 0}
  add_mem' {x y} hx hy v := by
    change (cohomologyMapAlong (φ v).toMonoidHom (continuous_toMonoidHom (φ v)) (𝟙 _) n).hom (x + y) = 0
    rw [map_add, hx v, hy v, add_zero]
  zero_mem' v := map_zero _
  smul_mem' c x hx v := by
    change (cohomologyMapAlong (φ v).toMonoidHom (continuous_toMonoidHom (φ v)) (𝟙 _) n).hom (c • x) = 0
    rw [map_smul, hx v, smul_zero]
end Sha
section Nsmul
end Nsmul
section Instances
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
instance isDiscreteRep_res_subtype_res_toMonoidHom {H' : Type u} [Group H'] [TopologicalSpace H']
    (ψ : H' →ₜ* G) (B : Rep.{u} k G) [IsDiscreteRep B] (S : Subgroup H') :
    IsDiscreteRep (Rep.res S.subtype (Rep.res ψ.toMonoidHom B)) :=
  haveI := IsDiscreteRep.res (continuous_toMonoidHom ψ) B
  IsDiscreteRep.res (continuous_subgroup_subtype S) _
instance isDiscreteRep_res_toMonoidHom_res_subtype {H' : Type u} [Group H'] [TopologicalSpace H']
    (S : Subgroup G) (ψ : H' →ₜ* S) (B : Rep.{u} k G) [IsDiscreteRep B] :
    IsDiscreteRep (Rep.res ψ.toMonoidHom (Rep.res S.subtype B)) :=
  haveI := IsDiscreteRep.res (continuous_subgroup_subtype S) B
  IsDiscreteRep.res (continuous_toMonoidHom ψ) _
end Instances
section Descent
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
  (V : OpenSubgroup G) (A : Rep.{u} k G) [IsDiscreteRep A]
def mackeyTranslateMor (p : MackeyIndex V φ) :
    Rep.res (mackeySubgroup (V : Subgroup G) (φ p.1).toMonoidHom p.2.out).subtype
        (Rep.res (φ p.1).toMonoidHom A) ⟶
      Rep.res (mackeyFamily V φ p).toMonoidHom (Rep.res (V : Subgroup G).subtype A) :=
  Rep.ofHom ⟨A.ρ p.2.out, fun h => by
    ext a
    change A.ρ p.2.out (A.ρ ((φ p.1) (h : Hv p.1)) a) =
      A.ρ (p.2.out * (φ p.1) (h : Hv p.1) * p.2.out⁻¹) (A.ρ p.2.out a)
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    group⟩
def mackeyTranslateInv (p : MackeyIndex V φ) :
    Rep.res (mackeyFamily V φ p).toMonoidHom (Rep.res (V : Subgroup G).subtype A) ⟶
      Rep.res (mackeySubgroup (V : Subgroup G) (φ p.1).toMonoidHom p.2.out).subtype
        (Rep.res (φ p.1).toMonoidHom A) :=
  Rep.ofHom ⟨A.ρ p.2.out⁻¹, fun h => by
    ext a
    change A.ρ p.2.out⁻¹ (A.ρ (p.2.out * (φ p.1) (h : Hv p.1) * p.2.out⁻¹) a) =
      A.ρ ((φ p.1) (h : Hv p.1)) (A.ρ p.2.out⁻¹ a)
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    group⟩
variable [(V : Subgroup G).Normal]
end Descent
end
end GroundTheory.ProfCoh


