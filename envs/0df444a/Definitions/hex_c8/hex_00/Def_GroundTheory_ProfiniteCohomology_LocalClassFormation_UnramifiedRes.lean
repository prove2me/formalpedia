-- Prove2me | Definitions.hex_c8.hex_00.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_UnramifiedRes
-- name    : GroundTheory_ProfiniteCohomology_LocalClassFormation_UnramifiedRes
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:33:09.80939+00:00
-- url     : https://prove2.me/theorems/c8004601-140c-585a-9a82-447ddfa8a8da
-- title:
--   Unramified Res
-- statement:
--   Definitions and structural lemmas for Unramified Res, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/UnramifiedRes.lean

import Mathlib
import Definitions.hex_cf.hex_8f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_Unramified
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
open CategoryTheory GroundTheory.LocalField ValuativeRel
instance valuativeExtension_self (F : Type*) [Field F] [ValuativeRel F] : ValuativeExtension F F :=
  ⟨fun _ _ => Iff.rfl⟩
section Tower
variable (K K' L L' : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  [IsUnramified K L] [Field K'] [Field L'] [Algebra K K'] [Algebra K L'] [Algebra K' L']
  [Algebra L L'] [IsScalarTower K K' L'] [IsScalarTower K L L']
noncomputable def galRestrict : Gal(L'/K') →* Gal(L/K) :=
  haveI : IsGalois K L := isGalois_of_unramified K L IsUnramified.ramificationIndex_eq_one
  (AlgEquiv.restrictNormalHom L).comp
    { toFun := fun σ : Gal(L'/K') => AlgEquiv.restrictScalars K σ
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
theorem algebraMap_galRestrict_apply (σ : Gal(L'/K')) (x : L) :
    algebraMap L L' (galRestrict K K' L L' σ x) = σ (algebraMap L L' x) := by
  have : IsGalois K L := isGalois_of_unramified K L IsUnramified.ramificationIndex_eq_one
  exact AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars K σ) L x
noncomputable def unitsResHom :
    Rep.res (galRestrict K K' L L') (galUnitsZ K L) ⟶ galUnitsZ K' L' :=
  Rep.ofHom ⟨(MonoidHom.toAdditive (Units.map (algebraMap L L' : L →* L'))).toIntLinearMap,
    fun σ => by
      ext x
      exact algebraMap_galRestrict_apply K K' L L' σ _⟩
noncomputable abbrev unitsResH2 :
    groupCohomology (galUnitsZ K L) 2 ⟶ groupCohomology (galUnitsZ K' L') 2 :=
  groupCohomology.map (galRestrict K K' L L') (unitsResHom K K' L L') 2
variable [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K'] [ValuativeRel L']
  [TopologicalSpace L'] [IsNonarchimedeanLocalField L'] [ValuativeExtension K K']
  [ValuativeExtension K' L'] [ValuativeExtension L L'] [FiniteDimensional K K']
  [FiniteDimensional K' L'] [IsUnramified K' L']
end Tower
section Inflation
variable (K L L' : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Field L'] [ValuativeRel L'] [TopologicalSpace L']
  [IsNonarchimedeanLocalField L'] [Algebra K L] [Algebra K L'] [Algebra L L']
  [IsScalarTower K L L'] [ValuativeExtension K L] [ValuativeExtension K L']
  [ValuativeExtension L L'] [FiniteDimensional K L] [FiniteDimensional K L'] [IsUnramified K L]
  [IsUnramified K L']
end Inflation
end GroundTheory.ProfCoh


