-- Prove2me | Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
-- name    : GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:00:28.39121+00:00
-- url     : https://prove2.me/theorems/77ecf080-d737-5cd6-91b9-785ef9956746
-- title:
--   Brauer Inflation
-- statement:
--   Definitions and structural lemmas for Brauer Inflation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/BrauerInflation.lean

import Mathlib
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_1f.hex_35.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Brauer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_d1.hex_2e.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflationDefs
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
open CategoryTheory Limits groupCohomology IntermediateField
universe u
section Surjective
variable {k Q P : Type u} [CommRing k] [Group Q] [Group P]
end Surjective
section Tower
variable (K E F : Type u) [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F] [Algebra E F]
  [IsScalarTower K E F] [Normal K E]
def galTowerKerHom : Gal(F/E) →* (AlgEquiv.restrictNormalHom (F := K) (K₁ := F) E).ker where
  toFun τ := ⟨τ.restrictScalars K, MonoidHom.mem_ker.2 <| AlgEquiv.ext fun x =>
    (algebraMap E F).injective <|
      (AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) E x).trans (τ.commutes x)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
noncomputable def galTowerKerEquiv :
    Gal(F/E) ≃* (AlgEquiv.restrictNormalHom (F := K) (K₁ := F) E).ker :=
  MulEquiv.ofBijective (galTowerKerHom K E F)
    ⟨fun τ τ' hτ => AlgEquiv.ext fun x =>
        congrArg (fun σ : (AlgEquiv.restrictNormalHom (F := K) (K₁ := F) E).ker => σ.1 x) hτ,
      fun σ => ⟨AlgEquiv.ofRingEquiv (f := (σ.1 : F ≃ₐ[K] F).toRingEquiv) fun x => by
          have hx := AlgEquiv.restrictNormal_commutes σ.1 E x
          have h1 : σ.1.restrictNormal E = 1 := MonoidHom.mem_ker.1 σ.2
          rw [h1] at hx
          exact hx.symm, Subtype.ext (AlgEquiv.ext fun _ => rfl)⟩⟩
end Tower
section LE
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {E F : IntermediateField K L}
  (h : E ≤ F)
variable [IsGalois K L]
end LE
section Profinite
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]
omit [IsGalois K L] in

theorem fixedField_le_of_le {U V : OpenNormalSubgroup Gal(L/K)} (h : V ≤ U) :
    fixedField (U : Subgroup Gal(L/K)) ≤ fixedField (V : Subgroup Gal(L/K)) :=
  fun _ hx => (mem_fixedField_iff _ _).2 fun σ hσ => (mem_fixedField_iff _ _).1 hx σ (h hσ)
end Profinite
end GroundTheory.ProfCoh


