-- Prove2me | Definitions.hex_72.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelWithBaseLoc
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelWithBaseLoc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T11:46:38.21545+00:00
-- url     : https://prove2.me/theorems/72512da4-b79c-5d61-ad7b-80bfbbebdbf2
-- title:
--   PModel With Base Loc
-- statement:
--   Definitions and structural lemmas for PModel With Base Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PModelWithBaseLoc.lean

import Mathlib
import Definitions.hex_f7.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraRest
import Definitions.hex_76.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMulMemAdjoinOfIsLocalization
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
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
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts)
section Local
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
end Local
section Loc
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
  {S' : Type} [CommRing S'] [Algebra S S'] [Algebra S' Ω] [IsScalarTower S S' Ω]
  (M : Submonoid S) [IsLocalization M S']
theorem algebraMap_mem_units {m : S} (hm : m ∈ M) (A' : Subalgebra S' Ω) :
    algebraMap S Ω m ≠ 0 ∧ algebraMap S Ω m ∈ A' ∧ (algebraMap S Ω m)⁻¹ ∈ A' := by
  obtain ⟨u, hu⟩ := IsLocalization.map_units S' (⟨m, hm⟩ : M)
  have hu' : (u : S') = algebraMap S S' m := hu
  have e : algebraMap S Ω m = algebraMap S' Ω u := by
    rw [IsScalarTower.algebraMap_apply S S' Ω, ← hu']
  have h1 : algebraMap S' Ω u * algebraMap S' Ω ↑u⁻¹ = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hne : algebraMap S Ω m ≠ 0 := fun h => by
    rw [e] at h; rw [h, zero_mul] at h1; exact zero_ne_one h1
  refine ⟨hne, e ▸ Subalgebra.algebraMap_mem _ _, ?_⟩
  rw [e, inv_eq_of_mul_eq_one_right h1]
  exact Subalgebra.algebraMap_mem _ _
def inclHom (A : Subalgebra S Ω) (A' : Subalgebra S' Ω) (hle : ∀ a ∈ A, a ∈ A') : A →+* A' where
  toFun a := ⟨a, hle a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
variable {K : Type} {ι : K → Type}
end Loc
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


