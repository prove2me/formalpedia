-- Prove2me | solution 1 for GlobalTheory.RayFromArtin.exists_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:20:57.877814+00:00
-- url     : https://prove2.me/submissions/21e9666d-4893-4200-86cc-d61e4836c0a9

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_c3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenConnectedComponentOfOneInf
import Definitions.hex_e8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.RayFieldCompare GlobalTheory.Mem.Chr GlobalTheory.Mem.LocTriv
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RayFromArtin
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (L : Type) [Field L] [NumberField L] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω] [IsGalois K L]
namespace GlobalTheory.RayFromArtin
theorem _root_.solution {B : Type} [CommGroup B] (φ : G K Ω →* B) (ho : IsOpen (φ.ker : Set (G K Ω))) :
    ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L) (_ : IsAbelianGalois K L),
      ∀ σ : G K Ω, AlgEquiv.restrictNormalHom L σ = 1 ↔ φ σ = 1 := by
  have : IsGalois K Ω := {}
  let N : ClosedSubgroup (G K Ω) := ⟨φ.ker, φ.ker.isClosed_of_isOpen ho⟩
  let L := IntermediateField.fixedField φ.ker
  have hN : L.fixingSubgroup = φ.ker := InfiniteGalois.fixingSubgroup_fixedField N
  have h1 : FiniteDimensional K L := (InfiniteGalois.isOpen_iff_finite L).1 (by rw [hN]; exact ho)
  have h2 : IsGalois K L := (InfiniteGalois.normal_iff_isGalois L).1 (by rw [hN]; infer_instance)
  have h3 : ∀ σ : G K Ω, AlgEquiv.restrictNormalHom L σ = 1 ↔ φ σ = 1 := fun σ => by
    rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker, hN, MonoidHom.mem_ker]
  have h4 : IsMulCommutative (L ≃ₐ[K] L) := ⟨⟨fun a b => by
    obtain ⟨a, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) Ω a
    obtain ⟨b, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) Ω b
    rw [← mul_inv_eq_one, ← map_mul, ← map_mul, ← map_inv, ← map_mul, h3, map_mul, map_inv, map_mul, map_mul,
      mul_comm (φ a), mul_inv_cancel]⟩⟩
  exact ⟨L, h1, {}, h3⟩
end GlobalTheory.RayFromArtin
