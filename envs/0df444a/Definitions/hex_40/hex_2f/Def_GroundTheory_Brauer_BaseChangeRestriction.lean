-- Prove2me | Definitions.hex_40.hex_2f.Def_GroundTheory_Brauer_BaseChangeRestriction
-- name    : GroundTheory_Brauer_BaseChangeRestriction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T10:15:02.180161+00:00
-- url     : https://prove2.me/theorems/402fd12f-be36-524a-bf26-81331f619de2
-- title:
--   Base Change Restriction
-- statement:
--   Definitions and structural lemmas for Base Change Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/Brauer/BaseChangeRestriction.lean

import Mathlib
import Definitions.hex_d9.hex_b5.Def_GroundTheory_Brauer_AbsoluteGalois
import Definitions.hex_02.hex_97.Def_GroundTheory_Brauer_BaseChangeCentralizer
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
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
namespace GroundTheory.Brauer
open CategoryTheory groupCohomology GroundTheory.ProfCoh
universe u
section Cocycles
variable {k : Type u} [CommRing k] {H : Type u} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {B : Rep.{u} k H} [IsDiscreteRep B]
end Cocycles
section Topology
variable {K Ks : Type u} [Field K] [Field Ks] [Algebra K Ks]
theorem continuous_restrictScalarsHom (E : IntermediateField K Ks) :
    Continuous (AlgEquiv.restrictScalarsHom K : (Ks ≃ₐ[E] Ks) →* (Ks ≃ₐ[K] Ks)) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨S, hS, hSs⟩ := (krullTopology_mem_nhds_one_iff K Ks s).1 hs
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  let b := Module.finBasis K S
  let T : Set Ks := Set.range fun i => (b i : Ks)
  refine ⟨IntermediateField.adjoin E T, ?_, ?_⟩
  · refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    obtain ⟨i, rfl⟩ := hx
    exact ((IsIntegral.of_finite K (b i)).map S.val).tower_top
  · intro σ hσ
    apply hSs
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
    intro x hx
    have hT : ∀ i, (AlgEquiv.restrictScalarsHom K σ) (b i : Ks) = b i := fun i =>
      hσ _ (IntermediateField.subset_adjoin E T ⟨i, rfl⟩)
    have hx' : x = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : Ks) := by
      calc x = S.val (∑ i, b.repr ⟨x, hx⟩ i • b i) := by rw [b.sum_repr]; rfl
        _ = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : Ks) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => map_smul S.val _ _
    rw [hx', map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hT]
def galUnitsRestrictScalars (E : IntermediateField K Ks) :
    Rep.res (AlgEquiv.restrictScalarsHom K : (Ks ≃ₐ[E] Ks) →* (Ks ≃ₐ[K] Ks)) (galUnits.{u} K Ks) ⟶
      galUnits.{u} E Ks :=
  Rep.ofHom ⟨uliftIntLinearMap (A := Additive Ksˣ) (B := Additive Ksˣ) (AddMonoidHom.id _),
    fun σ => by
      ext x
      rfl⟩
end Topology
section Main
variable {K Ks : Type u} [Field K] [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]
instance isSepClosure_intermediateField (E : IntermediateField K Ks) : IsSepClosure E Ks :=
  ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K E Ks⟩
variable (E : IntermediateField K Ks)
def restrictionH2 :
    Multiplicative (cohomologicalBrauerGroup K Ks) →* Multiplicative (cohomologicalBrauerGroup E Ks) :=
  AddMonoidHom.toMultiplicative
    (cohomologyMapAlong (AlgEquiv.restrictScalarsHom K) (continuous_restrictScalarsHom E)
      (galUnitsRestrictScalars E) 2).hom.toAddMonoidHom
def toFixingSubgroup : (Ks ≃ₐ[E] Ks) →* E.fixingSubgroup :=
  (AlgEquiv.restrictScalarsHom K).codRestrict E.fixingSubgroup fun σ =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => σ.commutes ⟨x, hx⟩
instance isDiscreteRep_res_fixingSubgroup :
    IsDiscreteRep (Rep.res E.fixingSubgroup.subtype (galUnits.{u} K Ks)) :=
  isDiscreteRep_res_subtype _ _
end Main
end GroundTheory.Brauer


