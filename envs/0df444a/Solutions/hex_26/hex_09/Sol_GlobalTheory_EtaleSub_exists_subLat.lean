-- Prove2me | solution 1 for GlobalTheory.EtaleSub.exists_subLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:43:46.654123+00:00
-- url     : https://prove2.me/submissions/71e8c449-a8bf-426b-9530-da566971119e

import Mathlib
import Definitions.hex_94.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExactOfTieLattice
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_9a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubOfMemSpan
import Definitions.hex_79.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FaithfullyFlatOfTie
import Theorems.hex_13.hex_03.Thm_GlobalTheory_AdmLoc_Admissible_of_equiv
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.EtaleExact TensorProduct
open GlobalTheory GlobalTheory.EtaleSub
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL]
namespace GlobalTheory.EtaleSub
theorem _root_.solution [IsDomain O] [IsPrincipalIdealRing O] (T : LocLat G Qp LL O)
    (S : Submodule O ↥T.L.T) (hS : ∀ g, ∀ x ∈ S, T.actT g x ∈ S) :
    ∃ (T' : LocLat G Qp LL O) (ι : LatHom T'.L T.L), Function.Injective ι.f ∧
      LinearMap.range (latMap ι) = S := by
  haveI := T.L.free
  haveI : Module.Finite O ↥T.L.T := Module.Finite.iff_fg.2 T.L.fg
  let S₁ : Submodule O T.V := S.map T.L.T.subtype
  have hle : S₁ ≤ T.L.T := Submodule.map_subtype_le _ _
  let V' : Submodule LL T.V := Submodule.span LL (S₁ : Set T.V)
  have hS₁ : ∀ g, ∀ x ∈ S₁, T.ρ g x ∈ S₁ := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, hS g x hx, rfl⟩
  have hV' : ∀ g, V' ≤ V'.comap (T.ρ g) := fun g =>
    Submodule.span_le.2 fun x hx => Submodule.subset_span (hS₁ g x hx)
  let ρ' : Representation LL G V' := T.ρ.subrepresentation V' hV'
  let S₂ : Submodule O V' := S₁.comap (V'.subtype.restrictScalars O)
  let e : S₂ ≃ₗ[O] S :=
    { toFun := fun x => ⟨⟨x.1.1, hle x.2⟩, by
        obtain ⟨y, hy, hy'⟩ := x.2
        have : (⟨x.1.1, hle x.2⟩ : ↥T.L.T) = y := Subtype.ext hy'.symm
        rw [this]
        exact hy⟩
      invFun := fun y => ⟨⟨y.1.1, Submodule.subset_span ⟨y.1, y.2, rfl⟩⟩, ⟨y.1, y.2, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : TopologicalSpace V' := moduleTopology LL V'
  haveI : IsModuleTopology LL V' := ⟨rfl⟩
  haveI : ContinuousAdd V' := IsModuleTopology.toContinuousAdd LL V'
  haveI : ContinuousSMul LL V' := IsModuleTopology.toContinuousSMul LL V'
  haveI : ContinuousSMul LL T.V := IsModuleTopology.toContinuousSMul LL T.V
  obtain ⟨r, hr⟩ := V'.subtype.exists_leftInverse_of_injective V'.ker_subtype
  have hrc : Continuous r := IsModuleTopology.continuous_of_linearMap r
  let T' : LocLat G Qp LL O :=
    { V := V'
      ρ := ρ'
      cont := fun x => by
        have : (fun g => ρ' g x) = fun g => r (T.ρ g x) :=
          funext fun g => (LinearMap.congr_fun hr (ρ' g x)).symm
        rw [this]
        exact hrc.comp (T.cont x)
      L :=
        { T := S₂
          stable := fun g x hx => hS₁ g _ hx
          fg := Module.Finite.iff_fg.1 (Module.Finite.equiv e.symm)
          free := Module.Free.of_equiv e.symm
          span := by
            apply Submodule.map_injective_of_injective V'.injective_subtype
            rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
            congr 1
            ext x
            exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun hx => ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩ } }
  refine ⟨T', ⟨V'.subtype, fun _ _ => rfl, IsModuleTopology.continuous_of_linearMap V'.subtype,
    fun x hx => hle hx⟩, V'.injective_subtype, ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (e y).2
  · intro hx
    exact ⟨e.symm ⟨x, hx⟩, rfl⟩
end GlobalTheory.EtaleSub
