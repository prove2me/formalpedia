-- Prove2me | solution 1 for GlobalTheory.NormCurve.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:26:14.203862+00:00
-- url     : https://prove2.me/submissions/399f39ff-638b-49ce-9324-5878118b360c

import Mathlib
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrimeLeNotMemRingKrullDimEqOne
import Definitions.hex_58.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteIntegralClosureOfIsIntegrallyClosed
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_ac.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsProperCurveThroughPoint
import Theorems.hex_de.hex_4f.Thm_GlobalTheory_NormCurve_finite_integralClosure
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_NormCurve_exists_prime
import Theorems.hex_3a.hex_74.Thm_GlobalTheory_NormCurve_finiteType_constHom
import Theorems.hex_f1.hex_d5.Thm_GlobalTheory_NormCurve_appLE_comp_constHom
import Theorems.hex_63.hex_59.Thm_GlobalTheory_NormCurve_isField_sections
import Theorems.hex_e1.hex_32.Thm_GlobalTheory_NormCurve_surjectiveOnStalks_appLE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.NormCurve
namespace GlobalTheory.NormCurve
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ Sp k) [LocallyOfFiniteType s] (x : X) (hx : IsClosed ({x} : Set X)) (W : X.Opens)
    (hW : Nonempty W) : ∃ ξ : X, ξ ∈ W ∧ ξ ⤳ x ∧
      letI := (constHom (X.fromSpecResidueField ξ ≫ s) ⊤).toAlgebra
      Algebra.trdeg k Γ(Spec (X.residueField ξ), ⊤) ≤ 1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  replace hU : IsAffineOpen U := hU
  haveI : Nonempty U := ⟨⟨x, hxU⟩⟩
  obtain ⟨w, hw⟩ := hW
  obtain ⟨y, hyU, hyW⟩ := nonempty_preirreducible_inter U.isOpen W.isOpen ⟨x, hxU⟩ ⟨w, hw⟩
  obtain ⟨h, hhW, hy⟩ := hU.exists_basicOpen_le ⟨y, hyW⟩ hyU
  have h0 : h ≠ 0 := by
    rintro rfl
    rw [Scheme.basicOpen_zero] at hy
    exact hy
  letI := (constHom s U).toAlgebra
  haveI : Algebra.FiniteType k Γ(X, U) := finiteType_constHom s hU
  obtain ⟨p, hp, hpm, hhp, hd⟩ := exists_prime k _ (hU.primeIdealOf_isMaximal_of_isClosed
    ⟨x, hxU⟩ hx) h h0
  let P : Spec Γ(X, U) := ⟨p, hp⟩
  have hmem (b : Γ(X, U)) : hU.fromSpec P ∈ X.basicOpen b ↔ b ∉ p := by
    change P ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen b ↔ _
    rw [hU.fromSpec_preimage_basicOpen]
    rfl
  refine ⟨hU.fromSpec P, hhW ((hmem h).mpr hhp), ?_, ?_⟩
  · have h1 : P ⤳ hU.primeIdealOf ⟨x, hxU⟩ := (PrimeSpectrum.le_iff_specializes _ _).mp hpm
    have h2 := h1.map hU.fromSpec.continuous
    rwa [hU.fromSpec_primeIdealOf] at h2
  · let f := X.fromSpecResidueField (hU.fromSpec P)
    have e : ⊤ ≤ f ⁻¹ᵁ U := fun z _ => by
      change f z ∈ U
      rw [Scheme.fromSpecResidueField_apply]
      exact hU.range_fromSpec.le ⟨P, rfl⟩
    haveI : Nonempty (⊤ : (Spec (X.residueField (hU.fromSpec P))).Opens) :=
      ⟨⟨Nonempty.some inferInstance, trivial⟩⟩
    letI := (isField_sections (⊤ : (Spec (X.residueField (hU.fromSpec P))).Opens)).toField
    letI := (constHom (f ≫ s) ⊤).toAlgebra
    letI := (f.appLE U ⊤ e).hom.toAlgebra
    haveI : IsScalarTower k Γ(X, U) Γ(Spec (X.residueField (hU.fromSpec P)), ⊤) :=
      .of_algebraMap_eq' (appLE_comp_constHom s f U ⊤ e).symm
    refine (finite_integralClosure k (surjectiveOnStalks_appLE f hU ⊤ e)).2 ?_
    have hk : RingHom.ker (f.appLE U ⊤ e).hom = p := by
      ext b
      rw [RingHom.mem_ker, ← basicOpen_eq_bot_iff, Scheme.basicOpen_appLE, top_inf_eq,
        ← not_iff_not, ← hmem b, ← Ne, TopologicalSpace.Opens.ne_bot_iff_nonempty]
      constructor
      · rintro ⟨z, hz⟩
        have hz' : f z ∈ X.basicOpen b := hz
        rwa [Scheme.fromSpecResidueField_apply] at hz'
      · intro hz
        refine ⟨Nonempty.some inferInstance, ?_⟩
        change f _ ∈ X.basicOpen b
        rwa [Scheme.fromSpecResidueField_apply]
    rw [RingHom.algebraMap_toAlgebra, hk]
    exact hd
end GlobalTheory.NormCurve
