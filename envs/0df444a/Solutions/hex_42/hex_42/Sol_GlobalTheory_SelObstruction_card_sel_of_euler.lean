-- Prove2me | solution 1 for GlobalTheory.SelObstruction.card_sel_of_euler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:18:42.021902+00:00
-- url     : https://prove2.me/submissions/7fa648c5-e5e3-42a7-b206-3f167acdf09c

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLCoeffMapFunctorial
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLSaturatedOfSelmerSetup
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepOnEqOfEqOne
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalEulerChar
import Definitions.hex_82.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptySubquotEquiv
import Definitions.hex_37.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H0TwDualEqZero
import Definitions.hex_03.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelAllLeInf
import Definitions.hex_bd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfComm
import Definitions.hex_52.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDegreeSum
import Definitions.hex_79.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerObstructionLeResidualSelmerSimpleExtension
import Theorems.hex_3b.hex_1e.Thm_GlobalTheory_SelObstruction_card_eq_ker_mul_range
import Theorems.hex_91.hex_26.Thm_GlobalTheory_SelObstruction_card_comap_mul
import Theorems.hex_7a.hex_cd.Thm_ReciprocityTheory_Gal_mem_Sel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelObstruction
open GlobalTheory.SelLeftExact
variable {R Γ M' M M'' : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup M'] [Module R M'] [TopologicalSpace M'] [DiscreteTopology M']
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [AddCommGroup M''] [Module R M''] [TopologicalSpace M''] [DiscreteTopology M'']
  (ρ' : Representation R Γ M') (ρ : Representation R Γ M) (ρ'' : Representation R Γ M'')
  (u : M' →ₗ[R] M) (w : M →ₗ[R] M'')
variable {ρ' ρ ρ'' u w}
variable (hu : ∀ g m, u (ρ' g m) = ρ g (u m)) (hw : ∀ g m, w (ρ g m) = ρ'' g (w m))
  (hinj : Function.Injective u) (hex : Function.Exact u w) (hsurj : Function.Surjective w) (hc : ContAction ρ)
variable {I : Type} {D : I → Type} [∀ i, Group (D i)] [∀ i, TopologicalSpace (D i)]
  (φ : ∀ i, D i →* Γ) (hφ : ∀ i, Continuous (φ i))
namespace GlobalTheory.SelObstruction
theorem _root_.solution [Fintype I] [∀ i, Finite (H1 (ρ.comp (φ i)))] (L : LocCond ρ φ) (m : ℕ)
    (hr : ∀ x : ∀ i, H2 (ρ.comp (φ i)), ∃ y, ∀ i, resH2 ρ (φ i) (hφ i) y = x i)
    (eG : Nat.card (H1 ρ) = Nat.card (H2 ρ) * m)
    (eP : ∏ i, Nat.card (H1 (ρ.comp (φ i))) =
      (∏ i, Nat.card (H0 (ρ.comp (φ i)))) * (∏ i, Nat.card (H2 (ρ.comp (φ i)))) * m ^ 2)
    (hL : ∏ i, Nat.card (L i) = (∏ i, Nat.card (H0 (ρ.comp (φ i)))) * m) :
    Finite (Cok ρ φ hφ L) ∧ Nat.card (Sel ρ φ hφ L) = Nat.card (Sha2 ρ φ hφ) * Nat.card (Cok ρ φ hφ L) := by
  haveI : Finite ((∀ v, H1 (ρ.comp (φ v))) ⧸ Submodule.pi Set.univ L) :=
    Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  refine ⟨Finite.of_surjective _ (Submodule.Quotient.mk_surjective _), ?_⟩
  let r2 : H2 ρ →ₗ[R] ∀ v, H2 (ρ.comp (φ v)) := LinearMap.pi fun v => resH2 ρ (φ v) (hφ v)
  have hr2 : LinearMap.range r2 = ⊤ := LinearMap.range_eq_top.2 fun x => (hr x).imp fun _ h => funext h
  have e2 := card_eq_ker_mul_range r2
  rw [hr2, LinearMap.ker_pi, Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_pi] at e2
  have e1 := card_comap_mul (res1 ρ φ hφ) (Submodule.pi Set.univ L)
  have eS : (Submodule.pi Set.univ L).comap (res1 ρ φ hφ) = Sel ρ φ hφ L := by
    ext x
    rw [mem_Sel]
    exact ⟨fun h v => h v trivial, fun h v _ => h v⟩
  have eL : Nat.card (Submodule.pi Set.univ L) = ∏ v, Nat.card (L v) := by
    rw [← Nat.card_pi]
    exact Nat.card_congr ⟨fun x v => ⟨x.1 v, x.2 v trivial⟩, fun x => ⟨fun v => x v, fun v _ => (x v).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hpos : 0 < Nat.card (∀ v, H1 (ρ.comp (φ v))) := Nat.card_pos
  have e2' : Nat.card (H2 ρ) = Nat.card (Sha2 ρ φ hφ) * ∏ v, Nat.card (H2 (ρ.comp (φ v))) := e2
  rw [eS, eL, hL, eG, e2'] at e1
  refine Nat.eq_of_mul_eq_mul_right hpos (e1.trans ?_)
  rw [Nat.card_pi, eP]
  ring
end GlobalTheory.SelObstruction
