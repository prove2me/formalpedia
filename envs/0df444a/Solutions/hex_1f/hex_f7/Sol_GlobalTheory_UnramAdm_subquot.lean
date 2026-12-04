-- Prove2me | solution 1 for GlobalTheory.UnramAdm.subquot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:59:04.288485+00:00
-- url     : https://prove2.me/submissions/046667f0-1f38-465b-90f1-c64c81a60231

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZl
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_8c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientOfFullRepresentation
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f4.hex_25.Thm_GlobalTheory_AdmLoc_SameSS_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct Pointwise
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1 H2)
noncomputable section
open GlobalTheory GlobalTheory.UnramAdm
open GlobalTheory.AdmClasses
variable {O G : Type} [CommRing O] [Group G]
  {Ad : ∀ (M : Type) [AddCommGroup M] [Module O M], Representation O G M → Prop}
namespace GlobalTheory.UnramAdm
theorem _root_.solution (h : ClosedClass Ad) {M M' N : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
    [AddCommGroup N] [Module O N] (π : Representation O G M) (π' : Representation O G M') (f : N →ₗ[O] M')
    (q : N →ₗ[O] M) (hs : ∀ g x, ∃ y, f y = π' g (f x) ∧ q y = π g (q x)) (hk : ∀ x, f x = 0 → q x = 0)
    (hq : Function.Surjective q) (h' : Ad M' π') : Ad M π := by
  let R : Submodule O (M' × M) := LinearMap.range (f.prod q)
  have hR : ∀ g, R ≤ R.comap ((π'.prod π) g) := by
    rintro g _ ⟨x, rfl⟩
    obtain ⟨y, h1, h2⟩ := hs g x
    exact ⟨y, Prod.ext h1 h2⟩
  refine h.quot (π := (π'.prod π).subrepresentation R hR) (LinearMap.snd O _ _ ∘ₗ R.subtype) (fun _ _ => rfl) ?_
    (h.sub (LinearMap.fst O _ _ ∘ₗ R.subtype) (fun _ _ => rfl) ?_ h')
  · intro m
    obtain ⟨x, rfl⟩ := hq m
    exact ⟨⟨_, x, rfl⟩, rfl⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨_, x, rfl⟩ hx
    exact Subtype.ext (Prod.ext hx (hk x hx))
end GlobalTheory.UnramAdm
