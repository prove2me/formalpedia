-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.countableGamma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:17:20.903401+00:00
-- url     : https://prove2.me/submissions/3633af8b-218e-402a-9968-53fbaf17c66b

import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremTwoFamilyOfVolume
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Theorems.hex_68.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_countableE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MeasureTheory
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
section Inst
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
private theorem countable_subgroupOf_of_countable' {G' : Type*} [Group G'] (H K : Subgroup G') (hH : Countable H) :
    Countable (H.subgroupOf K) :=
  Function.Injective.countable (f := fun x : H.subgroupOf K => (⟨((x : K) : G'), x.2⟩ : H))
    (by
      intro a b h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun w : H => (w : G')) h)
private theorem countable_subgroup_map_of_countable {A B : Type*} [Group A] [Group B] (f : A →* B) (H : Subgroup A)
    (hH : Countable H) : Countable (H.map f) := by
  haveI := hH
  exact (f.subgroupMap_surjective H).countable
private theorem countable_GL_fin_of_countable {R : Type*} [CommRing R] [Countable R] (n : ℕ) : Countable (GL (Fin n) R) := by
  haveI : Countable (Fin n → Fin n → R) := inferInstance
  exact Function.Injective.countable (α := GL (Fin n) R) (β := Fin n → Fin n → R)
    (f := fun u => (u : Matrix (Fin n) (Fin n) R)) (fun a b h => Units.ext h)
end Inst
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Mats
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
end Mats
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold
theorem _root_.solution : Countable (HFinIn (AF F) σ J) := by
  haveI := countableE (E := E)
  haveI := countable_GL_fin_of_countable (R := E) M
  unfold HFinIn HFin
  exact countable_subgroupOf_of_countable' _ _ (countable_subgroup_map_of_countable _ _ inferInstance)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold
