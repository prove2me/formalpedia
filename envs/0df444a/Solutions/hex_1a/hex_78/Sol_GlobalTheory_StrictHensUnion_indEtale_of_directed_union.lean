-- Prove2me | solution 1 for GlobalTheory.StrictHensUnion.indEtale_of_directed_union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:16:12.028993+00:00
-- url     : https://prove2.me/submissions/fd0b508b-2394-4dff-9e40-0cad10ca8b1e

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.StrictHensUnion
open CategoryTheory Limits
namespace GlobalTheory.StrictHensUnion
theorem _root_.solution : ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (ι : Type) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] (D : ι → Subalgebra R S), Monotone D → (∀ s : S, ∃ i, s ∈ D i) → (∀ i, GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap R (D i))) → GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap R S) := by
  intro R S _ _ _ ι _ _ _ D hmono hcov hD
  have hp : RingHom.toMorphismProperty @RingHom.Etale ≤
      MorphismProperty.isFinitelyPresentable.{0} CommRingCat.{0} := by
    intro X Y f hf
    refine CommRingCat.isFinitelyPresentable_hom f ?_
    letI := f.hom.toAlgebra
    haveI : Algebra.Etale X Y := hf
    exact RingHom.finitePresentation_algebraMap.2 inferInstance
  unfold GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale
  rw [← MorphismProperty.ind_ind hp]
  haveI : IsFiltered ι := inferInstance
  let F : ι ⥤ CommRingCat.{0} :=
    { obj := fun i => CommRingCat.of (D i)
      map := fun {i j} h => CommRingCat.ofHom
        (Subalgebra.inclusion (hmono (leOfHom h))).toRingHom
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let t : (Functor.const ι).obj (CommRingCat.of R) ⟶ F :=
    { app := fun i => CommRingCat.ofHom (algebraMap R (D i)), naturality := fun _ _ _ => rfl }
  let s : F ⟶ (Functor.const ι).obj (CommRingCat.of S) :=
    { app := fun i => CommRingCat.ofHom (D i).val.toRingHom, naturality := fun _ _ _ => rfl }
  refine ⟨ι, inferInstance, inferInstance, F, t, s, ?_, fun i => ⟨hD i, rfl⟩⟩
  haveI : ReflectsColimit F (forget CommRingCat.{0}) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  refine isColimitOfReflects (forget CommRingCat.{0}) ?_
  refine Types.FilteredColimit.isColimitOf' _ _ (fun x => ?_) (fun i x y hxy => ?_)
  · obtain ⟨i, hi⟩ := hcov x
    exact ⟨i, ⟨x, hi⟩, rfl⟩
  · have : x = y := Subtype.ext hxy
    exact ⟨i, 𝟙 i, by rw [this]⟩
end GlobalTheory.StrictHensUnion
