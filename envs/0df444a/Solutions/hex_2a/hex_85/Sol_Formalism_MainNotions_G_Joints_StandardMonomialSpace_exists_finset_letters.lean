-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.exists_finset_letters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:35:42.619684+00:00
-- url     : https://prove2.me/submissions/e6b6b1ff-a191-4874-abd7-a842fd35e3a2

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution {R : Type} [CommRing R] {ι : Type} {n : ℕ} (F G : MvPolynomial (ι × Fin n) R) :
    ∃ (t : Finset ι) (F' G' : MvPolynomial ({x // x ∈ t} × Fin n) R),
      F = rename (fun v : {x // x ∈ t} × Fin n => ((v.1 : ι), v.2)) F' ∧
      G = rename (fun v : {x // x ∈ t} × Fin n => ((v.1 : ι), v.2)) G' := by
  classical
  obtain ⟨s, F₁, G₁, hF, hG⟩ := exists_finset_rename₂ F G
  let t : Finset ι := s.image Prod.fst
  let e : {x // x ∈ s} → {x // x ∈ t} × Fin n := fun v => (⟨v.1.1, Finset.mem_image_of_mem _ v.2⟩, v.1.2)
  refine ⟨t, rename e F₁, rename e G₁, ?_, ?_⟩
  · rw [rename_rename, hF]; rfl
  · rw [rename_rename, hG]; rfl
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
