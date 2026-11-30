-- Prove2me | solution 1 for Formalism.MainNotions.N.res_T_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:56:29.141664+00:00
-- url     : https://prove2.me/submissions/e99dc29b-8b91-4ae7-9e83-289bafb8e6a0

import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
open scoped Pointwise
namespace Formalism.MainNotions.N
theorem _root_.solution (D : D7) (a : D.nd.Loc) (f : D.nd.T a) (x x' : D.nd.X a) :
    IsLocalRing.residue (D.nd.O a) ((f : D.nd.X a → D.nd.O a) x) =
      IsLocalRing.residue (D.nd.O a) ((f : D.nd.X a → D.nd.O a) x') := by
  have := D.nd.T_local a
  let ev : D.nd.X a → (D.nd.T a →+* IsLocalRing.ResidueField (D.nd.O a)) := fun y =>
    (IsLocalRing.residue (D.nd.O a)).comp
      ((Pi.evalRingHom (fun _ : D.nd.X a => D.nd.O a) y).comp (D.nd.T a).val.toRingHom)
  have hsurj : ∀ y, Function.Surjective (ev y) := by
    intro y c
    obtain ⟨c', rfl⟩ := IsLocalRing.residue_surjective c
    exact ⟨algebraMap (D.nd.O a) (D.nd.T a) c', rfl⟩
  have hker : ∀ y, RingHom.ker (ev y) = IsLocalRing.maximalIdeal (D.nd.T a) := fun y =>
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective (ev y) (hsurj y))
  have h1 : f - algebraMap (D.nd.O a) (D.nd.T a) ((f : D.nd.X a → D.nd.O a) x) ∈ RingHom.ker (ev x) := by
    rw [RingHom.mem_ker, map_sub]
    exact sub_self _
  rw [hker x, ← hker x', RingHom.mem_ker, map_sub, sub_eq_zero] at h1
  exact h1.symm
end Formalism.MainNotions.N
