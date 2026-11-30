-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.li_allDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:29:50.596615+00:00
-- url     : https://prove2.me/submissions/3ad7c57b-9e0f-4671-a275-a95f90698b4b

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_32.hex_a7.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_li_graded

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
theorem _root_.solution (O : Type) [CommRing O] (N n : ℕ) (LL : Letters (Fin N))
    (h : ∀ B : Fin N → ℕ,
      LinearIndependent O (fun x : {x : PPath n N LL B × (ℤ → Finset (Fin n)) // IsSt x.1.mu x.2} =>
        Psi O x.1.1.mu x.1.2) ∧
      Submodule.span O {G | ∃ P : PPath n N LL B, ∃ I : ℤ → Finset (Fin n), IsSt P.mu I ∧ G = Psi O P.mu I} =
        Pol O n B) :
    LinearIndependent O (fun x : li_Idx n N LL => Psi O x.1.1 x.1.2) := by
  classical
  refine li_graded (fun x : li_Idx n N LL => Psi O x.1.1 x.1.2) (fun x => Classical.choose x.2.1)
    (fun B => {m | ∀ i, multideg m i = B i}) ?_ ?_ ?_
  · intro k k' m h1 h2
    funext i
    rw [← h1 i, h2 i]
  · intro x
    obtain ⟨P, hP⟩ := Classical.choose_spec x.2.1
    have h1 : Psi O x.1.1 x.1.2 ∈ Pol O n (Classical.choose x.2.1) := by
      rw [← (h _).2]
      exact Submodule.subset_span ⟨P, x.1.2, by rw [hP]; exact x.2.2, by rw [hP]⟩
    exact h1
  · intro B
    have hex : ∀ x : {x : li_Idx n N LL // Classical.choose x.2.1 = B}, ∃ P : PPath n N LL B, P.mu = x.1.1.1 := by
      rintro ⟨x, rfl⟩
      exact Classical.choose_spec x.2.1
    let φ : {x : li_Idx n N LL // Classical.choose x.2.1 = B} →
        {x : PPath n N LL B × (ℤ → Finset (Fin n)) // IsSt x.1.mu x.2} :=
      fun x => ⟨(Classical.choose (hex x), x.1.1.2), by
        show IsSt (Classical.choose (hex x)).mu x.1.1.2
        rw [Classical.choose_spec (hex x)]; exact x.1.2.2⟩
    have hφ : Function.Injective φ := by
      intro x y hxy
      have h1 : (Classical.choose (hex x)).mu = (Classical.choose (hex y)).mu :=
        congrArg (fun z => z.1.1.mu) hxy
      have h2 : x.1.1.2 = y.1.1.2 := congrArg (fun z => z.1.2) hxy
      rw [Classical.choose_spec (hex x), Classical.choose_spec (hex y)] at h1
      exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
    have h3 := (h B).1.comp φ hφ
    have e : (fun x : {x : li_Idx n N LL // Classical.choose x.2.1 = B} => Psi O x.1.1.1 x.1.1.2) =
        (fun x : {x : PPath n N LL B × (ℤ → Finset (Fin n)) // IsSt x.1.mu x.2} => Psi O x.1.1.mu x.1.2) ∘ φ := by
      funext x
      show Psi O x.1.1.1 x.1.1.2 = Psi O (Classical.choose (hex x)).mu x.1.1.2
      rw [Classical.choose_spec (hex x)]
    rw [e]
    exact h3
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
