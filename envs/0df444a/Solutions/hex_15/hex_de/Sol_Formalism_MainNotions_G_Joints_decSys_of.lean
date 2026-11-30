-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.decSys_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:29:38.947217+00:00
-- url     : https://prove2.me/submissions/83b4ab35-797d-42f8-837c-7018f9eb699c

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {r : ℕ} [NeZero r] (LL : Letters ι) (S : Set ι)
variable {e : (Fin r → ℤ) → Module.End K (MvPolynomial (ι × Fin r) K)}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (he : ∀ mu, IsIsoProj (glOps K r LL S) mu (e mu))
    (hs : ∀ G : MvPolynomial (ι × Fin r) K, ∃ T : Finset (Fin r → ℤ),
      G = ∑ mu ∈ T, e mu G ∧ ∀ mu, e mu G ∈ isoSub (glOps K r LL S) mu) :
    DecSys (fun mu => isoSub (glOps K r LL S) mu) e where
  id_on mu x hx := (he mu).1 x hx
  zero_on mu nu hne x hx := (he mu).2 nu hne x hx
  cover x := by obtain ⟨T, h, _⟩ := hs x; exact ⟨T, h⟩
  mem mu x := by obtain ⟨_, _, h⟩ := hs x; exact h mu
end Formalism.MainNotions.G.Joints
