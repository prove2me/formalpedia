-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.IsConjM.charpoly_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:29:19.503827+00:00
-- url     : https://prove2.me/submissions/ad3e9e76-546d-438b-b1b8-9a06ee697cdb

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {Γ : Type} {K : Type} [CommRing K] {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.MainNotions.N.K.Norm
namespace IsConjM
theorem _root_.solution {M M' : Γ → Matrix n n K} (h : IsConjM M M') (g : Γ) :
    (M' g).charpoly = (M g).charpoly := by
  obtain ⟨P, Q, h1, h2, h3⟩ := h
  let u : (Matrix n n K)ˣ := ⟨P, Q, h1, h2⟩
  have hQ : Q = (u.val)⁻¹ := (Matrix.inv_eq_right_inv h1).symm
  have : M' g = u.val * M g * (u.val)⁻¹ := by
    rw [← hQ]
    show M' g = P * M g * Q
    rw [h3, Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [this, Matrix.charpoly_units_conj]
end IsConjM
end Formalism.MainNotions.N.K.Norm
