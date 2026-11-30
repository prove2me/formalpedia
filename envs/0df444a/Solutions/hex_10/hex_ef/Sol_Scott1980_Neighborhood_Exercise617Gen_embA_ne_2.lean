-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise617Gen.embA_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:43:37.712015+00:00
-- url     : https://prove2.me/submissions/91677638-4ee4-462b-8856-76413d87f4ee

import Definitions.hex_5a.hex_f0.Def_Scott1980_Neighborhood_Exercise617
import Definitions.hex_63.hex_c6.Def_Scott1980_Neighborhood_Exercise617Gen

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise617Gen
set_option linter.unusedSectionVars false
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
variable {A : Type} [DecidableEq A]
variable {A : Type} [DecidableEq A] [Inhabited A]
namespace Scott1980.Neighborhood.Exercise617Gen
theorem _root_.solution {a a' : A} (h : a ≠ a') {X Y : Set (Strn A)} (hX : X.Nonempty) :
    embA a X ≠ embA a' Y := by
  intro heq
  obtain ⟨w', hw'⟩ := hX
  have hmem : (a :: w') ∈ embA a' Y := heq ▸ (⟨w', rfl, hw'⟩ : (a :: w') ∈ embA a X)
  obtain ⟨w'', he, -⟩ := hmem
  rw [List.cons.injEq] at he; exact h he.1
end Scott1980.Neighborhood.Exercise617Gen
