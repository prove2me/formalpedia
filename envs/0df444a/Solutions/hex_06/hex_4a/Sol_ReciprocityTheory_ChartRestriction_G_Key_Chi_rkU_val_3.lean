-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.G.Key.Chi.rkU_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:12:36.461634+00:00
-- url     : https://prove2.me/submissions/924ff380-29b6-44b1-9ad6-242f5147b93b

import Definitions.hex_7a.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_GenBase
import Definitions.hex_68.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_GenCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Key ReciprocityTheory.ChartRestriction.G.Key.Chi
variable {g : ℕ}
theorem solution (u v : Fin g → ℤ) (h : v ⬝ᵥ u = 0) :
    ((rkU u v h : (Matrix (Fin g) (Fin g) ℤ)ˣ) : Matrix (Fin g) (Fin g) ℤ) = 1 + vecMulVec u v := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold vecMulVec; first | rfl | simp_all | ring | omega | grind | aesop)
