-- Prove2me | solution 1 for UpperTheory.V.Ws.Bl.hAB_mul_hAB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:44:24.682765+00:00
-- url     : https://prove2.me/submissions/b0997d89-e4b0-4686-b9d4-c490c5e50ab2

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_11.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_BlockMatrixPlaces_BlockDiagonalOrdinaryGSpRep
import Theorems.hex_d1.hex_24.Thm_GlobalTheory_Published_PoitouTate_NineTermExact_sum_eq_zero
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Bl
variable {R : Type} [CommRing R]
namespace UpperTheory.V.Ws.Bl
theorem _root_.solution {Y Z : M4 R} (hY : Y ∈ hAB R) (hZ : Z ∈ hAB R) : Y * Z = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases e : lamW i < lamW b
  · have h : ∀ i b j : Fin 4, lamW i < lamW b → ¬ lamW b < lamW j := by decide
    rw [hZ b j (h i b j e), mul_zero]
  · rw [hY i b e, zero_mul]
end UpperTheory.V.Ws.Bl
