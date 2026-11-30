-- Prove2me | solution 1 for UpperTheory.Ru.crystallineComparison.Th.vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:13:48.555537+00:00
-- url     : https://prove2.me/submissions/fd8a656c-c17d-42f5-ba82-4f042c352f85

import Definitions.hex_e5.hex_2f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_VanishOfExact
import Definitions.hex_83.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceSnocCastSucc
import Definitions.hex_85.hex_fb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GFaceSnGCastSucc
import Theorems.hex_ea.hex_87.Thm_UpperTheory_Ru_crystallineComparison_Th_exact_dL
import Theorems.hex_0a.hex_34.Thm_UpperTheory_Ru_crystallineComparison_Th_vanish_of_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
open GlobalTheory.CatH (face toLast)
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.Th
variable {C : Type 1} [Category.{0} C]
variable {P : C ⥤ Type}
namespace UpperTheory.Ru.crystallineComparison.Th
theorem _root_.solution (P : C ⥤ Type) (K : Coef C) (hK : Injective K) (j : ℕ) : Subsingleton (TH P K (j + 1)) :=
  vanish_of_exact exact_dL K hK j
end UpperTheory.Ru.crystallineComparison.Th
