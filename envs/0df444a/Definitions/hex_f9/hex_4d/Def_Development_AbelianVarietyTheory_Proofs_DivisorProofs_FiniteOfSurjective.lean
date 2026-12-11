-- Prove2me | Definitions.hex_f9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfSurjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfSurjective
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-11T05:59:29.715412+00:00
-- url     : https://prove2.me/theorems/f94dbc2f-9faf-5fbb-a50a-47bba5e20654
-- title:
--   Finite Of Surjective
-- statement:
--   Definitions and structural lemmas for Finite Of Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOfSurjective.lean

import Mathlib
import Definitions.hex_65.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSimR
import Definitions.hex_b8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetOfInvolutive
import Definitions.hex_e4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousFiniteAdeleEquivRatIntStatement
import Definitions.hex_09.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousRestrStatement
import Definitions.hex_af.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatFiniteAdelesSplitAwayFromPrimePadicStatement
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_fa.hex_66.Thm_Formalism_L2_G_Cmp_ValRat_all
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.CentTorus
open scoped TensorProduct
namespace GlobalTheory.CentTorus.ClassSplit
section Tmap
variable {A B L : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] [CommRing L] [Algebra ℚ L]
def tmap (π : A →ₐ[ℚ] B) : L ⊗[ℚ] A →ₐ[ℚ] B ⊗[ℚ] L :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeRight (Algebra.TensorProduct.includeLeft.comp π)
    (fun _ _ => Commute.all _ _)
end Tmap
end GlobalTheory.CentTorus.ClassSplit
namespace GlobalTheory.CentTorus.ClassSplit
end GlobalTheory.CentTorus.ClassSplit
namespace GlobalTheory.CentTorus.ClassSplit
end GlobalTheory.CentTorus.ClassSplit
section Final
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.CentTorus
open scoped TensorProduct Classical
end Final


