-- Prove2me | solution 1 for GlobalTheory.Vert.Model.Hom.fibreDeg_one_eq_residueDegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:53:28.788535+00:00
-- url     : https://prove2.me/submissions/53a25e9b-e1ad-43a6-9749-539992dd8037

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_3d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreDegreeMultiplicative
import Theorems.hex_f6.hex_54.Thm_GlobalTheory_Vert_Model_Hom_eq_genericPoint_of_relDim_eq_zero
import Theorems.hex_f6.hex_49.Thm_GlobalTheory_Vert_Model_Hom_finrank_fiber_eq_residueDegree
import Theorems.hex_55.hex_7f.Thm_GlobalTheory_Vert_Model_Hom_apply_genericPoint
import Theorems.hex_b2.hex_80.Thm_GlobalTheory_Vert_Model_Hom_fibreDeg_one_eq_finrank
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_21.hex_57.Thm_GlobalTheory_FiniteEndFlat_apply_genericPoint
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.Vert.Model.Hom
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.Vert.Model.Hom
theorem _root_.solution {Z₁ Z : Model O} (f : Hom Z₁ Z) (hf : f.relDim = 0) :
    f.fibreDeg 1 = (f.f.residueDegree (genericPoint Z₁.X) : ℚ) := by
  rw [fibreDeg_one_eq_finrank f hf]
  exact congrArg Nat.cast (finrank_fiber_eq_residueDegree Z₁.X Z.X f.f _ f.apply_genericPoint (eq_genericPoint_of_relDim_eq_zero O Z₁ Z f hf))
end GlobalTheory.Vert.Model.Hom
