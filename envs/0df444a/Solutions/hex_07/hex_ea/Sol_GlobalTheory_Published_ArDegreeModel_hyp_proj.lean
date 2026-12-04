-- Prove2me | solution 1 for GlobalTheory.Published.ArDegreeModel.hyp_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:02:24.655025+00:00
-- url     : https://prove2.me/submissions/2e4439ff-4f81-4b5a-8cfc-faa34a23b76b

import Mathlib
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Definitions.hex_52.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernDegreePoint_f11e9be2d82b1ae3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.ArDegreeModel
variable {F : Type} [Field F] (Y : Var F) (σ : F →+* ℂ)
namespace GlobalTheory.Published.ArDegreeModel
theorem _root_.solution (N : ℕ) : GenSmooth (𝟙 (Sp ℤ)) 0 ∧ IsArithVar (PSpace.str ℤ N) N ∧ GenSmooth (PSpace.str ℤ N) N ∧
    IsIso (𝟙 (PSpace ℤ N) ∣_ ⊤) :=
  ⟨genSmooth_of_smooth _ _, ProjSpace.isArithVar_int N, genSmooth_of_smooth _ _, inferInstance⟩
end GlobalTheory.Published.ArDegreeModel
