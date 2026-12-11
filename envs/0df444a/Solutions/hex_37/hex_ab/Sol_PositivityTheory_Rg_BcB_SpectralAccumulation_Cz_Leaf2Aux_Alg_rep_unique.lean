-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg.rep_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:27:08.223936+00:00
-- url     : https://prove2.me/submissions/77d49ff4-4a72-4072-ae92-303a47096174

import Definitions.hex_c8.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_GrowPHolds
import Definitions.hex_91.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PrHolds
import Definitions.hex_f5.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_CptRepMemTypePart
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_58.hex_20.Thm_GlobalTheory_CapOrth_cls_sub
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory ComplexConjugate
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CapOrth GlobalTheory.LevelTypeProj GlobalTheory.PRep
  GlobalTheory.CuspRep.LocEx PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PrAdm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
variable {W : Submodule ℂ (Sm E N)} (h : ∀ φ ∈ W, MemL2Quotient (latticeGL E N) (Measure.haar : Measure (GA E N)) φ.1)
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg
theorem _root_.solution (hinj : ∀ x ∈ W, cls h x = 0 → x = 0) {S : Submodule ℂ (Sm E N)} (hS : S ≤ W) {a b : Sm E N}
    (ha : a ∈ S) (hb : b ∈ S) (e : ∀ u ∈ S, inner ℂ (cls h u) (cls h a) = inner ℂ (cls h u) (cls h b)) : a = b := by
  have hm : a - b ∈ S := S.sub_mem ha hb
  have h0 : inner ℂ (cls h (a - b)) (cls h (a - b)) = 0 := by
    rw [cls_sub h (hS ha) (hS hb), inner_sub_right, ← cls_sub h (hS ha) (hS hb), e _ hm, sub_self]
  exact sub_eq_zero.1 (hinj _ (hS hm) (inner_self_eq_zero.1 h0))
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg
