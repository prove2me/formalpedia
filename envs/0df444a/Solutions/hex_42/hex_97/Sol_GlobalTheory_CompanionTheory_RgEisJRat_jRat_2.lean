-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RgEisJRat.jRat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:27:08.890612+00:00
-- url     : https://prove2.me/submissions/39217ee9-9054-411e-b40a-3e7329bccd65

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapScalarVal
import Theorems.hex_bf.hex_72.Thm_GlobalTheory_CompanionTheory_RgEisJRat_sub_rat
import Theorems.hex_a7.hex_b7.Thm_GlobalTheory_CompanionTheory_RgEisJRat_sup_rat
import Theorems.hex_95.hex_2a.Thm_GlobalTheory_CompanionTheory_RgEisJRat_second
import Theorems.hex_4a.hex_2e.Thm_GlobalTheory_ThK_Dbl_IsEmb_rat
import Theorems.hex_2a.hex_02.Thm_GlobalTheory_ThK_Dbl_Law_rat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisJRat
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.RgEisJRat
theorem _root_.solution : JRat := by
  intro F E R _ _ _ _ _ _ _ _ _ _ A ε ν r δ α ω ι _ _ i j hA hB hi hj
  refine ⟨?_, fun g hg => second A ν i hi g hg⟩
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact sub_rat A ν hB.rat δ j hj x hx
  · intro hg
    obtain ⟨x, hx, rfl⟩ := sup_rat A ν r δ α ω hA.iinj hB i hi j hj g hg
    exact ⟨x, hx, rfl⟩
end GlobalTheory.CompanionTheory.RgEisJRat
