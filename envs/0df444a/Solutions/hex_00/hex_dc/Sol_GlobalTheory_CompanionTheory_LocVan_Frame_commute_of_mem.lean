-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocVan.Frame.commute_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:58:26.572426+00:00
-- url     : https://prove2.me/submissions/c6743cd5-05c8-4cc2-a092-6c19e323e9c4

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_64.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBasisDiagonalTwistedCentralizer
import Theorems.hex_b2.hex_64.Thm_GlobalTheory_CompanionTheory_LocVan_Frame_thC_sq
import Theorems.hex_5c.hex_b2.Thm_GlobalTheory_CompanionTheory_LocVan_Frame_twNorm_thC
import Theorems.hex_ae.hex_86.Thm_PositivityTheory_Rg_Tf_Loc_twCent_commute_twNorm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.Frame
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LocVan.Frame
theorem _root_.solution (d t : GL (Fin n) ℂ) (ht : t ∈ twCent (thC n) d) :
    t * (d * thC n d) = (d * thC n d) * t := by
  have := twCent_commute_twNorm (thC n) thC_sq d ht
  rwa [twNorm_thC] at this
end GlobalTheory.CompanionTheory.LocVan.Frame
