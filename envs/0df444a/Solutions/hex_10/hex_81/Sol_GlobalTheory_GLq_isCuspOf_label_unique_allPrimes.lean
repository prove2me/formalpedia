-- Prove2me | solution 1 for GlobalTheory.GLq.isCuspOf_label_unique_allPrimes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:18:52.918384+00:00
-- url     : https://prove2.me/submissions/c2201e8f-7c57-45db-bc62-276a4cf6379f

import Mathlib
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_0f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonListLength
import Definitions.hex_c0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharacterLabelUniqueGLn
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EsymmEqOfPsumEq
import Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CuspidalLabelPolynomialUniqueAllPrimes
import Theorems.hex_5d.hex_c5.Thm_GlobalTheory_GLq_LabelUniqueAll_label_eq
import Theorems.hex_0a.hex_de.Thm_GlobalTheory_GLq_LabelUnique_label_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq
namespace GlobalTheory.GLq
theorem _root_.solution : GlobalTheory.Published.GreenCuspidal → ∀ (g : ℕ) [Fact g.Prime]
    (L : GlobalTheory.GLq.LabelDatum g) (d : ℕ) (P P' : (ZMod g)[X]) (χ : GlobalTheory.GLq.Gn g d → ℂ),
    GlobalTheory.GLq.IsCuspOf L P χ → GlobalTheory.GLq.IsCuspOf L P' χ → P = P' :=
  fun _ _ _ L d P P' χ h h' => LabelUniqueAll.label_eq L d P P' χ h h'
end GlobalTheory.GLq
