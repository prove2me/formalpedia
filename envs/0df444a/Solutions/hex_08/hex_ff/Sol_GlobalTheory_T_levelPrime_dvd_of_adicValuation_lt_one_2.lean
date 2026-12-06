-- Prove2me | solution 2 for GlobalTheory.T.levelPrime_dvd_of_adicValuation_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:24:21.348207+00:00
-- url     : https://prove2.me/submissions/7c14636a-3656-4cd5-82a5-e009dada76bb

import Mathlib
import Definitions.hex_ca.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDvdOfAdicValuationLtOne
import Mathlib
import Definitions.hex_20.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeUnramifiedUniformizer
import Definitions.hex_a4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDvdOfAdicValuationLtOneStatement
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_dd.hex_54.Thm_GlobalTheory_LevelUnif_dvd_of_val_lt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Matrix
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (u : D.what₂.Word) (A : Formalism.L2.Forms.AtTTied u) (v : HeightOneSpectrum (𝓞 D.host.F)) (_ : (((D.mem u).A.T : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal)
    (a : v.adicCompletionIntegers D.host.F) (_ : Valued.v (a : v.adicCompletion D.host.F) < 1),
    ∃ b : v.adicCompletionIntegers D.host.F, a = (((D.mem u).A.T : ℕ) : v.adicCompletionIntegers D.host.F) * b := by
  first | exact @GlobalTheory.LevelUnif.dvd_of_val_lt_one | exact GlobalTheory.LevelUnif.dvd_of_val_lt_one | (intros; apply GlobalTheory.LevelUnif.dvd_of_val_lt_one <;> assumption)
end _root_.GlobalTheory.T
