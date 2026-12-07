-- Prove2me | solution 1 for GlobalTheory.LeviGramDual.invK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:37:58.123257+00:00
-- url     : https://prove2.me/submissions/9a8baca3-8cc1-48fa-b703-5937de698248

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingGammaStabilizerUnique
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.SplitCoord
open Matrix GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.SplitCoord
open GlobalTheory GlobalTheory.LeviGramDual
variable {R : Type} [CommRing R]
namespace GlobalTheory.LeviGramDual
theorem _root_.solution {m : ℕ} (K : GL (Fin m) R) (i j : Fin m) :
    ∑ y, ((K⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) i y * (K : Matrix (Fin m) (Fin m) R) y j =
      if i = j then 1 else 0 := by
  rw [← mul_apply, Units.inv_mul, one_apply]
end GlobalTheory.LeviGramDual
