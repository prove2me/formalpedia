-- Prove2me | solution 1 for GlobalTheory.LeviGramDual.one_by_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:37:22.104061+00:00
-- url     : https://prove2.me/submissions/69ed534f-e59e-48e9-bd06-ebe9fa2bafb5

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingGammaStabilizerUnique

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
open GlobalTheory GlobalTheory.LeviGramDual
variable {R : Type} [CommRing R]
namespace GlobalTheory.LeviGramDual
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] [Subsingleton ι] (g : GL ι R) (x y z w : ι) :
    (g : Matrix ι ι R) x y * ((g⁻¹ : GL ι R) : Matrix ι ι R) z w = 1 := by
  have h := congrFun (congrFun (Units.mul_inv g) x) x
  rw [mul_apply, Fintype.sum_subsingleton _ x, one_apply_eq] at h
  rwa [Subsingleton.elim y x, Subsingleton.elim z x, Subsingleton.elim w x]
end GlobalTheory.LeviGramDual
