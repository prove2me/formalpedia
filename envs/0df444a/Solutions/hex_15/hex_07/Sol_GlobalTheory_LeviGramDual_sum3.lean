-- Prove2me | solution 1 for GlobalTheory.LeviGramDual.sum3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:38:47.356364+00:00
-- url     : https://prove2.me/submissions/55e208be-96f1-490b-8ab2-7cdb49c59975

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
open Matrix GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.SplitCoord
open GlobalTheory GlobalTheory.LeviGramDual
variable {R : Type} [CommRing R]
namespace GlobalTheory.LeviGramDual
theorem _root_.solution {M : Type} [AddCommMonoid M] {m : ℕ} (f : Ix m → M) :
    ∑ p, f p = ∑ y : Fin (blk3 m 0), f ⟨0, y⟩ + ∑ y : Fin (blk3 m 1), f ⟨1, y⟩ + ∑ y : Fin (blk3 m 2), f ⟨2, y⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_three]
end GlobalTheory.LeviGramDual
