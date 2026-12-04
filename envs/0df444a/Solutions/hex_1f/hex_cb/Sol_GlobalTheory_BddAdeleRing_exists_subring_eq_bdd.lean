-- Prove2me | solution 1 for GlobalTheory.BddAdeleRing.exists_subring_eq_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:57:31.128083+00:00
-- url     : https://prove2.me/submissions/cc301391-7c8c-4990-9aa3-cdc81106c0e3

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_e7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedAdelesSubring

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.BddAdeleRing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.BddAdeleRing
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (ι : Type) : ∃ R : Subring (ι → AE F E), (R : Set (ι → AE F E)) = Bdd F E ι :=
  ⟨bddSubring F E ι, rfl⟩
end GlobalTheory.BddAdeleRing
