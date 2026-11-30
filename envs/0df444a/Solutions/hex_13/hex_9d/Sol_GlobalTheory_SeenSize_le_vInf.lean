-- Prove2me | solution 1 for GlobalTheory.SeenSize.le_vInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:19:18.537123+00:00
-- url     : https://prove2.me/submissions/010fbcda-c52e-4d86-8378-27016b06f61e

import Mathlib
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_b2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePlaceRelativeNormLeLocalSizePowStatement
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePlaceRelativeNormLeMaxEmbeddingPowStatement
import Definitions.hex_a0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeigh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth
open scoped NNReal TensorProduct
open GlobalTheory GlobalTheory.SeenSize
variable {D : D7}
namespace GlobalTheory.SeenSize
theorem _root_.solution (w : InfinitePlace D.host.F) {n : ℕ} (x : Fin n → AE D) (τ : EmbOver D.host.E w) (j : Fin n) :
    ‖infEmb τ (compInf D.host.F D.host.E w (x j))‖₊ ≤ vInf w x := by
  classical
  unfold vInf
  convert Finset.le_sup (f := fun p : EmbOver D.host.E w × Fin n =>
    ‖infEmb p.1 (compInf D.host.F D.host.E w (x p.2))‖₊) (Finset.mem_univ (τ, j))
end GlobalTheory.SeenSize
