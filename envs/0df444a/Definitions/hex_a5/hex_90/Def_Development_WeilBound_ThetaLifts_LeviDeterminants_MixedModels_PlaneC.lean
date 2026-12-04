-- Prove2me | Definitions.hex_a5.hex_90.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneC
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneC
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T21:03:28.993682+00:00
-- url     : https://prove2.me/theorems/a5906573-ad73-5aab-a8c7-40c2eb5476d8
-- title:
--   Plane C
-- statement:
--   Definitions and structural lemmas for Plane C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/PlaneC.lean

import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
namespace PositivityTheory.Mix.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n n₁ d : ℕ} {H : Plane E n n₁}
def what₂ {R : Type} (z : Matrix (Fin n₁) (Fin d) R) (a b : Fin d → R) : Matrix (Fin n₁ ⊕ Fin 2) (Fin d) R :=
  Matrix.of fun i => Sum.elim z ![a, b] i
variable {A : Matrix (Fin n₁ ⊕ Fin 2) (Fin n) (AE F E)}
end PositivityTheory.Mix.Adapt


