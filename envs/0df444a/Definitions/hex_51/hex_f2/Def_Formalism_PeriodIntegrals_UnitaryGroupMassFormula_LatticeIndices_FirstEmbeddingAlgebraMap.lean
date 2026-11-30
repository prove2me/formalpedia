-- Prove2me | Definitions.hex_51.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstEmbeddingAlgebraMap
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstEmbeddingAlgebraMap
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:08:27.380439+00:00
-- url     : https://prove2.me/theorems/51f281c4-694a-51b1-a419-0fd083130dd1
-- title:
--   First Embedding Algebra Map
-- statement:
--   Definitions and structural lemmas for First Embedding Algebra Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/FirstEmbeddingAlgebraMap.lean

import Mathlib
import Definitions.hex_73.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_DenomHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain Formalism.BasicNotions
  Formalism.L2.SG.HidaSetting
open scoped TensorProduct Matrix
section Loc
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
def DenseF : Prop :=
  ∀ c ε : FpX X p, ε ≠ 0 → ∃ b : X.B.I.F, ∃ o ∈ OpX X p, algebraMap X.B.I.F (FpX X p) b - c = ε * o
def EpsLat : Prop :=
  ∃ ε : FpX X p, ε ≠ 0 ∧ ∀ u : Fin X.B.I.n → FpX X p, (∀ i, u i ∈ OpX X p) →
    ε • u ∈ Mlat1 X p θ ∧ ε • u ∈ Mlat2 X p θ
end Loc
end MassDataIdxSteps


