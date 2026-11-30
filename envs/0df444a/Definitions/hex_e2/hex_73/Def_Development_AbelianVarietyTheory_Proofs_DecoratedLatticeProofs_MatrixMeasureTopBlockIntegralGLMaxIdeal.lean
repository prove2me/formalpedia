-- Prove2me | Definitions.hex_e2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixMeasureTopBlockIntegralGLMaxIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixMeasureTopBlockIntegralGLMaxIdeal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:21:47.36755+00:00
-- url     : https://prove2.me/theorems/e273b116-1e7f-5c10-a66f-0d69810dee3a
-- title:
--   Matrix Measure Top Block Integral GLMax Ideal
-- statement:
--   Definitions and structural lemmas for Matrix Measure Top Block Integral GLMax Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MatrixMeasureTopBlockIntegralGLMaxIdeal.lean

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_03.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockVolumeProd
import Definitions.hex_88.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixEntrywiseProductMeasureUniformizerPowerBox
import Definitions.hex_b4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepIdentities
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.IndefR.Datum
open scoped NNReal ENNReal
noncomputable section
namespace GlobalTheory.RectBlockVolume
section Gen
variable {k : Type} [MeasurableSpace k] (ν : Measure k) [SigmaFinite ν]
def rectEquiv (A D B C : Type) [Fintype A] [Fintype D] [Fintype B] [Fintype C] :
    Matrix (A ⊕ D) (B ⊕ C) k ≃ᵐ ((Matrix A B k × Matrix A C k) × (Matrix D B k × Matrix D C k)) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : A ⊕ D => (B ⊕ C) → k)).trans
    (MeasurableEquiv.prodCongr (GlobalTheory.BlockVolume.colSplit A B C) (GlobalTheory.BlockVolume.colSplit D B C))
def reidx (r a' b' : ℕ) : Matrix (Fin r ⊕ Fin b') (Fin r ⊕ Fin a') k ≃ᵐ Matrix (Fin (r + b')) (Fin (r + a')) k :=
  (MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.piCongrLeft (fun _ => k) finSumFinEquiv).trans
    (MeasurableEquiv.piCongrLeft (fun _ => Fin (r + a') → k) finSumFinEquiv)
end Gen
section Loc
open ValuativeRel
variable {k : Type} [MeasurableSpace k]
variable [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [BorelSpace k]
end Loc
end GlobalTheory.RectBlockVolume


