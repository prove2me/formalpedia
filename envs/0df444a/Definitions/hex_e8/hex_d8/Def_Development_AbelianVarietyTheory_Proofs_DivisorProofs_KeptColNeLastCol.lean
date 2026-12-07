-- Prove2me | Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeptColNeLastCol
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeptColNeLastCol
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:22.782848+00:00
-- url     : https://prove2.me/theorems/e8d83087-175a-5e0c-889f-6232416d7b62
-- title:
--   Kept Col Ne Last Col
-- statement:
--   Definitions and structural lemmas for Kept Col Ne Last Col, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeptColNeLastCol.lean

import Mathlib
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_8f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DropColsInsB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ColFib
open GlobalTheory.StdPairLoc GlobalTheory.ColIns GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
section Set
variable {R : Type} {a b : ℕ}
def setA (X : Matrix (Fin a) (Fin (a + (b + 2))) R) (t : Fin a → R) : Matrix (Fin a) (Fin (a + (b + 2))) R :=
  fun i j => if j = newCol a b then t i else X i j
def setS (X : Matrix (Fin a) (Fin (a + (b + 2))) R) (s : Fin a → R) : Matrix (Fin a) (Fin (a + (b + 2))) R :=
  fun i j => if j = lastCol a b then s i else X i j
end Set
variable {F : Type} [Field F] [NumberField F]
def vecInd (v : Pl F) {p : ℕ} : (Fin p → Fv F v) → ℂ := Set.indicator {t | ∀ i, t i ∈ v.adicCompletionIntegers F} 1
variable {a b : ℕ}
def extE (v : Pl F) (g : Matrix (Fin a) (Fin (a + b)) (Fv F v) → ℂ) (X : Matrix (Fin a) (Fin (a + (b + 2))) (Fv F v)) : ℂ :=
  g (dropCols X) * vecInd v (colA X) * vecInd v (colS X)
def cutS (v : Pl F) (Φ : Matrix (Fin a) (Fin (a + (b + 2))) (Fv F v) → ℂ) (X : Matrix (Fin a) (Fin (a + (b + 2))) (Fv F v)) :
    ℂ :=
  Φ (setS X 0) * vecInd v (colS X)
def fibInt (v : Pl F) (Φ : Matrix (Fin a) (Fin (a + (b + 2))) (Fv F v) → ℂ) (Y : Matrix (Fin a) (Fin (a + b)) (Fv F v)) : ℂ :=
  ∫ t, Φ (insB Y t) ∂(haarVec v a)
end GlobalTheory.ColFib
end


