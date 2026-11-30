-- Prove2me | Definitions.hex_04.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIdempotentCoefficientConjugate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIdempotentCoefficientConjugate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:46:45.426103+00:00
-- url     : https://prove2.me/theorems/0430232e-d259-5b0c-9601-1a0dbb9400fd
-- title:
--   Good Idempotent Coefficient Conjugate
-- statement:
--   Definitions and structural lemmas for Good Idempotent Coefficient Conjugate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodIdempotentCoefficientConjugate.lean

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Definitions.hex_f8.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BadPlacesGoodCoefficients
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypeCharacterConjugateInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters
namespace GlobalTheory.GoodIdemFlip
section Local
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r : ℕ}
def invParam (s : SSParam p K r) : SSParam p K r := ⟨s.1, fun c => (s.2 c)⁻¹⟩
end Local
section Global
variable {R : Ranks} {H : Host R} {K : Type} [Field K]
open Classical in

def flipAt (S : Set (Sq H)) (x : LevelGroup H) : LevelGroup H := fun v => if v ∈ S then (x v)⁻¹ else x v
open Classical in

def flipParam (S : Set (Sq H)) (s : ∀ v : Sq H, SSParam (H.g v.1) K R.r) : ∀ v : Sq H, SSParam (H.g v.1) K R.r :=
  fun v => if v ∈ S then invParam (s v) else s v
end Global
end GlobalTheory.GoodIdemFlip


