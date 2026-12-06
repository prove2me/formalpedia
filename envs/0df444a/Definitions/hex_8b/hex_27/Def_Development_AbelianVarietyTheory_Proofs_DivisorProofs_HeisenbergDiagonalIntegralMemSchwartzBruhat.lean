-- Prove2me | Definitions.hex_8b.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDiagonalIntegralMemSchwartzBruhat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDiagonalIntegralMemSchwartzBruhat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T22:46:45.912935+00:00
-- url     : https://prove2.me/theorems/8b273f7f-e1ed-5cfd-99c3-d72604fe3f01
-- title:
--   Heisenberg Diagonal Integral Mem Schwartz Bruhat
-- statement:
--   Definitions and structural lemmas for Heisenberg Diagonal Integral Mem Schwartz Bruhat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergDiagonalIntegralMemSchwartzBruhat.lean

import Mathlib
import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagWZero
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_61.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerIrreducibleFinitePlaceCompletion
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels MeasureTheory GlobalTheory.LatVac GlobalTheory.InertVacLag GlobalTheory.InertLagChar
open scoped TensorProduct Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.DiagWSB
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {κ : Type} [Fintype κ]
def diagG (ψ : AddChar (Fv F v) ℂ) (μ : @Measure (κ → Fv F v) (borel _)) (Φ : (κ ⊕ κ → Fv F v) → ℂ)
    (w : (κ → Fv F v) × (κ → Fv F v)) : ℂ :=
  ∫ x, ψ (x ⬝ᵥ w.2) * Φ (Sum.elim (x + w.1) x) ∂μ
end GlobalTheory.DiagWSB
end


