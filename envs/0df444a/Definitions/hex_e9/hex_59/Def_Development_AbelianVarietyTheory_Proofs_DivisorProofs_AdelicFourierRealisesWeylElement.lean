-- Prove2me | Definitions.hex_e9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFourierRealisesWeylElement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFourierRealisesWeylElement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T20:03:06.290833+00:00
-- url     : https://prove2.me/theorems/e959b899-b11d-59d2-919c-e7860cdf95a8
-- title:
--   Adelic Fourier Realises Weyl Element
-- statement:
--   Definitions and structural lemmas for Adelic Fourier Realises Weyl Element, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicFourierRealisesWeylElement.lean

import Mathlib
import Definitions.hex_8c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DblActId
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzWeylFourier
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzLeviInverseTranspose
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.TowU
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix
noncomputable section
namespace GlobalTheory.TowU.FourWeyl
open GlobalTheory.AdelicSvN.Weyl GlobalTheory.AdelicSvNLevi
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
def sgnV {R : Type} [Ring R] (ε : κ → ℤˣ) (y : κ → R) : κ → R := fun i => ((ε i : ℤ) : R) * y i
variable (F) in

def compS (ε : κ → ℤˣ) : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ → AF F) → ℂ) := LinearMap.funLeft ℂ ℂ (sgnV ε)
variable [DecidableEq κ]
end GlobalTheory.TowU.FourWeyl
namespace GlobalTheory.TowU.FourWeyl
open GlobalTheory.AdelicSvN.Weyl
end GlobalTheory.TowU.FourWeyl
end


