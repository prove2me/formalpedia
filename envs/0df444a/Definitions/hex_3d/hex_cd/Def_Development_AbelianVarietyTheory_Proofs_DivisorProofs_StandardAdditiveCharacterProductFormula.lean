-- Prove2me | Definitions.hex_3d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdditiveCharacterProductFormula
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdditiveCharacterProductFormula
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:49:14.343518+00:00
-- url     : https://prove2.me/theorems/3dcd78cb-d74d-54ad-a23f-6a9d2d0ef8d6
-- title:
--   Standard Additive Character Product Formula
-- statement:
--   Definitions and structural lemmas for Standard Additive Character Product Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdditiveCharacterProductFormula.lean

import Mathlib
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeylFour
open scoped GlobalTheory.VacAny
noncomputable section
namespace GlobalTheory.AdeleCharProd
variable {F : Type} [Field F] [NumberField F]
def ofInt (q : ∀ v : HeightOneSpectrum (𝓞 F), HeightOneSpectrum.adicCompletionIntegers F v) : Af F :=
  RestrictedProduct.structureMap _ _ _ q
end GlobalTheory.AdeleCharProd
namespace GlobalTheory.AdeleCharProd
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.AdeleCharProd
namespace GlobalTheory.AdeleCharProd
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.AdeleCharProd
namespace GlobalTheory.AdeleCharProd
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.AdeleCharProd
namespace GlobalTheory.AdeleCharProd
end GlobalTheory.AdeleCharProd
end


