-- Prove2me | Definitions.hex_d8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionalArchimedeanFactor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionalArchimedeanFactor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:10:40.498224+00:00
-- url     : https://prove2.me/theorems/d8f81771-2988-578e-922d-097fb1b96779
-- title:
--   Schwartz Functional Archimedean Factor
-- statement:
--   Definitions and structural lemmas for Schwartz Functional Archimedean Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFunctionalArchimedeanFactor.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartz
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledLatticeTranslationInvariantStatement
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledLatticeFourierInvariantStatement
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleApproxScaledStatement
import Definitions.hex_ba.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledIndicatorCosetSumStatement
import Definitions.hex_11.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumIndicatorNonzeroStatement
import Definitions.hex_c9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledCosetIndicatorSchwartzStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct Classical
noncomputable section
namespace GlobalTheory.ThetaFunctionalUnique
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable (F κ) in

abbrev boxInd (a : F) : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ :=
  (GlobalTheory.EvAdm.scaledInt F κ a : Set (κ → FiniteAdeleRing (𝓞 F) F)).indicator (fun _ => (1 : ℂ))
variable (F κ) in

abbrev cosInd (a : F) (r : κ → FiniteAdeleRing (𝓞 F) F) : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ :=
  {y | y - r ∈ GlobalTheory.EvAdm.scaledInt F κ a}.indicator (fun _ => (1 : ℂ))
end GlobalTheory.ThetaFunctionalUnique
namespace GlobalTheory.ThetaFunctionalUnique
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
end GlobalTheory.ThetaFunctionalUnique
namespace GlobalTheory.ThetaFunctionalUnique
end GlobalTheory.ThetaFunctionalUnique


