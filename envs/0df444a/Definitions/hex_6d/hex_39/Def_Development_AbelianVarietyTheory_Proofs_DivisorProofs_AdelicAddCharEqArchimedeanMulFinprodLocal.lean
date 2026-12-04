-- Prove2me | Definitions.hex_6d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAddCharEqArchimedeanMulFinprodLocal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAddCharEqArchimedeanMulFinprodLocal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T20:18:09.200809+00:00
-- url     : https://prove2.me/theorems/6d39ded0-08bb-505f-a5e2-d065bfeab699
-- title:
--   Adelic Add Char Eq Archimedean Mul Finprod Local
-- statement:
--   Definitions and structural lemmas for Adelic Add Char Eq Archimedean Mul Finprod Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicAddCharEqArchimedeanMulFinprodLocal.lean

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_e1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalAddCharComponentTrivialIntegersEventually
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
namespace GlobalTheory.PsiProd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F]
def intFin (y : ∀ v : HeightOneSpectrum (𝓞 F), ↥(v.adicCompletionIntegers F)) : Af F :=
  RestrictedProduct.structureMap (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) Filter.cofinite
    (fun v => ⟨(y v).1, (y v).2⟩)
end GlobalTheory.PsiProd
namespace GlobalTheory.PsiProd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
end GlobalTheory.PsiProd


