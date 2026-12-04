-- Prove2me | Definitions.hex_6e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLaws
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLaws
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T16:18:10.875256+00:00
-- url     : https://prove2.me/theorems/6ee509b0-a604-506a-bc68-e5b9ecb92a0f
-- title:
--   Fock Polynomial Space Eq Fock Image Of Arch Laws
-- statement:
--   Definitions and structural lemmas for Fock Polynomial Space Eq Fock Image Of Arch Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockPolynomialSpaceEqFockImageOfArchLaws.lean

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_48.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanAdeleCMPrescribedEmbeddingValueStatement
import Definitions.hex_6a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVariableMultiplicationMemSpanHeisenbergOperaStatement
import Definitions.hex_08.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiTensorMvPolynomialSubmoduleEqTopOfOneMulXStatement
import Definitions.hex_7d.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHeisenbergOperatorISignatureConjApplyOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.RealLift.PolRangePf
section Tensor
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
end Tensor
end GlobalTheory.RealLift.PolRangePf


