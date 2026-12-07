-- Prove2me | Definitions.hex_28.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralElementCommutesTranslates
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralElementCommutesTranslates
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:35:41.833245+00:00
-- url     : https://prove2.me/theorems/284d72dd-f0ef-5984-8ff4-cb0b8e7ad301
-- title:
--   Central Element Commutes Translates
-- statement:
--   Definitions and structural lemmas for Central Element Commutes Translates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralElementCommutesTranslates.lean

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_9a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GelfandTransposeEqOfInvariantWords
import Definitions.hex_fa.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuantumDetCentralCoeffsConj
import Theorems.hex_94.hex_68.Thm_GlobalTheory_EisCont_CentreFinite_isSm_mul_right
import Theorems.hex_1c.hex_a6.Thm_GlobalTheory_LeviHC_mem_SmG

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
namespace GlobalTheory.LeviHC.RightTr
section Alg
variable {A : Type} [Ring A]
end Alg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
def rtr (h : IsCMExt F E σ) (a : GAd σ J) : Module.End ℂ (SmG σ J) where
  toFun f := ⟨fun x => f.1 (x * a), mem_SmG.2 (GlobalTheory.EisCont.CentreFinite.isSm_mul_right h (mem_SmG.1 f.2) a)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end GlobalTheory.LeviHC.RightTr
namespace GlobalTheory.LeviHC.RightTr
end GlobalTheory.LeviHC.RightTr


