-- Prove2me | solution 2 for GlobalTheory.Mem.ReadEx.exists_reads
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:44:07.79963+00:00
-- url     : https://prove2.me/submissions/f764624d-9e6c-4b76-99d6-0cf976531d40

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Theorems.hex_3a.hex_8c.Thm_GlobalTheory_Mem_ReadEx_continuous_of_congSet
import Theorems.hex_c2.hex_c7.Thm_GlobalTheory_Mem_ReadEx_finAf_mem_congN
import Theorems.hex_9e.hex_98.Thm_GlobalTheory_Mem_ReadEx_finAf_diag
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open Formalism.L2.DIV (AfE RInt congN congU intU suppAt inertAt wildAt ratId idF GoodPl)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ReadEx
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.ReadEx
theorem _root_.solution {K : Type} [Field K] (σ : K →+* ℂ) (μ : Formalism.L2.DIV.Chr F E K) (h1 : (ratId F E).range ≤ μ.ker)
    (h2 : μ ∈ Formalism.L2.DIV.openChr F E K) : ∃ ξ : HChar E, Reads σ μ ξ := by
  obtain ⟨N, hN, h2⟩ := h2
  refine ⟨⟨(Units.map (σ : K →* ℂ)).comp (μ.comp (finAf F E)), continuous_of_congSet _ N fun a ha => ?_, fun k => ?_⟩,
    fun a => rfl⟩
  · have h : μ (finAf F E a) = 1 := h2 (finAf_mem_congN hN ha)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h, map_one]
  · have h : μ (ratId F E k) = 1 := h1 ⟨k, rfl⟩
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, finAf_diag, h, map_one]
end GlobalTheory.Mem.ReadEx
