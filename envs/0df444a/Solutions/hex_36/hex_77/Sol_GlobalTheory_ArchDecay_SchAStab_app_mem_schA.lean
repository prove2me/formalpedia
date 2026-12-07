-- Prove2me | solution 1 for GlobalTheory.ArchDecay.SchAStab.app_mem_schA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:43.105527+00:00
-- url     : https://prove2.me/submissions/0683001d-dcc5-4ef1-a558-43f4bd82f55e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_4e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanDecayOperatorApplyMemAdelicSchwartz
import Theorems.hex_53.hex_7a.Thm_GlobalTheory_ArchDecay_SchAStab_mem_schA_mM
import Theorems.hex_a8.hex_18.Thm_GlobalTheory_ArchDecay_SchAStab_archimedeanDirectionalDerivative_mem_adelicSchwartz
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory.ArchDecay LineDeriv
open GlobalTheory GlobalTheory.ArchDecay GlobalTheory.ArchDecay.SchAStab
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.ArchDecay.SchAStab
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (o : Op F κ),
    ∀ f ∈ schA F κ, app F o f ∈ schA F κ := by
  intro F _ _ κ _ o f hf
  rcases o with v | l
  · exact (archimedeanDirectionalDerivative_mem_adelicSchwartz F v hf).2
  · exact mem_schA_mM F l hf
end GlobalTheory.ArchDecay.SchAStab
