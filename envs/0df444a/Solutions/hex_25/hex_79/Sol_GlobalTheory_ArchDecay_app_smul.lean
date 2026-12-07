-- Prove2me | solution 1 for GlobalTheory.ArchDecay.app_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:13:21.174343+00:00
-- url     : https://prove2.me/submissions/04843ed9-473a-4ab1-914e-00550d7aa774

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_9d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppSmul
import Theorems.hex_ee.hex_30.Thm_GlobalTheory_ArchDecay_dD_smul
import Theorems.hex_9d.hex_a2.Thm_GlobalTheory_ArchDecay_mM_smul
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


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
open GlobalTheory GlobalTheory.ArchDecay
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.ArchDecay
theorem _root_.solution {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (o : Op F κ) (c : ℂ)
    (f : (κ → AF F) → ℂ) : app F o (c • f) = c • app F o f := by
  cases o with
  | inl v => exact dD_smul v c f
  | inr l => exact mM_smul l c f
end GlobalTheory.ArchDecay
