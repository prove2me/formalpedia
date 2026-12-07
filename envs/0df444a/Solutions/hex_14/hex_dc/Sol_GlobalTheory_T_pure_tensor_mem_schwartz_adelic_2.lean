-- Prove2me | solution 2 for GlobalTheory.T.pure_tensor_mem_schwartz_adelic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:10:55.97513+00:00
-- url     : https://prove2.me/submissions/6c4fcff7-5e07-4234-9bcc-f48893eb6f4b

import Mathlib
import Definitions.hex_26.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorMemSchwartzAdelic
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_59.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorMemSchwartzAdelicStatement
import Theorems.hex_58.hex_14.Thm_GlobalTheory_PureIndO_pure_mem_schA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
set_option maxHeartbeats 1000000
theorem solution : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (f : SInf F κ)
    (φ : ∀ v : Pl F, (κ → Fv F v) → ℂ), (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = GlobalTheory.FinComm.indO v) →
    pure f φ ∈ schA F κ := by
  first | exact @GlobalTheory.PureIndO.pure_mem_schA | exact GlobalTheory.PureIndO.pure_mem_schA | (intros; apply GlobalTheory.PureIndO.pure_mem_schA <;> assumption)
