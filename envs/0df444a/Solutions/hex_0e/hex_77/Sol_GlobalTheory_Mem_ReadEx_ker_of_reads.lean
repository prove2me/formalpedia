-- Prove2me | solution 1 for GlobalTheory.Mem.ReadEx.ker_of_reads
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:39:09.871153+00:00
-- url     : https://prove2.me/submissions/7e94c557-92a5-4069-aaf8-03ad3b58f8e9

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet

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
theorem _root_.solution {K : Type} [Field K] {σ : K →+* ℂ} {μ : Formalism.L2.DIV.Chr F E K} {ξ : HChar E} (h : Reads σ μ ξ)
    {y : (AfE F E)ˣ} (hy : ξ.1 (toIdl F E y) = 1) : y ∈ μ.ker := by
  have h1 := h.apply (toIdl F E y) y rfl
  rw [hy] at h1
  exact Units.ext (σ.injective (h1.symm.trans (map_one σ).symm))
end GlobalTheory.Mem.ReadEx
