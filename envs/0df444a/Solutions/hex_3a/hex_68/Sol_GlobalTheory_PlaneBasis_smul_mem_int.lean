-- Prove2me | solution 1 for GlobalTheory.PlaneBasis.smul_mem_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:44:03.588799+00:00
-- url     : https://prove2.me/submissions/63ea2857-e120-43e4-8708-12f413345b1c

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceBasisHyperbolicPlaneComplement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.PlaneBasis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
namespace GlobalTheory.PlaneBasis
theorem _root_.solution {S : Submodule (v.adicCompletionIntegers F) (Fin n → v.adicCompletion F)}
    {a : v.adicCompletion F} (ha : a ∈ v.adicCompletionIntegers F) {u : Fin n → v.adicCompletion F}
    (hu : u ∈ S) : a • u ∈ S := S.smul_mem ⟨a, ha⟩ hu
end GlobalTheory.PlaneBasis
