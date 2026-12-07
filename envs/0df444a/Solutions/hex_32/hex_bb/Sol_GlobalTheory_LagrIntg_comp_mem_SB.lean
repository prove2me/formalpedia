-- Prove2me | solution 1 for GlobalTheory.LagrIntg.comp_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:25:54.948331+00:00
-- url     : https://prove2.me/submissions/0430dc1a-a22e-4aa4-8b24-2d773235e5a2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_bd.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatIntegrable
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_0f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLatticeSumIntegrable
import Theorems.hex_2e.hex_7e.Thm_GlobalTheory_LagrIntg_continuous_linC
import Theorems.hex_65.hex_c2.Thm_GlobalTheory_LagrIntg_continuous_linD
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
open GlobalTheory GlobalTheory.LagrIntg
variable (F : Type) [Field F] [NumberField F]
variable {F}
namespace GlobalTheory.LagrIntg
theorem _root_.solution {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {κ : Type} [Fintype κ] {r : ℕ}
    (c d : Fin r → κ → R) (hdc : ∀ y, linD d (linC c y) = y)
    {g : (κ → R) → ℂ} (hg : g ∈ SB (κ → R)) : (g ∘ linC c) ∈ SB (Fin r → R) := by
  have hg' : IsLocallyConstant g ∧ HasCompactSupport g := hg
  show IsLocallyConstant (g ∘ linC c) ∧ HasCompactSupport (g ∘ linC c)
  refine ⟨hg'.1.comp_continuous (continuous_linC c), ?_⟩
  have h1 : tsupport (g ∘ linC c) ⊆ linC c ⁻¹' tsupport g :=
    closure_minimal (fun y hy => subset_tsupport g hy) ((isClosed_tsupport g).preimage (continuous_linC c))
  have hsub : tsupport (g ∘ linC c) ⊆ linD d '' tsupport g := fun y hy => ⟨linC c y, h1 hy, hdc y⟩
  exact (hg'.2.image (continuous_linD d)).of_isClosed_subset (isClosed_tsupport _) hsub
end GlobalTheory.LagrIntg
