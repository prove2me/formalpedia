-- Prove2me | solution 1 for GlobalTheory.ThetaFacW.wStable_sSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:55:54.520651+00:00
-- url     : https://prove2.me/submissions/3b41aa3a-3a90-4797-8427-d38379e4dd73

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_8d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxNotMem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFacW
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaFac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.ThetaFacW
theorem _root_.solution (B : Base F E) (om : Rep σ Y W) (D : Submodule ℂ (Fn F n d)) (c : Set (Submodule ℂ (Fn F n d)))
    (hne : c.Nonempty) (hc : IsChain (· ≤ ·) c) (h : ∀ N ∈ c, WStable B om D N) : WStable B om D (sSup c) := by
  have mem := fun Φ => Submodule.mem_sSup_of_directed (z := Φ) hne hc.directedOn
  refine ⟨fun v g hg Φ hΦ => ?_, fun γ hγ Φ hΦ Φ₁ hΦ₁ hd => ?_, fun k hk Φ hΦ => ?_⟩
  · obtain ⟨N, hN, hΦN⟩ := (mem Φ).1 hΦ
    exact (mem _).2 ⟨N, hN, (h N hN).fin v g hg Φ hΦN⟩
  · obtain ⟨N, hN, hΦN⟩ := (mem Φ).1 hΦ
    exact (mem _).2 ⟨N, hN, (h N hN).lie γ hγ Φ hΦN Φ₁ hΦ₁ hd⟩
  · obtain ⟨N, hN, hΦN⟩ := (mem Φ).1 hΦ
    exact (mem _).2 ⟨N, hN, (h N hN).cpt k hk Φ hΦN⟩
end GlobalTheory.ThetaFacW
