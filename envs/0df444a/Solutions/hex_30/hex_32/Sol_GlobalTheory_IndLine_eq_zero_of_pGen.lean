-- Prove2me | solution 1 for GlobalTheory.IndLine.eq_zero_of_pGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:34:14.071428+00:00
-- url     : https://prove2.me/submissions/3ed9eeb4-5f8e-4a9e-8ca3-3510c6537fd9

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaIntegrabilityStatement
import Definitions.hex_02.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLineLeviEigenvalueStatement
import Definitions.hex_b3.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaUnfoldingStatement
import Definitions.hex_2a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaNonvanishingStatement
import Definitions.hex_0b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigBFinite
import Theorems.hex_c3.hex_d6.Thm_GlobalTheory_IndLine_actsD_zero_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_83.hex_44.Thm_GlobalTheory_T_hecke_line_levi_eigenvalue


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IndLine
namespace GlobalTheory.IndLine
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {B : Base F E} {a b : ℕ} {G : Geo σ a (b + 2)} {G₁ : Geo σ a b} {H : Plane E (b + 2) b}
    {H' : Plane E (a + (b + 2)) (a + b)} (hC : CfgB B G G₁ H H') {X : Chars F E} (hX : IsHecke F E X.β)
    {om : Rep σ G.V G.W} {om₁ : Rep σ G₁.V G₁.W} {R : RealMaps F a (b + 2)} {R₁ : RealMaps F a b}
    {φ : R.Pi →ₗ[ℂ] R₁.Pi} (hφ : IsFrobInf B G.M G₁.M om om₁ R.p R₁.p H' X.β ((a : ℝ) / 2) φ)
    {V : Submodule ℂ R.Pi} (hG : PGen B G.M om R.p G₁.W H' V) (h0 : ∀ v ∈ V, φ v = 0) : φ = 0 := by
  have hN := hG (LinearMap.ker φ) (fun v hv => LinearMap.mem_ker.2 (h0 v hv))
    (fun γ hγ hu f hf f₁ h1 _ => LinearMap.mem_ker.2 (hφ.unip γ hγ hu f hf f₁ h1))
    (fun γ hγ ⟨t, γ₁, hγ₁, hL⟩ f hf f₁ h1 hpf => by
      obtain ⟨c, hc⟩ := GlobalTheory.T.hecke_line_levi_eigenvalue F E σ B _ _ G.W G₁.W H' _ _ hC.hH' X.β hX ((a : ℝ) / 2) γ hγ γ₁ t hL
      have e := hφ.lie γ hγ γ₁ hγ₁ t hL f hf f₁ h1 0 (zero_mem _) 0
        (actsD_zero_zero (fun s => om₁ (1, γ₁ (Multiplicative.ofAdd s))))
        (by rw [LinearMap.mem_ker.1 hpf, map_zero]) c hc
      rw [LinearMap.mem_ker.1 hpf, map_zero, smul_zero, add_zero] at e
      exact LinearMap.mem_ker.2 e)
  exact LinearMap.ker_eq_top.1 hN
end GlobalTheory.IndLine
