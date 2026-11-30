-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirLevi.ker_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:37:59.452519+00:00
-- url     : https://prove2.me/submissions/0882cad4-83a2-4e0f-9f17-01f7990c4b75

import Mathlib
import Definitions.hex_3a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MvecLeviMulUv
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_bf.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuous
import Definitions.hex_29.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedBallIndicatorStatement
import Definitions.hex_f7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantFiniteBallSumStatement
import Definitions.hex_e7.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionBallIndicatorSpanStatement
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_a3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds
import Theorems.hex_88.hex_96.Thm_GlobalTheory_CompanionTheory_MirLevi_restr_periodic
import Theorems.hex_19.hex_a4.Thm_GlobalTheory_CompanionTheory_MirLevi_restr_support
import Theorems.hex_dc.hex_2c.Thm_GlobalTheory_CompanionTheory_MirLevi_exists_bump
import Theorems.hex_94.hex_e6.Thm_GlobalTheory_CompanionTheory_MirLevi_exists_reps
import Theorems.hex_62.hex_33.Thm_GlobalTheory_CompanionTheory_MirLevi_exists_small
import Theorems.hex_91.hex_cd.Thm_GlobalTheory_CompanionTheory_MirLevi_exists_common
import Theorems.hex_05.hex_3a.Thm_GlobalTheory_CompanionTheory_MirLevi_twKer_le_ker
import Theorems.hex_bf.hex_6a.Thm_GlobalTheory_CompanionTheory_MirLevi_ker_abs
import Theorems.hex_d0.hex_4f.Thm_P2M_GlobalTheory_CompanionTheory_MirLevi_mirChar_uv__47c1a91a2ec3
import Theorems.hex_29.hex_35.Thm_GlobalTheory_CompanionTheory_MirLevi_T_mirChar
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cd.hex_7f.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_exists_reps
import Theorems.hex_2b.hex_2b.Thm_GlobalTheory_CompanionTheory_BZMirOnto_exists_bump
import Theorems.hex_09.hex_cf.Thm_GlobalTheory_CompanionTheory_MirLevi_restr_injective
import Theorems.hex_86.hex_7d.Thm_GlobalTheory_CompanionTheory_MirLevi_restr_uv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirLevi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]
open Classical
namespace GlobalTheory.CompanionTheory.MirLevi
theorem _root_.solution (ψ : AddChar k Circle) (hψ : Continuous ψ) (N : ℕ) (ρ : Representation ℂ (LH k (N + 1)) E) (hρ : IsSmooth ρ)
    (T : cIndSpace (LH k (N + 1)) ρ →ₗ[ℂ] E)
    (hT1 : ∀ (a : Fin (N + 1) → k) (f), T (cInd (LH k (N + 1)) ρ (uv (N + 1) a) f) = ((ψ (a (Fin.last N)) : Circle) : ℂ) • T f)
    (hT3 : ∀ s : kˣ, (∀ a : Fin (N + 1) → k, Multiplicative.ofAdd a ∈ polyBall (k := k) (N + 1) s → ψ (a (Fin.last N)) = 1) →
        ∃ c : ℂ, c ≠ 0 ∧ ∀ (b : cIndSpace (LH k (N + 1)) ρ) (e : E),
          (∀ v, restr ρ b v = if Multiplicative.ofAdd v ∈ polyBall (k := k) (N + 1) s then e else 0) → T b = c • e) :
    LinearMap.ker T = twKer (cInd (LH k (N + 1)) ρ) (MirUin k (N + 1)) (mirChar k ψ N) := by
  apply le_antisymm
  · intro f hf
    have hs₁ := (restr_periodic ρ f).choose_spec
    have hs₂ := (exists_small ψ hψ N).choose_spec
    have hS := (restr_support ρ f).choose_spec
    have hs := exists_common (N + 1) (restr_periodic ρ f).choose (exists_small ψ hψ N).choose
    have h1 := hs.choose_spec.1
    have h2 := hs.choose_spec.2
    have hc3 := hT3 hs.choose (fun a ha => hs₂ a (h2 ha))
    have hR := exists_reps (restr ρ f) hs.choose (restr_support ρ f).choose (fun v a ha => hs₁ v a (h1 ha)) hS
    refine ker_abs T (restr ρ) (restr_injective ρ) (fun a => (cInd (LH k (N + 1)) ρ (uv (N + 1) a)))
      (fun a f v => restr_uv ρ a f v) (fun a => ((ψ (a (Fin.last N)) : Circle) : ℂ)) hT1
      (fun v => Multiplicative.ofAdd v ∈ polyBall (k := k) (N + 1) hs.choose) hc3.choose hc3.choose_spec.1
      (fun e => (exists_bump ρ hρ hs.choose e).choose)
      (fun e => (exists_bump ρ hρ hs.choose e).choose_spec)
      (fun e => hc3.choose_spec.2 _ _ (exists_bump ρ hρ hs.choose e).choose_spec)
      _ (fun x g => ?_) f hf hR.choose hR.choose_spec
    refine Submodule.subset_span ⟨⟨_, uv_mem _ (-x)⟩, g, ?_⟩
    exact congrArg (fun c : ℂ => cInd (LH k (N + 1)) ρ (uv (N + 1) (-x)) g - c • g) (mirChar_uv' ψ N (-x)).symm
  · exact twKer_le_ker _ _ _ T (T_mirChar ψ N ρ T hT1)
end GlobalTheory.CompanionTheory.MirLevi
