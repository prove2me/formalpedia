-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_framepf______5177b98392f9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:44:42.14619+00:00
-- url     : https://prove2.me/submissions/ebacea12-dce4-45fb-a5ee-65cf623c0764

import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_23.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfEqv
import Theorems.hex_55.hex_e9.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf___JP_f2a587178aa1
import Theorems.hex_42.hex_a0.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf___LamLA_6a74f21dbb07

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n}
variable {T : LocLat G Qp LL O} (π' Eπ : LetA O n) (h' M : ℕ) (c : ZMod n)
variable {f t t' : LetA O n} (hfΔ : f ∈ W.AΔ) (hf : W.γA W.gamK π' = π' * f)
    (htΔ : t ∈ W.AΔ) (ht : W.γA W.gamK Eπ = Eπ * t)
    (ht'Δ : t' ∈ W.AΔ) (ht' : Eπ = W.γA W.gamK Eπ * t')
include hfΔ hf htΔ ht ht'Δ ht'
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (Ψ : W.EE ⊗[O] LcQ W T π' c →ₗ[W.EE] W.DD T)
    (Φ : W.DD T →ₗ[W.EE] W.EE ⊗[O] LcQ W T π' c) (lam : O)
    (hΨγ : ∀ x ∈ LamLA W T π' Eπ h' c ⊤,
      W.γD T W.gamK (Ψ x) - Ψ (γLA W T π' c x) ∈ JP W T π' Eπ h' M c)
    (hΦ : ∀ y ∈ LamPS W T Eπ h' c, Φ y ∈ LamLA W T π' Eπ h' c ⊤)
    (hJ : ∀ y ∈ JP W T π' Eπ h' M c, Φ y ∈ JLA W T π' Eπ h' M c)
    (hαβ : ∀ y ∈ LamPS W T Eπ h' c, Ψ (Φ y) - lam • y ∈ JP W T π' Eπ h' M c)
    (hβα : ∀ x ∈ LamLA W T π' Eπ h' c ⊤, Φ (Ψ x) - lam • x ∈ JLA W T π' Eπ h' M c)
    (hsat : ∀ x ∈ LamLA W T π' Eπ h' c ⊤, lam • x ∈ JLA W T π' Eπ h' M c → x ∈ JLA W T π' Eπ h' M c)
    (y : W.DD T) (hy : y ∈ LamPS W T Eπ h' c) (hgy : W.γD T W.gamK y ∈ LamPS W T Eπ h' c) :
    Φ (W.γD T W.gamK y) - γLA W T π' c (Φ y) ∈ JLA W T π' Eπ h' M c := by
  have hL := framepf_γ_LamLA π' Eπ h' c ht'Δ ht' (hΦ y hy)
  have h1 := hJ _ (Submodule.sub_mem _ (framepf_γ_JP π' Eπ h' M c hfΔ hf htΔ ht (hαβ y hy))
    (hΨγ _ (hΦ y hy)))
  have h2 := Submodule.sub_mem _ (hβα _ hL) h1
  rw [map_sub (W.γD T W.gamK), sub_sub_sub_cancel_left, map_sub Φ, sub_sub_sub_cancel_left,
    map_smul, LinearMap.map_smul_of_tower, ← smul_sub] at h2
  exact hsat _ (Submodule.sub_mem _ (hΦ _ hgy) hL) h2
end Formalism.MainNotions.N.Ln34
