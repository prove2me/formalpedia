-- Prove2me | Definitions.hex_0d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnlyTrivialPartner
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnlyTrivialPartner
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T22:51:20.772717+00:00
-- url     : https://prove2.me/theorems/0d01b572-b57a-579a-a2f2-9185d7b4a7cc
-- title:
--   Only Trivial Partner
-- statement:
--   Definitions and structural lemmas for Only Trivial Partner, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnlyTrivialPartner.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblOpOfConst
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.SmallTheta
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
def OnlyTrivialPartner : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a')
    (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf → ∀ v : Pl F, X.Good v →
    ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (ρ : UA σ G.V'.J → Module.End ℂ Y),
      ρ 1 = 1 → (∀ k ∈ UAt σ G.V' (evFin F v), ∀ k' ∈ UAt σ G.V' (evFin F v), ρ (k * k') = ρ k * ρ k') →
      (∀ y : Y, ∃ U ∈ 𝓝 (1 : UA σ G.V'.J), ∀ k ∈ U, k ∈ UAt σ G.V' (evFin F v) → ρ k y = y) →
      Nontrivial Y → (∀ N : Submodule ℂ Y, (∀ k ∈ UAt σ G.V' (evFin F v), ∀ y ∈ N, ρ k y ∈ N) → N = ⊥ ∨ N = ⊤) →
      ∀ A : UA σ G.W.J → Module.End ℂ (Rf.Pi v),
      (∀ h ∈ UAt σ G.W (evFin F v), ∀ φ ∈ SB _, ∀ φ₁ ∈ SB _, Acts (evFin F v) (om' (1, h)) φ φ₁ →
        A h (Rf.p' v φ) = Rf.p' v φ₁) →
      ∀ T : ((Fin a' × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] Y ⊗[ℂ] Rf.Pi v,
      (∀ h ∈ UAt σ G.W (evFin F v), ∀ φ ∈ SB _, ∀ φ₁ ∈ SB _, Acts (evFin F v) (om' (1, h)) φ φ₁ →
        T φ₁ = TensorProduct.map LinearMap.id (A h) (T φ)) →
      (∀ k ∈ UAt σ G.V' (evFin F v), ∀ φ ∈ SB _, ∀ φ₁ ∈ SB _, Acts (evFin F v) (om' (k, 1)) φ φ₁ →
        T φ₁ = TensorProduct.map (ρ k) LinearMap.id (T φ)) →
      (∃ φ ∈ SB _, T φ ≠ 0) →
      ∀ k ∈ UAt σ G.V' (evFin F v), ρ k = 1
end GlobalTheory.ThK.SmallTheta
end


