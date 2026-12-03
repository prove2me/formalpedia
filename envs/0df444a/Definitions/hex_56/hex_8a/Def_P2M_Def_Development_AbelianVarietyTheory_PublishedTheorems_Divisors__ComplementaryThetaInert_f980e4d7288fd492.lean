-- Prove2me | Definitions.hex_56.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ComplementaryThetaInert_f980e4d7288fd492
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ComplementaryThetaInert_f980e4d7288fd492
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T08:26:29.553428+00:00
-- url     : https://prove2.me/theorems/568a1594-4952-5a77-8c1d-2ef7816bed93
-- title:
--   Complementary Theta Inert
-- statement:
--   Definitions and structural lemmas for Complementary Theta Inert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ComplementaryThetaInert.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct Matrix
namespace GlobalTheory.Published
def ComplementaryThetaInert : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n a a' r : ℕ) (V : Spc F E a) (V' : Spc F E a') (W : Spc F E (a + a')) (M : Model σ V W) (M' : Model σ V' W)
      (ψ : AddChar (AF F) ℂ) (χV χW χV' χW' : Chr F E) (om : Rep σ V W) (om' : Rep σ V' W),
      a + a' = 2 * n → a = a' + 2 * r → 0 < r → 0 < a' → IsStd ψ →
      (∀ i j, σ (V.J j i) = V.J i j) → V.J.det ≠ 0 → (∀ i j, σ (V'.J j i) = V'.J i j) → V'.J.det ≠ 0 →
      (∀ i j, σ (W.J j i) = -W.J i j) → W.J.det ≠ 0 →
      ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χV a →
      ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χV' a' →
      ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χW (a + a') →
      ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χW' (a + a') →
      IsHecke F E χV → IsHecke F E χV' → IsHecke F E χW → IsHecke F E χW' →
      M.IsWeil ψ χV χW om → M'.IsWeil ψ χV' χW' om' →
    ∀ v : Pl F, IsField (Fv F v ⊗[F] E) →
      (∃ Cy : Matrix (Fin (a + a')) (Fin n) (Fv F v ⊗[F] E),
        IsLagr (Algebra.TensorProduct.map (AlgHom.id (Fv F v) (Fv F v)) σ) (JR (Fv F v) W.J) Cy) →
      (∃ P : Matrix (Fin a) (Fin a' ⊕ (Fin r ⊕ Fin r)) (Fv F v ⊗[F] E),
        Pᵀ * JR (F := F) (Fv F v) V.J * P.map (sigR (Fv F v) σ) =
          (Matrix.fromBlocks (JR (Fv F v) V'.J) 0 0 (Matrix.fromBlocks 0 1 1 0) :
            Matrix (Fin a' ⊕ (Fin r ⊕ Fin r)) (Fin a' ⊕ (Fin r ⊕ Fin r)) (Fv F v ⊗[F] E))) →
      (∀ z : (AE F E)ˣ, At (evFin F v) ((z : AE F E) - 1) → χV z = χV' z ∧ χW z = 1 ∧ χW' z = 1) →
      augAt om' v ≠ SB _ ∧
      (∀ N : Submodule ℂ (_ → ℂ), augAt om' v ≤ N → N ≤ SB _ → (∀ h ∈ UAt σ W (evFin F v), ∀ φ ∈ N, ∀ φ₁ ∈ SB _,
        Acts (evFin F v) (om' (1, h)) φ φ₁ → φ₁ ∈ N) → N = augAt om' v ∨ N = SB _) ∧
      ∃ p : ((Fin a × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] (((Fin a' × Fin (a + a') → Fv F v) → ℂ) ⧸ augAt om' v),
        (SB _).map p = (SB _).map (augAt om' v).mkQ ∧ augAt om v ≤ LinearMap.ker p ∧
        ∀ h ∈ UAt σ W (evFin F v), ∀ φ ∈ SB _, ∀ φ' ∈ SB _, ∀ φ₁ ∈ SB _, ∀ φ₁' ∈ SB _,
          Acts (evFin F v) (om (1, h)) φ φ₁ → Acts (evFin F v) (om' (1, h)) φ' φ₁' →
          p φ = (augAt om' v).mkQ φ' → p φ₁ = (augAt om' v).mkQ φ₁'
end GlobalTheory.Published
end


