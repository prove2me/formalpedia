-- Prove2me | Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T02:36:12.8745+00:00
-- url     : https://prove2.me/theorems/e10c94fb-aab0-5f35-92ff-e7316cb716f5
-- title:
--   Th Lift Mem Lift Space
-- statement:
--   Definitions and structural lemmas for Th Lift Mem Lift Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThLiftMemLiftSpace.lean

import Mathlib
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst
namespace GlobalTheory.ThK.SplitInv
section Abstract
variable {H : Type} [Group H]
def rt (k : H) (φ : H → ℂ) : H → ℂ := fun g => φ (g * k)
def RStable (G₀ : Subgroup H) (U : Submodule ℂ (H → ℂ)) : Prop := ∀ φ ∈ U, ∀ k ∈ G₀, rt k φ ∈ U
def fixIn (S : Submodule ℂ (H → ℂ)) (K : Subgroup H) : Submodule ℂ (H → ℂ) where
  carrier := {φ | φ ∈ S ∧ ∀ k ∈ K, rt k φ = φ}
  add_mem' := fun {φ ψ} hφ hψ => ⟨S.add_mem hφ.1 hψ.1, fun k hk => by
    show rt k φ + rt k ψ = φ + ψ
    rw [hφ.2 k hk, hψ.2 k hk]⟩
  zero_mem' := ⟨S.zero_mem, fun _ _ => rfl⟩
  smul_mem' := fun c φ hφ => ⟨S.smul_mem c hφ.1, fun k hk => by
    show c • rt k φ = c • φ
    rw [hφ.2 k hk]⟩
def SmAdm (G₀ : Subgroup H) (S : Submodule ℂ (H → ℂ)) (𝒦 : Set (Subgroup H)) : Prop :=
  (∀ K ∈ 𝒦, K ≤ G₀) ∧ (∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ⊓ K' ∈ 𝒦 ∧ ((K ⊓ K').subgroupOf K).FiniteIndex) ∧
    (∀ φ ∈ S, ∃ K ∈ 𝒦, ∀ k ∈ K, rt k φ = φ) ∧ ∀ K ∈ 𝒦, FiniteDimensional ℂ (fixIn S K)
def Unitary (G₀ : Subgroup H) (S : Submodule ℂ (H → ℂ)) : Prop :=
  ∃ b : (H → ℂ) → (H → ℂ) → ℂ,
    (∀ φ ∈ S, ∀ ψ ∈ S, ∀ χ ∈ S, ∀ c : ℂ, b (c • φ + ψ) χ = c * b φ χ + b ψ χ) ∧
    (∀ φ ∈ S, ∀ ψ ∈ S, b φ ψ = starRingEnd ℂ (b ψ φ)) ∧
    (∀ φ ∈ S, φ ≠ 0 → 0 < (b φ φ).re) ∧
    ∀ φ ∈ S, ∀ ψ ∈ S, ∀ k ∈ G₀, b (rt k φ) (rt k ψ) = b φ ψ
def CompRed (G₀ : Subgroup H) (S : Submodule ℂ (H → ℂ)) : Prop :=
  ∀ C : Submodule ℂ (H → ℂ), C ≤ S → RStable G₀ C →
    ∃ C' : Submodule ℂ (H → ℂ), C' ≤ S ∧ RStable G₀ C' ∧ C ⊓ C' = ⊥ ∧ C ⊔ C' = S
def QuotTriv (G₀ : Subgroup H) (S : Submodule ℂ (H → ℂ)) : Prop :=
  ∀ N : Submodule ℂ (H → ℂ), N ≤ S → RStable G₀ N → N ≠ S →
    (∀ N' : Submodule ℂ (H → ℂ), RStable G₀ N' → N ≤ N' → N' ≤ S → N' = N ∨ N' = S) →
    ∀ φ ∈ S, ∀ k ∈ G₀, rt k φ - φ ∈ N
end Abstract
section Lift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
def datAt (om : Rep σ X W) (Φ : (Fin n × Fin d → AF F) → ℂ) (v : Pl F) : Set ((Fin n × Fin d → AF F) → ℂ) :=
  {Ψ | ∃ k ∈ UAt σ X (evFin F v), ∃ h ∈ UAt σ W (evFin F v), ∃ Φ' : (Fin n × Fin d → AF F) → ℂ,
    (Φ' = Φ ∨ (Φ ≠ 0 ∧ ∃ (φ φ' : (Fin n × Fin d → Fv F v) → ℂ) (r : (Fin n × Fin d → AF F) → ℂ),
      Rest (evFin F v) φ r ∧ Φ = tens (evFin F v) φ r ∧ Rest (evFin F v) φ' r ∧ Φ' = tens (evFin F v) φ' r)) ∧
    Ψ = om (k, h) Φ'}
def funAt (f : UA σ W.J → ℂ) (v : Pl F) : Set (UA σ W.J → ℂ) :=
  {f' | ∃ h ∈ UAt σ W (evFin F v), f' = rt h f}
def liftSpace (om : Rep σ X W) (Φ : (Fin n × Fin d → AF F) → ℂ) (μ : Measure (UA σ W.J)) (𝓕 : Set (UA σ W.J))
    (f : UA σ W.J → ℂ) (v : Pl F) : Submodule ℂ (UA σ X.J → ℂ) :=
  Submodule.span ℂ {G | ∃ Ψ ∈ datAt om Φ v, ∃ f' ∈ funAt f v, G = thLift om Ψ μ 𝓕 f'}
end Lift
end GlobalTheory.ThK.SplitInv
end


