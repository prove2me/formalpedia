-- Prove2me | Definitions.hex_14.hex_eb.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeLaw
-- name    : Development_WeilBound_ThetaLifts_SmallCones_ConeLaw
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:51:15.786161+00:00
-- url     : https://prove2.me/theorems/14ebdcb1-2ca7-5bcf-9028-05edc77ef5bf
-- title:
--   Cone Law
-- statement:
--   Definitions and structural lemmas for Cone Law, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/ConeLaw.lean

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_4e.hex_36.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeUnf
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
section Core
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
structure LawsT (B : Base F E) (M : Model σ X W) (om : Rep σ X W) (om₀ : Rep σ X₁ W₁) (H : Plane E n n₁) (H' : Plane E d d₁)
    (e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁) (u : (AE F E)ˣ → Ten F E n d) (w : (AE F E)ˣ → ℂ) (ι : (AE F E)ˣ → (AE F E)ˣ) : Prop where
  one : ι 1 = 1
  w1 : w 1 = 1
  uni : ∀ m ∈ unip σ X H, ∀ Ψ ∈ schA F (Fin n × Fin d), e (M.co.rho B.ψ (u 1) (om (m, 1) Ψ)) = e (M.co.rho B.ψ (u 1) Ψ)
  tor : ∀ l g₁ p h₁ p', IsLevi H (ι l) g₁ p → IsLevi H' 1 h₁ p' → ∀ Ψ ∈ schA F (Fin n × Fin d),
    (((absE F E (ι l) : ℝ) ^ (1 - (n : ℝ)) : ℝ) : ℂ) • e (M.co.rho B.ψ (u 1) (om (p, p') Ψ)) =
      w l • om₀ (g₁, h₁) (e (M.co.rho B.ψ (u l) Ψ))
structure Laws (B : Base F E) (M : Model σ X W) (om : Rep σ X W) (om₀ : Rep σ X₁ W₁) (H : Plane E n n₁) (H' : Plane E d d₁)
    (e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁) (u : (AE F E)ˣ → Ten F E n d) (ν χ : Chr F E) (z : ℕ) (ι : (AE F E)ˣ → (AE F E)ˣ) : Prop
    extends LawsT B M om om₀ H H' e u (fun l => (ν l : ℂ) * ((absE F E l : ℝ) : ℂ) ^ z) ι where
  torW : ∀ t h₁ p', IsLevi H' t h₁ p' → ∃ s : (AE F E)ˣ, ∀ l, ∀ Ψ ∈ schA F (Fin n × Fin d),
    e (M.co.rho B.ψ (u l) (om (1, p') Ψ)) = ((χ t : ℂ) * (((absE F E t : ℝ) ^ (((d : ℝ) - n) / 2) : ℝ) : ℂ) *
      ((ν s : ℂ) * ((absE F E s : ℝ) : ℂ) ^ z)) • om₀ (1, h₁) (e (M.co.rho B.ψ (u (l * s)) Ψ))
variable {B : Base F E} {M : Model σ X W} {om : Rep σ X W} {M₀ : Model σ X₁ W₁} {om₀ : Rep σ X₁ W₁} {H : Plane E n n₁}
  {H' : Plane E d d₁} {e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁} {μ : Measure (AE F E)ˣ} {u : (AE F E)ˣ → Ten F E n d} {ν χ : Chr F E} {z : ℕ}
  {ι : (AE F E)ˣ → (AE F E)ˣ} {w : (AE F E)ˣ → ℂ} {χX χW : Chr F E} {r s r' s' r₀ s₀ r₀' s₀' : ℕ}
end Core
end PositivityTheory.ThKCT
end


