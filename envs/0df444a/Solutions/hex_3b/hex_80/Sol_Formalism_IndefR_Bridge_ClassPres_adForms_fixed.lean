-- Prove2me | solution 1 for Formalism.IndefR.Bridge.ClassPres.adForms_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:00:28.381386+00:00
-- url     : https://prove2.me/submissions/3bbd278f-6886-4194-b5e6-bdec1ef992dd

import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Bridge
open Formalism.L2.DIV
open Formalism.IndefR.Bridge.ClassPres
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
  (P : ClassPres ι S σ ρ J χ)
namespace Formalism.IndefR.Bridge.ClassPres
theorem _root_.solution {F : G → W} (hF : F ∈ AdForms ι ρ J χ) (c : S.Cl) (g : S.Gam c) :
    (χ (stabK ι (P.stabI c g)) : ℂ) • ρ (P.stabI c g : Γ) (F (P.y c)) = F (P.y c) := by
  have hm : ∀ (γ : Γ) (h : G) (k : J), F (ι γ * h * k) = (χ k : ℂ) • ρ γ (F h) := hF
  have e : ∀ δ : stab ι J (P.y c), ι (δ : Γ) * P.y c * ((stabK ι δ : J) : G) = P.y c := by
    intro δ
    show ι (δ : Γ) * P.y c * ((P.y c)⁻¹ * ι (δ : Γ) * P.y c)⁻¹ = P.y c
    group
  rw [← hm, e]
end Formalism.IndefR.Bridge.ClassPres
