-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.HL_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:11:15.33298+00:00
-- url     : https://prove2.me/submissions/f9222348-b738-4876-bd56-159f8d416fc1

import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_2b.hex_3e.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeLatticeMulOfWeightSum
import Theorems.hex_39.hex_f8.Thm_Formalism_MainNotions_Pf14_toV_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {n' m : ℕ}
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hM : tableLineDegreeFive.LevelPrimesProviso D) (ι : Qq →+* Kf) (σ : Qq ≃+* Qq)
    {lam mu nu : Fin n' → Fin (m + 1) → ℤ} (hnu : nu = lam + mu)
    (h1 : IsDominant lam) (h2 : IsDominant mu) (L : Submodule W (Fin (m + 1) → Qq)) (c : Kf) (hc : c ≠ 0) (a b : ℤ)
    {x : Vsp Kf lam} {y : Vsp Kf mu} {z : Vsp Kf nu}
    (hz : (z : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) = x * y)
    (hx : x ∈ scale (c ^ a) (HL (O := O) ι σ lam L)) (hy : y ∈ scale (c ^ b) (HL (O := O) ι σ mu L)) :
    z ∈ scale (c ^ (a + b)) (HL (O := O) ι σ nu L) := by
  rw [zpow_add₀ hc]
  exact toV_mul D hM hnu h1 h2 _ _ _ hz hx hy
end Formalism.MainNotions.Pf14
