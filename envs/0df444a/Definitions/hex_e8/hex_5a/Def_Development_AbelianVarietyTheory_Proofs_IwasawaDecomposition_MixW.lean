-- Prove2me | Definitions.hex_e8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MixW
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MixW
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T13:47:01.758081+00:00
-- url     : https://prove2.me/theorems/e85a506c-87b3-5649-991f-fbf94ea803ed
-- title:
--   Mix W
-- statement:
--   Definitions and structural lemmas for Mix W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MixW.lean

import Mathlib
import Definitions.hex_57.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRigFr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.RayEv GlobalTheory.RayHoriz
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RayRosEx
section Weights
variable {S : Type} [CommRing S] {ρ : Type}
def mixW (M : Fin 2 → Fin 3 → S) (W : Fin 2 → ρ → S) : Fin 3 → ρ → S := fun i r => ∑ k, M k i * W k r
def rat3 {U : Type} [CommGroup U] (E : (Fin 3 → ρ → S) → U) (α β : ρ → S) (M : Fin 2 → Fin 3 → S) : U :=
  E (mixW M ![α, fun _ => 1]) * (E (mixW M ![α, fun _ => 0]))⁻¹ * (E (mixW M ![fun _ => 0, fun _ => 1]))⁻¹ *
    (E (mixW M ![fun _ => 1, β]))⁻¹ * E (mixW M ![fun _ => 1, fun _ => 0]) * E (mixW M ![fun _ => 0, β])
def th3 {U : Type} [CommGroup U] (E : (Fin 3 → ρ → S) → U) (s : Fin 3 → ρ → S) : U :=
  ∏ I : Finset (Fin 3), E (fun i r => if i ∈ I then s i r else 0) ^ ((-1 : ℤ) ^ (3 - I.card))
def subL (M : Fin 2 → Fin 3 → S) (m : ℕ) : Jet S (Fin 2 × ρ) m →ₐ[S] Jet S (Fin 3 × ρ) m :=
  jetMap (fun p => ∑ i, MvPolynomial.C (M p.1 i) * MvPolynomial.X (i, p.2)) fun p =>
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (X_mem_orig (i, p.2))
def sc3 (s : Fin 3 → ρ → S) (m : ℕ) : Jet S (Fin 3 × ρ) m →ₐ[S] Jet S (Fin 3 × ρ) m :=
  jetScale fun p => s p.1 p.2
end Weights
end GlobalTheory.RayRosEx


