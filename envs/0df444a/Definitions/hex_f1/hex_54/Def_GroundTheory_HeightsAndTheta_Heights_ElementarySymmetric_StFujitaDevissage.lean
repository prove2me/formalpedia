-- Prove2me | Definitions.hex_f1.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StFujitaDevissage
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StFujitaDevissage
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:01:41.493415+00:00
-- url     : https://prove2.me/theorems/f154abe0-ff9f-5dff-8b91-8a83b01c7c7e
-- title:
--   St Fujita Devissage
-- statement:
--   Definitions and structural lemmas for St Fujita Devissage, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StFujitaDevissage.lean

import Mathlib
import Definitions.hex_ea.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
def FujitaDevissage.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type)
    [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] (V : Ideal (MRingOver S ι)) (𝒩 : Set (K → ℤ)),
    IsNoetherianRing S →
    (∀ P : Ideal (MRingOver S ι), IsMultiProjPrime P → V ≤ P → ∀ e : K → ℤ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ N ∈ 𝒩, ∀ i : ℕ, 1 ≤ i →
        Subsingleton (KH.cechHc ι (KH.quotPart S P) (e + ((fun _ => (m : ℤ)) + N)) i)) →
    ∀ (M : Type) [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
      (𝓜 : (K → ℤ) → Submodule S M),
      Module.Finite (MRingOver S ι) M → KH.IsMGraded S ι 𝓜 → V ≤ Module.annihilator (MRingOver S ι) M →
      ∀ e : K → ℤ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ N ∈ 𝒩, ∀ i : ℕ, 1 ≤ i →
        Subsingleton (KH.cechHc ι 𝓜 (e + ((fun _ => (m : ℤ)) + N)) i)
namespace FujitaDevissage
end FujitaDevissage
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


