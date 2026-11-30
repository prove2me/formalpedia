-- Prove2me | Definitions.hex_6b.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_Imports
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_Imports
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:13:39.493051+00:00
-- url     : https://prove2.me/theorems/6b2858dc-d8f1-5d65-b670-b1a1179e7b69
-- title:
--   Imports
-- statement:
--   Definitions and structural lemmas for Imports, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/Imports.lean

import Mathlib
import Definitions.hex_f1.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StFujitaDevissage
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
def FujitaVanishingPrime.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type)
    [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] (I : IFamily F ι) (P : Ideal (MRingOver F ι)),
    IsFieldIntersection I → IsMultiProjPrime P →
    (∀ W : Ideal (MRingOver F ι), P < W →
      ∀ (M : Type) [AddCommGroup M] [Module (MRingOver F ι) M] [Module F M]
        [IsScalarTower F (MRingOver F ι) M] (𝓜 : (K → ℤ) → Submodule F M),
        Module.Finite (MRingOver F ι) M → KH.IsMGraded F ι 𝓜 → W ≤ Module.annihilator (MRingOver F ι) M →
        ∀ e : K → ℤ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ N : K → ℤ, KH.NefOnF I P N → ∀ i : ℕ, 1 ≤ i →
          Subsingleton (KH.cechHc ι 𝓜 (e + ((fun _ => (m : ℤ)) + N)) i)) →
    (∀ e : K → ℤ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ N : K → ℤ, KH.NefOnF I P N → ∀ i : ℕ, 2 ≤ i →
      Subsingleton (KH.cechHc ι (KH.quotPart F P) (e + ((fun _ => (m : ℤ)) + N)) i)) →
    ∀ e : K → ℤ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ N : K → ℤ, KH.NefOnF I P N →
      Subsingleton (KH.cechHc ι (KH.quotPart F P) (e + ((fun _ => (m : ℤ)) + N)) 1)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


