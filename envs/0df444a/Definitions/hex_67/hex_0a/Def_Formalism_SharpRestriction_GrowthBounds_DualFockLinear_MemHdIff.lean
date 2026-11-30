-- Prove2me | Definitions.hex_67.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_MemHdIff
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_MemHdIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:45:56.450609+00:00
-- url     : https://prove2.me/theorems/670afae7-5070-5e3d-aa52-2704cbc398ad
-- title:
--   Mem Hd Iff
-- statement:
--   Definitions and structural lemmas for Mem Hd Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/MemHdIff.lean

import Definitions.hex_bf.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePosDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model (theta Hd nuL)
open Formalism.L2.G.Model.TS (fockR)
def RE (K : Type) [CommRing K] (k : ℕ) (a b : Fin k) (f : MvPolynomial (Fin k × Fin k) K) : MvPolynomial (Fin k × Fin k) K :=
  ∑ t : Fin k, X (a, t) * pderiv (b, t) f
def TE (K : Type) [CommRing K] (k : ℕ) (vec : Bool) (d : ℕ) (a b : Fin k) (f : MvPolynomial (Fin k) K) : MvPolynomial (Fin k) K :=
  if vec then X a * pderiv b f else (if a = b then (d : K) • f else 0) - X b * pderiv a f
def RestAdj : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ) (a b : Fin k) (P Q : MvPolynomial (Fin k × Fin k) K),
    fockR (RE K k a b P) Q = fockR P (RE K k b a Q)
def RestStab : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (k : ℕ) (ν : Fin k → ℕ) (a b : Fin k), ∀ P ∈ dualWeyl K k k ν, RE K k a b P ∈ dualWeyl K k k ν
def RestTheta : Prop :=
  ∀ (K : Type) [Field K] (m : ℕ) (vec : Bool) (d : ℕ) (a b : Fin (m + 1)), ∀ P ∈ Hd K (m + 1) d,
    RE K (m + 1) a b (theta K m vec P) = theta K m vec (TE K (m + 1) vec d a b P)
def RestWt : Prop :=
  ∀ (K : Type) [Field K] (m : ℕ) (ν : Fin (m + 1) → ℕ), Antitone ν →
    ∃ (J : Type) (b : J → MvPolynomial (Fin (m + 1) × Fin (m + 1)) K) (μ : J → Fin (m + 1) → ℕ),
      Submodule.span K (Set.range b) = dualWeyl K (m + 1) (m + 1) ν ∧
      (∀ i a, RE K (m + 1) a a (b i) = (μ i a : K) • b i) ∧ ∀ i a, μ i a ≤ ν 0
def RestRep : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m : ℕ), 1 ≤ m → ∀ (vec : Bool) (d : ℕ),
    (∀ P ∈ Hd K (m + 1) d, (∀ Q ∈ Hd K (m + 1) d, fockR (theta K m vec P) (theta K m vec Q) = 0) → P = 0)
end Formalism.MainNotions.TestSideCounting


