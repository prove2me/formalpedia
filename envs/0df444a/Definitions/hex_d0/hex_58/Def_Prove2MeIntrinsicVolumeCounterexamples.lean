-- Prove2me | Definitions.hex_d0.hex_58.Def_Prove2MeIntrinsicVolumeCounterexamples
-- name    : Prove2MeIntrinsicVolumeCounterexamples
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:23:41.369186+00:00
-- url     : https://prove2.me/theorems/d05806f5-8dad-54f5-a3aa-454e69e8e33f
-- title:
--   Factorial intrinsic-volume sequences violate the Dospolova–Germanskov–Zaporozhets characterization — definitions
-- statement:
--   In a finite Euclidean space, the parallel body consists of points within distance r of the convex compact. Its volume equals the Steiner polynomial with the standard Euclidean unit-ball constants. Each finite section maps into K by an affine isometry. The Hilbert-space kth intrinsic volume is the supremum of the kth coefficients over all such sections.
-- source:
--   Dospolova, Germanskov and Zaporozhets, On Steiner entire function, Conjecture 3.6, https://arxiv.org/html/2507.11626v1#S3.SS4

import Mathlib

namespace Prove2MeIntrinsicVolumeCounterexamples

open MeasureTheory
open scoped BigOperators ENNReal

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def ballVolume (d : ℕ) : ℝ :=
  (volume (Metric.closedBall (0 : E d) 1)).toReal

def parallelBody {d : ℕ} (K : Set (E d)) (r : ℝ) : Set (E d) :=
  {x | ∃ y ∈ K, ‖x-y‖ ≤ r}

def SteinerCoefficients {d : ℕ} (K : Set (E d)) (a : Fin (d+1) → ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r →
    (volume (parallelBody K r)).toReal =
      ∑ j : Fin (d+1), ballVolume (d-j.val)*a j*r^(d-j.val)

def FiniteSection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) {d : ℕ} (P : Set (E d)) : Prop :=
  P.Nonempty ∧ IsCompact P ∧ Convex ℝ P ∧
    ∃ (a : H) (f : E d →ₗᵢ[ℝ] H), (fun x => a+f x) '' P ⊆ K

noncomputable def intrinsicVolume {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (k : ℕ) : ℝ≥0∞ :=
  sSup {x | ∃ (d : ℕ) (i : Fin (d+1)) (P : Set (E d)) (a : Fin (d+1) → ℝ),
    i.val=k ∧ FiniteSection K P ∧ SteinerCoefficients P a ∧ x=ENNReal.ofReal (a i)}

noncomputable def factorialSequence (c : ℝ) (k : ℕ) : ℝ :=
  c^k/(k.factorial : ℝ)

end Prove2MeIntrinsicVolumeCounterexamples


