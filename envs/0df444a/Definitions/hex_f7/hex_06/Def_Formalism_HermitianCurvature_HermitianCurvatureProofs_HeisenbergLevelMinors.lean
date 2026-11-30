-- Prove2me | Definitions.hex_f7.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLevelMinors
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLevelMinors
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-25T02:34:36.397212+00:00
-- url     : https://prove2.me/theorems/f706015c-026f-52df-8f74-bb50df926357
-- title:
--   Heisenberg Level Minors
-- statement:
--   Definitions and structural lemmas for Heisenberg Level Minors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeisenbergLevelMinors.lean

import Definitions.hex_90.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JDomBoundOfNnMaj
import Definitions.hex_28.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfJqSmoothOfNnMaj
import Definitions.hex_20.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LastLevelSliceOfScalar
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_49.hex_ae.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormBallVolumes
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace Formalism.FourierDecayAlt.P.HeisenbergLevelMinors
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def NNMinor : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (K : Set (Mat k r)), IsCompact K →
    (∀ g ∈ K, g ∈ GV k r ∧ ∀ l : Fin (r + 2), l.val ≤ r → Dmin k r z z' g l ≠ 0) →
    ∃ C : ℝ, ∀ g ∈ K, ∀ n ∈ Formalism.QuantumDeterminants.Nset k r, ∀ n' ∈ Formalism.QuantumDeterminants.Nset k r,
      gN n ≤ C * gN (n⁻¹ * g * n') ^ (3 * r) ∧ gN n' ≤ C * gN (n⁻¹ * g * n') ^ (3 * r)
def NNVol : Prop :=
  ∀ (k r : ℕ) (μ : Measure (Mt k r)), IsHaarOn (Formalism.QuantumDeterminants.Nset k r) μ →
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
      μ {x | gN (Matrix.of x : Mat k r) ≤ R} ≤ ENNReal.ofReal (C * R ^ (((2 * r + k + 1 : ℕ) : ℝ) ^ 2))
variable {k r : ℕ}
section vol
open Formalism.FourierDecayAlt.P.B2x6
variable {k r' : ℕ}
end vol
def heisM (k r' : ℕ) (x : Formalism.FourierDecayAlt.B2.HPar k r') : Mt k (1 + r') := Formalism.FourierDecayAlt.B2.heis0 k r' x
def NNMinorL : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (K : Set (Mat k r)), IsCompact K →
    (∀ g ∈ K, g ∈ GV k r ∧ ∀ l : Fin (r + 2), l.val ≤ r → Dmin k r z z' g l ≠ 0) →
    ∃ C : ℝ, ∀ g ∈ K, ∀ n ∈ Formalism.QuantumDeterminants.Nset k r, ∀ n' ∈ Formalism.QuantumDeterminants.Nset k r,
      gN n ≤ C * gN (n⁻¹ * g * n') ^ (3 * r)
end Formalism.FourierDecayAlt.P.HeisenbergLevelMinors


