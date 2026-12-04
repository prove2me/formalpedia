-- Prove2me | Definitions.hex_ff.hex_bc.Def_CompanionTheory_AutomorphicTheory_RankOneTori_MatGroupOf
-- name    : CompanionTheory_AutomorphicTheory_RankOneTori_MatGroupOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T18:11:53.790017+00:00
-- url     : https://prove2.me/theorems/ffbcb468-a29f-5492-bee4-429e4902129f
-- title:
--   Mat Group Of
-- statement:
--   Definitions and structural lemmas for Mat Group Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/MatGroupOf.lean

import Definitions.hex_5b.hex_7d.Def_CompanionTheory_AutomorphicTheory_RankOneTori_RpowNegLe
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_b5.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_RStabInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Pv.AmpDDPf Formalism.MainNotions.S.Pv.AmpDDPf.CC Formalism.FourierDecayAlt
open scoped ENNReal
noncomputable section
namespace Formalism.MainStatements.RankOne
variable {k r : ℕ}
def Cell (L : LocBessel k r) (a : ℝ) (γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (μR : Measure (Mt k r)) (ν : Measure (PairSp k r)) : Prop :=
  γ ∈ UH (Hpk k r) ∧ IsRelStab L γ ∧ IsHaarOn (RStab k r γ) μR ∧ IsOrbQuot L γ μR ν ∧
    MeasurePreserving (P.B7.invM (k := k) (r := r)) μR μR ∧
    ∃ b : ℝ, 0 ≤ b ∧ ThreeDimData.AG k r + 1 < a - b ∧ Integrable (Pv.AmpDD.pairMaj γ b) ν
def lr (a b : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (x : Mt k r) : Mt k r := fun i j => (a * Matrix.of x * b) i j
def oneM (k r : ℕ) : Mt k r := fun i j => (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) i j
end Formalism.MainStatements.RankOne


