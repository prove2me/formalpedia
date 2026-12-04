-- Prove2me | Definitions.hex_12.hex_09.Def_CompanionTheory_AutomorphicTheory_RankOneTori_Factor
-- name    : CompanionTheory_AutomorphicTheory_RankOneTori_Factor
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T18:31:41.995313+00:00
-- url     : https://prove2.me/theorems/12092c8d-ea11-5c20-8802-5d6e66d402d9
-- title:
--   Factor
-- statement:
--   Definitions and structural lemmas for Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/RankOneTori/Factor.lean

import Definitions.hex_ff.hex_bc.Def_CompanionTheory_AutomorphicTheory_RankOneTori_MatGroupOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Pv.AmpDDPf Formalism.FourierDecayAlt
open scoped ENNReal InnerProductSpace
noncomputable section
namespace Formalism.MainStatements.RankOne
variable {k r : ℕ}
def lamP (L : LocBessel k r) (l : L.Hs → L.Wp) (P : L.Hs →L[ℂ] L.Wp) : ℂ :=
  ∑ i, ⟪l (ContinuousLinearMap.adjoint P (stdOrthonormalBasis ℂ L.Wp i)), stdOrthonormalBasis ℂ L.Wp i⟫_ℂ
def lamQ (L : LocBessel k r) (l' : L.Hs → L.Wq) (Q : L.Wq →L[ℂ] L.Hs) : ℂ :=
  ∑ j, ⟪stdOrthonormalBasis ℂ L.Wq j, l' (Q (stdOrthonormalBasis ℂ L.Wq j))⟫_ℂ
end Formalism.MainStatements.RankOne


