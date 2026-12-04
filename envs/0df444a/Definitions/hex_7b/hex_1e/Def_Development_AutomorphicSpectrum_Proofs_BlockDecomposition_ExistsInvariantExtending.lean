-- Prove2me | Definitions.hex_7b.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvariantExtending
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvariantExtending
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:22:53.618081+00:00
-- url     : https://prove2.me/theorems/7b1e7749-3274-5c8a-b878-50df6e7ec149
-- title:
--   Exists Invariant Extending
-- statement:
--   Definitions and structural lemmas for Exists Invariant Extending, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsInvariantExtending.lean

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_21.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEuclideanModelStatement
import Definitions.hex_84.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieActionStatement
import Definitions.hex_48.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightTensorDecompositionStatement
import Definitions.hex_ab.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeUnitaryActionStatement
import Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
namespace GlobalTheory.CompanionTheory.RealCountG.ExtMulti
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def lowS (D : Fin n → Fin n → Module.End ℂ H) (S : Submodule ℂ H) (k : ℕ) : Submodule ℂ H :=
  Nat.rec S (fun _ N => N ⊔ ⨆ (a : Fin n) (b : Fin n) (_ : b < a), N.map (D a b)) k
end GlobalTheory.CompanionTheory.RealCountG.ExtMulti


