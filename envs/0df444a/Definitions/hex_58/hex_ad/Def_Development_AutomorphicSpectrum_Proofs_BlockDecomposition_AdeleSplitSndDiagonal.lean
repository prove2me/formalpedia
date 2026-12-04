-- Prove2me | Definitions.hex_58.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdeleSplitSndDiagonal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdeleSplitSndDiagonal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:46:58.88462+00:00
-- url     : https://prove2.me/theorems/58ad4e83-ec06-512a-b838-b2ef87b54e45
-- title:
--   Adele Split Snd Diagonal
-- statement:
--   Definitions and structural lemmas for Adele Split Snd Diagonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdeleSplitSndDiagonal.lean

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_0e.hex_70.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_Bridge
import Definitions.hex_e5.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_OfUnfolding
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT bc UJ)
open scoped TensorProduct NNReal ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.ClassFin
section Reduction
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Reduction
section Lattices
open GroundTheory.Automorphic GroundTheory.Heights₂.Heights.FiniteCovolume Module
open scoped Pointwise
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
end Lattices
end GlobalTheory.CompanionTheory.ClassFin


