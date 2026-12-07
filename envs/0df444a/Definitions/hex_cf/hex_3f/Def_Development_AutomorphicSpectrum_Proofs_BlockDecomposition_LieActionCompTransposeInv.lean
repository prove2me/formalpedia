-- Prove2me | Definitions.hex_cf.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionCompTransposeInv
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionCompTransposeInv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:50:40.363828+00:00
-- url     : https://prove2.me/theorems/cf3f471e-66f7-5ab6-8bf0-5f4e5086b658
-- title:
--   Lie Action Comp Transpose Inv
-- statement:
--   Definitions and structural lemmas for Lie Action Comp Transpose Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieActionCompTransposeInv.lean

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv
abbrev archT (Y : ArchMatrix ℚ 3) : ArchMatrix ℚ 3 :=
  Matrix.transpose (show Matrix (Fin 3) (Fin 3) (mixedEmbedding.mixedSpace ℚ) from Y)
def eL (i j : Fin 3) : archLie ℚ 3 :=
  ⟨(Matrix.single i j 1 : Matrix (Fin 3) (Fin 3) (mixedEmbedding.mixedSpace ℚ)), Submodule.mem_top⟩
end GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv
end


