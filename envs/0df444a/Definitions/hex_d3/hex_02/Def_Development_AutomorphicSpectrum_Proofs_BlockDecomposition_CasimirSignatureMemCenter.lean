-- Prove2me | Definitions.hex_d3.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirSignatureMemCenter
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirSignatureMemCenter
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T18:49:40.382318+00:00
-- url     : https://prove2.me/theorems/d302e380-ff13-577d-9c0c-0b8dee99ebfe
-- title:
--   Casimir Signature Mem Center
-- statement:
--   Definitions and structural lemmas for Casimir Signature Mem Center, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasimirSignatureMemCenter.lean

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_ef.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirMemCenterEnveloping
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
namespace GlobalTheory.CompanionTheory.CasFamily
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def sgl (i j : Fin a) : Cinf E →ₗ[ℝ] Lie E a :=
  (Matrix.singleLinearMap ℝ i j : Cinf E →ₗ[ℝ] Matrix (Fin a) (Fin a) (Cinf E))
def eW (w : InfinitePlace E) : Cinf E := atEmb w.embedding 1
def fW (w : InfinitePlace E) : Cinf E := atEmb w.embedding Complex.I
def famZ : InfinitePlace E × Fin a × Fin a × Bool × Bool → Lie E a
  | (w, i, j, false, false) => sgl i j (eW w) + sgl j i (eW w)
  | (w, i, j, false, true) => sgl i j (eW w) - sgl j i (eW w)
  | (w, i, j, true, false) => sgl i j (fW w) - sgl j i (fW w)
  | (w, i, j, true, true) => sgl i j (fW w) + sgl j i (fW w)
end GlobalTheory.CompanionTheory.CasFamily


