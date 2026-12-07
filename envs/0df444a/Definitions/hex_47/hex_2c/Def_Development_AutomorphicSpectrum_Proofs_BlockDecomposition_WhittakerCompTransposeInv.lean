-- Prove2me | Definitions.hex_47.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCompTransposeInv
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCompTransposeInv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:50:09.970161+00:00
-- url     : https://prove2.me/theorems/472c98a8-f963-5ba9-81d8-ba955f81a2e6
-- title:
--   Whittaker Comp Transpose Inv
-- statement:
--   Definitions and structural lemmas for Whittaker Comp Transpose Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCompTransposeInv.lean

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
open scoped NumberField.AdeleRing ENNReal Pointwise
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit
open GroundTheory.Automorphic.FourierWhittaker
abbrev pa : Pos 3 := ⟨(0, 1), by decide⟩
abbrev pb : Pos 3 := ⟨(0, 2), by decide⟩
abbrev pc : Pos 3 := ⟨(1, 2), by decide⟩
def sp : Pos 3 ≃ Fin 2 ⊕ Fin 1 where
  toFun p := if p = pa then Sum.inl 0 else if p = pc then Sum.inl 1 else Sum.inr 0
  invFun := Sum.elim (fun i => if i = 0 then pa else pc) (fun _ => pb)
  left_inv := by decide
  right_inv := by decide
def sw : Pos 3 ≃ Pos 3 where
  toFun p := if p = pa then pc else if p = pc then pa else p
  invFun p := if p = pa then pc else if p = pc then pa else p
  left_inv := by decide
  right_inv := by decide
def fl (X : Pos 3 → 𝔸[ℚ]) : Pos 3 → 𝔸[ℚ] := fun p => if p = pb then X pa * X pc - X pb else X p
def cq : GL (Fin 3) ℚ := w3 * ti dl3
end GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit
end


