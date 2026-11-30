-- Prove2me | Definitions.hex_9b.hex_90.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifEx
-- name    : Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifEx
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:26:56.080426+00:00
-- url     : https://prove2.me/theorems/9b902837-f193-55aa-acf4-d0c7adee0b27
-- title:
--   Clif Ex
-- statement:
--   Definitions and structural lemmas for Clif Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/ClifEx.lean

import Mathlib
import Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
import Definitions.hex_7b.hex_87.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SgMulSelf
import Definitions.hex_e9.hex_2f.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SymOfMul
import Definitions.hex_cb.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_CfBasic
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
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
open Formalism.REAL (GlRel IsWeight KHighest Cas)
namespace UpperTheory.RealTr.ClifP
variable {n : ℕ}
abbrev Io (n : ℕ) : Type := {p : Fin n × Fin n // p.1 ≤ p.2}
abbrev Mt (n : ℕ) : Type := Matrix (Finset (Io n)) (Finset (Io n)) ℂ
def rr : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
def pr (a b : Fin n) : Io n := ⟨(min a b, max a b), min_le_max⟩
def cs (a b : Fin n) : ℂ := if a < b then 0 else if b < a then 1 else rr
def cM (α : Io n → Mt n) (a b : Fin n) : Mt n :=
  cs a b • α (pr a b) + cs b a • (α (pr a b))ᴴ
def sg (a d : Fin n) : ℝ := (if a < d then 1 else 0) - (if d < a then 1 else 0)
def eta (A : Finset (Io n)) : Wt n := -rhoV n + ∑ i ∈ A, rt i.1.1 i.1.2
end UpperTheory.RealTr.ClifP


