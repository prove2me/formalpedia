-- Prove2me | Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:18:10.974266+00:00
-- url     : https://prove2.me/theorems/66088679-de8c-489f-8da8-f6060bacd368
-- title:
--   Dbar Add Vector Scalar
-- statement:
--   Definitions and structural lemmas for Dbar Add Vector Scalar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
namespace GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
def nabHol (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (s : Pt E g → Ext (n + n + g))
    (Q : Pt E g) (v : E) : Ext (n + n + g) :=
  pointDifference h s Q (hor τ Q v)
def nabAnti (τ : E → Matrix (Fin g) (Fin g) ℂ) (s : Pt E g → Ext (n + n + g))
    (Q : Pt E g) (v : E) : Ext (n + n + g) :=
  d01 s Q (hor τ Q v) + connForm τ Q.1 v (s Q)
def nabPiece (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (s : Pt E g → Ext (n + n + g))
    (Q : Pt E g) (i : Fin n) (v : E) : Ext (n + n + g) :=
  wedge (dt g i) (nabHol τ h s Q v) + wedge (dtb g i) (nabAnti τ s Q v)
section Lin
variable {m : ℕ}
end Lin
section Lin2
variable (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ)
variable (s : Pt E g → Ext (n + n + g)) (Q : Pt E g)
end Lin2
section Add
variable {s t : Pt E g → Ext (n + n + g)} {P : Pt E g}
end Add
end GlobalTheory.TorsionForm.Pullback


