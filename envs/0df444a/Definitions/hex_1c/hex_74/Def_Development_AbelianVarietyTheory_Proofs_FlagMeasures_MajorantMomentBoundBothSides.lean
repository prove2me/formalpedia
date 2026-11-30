-- Prove2me | Definitions.hex_1c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantMomentBoundBothSides
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantMomentBoundBothSides
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:12:03.237454+00:00
-- url     : https://prove2.me/theorems/1c742a81-1551-5985-bb49-c7a1be7f79c9
-- title:
--   Majorant Moment Bound Both Sides
-- statement:
--   Definitions and structural lemmas for Majorant Moment Bound Both Sides, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MajorantMomentBoundBothSides.lean

import Mathlib
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.MomBoth
def swapW {k r : ℕ} (W : LocW k r) : LocW k r where
  Wp := W.Wq
  Wq := W.Wp
  π := W.π'
  π' := W.π
  z := W.z'
  z' := W.z
  μG := W.μG
  μW := W.μW'
  μW' := W.μW
  μN := W.μN
  νS := W.νS'
  νS' := W.νS
def swapS {k r : ℕ} {W : LocW k r} (A : LocS W) : LocS (swapW W) where
  H := A.H
  σ := A.σ
  B := A.B'
  B' := A.B
  v0 := A.v0
  cN := A.cN
  deg := A.deg
end GlobalTheory.Amp.MomBoth


