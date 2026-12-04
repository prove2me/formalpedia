-- Prove2me | Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightWith
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightWith
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T06:59:43.583214+00:00
-- url     : https://prove2.me/theorems/3b7cd9ef-b0f5-50b7-8158-ec800535fc56
-- title:
--   Rec Height With
-- statement:
--   Definitions and structural lemmas for Rec Height With, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RecHeightWith.lean

import Mathlib
import Definitions.hex_78.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColMatchAll
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassFam
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CoreHt
open NumberField Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mem GlobalTheory.Mem.Col2
def OverTC (D : D7) (a : ℝ) : Prop :=
  ∃ (B : GlobalTheory.Mem.Base) (X : PreX B.toPre) (I : TC B X) (_ : I.Ok) (l : I.Laws) (Z : TC.Later B (I.cols l)),
    ColIn.JetsIn I ∧ Formalism.L2.Col.Sizes (B.primes X) B.wts a ∧ D = I.rec7 l Z
def DelNat (D : D7) : Prop := ∃ n : ℕ, D.s.Del = n
def ThickUp {D : D7} (L : SizeData₂ D) : Prop :=
  ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ τ, (D.eTau τ : D.R.GG) ∈ D.host.thickPlaces → wj D j τ ≤ L.sc.b + L.etaSz + 1
def HtRows {D : D7} (L : SizeData₂ D) : Prop :=
  Nonempty (ParameterChoice' D L) ∧ placeRankTwoOne.Sizes D L 25 ∧ DelNat D ∧ (∀ i, Real.log (D.host.g i) ≤ 9 * L.sc.L + 1) ∧ ThickUp L
def hRec {D : D7} (L : SizeData₂ D) (u : D.what₂.Word) (c : ℝ) : ℝ := DV.SZbP D L c u + ∑ j ∈ SizeData₂.lifts D, DV.kernelPlaceMeanBound D L c u j
def RecHeightWith (c : ℝ) : Prop :=
  ∀ (D : D7) (L : SizeData₂ D) (u : D.what₂.Word), OverTC D L.sc.a → HtRows L → (∀ v, IsUnit ((D.div.Nu u).X v).det) →
    GlobalTheory.Core.HtLe (D.div.Nu u) (GlobalTheory.Core.Rk.Pt D u) (GlobalTheory.Core.Rk.Psi D u) (hRec L u c)
def RecHeight : Prop := ∃ c : ℝ, 0 ≤ c ∧ RecHeightWith c
end GlobalTheory.CoreHt


