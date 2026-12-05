-- Prove2me | solution 1 for GlobalTheory.Mem.HostFrames.first_node
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:05:26.504996+00:00
-- url     : https://prove2.me/submissions/a6fdb516-c2e3-4cba-904c-06edd8e546f7

import Mathlib
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_76.hex_17.Def_Formalism_LocalToGlobal_IndefiniteReal_IsFDiagIffDiagonal
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Definitions.hex_1a.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalFrameClauses
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSpacesOfOver
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal
import Theorems.hex_e3.hex_e6.Thm_GlobalTheory_Mem_HostFrames_thin_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace Formalism.HC
open Formalism.FrobeniusOrbits
namespace Frame
variable (φ : Frame)
private theorem portHelper905963546beb : 0 < φ.ord := by
  exact Fin.pos (n := φ.ord) (0 : φ.A)
end Frame
end Formalism.HC
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HostFrames
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem solution (s : Scale) {C : FC} {cD ch : ℝ} {P : PreCh} {q1 : ℕ} {a b : P.R.A → ℤ}
    {c : P.Word → Fin (P.R.k - 2) → Bool} (ok : ChOK s C cD ch P q1 a b c)
    (hs : 100 * (P.R.r : ℝ) ^ 4 + 1 ≤ s.w'' P.R.n) (u : P.Word) (τ : Tau P.R) (hm : 0 < P.R.m) :
    100 * (P.R.r : ℝ) ^ 4 ≤ (((P.hcW u τ).b ⟨0, hm⟩ : ℚ) : ℝ) := by
  obtain ⟨b1, hb, hT, hTh, hTn⟩ := (ok.hc u).2.2.1
  have e0 : (((P.hcW u τ).b ⟨0, hm⟩ : ℚ) : ℝ) = (b1 τ : ℝ) := by
    rw [(hb τ ⟨0, hm⟩).1]; simp
  rw [e0]
  have hn : 1 ≤ P.R.n := Formalism.HC.Frame.portHelper905963546beb _
  obtain ⟨hb0, hw1, hw2⟩ := thin_le s hn
  by_cases h1 : (τ : P.R.GG) ∈ P.H.topPlaces
  · obtain ⟨t, ht, hte⟩ := Finset.mem_image.1 h1
    have e1 := hT τ ⟨t, ht⟩ hte.symm
    have w := (ok.win t ht).2.1
    rw [e1]
    push_cast
    have f := Int.sub_one_lt_floor (s.b' / s.x)
    have f' : s.b' / s.x - 1 < (⌊s.b' / s.x⌋ : ℝ) := by exact_mod_cast f
    linarith
  · by_cases h2 : (τ : P.R.GG) ∈ P.H.thickPlaces
    · have c1 : s.b ≤ (⌈s.b⌉ : ℝ) := Int.le_ceil _
      have e1 : ((⌈s.b⌉ : ℤ) : ℝ) ≤ (b1 τ : ℝ) := by exact_mod_cast (hTh τ h2).1
      linarith
    · have e1 := hTn τ ⟨τ.2, h1, h2⟩
      have c1 : s.w'' P.R.n ≤ (⌈s.w'' P.R.n⌉ : ℝ) := Int.le_ceil _
      rw [e1]
      linarith
