-- Prove2me | solution 1 for GlobalTheory.ChainOnto.FlagModel.levelLaw_of_pairLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:31:43.206891+00:00
-- url     : https://prove2.me/submissions/f48df46c-a8bf-4721-acb8-447a1ef215f2

import Mathlib
import Definitions.hex_4f.hex_89.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TowerIsChain
import Definitions.hex_89.hex_70.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevelLawOfPairLaw
import Theorems.hex_1b.hex_0d.Thm_GlobalTheory_ChainOnto_FlagModel_inFlag_one
import Theorems.hex_ff.hex_3a.Thm_GlobalTheory_ChainOnto_FlagModel_ch_one
import Theorems.hex_68.hex_24.Thm_GlobalTheory_ChainOnto_FlagModel_ch_eq_levChi
import Theorems.hex_c8.hex_81.Thm_GlobalTheory_ChainOnto_FlagModel_rTup_eq_one
import Theorems.hex_6c.hex_eb.Thm_GlobalTheory_ChainOnto_FlagModel_sameBlock_of_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.FlagModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {c : Com D} {s s' : PiLocalization₂ D}
namespace GlobalTheory.ChainOnto.FlagModel
theorem _root_.solution (h : PairLaw D) : ForStep D fun c _ s s' p => c.P.H = ⊥ → ∀ φ,
    VecLaw p.ω (Lev.levG s.V s.β s.L) (Lev.levChi s.V s.β s.L) (Lev.levG s'.V s'.β s'.L)
      (fun κ => (Lev.levChi s'.V s'.β s'.L κ)⁻¹) (p.pt φ) := by
  intro hg c hc k hk s s' hs hs' p hp hP φ
  have H := h hg c hc k hk s s' hs hs' p hp hP
  have o : rTup s.β s.L (Lev.finE s.V 1) = 1 := by rw [map_one]; exact rTup_one
  have o' : rTup s'.β s'.L (Lev.finE s'.V 1) = 1 := by rw [map_one]; exact rTup_one
  refine ⟨fun κ hκ => ?_, fun κ hκ => ?_⟩
  · have := H κ 1 ⟨hκ.1, hκ.2.1⟩ inFlag_one (sameBlock_of_one hs hs' (rTup_eq_one hs hP hκ) o') φ
    rw [this, ch_one, ch_eq_levChi hs hP, inv_one, mul_one]
  · have := H 1 κ inFlag_one ⟨hκ.1, hκ.2.1⟩ (sameBlock_of_one hs hs' o (rTup_eq_one hs' hP hκ)) φ
    rw [this, ch_one, ch_eq_levChi hs' hP, one_mul]
end GlobalTheory.ChainOnto.FlagModel
