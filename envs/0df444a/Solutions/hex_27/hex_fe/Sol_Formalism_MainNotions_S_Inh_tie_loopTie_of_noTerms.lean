-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.tie_loopTie_of_noTerms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:09:51.618356+00:00
-- url     : https://prove2.me/submissions/4bb396b7-2ce8-4a16-8c6c-fce29e36561e

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_00.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleClassGroupCardPos
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (X : TermTie D) (u u' : D.what₂.Word) (C1 : ℝ)
    (h : IsEmpty (D.s.Term u u')) (hR : tie_HRows D u) (hA : tie_HAmp D large₂ u u' C1) :
    Nonempty (LoopTie D large₂ X u u' C1) := by
  unfold tie_HRows at hR
  unfold tie_HAmp at hA
  obtain ⟨what₂, hrows⟩ := hR
  obtain ⟨θ, hθ, W, hW, A, hAS, hdeg⟩ := hA
  exact ⟨{
    F0 := tie_flag0 D u
    flag_e_eq_hyperbolic := rfl
    formsAtZero := rfl
    what₂ := what₂
    isRows := hrows
    fl_eq := fun t => (h.false t).elim
    Lam_mem := fun t => (h.false t).elim
    frame_ok := fun t => (h.false t).elim
    wRow_eq := fun p => (h.false (D.s.pfst p)).elim
    pair_inj := fun p => (h.false (D.s.pfst p)).elim
    θ := θ
    θ_win := hθ
    W := W
    goodW := hW
    A := A
    goodS := hAS
    deg_eq := hdeg
    γ := fun t => (h.false t).elim
    pt := fun t => (h.false t).elim
    θR := fun t => (h.false t).elim
    νR := fun t => (h.false t).elim
    volR := fun t => (h.false t).elim
    volR_pos := fun t => (h.false t).elim
    gram := fun t => (h.false t).elim
    rel := fun t => (h.false t).elim
    J_irr := fun t => (h.false t).elim
    J_norm := fun t => (h.false t).elim }⟩
end Formalism.MainNotions.S.Inh
