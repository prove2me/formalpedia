-- Prove2me | solution 1 for GlobalTheory.LocGL.ProjLine.const_or_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:58:15.591144+00:00
-- url     : https://prove2.me/submissions/d419e1e6-be52-4395-ad3e-2d440ef9b80b

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
import Definitions.hex_83.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnSubMemOfRadial
import Definitions.hex_ca.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnMemAndOneMemOfSubMem
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Theorems.hex_e9.hex_15.Thm_GlobalTheory_LocGL_ProjLine_Stable_mem_of_ballFn
import Theorems.hex_84.hex_26.Thm_GlobalTheory_LocGL_ProjLine_exists_radii
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_LocGL_ProjLine_stable_funs
import Theorems.hex_13.hex_5a.Thm_GlobalTheory_LocGL_ProjLine_ballFn_mem_funs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix Topology
open scoped OnePoint
open GlobalTheory GlobalTheory.LocGL
open GlobalTheory.LocGL.ProjLine
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [DecidableEq k]
namespace GlobalTheory.LocGL.ProjLine
theorem _root_.solution (S : Subrepresentation (smoothRep (funRep k))) :
    (∀ F ∈ S, ∀ x, F.1 x = F.1 ∞) ∨ S = ⊤ := by
  refine or_iff_not_imp_left.2 fun h => eq_top_iff.2 fun F _ => ?_
  push Not at h
  obtain ⟨F₀, h0, x, hx⟩ := h
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe a =>
    obtain ⟨h1, h2⟩ := ballFn_mem_funs ⟨F₀, h0, rfl⟩ hx
    obtain ⟨⟨r, hr, h3⟩, R, h4⟩ := exists_radii F.2
    obtain ⟨F', h5, e⟩ := (stable_funs S).mem_of_ballFn h1 h2 hr h3 h4
    exact (Subtype.ext e : F' = F) ▸ h5
end GlobalTheory.LocGL.ProjLine
