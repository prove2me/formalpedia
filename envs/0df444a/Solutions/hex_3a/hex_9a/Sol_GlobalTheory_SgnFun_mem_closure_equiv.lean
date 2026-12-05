-- Prove2me | solution 1 for GlobalTheory.SgnFun.mem_closure_equiv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:42:52.375811+00:00
-- url     : https://prove2.me/submissions/bcdc99f8-191e-47d2-8917-61aef6e04c52

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.SgnFun
variable {D : D7}
variable {θ : InfFam D} {V : HSp D}
theorem solution {G H : Type*} [Group G] [Group H] (e : G ≃* H) {s : Set G} {t : Set H}
    (h : ∀ x, x ∈ s ↔ e x ∈ t) (x : G) : x ∈ Subgroup.closure s ↔ e x ∈ Subgroup.closure t := by
  have h1 : Subgroup.closure s ≤ (Subgroup.closure t).comap e.toMonoidHom :=
    (Subgroup.closure_le _).2 fun y hy => Subgroup.subset_closure ((h y).1 hy)
  have h2 : Subgroup.closure t ≤ (Subgroup.closure s).map e.toMonoidHom :=
    (Subgroup.closure_le _).2 fun y hy => ⟨e.symm y, Subgroup.subset_closure ((h _).2 (by simpa using hy)), by simp⟩
  refine ⟨fun hx => h1 hx, fun hx => ?_⟩
  obtain ⟨y, hy, hyx⟩ := h2 hx
  have : y = x := e.injective (by simpa using hyx)
  exact this ▸ hy
