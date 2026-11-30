-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.measurePreserving_piSplitAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:45:49.584465+00:00
-- url     : https://prove2.me/submissions/15d858d9-6e56-4d39-ad2f-0bc21364853a

import Mathlib
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
import Definitions.hex_44.hex_1c.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlock
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_ce.hex_27.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviPeel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (H : Type*) [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] (a : ι)
variable [∀ n : ℕ, MeasurableSpace (GL (Fin n) F)] [∀ n : ℕ, BorelSpace (GL (Fin n) F)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ : ∀ i, Measure (GL (Fin (d i)) F))
    [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (Equiv.piSplitAt a fun i => GL (Fin (d i)) F) (Measure.pi μ)
      ((μ a).prod (Measure.pi fun j : {i // i ≠ a} => μ j)) := by
  classical
  let _ : Unique {i // i = a} := ⟨⟨⟨a, rfl⟩⟩, fun x => Subtype.ext x.2⟩
  have h2 := measurePreserving_piUnique (fun i : {i // i = a} => μ i)
  have h3 := h2.prod (MeasurePreserving.id (Measure.pi fun j : {i // ¬ i = a} => μ j))
  have h1 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun i => GL (Fin (d i)) F) fun i => i = a)
      (Measure.pi μ) ((Measure.pi fun i : {i // i = a} => μ i).prod
        (Measure.pi fun j : {i // ¬ i = a} => μ j)) := by
    convert measurePreserving_piEquivPiSubtypeProd μ (fun i => i = a)
  exact h3.comp h1
end GroundTheory.Automorphic.GodementJacquet
