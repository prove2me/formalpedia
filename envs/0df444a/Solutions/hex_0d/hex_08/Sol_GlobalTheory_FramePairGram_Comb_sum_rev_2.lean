-- Prove2me | solution 2 for GlobalTheory.FramePairGram.Comb.sum_rev
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:31:55.815484+00:00
-- url     : https://prove2.me/submissions/c17ead9a-291e-4a5e-8170-10f1c19a6c17

import Mathlib
import Definitions.hex_51.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramTransformOfCoordinateChangeImports
import Definitions.hex_4c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExpFourClauses
import Definitions.hex_c5.hex_5d.Def_Formalism_LocalToGlobal_ProjectiveLattices_OpenRowsFree
import Definitions.hex_c4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfoldedFramesParabolicRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.FramePairGram
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FramePairGram GlobalTheory.FramePairGram.Comb
theorem _root_.solution {r p : ℕ} (hp : p ≤ r) (f : Fin r → ℂ) (h : ∀ c : Fin r, p ≤ (c : ℕ) → f c = 0) :
    ∑ c, f c = ∑ i : Fin p, f ⟨p - 1 - i, by omega⟩ := by
  classical
  have e1 : (∑ i : Fin p, f ⟨p - 1 - i, by omega⟩) = ∑ i : Fin p, f (Fin.castLE hp i) :=
    Fintype.sum_equiv Fin.revPerm _ _ (fun i => congrArg f (Fin.ext (by
      simp [Fin.revPerm_apply, Fin.coe_castLE, Fin.val_rev]; omega)))
  rw [e1, show (∑ r : Fin p, f (Fin.castLE hp r)) =
      ∑ c ∈ Finset.univ.map ⟨Fin.castLE hp, Fin.castLE_injective hp⟩, f c by
    rw [Finset.sum_map]; rfl]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c _ hc
  apply h
  by_contra hlt
  push_neg at hlt
  exact hc (Finset.mem_map.2 ⟨⟨c.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
