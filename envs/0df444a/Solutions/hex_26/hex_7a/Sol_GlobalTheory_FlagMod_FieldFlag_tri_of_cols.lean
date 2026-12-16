-- Prove2me | solution 1 for GlobalTheory.FlagMod.FieldFlag.tri_of_cols
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:18:21.17965+00:00
-- url     : https://prove2.me/submissions/88cad81f-87bf-472c-bbb0-c1374d9d8f58

import Mathlib
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSpMapEv
import Definitions.hex_51.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvRFrMapOfIsReduced
import Definitions.hex_9f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanOfPluckerProportional
import Definitions.hex_03.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellsFramesTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.FlagEmb GlobalTheory.ProjSpace
open GlobalTheory.FlagMod.LowRank (ECh Proj str)
theorem _root_.solution {L : Type} [CommRing L] {n m : ℕ} (U : Matrix (Fin n) (Fin m) L) (Wm : Matrix (Fin m) (Fin n) L)
    (hWU : Wm * U = 1) (V : Matrix (Fin n) (Fin m) L)
    (h : ∀ j, ∃ a : Fin m → L, (∀ i, j < i → a i = 0) ∧ (fun r => V r j) = U.mulVec a) :
    V = U * (Wm * V) ∧ ∀ i j, j < i → (Wm * V) i j = 0 := by
  have key : ∀ j, ∀ a : Fin m → L, (fun r => V r j) = U.mulVec a → (fun i => (Wm * V) i j) = a := by
    intro j a ha
    funext i
    have e : (Wm * V) i j = (Wm.mulVec (fun r => V r j)) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [e, ha, Matrix.mulVec_mulVec, hWU, Matrix.one_mulVec]
  constructor
  · ext r j
    obtain ⟨a, -, ha⟩ := h j
    have hk := key j a ha
    have e : (U * (Wm * V)) r j = U.mulVec (fun i => (Wm * V) i j) r := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [e, hk, ← ha]
  · intro i j hij
    obtain ⟨a, ha0, ha⟩ := h j
    have e : (Wm * V) i j = a i := congrFun (key j a ha) i
    rw [e]
    exact ha0 i hij
