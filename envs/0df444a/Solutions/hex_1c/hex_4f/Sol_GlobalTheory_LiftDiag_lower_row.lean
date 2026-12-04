-- Prove2me | solution 1 for GlobalTheory.LiftDiag.lower_row
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T21:06:23.211189+00:00
-- url     : https://prove2.me/submissions/df00959a-fca3-419c-b7de-1e450fcf15e3

import Mathlib
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_9b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftBlockDiagReductionToFlagGroup
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
noncomputable section
open GlobalTheory GlobalTheory.LiftDiag
variable {k : Type} [CommRing k] {n r t : ℕ}
theorem solution (h : r + t = n) (A : Matrix (Fin r) (Fin r) k) {a : Fin n} (ha : r ≤ a.val) (b : Fin n) :
    ((Matrix.fromBlocks A 0 0 (1 : Matrix (Fin t) (Fin t) k)).submatrix (rowIx h).symm (rowIx h).symm) a b =
      (1 : Matrix (Fin n) (Fin n) k) a b := by
  have t3 : ∃ j, (rowIx h).symm a = Sum.inr j := by
    refine ⟨⟨a.val - r, by omega⟩, ?_⟩
    rw [Equiv.symm_apply_eq]
    ext; simp [GlobalTheory.DownLift.GenSplit.rowIx]; omega
  obtain ⟨j, hj⟩ := t3
  simp only [Matrix.submatrix_apply, hj]
  rcases hb : (rowIx h).symm b with l | l
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    have : a ≠ b := by
      intro e; subst e; rw [hj] at hb; cases hb
    simp [Matrix.one_apply_ne this]
  · simp only [Matrix.fromBlocks_apply₂₂]
    by_cases e : j = l
    · subst e
      have : a = b := (rowIx h).symm.injective (hj.trans hb.symm)
      subst this; simp
    · have : a ≠ b := by
        intro e'; subst e'; rw [hj] at hb; exact e (Sum.inr_injective hb)
      simp [Matrix.one_apply_ne this, Matrix.one_apply_ne e]
