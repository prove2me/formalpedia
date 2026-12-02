-- Prove2me | solution 1 for GlobalTheory.GaussInner.IsPDer.coeff_X_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:02:09.968049+00:00
-- url     : https://prove2.me/submissions/fe1b5006-604a-45fd-b479-b4eb96e4a8cd

import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_f2.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffXMulOfNotMem
import Definitions.hex_c4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussianVectorAnnihilatorEquations
import Definitions.hex_d3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitDetOneSubConjTransposeMulContractions
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPowerSeries GlobalTheory.FockSeq
open GlobalTheory GlobalTheory.GaussInner
variable {σ : Type} [DecidableEq σ]
variable {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
theorem _root_.solution {l : σ} {E D : MvPowerSeries σ ℂ} (h : IsPDer l E D) (α : σ →₀ ℕ) :
    coeff α (X l * D) = (α l : ℂ) * coeff α E  := by
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  split_ifs with hle
  · have hα : α = (α - Finsupp.single l 1) + Finsupp.single l 1 := (tsub_add_cancel_of_le hle).symm
    have h2 := h (α - Finsupp.single l 1)
    rw [← hα] at h2
    have h1 : (((α - Finsupp.single l 1 : σ →₀ ℕ) l : ℕ) : ℂ) + 1 = (α l : ℂ) := by
      have := hle l
      simp at this ⊢
      norm_cast
      omega
    rw [h1] at h2
    simp [h2]
  · have : α l = 0 := by
      have : ¬ (1 ≤ α l) := by simpa using hle
      omega
    simp [this]

