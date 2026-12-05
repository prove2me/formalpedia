-- Prove2me | solution 1 for GlobalTheory.LowerBoundCompare.not_restrDensity_rescale
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:06:12.983301+00:00
-- url     : https://prove2.me/submissions/467fc02b-4c7b-4919-8a95-0a890d777d05

import Mathlib
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_a3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FrameNormRestrictedDensity
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjCmHostRootNeSelf
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotRestrDensityRescale
import Theorems.hex_fa.hex_cd.Thm_Formalism_L2_Pj_supN_nonneg
import Theorems.hex_1b.hex_e6.Thm_GlobalTheory_LowerBoundCompare_genSup_rescale
import Theorems.hex_2f.hex_61.Thm_GlobalTheory_LowerBoundCompare_restrDensity_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LowerBoundCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 GlobalTheory.IndefiniteRowSideFullHecke.FrameNormRestrictedDensity
variable {D : D7} {T : Core D}
variable {j : ℕ}
theorem solution (h : LawsCore T) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (fn : FrameNorms T j)
    (yP : GenericFrames T j) (ka : WeightFamilies.Wt D j) (hn : ka.n ≠ 0) (a : T.Q.c.F) (σ : T.Q.c.F →+* ℂ) (hσ : ‖σ a‖ < 1)
    (Z : Comp (T.Q.Xo j) T.Q.c)
    (hle : ∀ G : (recB h).Cusp j ka, genSup hG fn yP ka (G : T.R j) Z σ ≤ (recB h).supN j ka σ G)
    (F : (recB h).Cusp j ka) (hF : F ∈ (recB h).Mlat j ka) (hZ : evC hG Z (F : T.R j) ≠ 0) :
    ¬ RestrDensity h j hG (rescale fn a) yP ka := by
  rw [restrDensity_iff]
  intro H
  obtain ⟨F', -, h2, h3, h4⟩ := H Z F hF hZ
  have h5 : genSup hG fn yP ka (F : T.R j) Z σ = genSup hG fn yP ka (F' : T.R j) Z σ := by
    have h6 : evC hG Z (F' : T.R j) = evC hG Z (F : T.R j) := h3.1
    simp only [genSup, genNorm, valC, h6]
  have hpos : 0 < (recB h).supN j ka σ F' :=
    lt_of_le_of_ne ((recB h).supN_nonneg _ _ _ _) fun h0 => h2 (((recB h).supN_eq_zero _ _ _ _).1 h0.symm)
  have h7 := h4 σ
  rw [genSup_rescale, h5] at h7
  have h8 : ‖σ a‖ ^ ka.n < 1 := pow_lt_one₀ (norm_nonneg _) hσ hn
  have h9 := mul_le_mul_of_nonneg_left (hle F') (pow_nonneg (norm_nonneg (σ a)) ka.n)
  nlinarith
