-- Prove2me | solution 1 for GlobalTheory.Eis.ContModel.hypotheses_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:21:57.0378+00:00
-- url     : https://prove2.me/submissions/76778501-047a-4d36-a303-7bf208fd30a0

import Mathlib
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConstOneMemCuspFormsOfAnisotropic
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_62.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__ExistsNotEisContinues_c582e5c24844cc0f
import Theorems.hex_b2.hex_8d.Thm_GlobalTheory_Core_Rk_IP_hasIwasawa_Khat
import Theorems.hex_d9.hex_6b.Thm_GlobalTheory_Doubling_hgtH_pos
import Theorems.hex_99.hex_1a.Thm_GlobalTheory_Doubling_npow_eq_exp
import Theorems.hex_06.hex_91.Thm_GlobalTheory_Eis_DblModel_hypotheses_inhabited
import Theorems.hex_99.hex_16.Thm_GlobalTheory_Eis_DblModel_resEta_one
import Theorems.hex_92.hex_2a.Thm_GlobalTheory_Eis_sph_mem
import Theorems.hex_a9.hex_3d.Thm_GlobalTheory_Mem_nonempty_record
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_55.hex_db.Thm_GlobalTheory_ThetaMean_Model_hypotheses_inhabited
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Filter Topology Set Metric MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.ContModel
namespace GlobalTheory.Eis.ContModel
theorem _root_.solution (n b : ℕ) (s₁ : ℂ) :
    ∃ (D : D7) (V : HSp D) (a : GL (Fin V.rank) (AE D)) (μ : (AE D)ˣ →* Circle) (φ : GA D (dblSp V) → ℂ),
      V.rank = n ∧ IsMaj V a ∧ HasIwasawa D.sp.cm.sig (dblSp V).gram (Khat V a) ∧ IsHeckeChar D μ ∧ ResEta D μ (2 * b) ∧
        φ ∈ degPS V a μ s₁ ∧ ∀ g, φ g ≠ 0 := by
  obtain ⟨D⟩ := GlobalTheory.Mem.nonempty_record
  obtain ⟨V, a, -, -, -, -, h1, h2, -⟩ := DblModel.hypotheses_inhabited D n 0
  have hI := GlobalTheory.Core.Rk.IP.hasIwasawa_Khat D V a h2
  refine ⟨D, V, a, 1, sph V a s₁, h1, h2, hI, ⟨continuous_const, fun _ => rfl⟩, DblModel.resEta_one D b,
    sph_mem hI s₁, fun g => ?_⟩
  rw [sph, npow_eq_exp (hgtH_pos _)]
  exact Complex.exp_ne_zero _
end GlobalTheory.Eis.ContModel
