-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrForm.stCocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:40:41.95119+00:00
-- url     : https://prove2.me/submissions/d4658572-719e-4a34-813c-7fa0c872170c

import Mathlib
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
import Definitions.hex_e9.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingAlongIdealFiltration
import Definitions.hex_a1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormCocycle
import Theorems.hex_bd.hex_0d.Thm_GlobalTheory_CompanionTheory_GrForm_Coc_d_mem
import Theorems.hex_85.hex_b4.Thm_GlobalTheory_CompanionTheory_CocProd_tele
import Theorems.hex_f9.hex_e3.Thm_GlobalTheory_CompanionTheory_GrForm_wz_mem
import Theorems.hex_dc.hex_25.Thm_GlobalTheory_CompanionTheory_TowerEnd_d_cl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CatH (face toLast)
open GlobalTheory.CompanionTheory.CocProd (tele sa_val)
open GlobalTheory.CompanionTheory.TowerEnd (Q dQ val Vals cl d_cl dQ_apply)
noncomputable section
open GlobalTheory.CompanionTheory.GrForm.Coc
namespace GlobalTheory.CompanionTheory.GrForm
theorem _root_.solution : GlobalTheory.CompanionTheory.GrForm.StCocycle := by
  intro R _ C _ Φ Fil hF d j u hu y hy I
  let z : Q Φ.A j := fun s => (wz u I s * y (s.obj (Fin.last j)) : Φ.A.obj (s.obj (Fin.last j)))
  have hz : Vals (Fil j) z := fun s => Ideal.mul_mem_right _ _ (wz_mem hF u hu I s)
  refine ⟨cl (Fil j) (Fil ((j : ℤ) + 1)) z hz, ?_, fun s => rfl⟩
  rw [d_cl]
  funext s
  apply Subtype.ext
  change Ideal.Quotient.mk _ (val (dQ Φ.A j z) s) = 0
  rw [dQ_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (d_mem hF u hu y hy I s)
end GlobalTheory.CompanionTheory.GrForm
