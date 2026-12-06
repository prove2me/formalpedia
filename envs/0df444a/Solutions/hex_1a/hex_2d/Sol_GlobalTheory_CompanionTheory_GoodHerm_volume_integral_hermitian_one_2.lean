-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GoodHerm.volume_integral_hermitian_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:46:50.483401+00:00
-- url     : https://prove2.me/submissions/3ac69196-adb5-49aa-a9c0-b33c866a331d

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_22.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralHermitianVolumeOne
import Theorems.hex_8b.hex_0c.Thm_GlobalTheory_CompanionTheory_GoodHerm_measure_eq_one_of_selfDual
import Theorems.hex_80.hex_30.Thm_GlobalTheory_CompanionTheory_GoodHerm_isTopAdd_tens
import Theorems.hex_12.hex_7b.Thm_GlobalTheory_CompanionTheory_GoodHerm_isOpen_integral_hermitian
import Theorems.hex_2a.hex_1d.Thm_GlobalTheory_CompanionTheory_GoodHerm_isCompact_integral_hermitian
import Theorems.hex_b4.hex_51.Thm_GlobalTheory_CompanionTheory_GoodHerm_pair_add
import Theorems.hex_5c.hex_6a.Thm_GlobalTheory_CompanionTheory_GoodHerm_continuous_pair
import Theorems.hex_1a.hex_0d.Thm_GlobalTheory_CompanionTheory_GoodHerm_annihilator
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GoodHerm
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.SiegelWeilFormula.Gunr PositivityTheory.PfSWUS.Loc Topology
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.GoodHerm
theorem _root_.solution : HermitianLatticeVolumeOne := by
  intro F E _ _ _ _ _ σ M n d J T bs v ψv S σS ϖ ε hG νv hν
  haveI := isTopAdd_tens (E := E) v
  haveI : BorelSpace (HermR (Fv F v) σ n) := ⟨rfl⟩
  refine measure_eq_one_of_selfDual νv _ hν (H0 S σ n) (isOpen_integral_hermitian hG) (isCompact_integral_hermitian hG) ?_ ?_ (annihilator hG)
  · intro x x' y
    rw [pair_add, hG.psi_add]
  · intro y
    exact hG.psi_cont.comp (continuous_pair y bs)
end GlobalTheory.CompanionTheory.GoodHerm
