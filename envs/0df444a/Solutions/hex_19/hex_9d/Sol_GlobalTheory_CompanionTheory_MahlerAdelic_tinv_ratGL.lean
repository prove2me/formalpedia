-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MahlerAdelic.tinv_ratGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:04:34.218746+00:00
-- url     : https://prove2.me/submissions/a7e5d698-4d90-47dd-b6c4-be457c939a4b

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_03.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MahlerBoundOfDegree
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Definitions.hex_22.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeRationalSubspace
import Definitions.hex_1f.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBasisGeneral
import Definitions.hex_2b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicDegreeFormula
import Definitions.hex_72.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportOfSize
import Definitions.hex_84.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeFinitePlaces
import Definitions.hex_33.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogAbsBasicFacts
import Definitions.hex_7e.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicativityFinitePlaces
import Definitions.hex_8d.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeterminantMonotonicity
import Definitions.hex_42.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicativityInfinitePlaces
import Definitions.hex_a2.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeBoundFinitePlaces
import Definitions.hex_e5.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeBoundInfinitePlaces
import Definitions.hex_a3.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicGLNormOneSplit
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_50.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMahlerBound
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_CompanionTheory_MahlerAdelic_tinv_val
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GroundTheory.Automorphic GroundTheory.Global
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MahlerAdelic
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.MahlerAdelic
theorem _root_.solution (γ : GL (Fin n) E) : tinv (Ad E) n (ratGL E n γ) = ratGL E n (tinv E n γ) := by
  refine Units.ext ?_
  rw [tinv_val, ← map_inv]
  ext i j
  change (ratGL E n γ⁻¹).val j i = (ratGL E n (tinv E n γ)).val i j
  change algebraMap E (Ad E) ((γ⁻¹).val j i) = algebraMap E (Ad E) ((tinv E n γ).val i j)
  rw [tinv_val]
  rfl
end GlobalTheory.CompanionTheory.MahlerAdelic
