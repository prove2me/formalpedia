-- Prove2me | solution 1 for GlobalTheory.SpehInfChar.lie_mem_indForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:34:24.174713+00:00
-- url     : https://prove2.me/submissions/ad421340-d6a2-484e-93d9-6e4c3556e5ee

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfCharInfCharOfCommute
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_68.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdealStatement
import Definitions.hex_80.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UpperMatrixUnitKillsUnipotentInvariantOnLeviStatement
import Definitions.hex_53.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetDiagonalBlockActsByInfinitesimalCharacStatement
import Definitions.hex_1e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLIwasawaDecompositionStandardParabolicStatement
import Definitions.hex_b5.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieMemCompactFiniteVectorsOfMemStatement
import Definitions.hex_ee.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDerivativeInducedTensorFormsStatement
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Theorems.hex_0c.hex_65.Thm_GlobalTheory_SpehInfChar_lie_mem_finVec
import Theorems.hex_6b.hex_48.Thm_GlobalTheory_SpehInfChar_lie_tensorForms
import Theorems.hex_46.hex_f9.Thm_GlobalTheory_SpehInfChar_lie_leftInv
import Theorems.hex_cb.hex_41.Thm_GlobalTheory_SpehInfChar_lie_mem_smoothPart
import Theorems.hex_8b.hex_ef.Thm_GlobalTheory_LieFin_lie_mem_finVec
import Theorems.hex_fb.hex_6e.Thm_GlobalTheory_LieTensor_lie_tensorForms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GlobalTheory GlobalTheory.SpehInfChar
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.SpehInfChar
theorem _root_.solution {c N : ℕ} (n : Fin c → ℕ) (h : ∑ i, n i = N) (π : ∀ i, CuspSub E (n i)) (X : Lie E N)
    (φ : Sm E N) (hφ : φ ∈ indForms h π) : lie E N X φ ∈ indForms h π :=
  ⟨lie_leftInv _ X hφ.1, lie_mem_smoothPart X hφ.2.1, lie_mem_finVec E X φ hφ.2.2.1,
    lie_tensorForms E n h π X φ hφ⟩
end GlobalTheory.SpehInfChar
