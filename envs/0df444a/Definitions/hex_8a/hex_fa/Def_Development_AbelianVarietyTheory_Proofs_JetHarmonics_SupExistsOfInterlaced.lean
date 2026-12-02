-- Prove2me | Definitions.hex_8a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SupExistsOfInterlaced
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_SupExistsOfInterlaced
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:20:41.967448+00:00
-- url     : https://prove2.me/theorems/8afa22e2-d89c-5ecd-bc3c-dd5b327c1528
-- title:
--   Sup Exists Of Interlaced
-- statement:
--   Definitions and structural lemmas for Sup Exists Of Interlaced, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SupExistsOfInterlaced.lean

import Mathlib
import Definitions.hex_a4.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Jets_TauZero
import Definitions.hex_88.hex_13.Def_Formalism_PeriodIntegrals_BesselPeriodGGP
import Definitions.hex_7f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PieriTensorDecomposition
import Definitions.hex_c5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentEstimate
import Definitions.hex_f3.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliKFiniteCoefficient
import Definitions.hex_28.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FixesWedgeAndForm
import Definitions.hex_e8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapExistsFunctionalStatement
import Definitions.hex_87.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselDatumBothSidesAreSidesStatement
import Definitions.hex_a0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilyThroughDiscreteSeries
import Definitions.hex_87.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsCoordLeOfLOneNormLe
import Definitions.hex_d9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFrameConjUnitaryBlockEqUnitaryComplement
import Definitions.hex_10.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDerivedActionFiniteDimUnitaryRep
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_5b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselDatumBothSidesAreSides
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyExistsAndAny
import Definitions.hex_f9.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsBesselMapSmBesselCharIff
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_fc.hex_11.Thm_GlobalTheory_KapBes_main
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.SupNonzero
section exp
open scoped Matrix.Norms.Operator
end exp
section frame
open PI.UpqRep PI.HwUniqW GlobalTheory.BesselFrame Formalism.FourierDecayAlt.P.SettingConstruction
variable {k r : ℕ}
def incl (k r : ℕ) : Matrix (Fin (2 * r + k + 1)) (Fin k) ℂ := fun i a => if i = bl k r a then 1 else 0
variable {z : Fin (2 * r + k + 1) → ℂ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
end frame
section weight
open PI.UpqRep GlobalTheory.UnitaryHighestWeight
end weight
section param
open PI.UpqRep PI.HwUniqW GlobalTheory.BesselFrame
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (W →L[ℂ] W)}
end param
section main
open PI.BesselPeriodGGP
end main
end GlobalTheory.SupNonzero


