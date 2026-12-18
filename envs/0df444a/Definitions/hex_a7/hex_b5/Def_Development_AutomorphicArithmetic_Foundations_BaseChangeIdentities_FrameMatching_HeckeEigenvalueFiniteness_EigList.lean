-- Prove2me | Definitions.hex_a7.hex_b5.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_FrameMatching_HeckeEigenvalueFiniteness_EigList
-- name    : Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_FrameMatching_HeckeEigenvalueFiniteness_EigList
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T00:52:48.852127+00:00
-- url     : https://prove2.me/theorems/a7b521d4-02cd-56b0-bdab-fcc3bd2352a9
-- title:
--   Eig List
-- statement:
--   Definitions and structural lemmas for Eig List, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/FrameMatching/HeckeEigenvalueFiniteness/EigList.lean

import Definitions.hex_61.hex_46.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_FrameMatching_HeckeEigenvalueFiniteness_EigFin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_23.hex_0d.Thm_ReciprocityTheory_L2DbarEstimates_I_fixed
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
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.SpectralAccumulation
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.HeckeLevelFrameExistence.CF
open PositivityTheory.Rg.BcB.F.FX PositivityTheory.Rg.BcB.F.FX.Bo
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.CG
def dimI {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ} (Pa : Pre E a) (Pb : Pre E b) (w : Pl E) : ℕ :=
  Module.finrank ℂ (fixed (pairAt Pa Pb w) (I2 a b w))
end UpperTheory.HeckeLevelFrameExistence.CF
end


