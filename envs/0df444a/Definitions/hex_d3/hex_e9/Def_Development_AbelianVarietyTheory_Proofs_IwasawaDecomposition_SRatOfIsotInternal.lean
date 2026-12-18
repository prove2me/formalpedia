-- Prove2me | Definitions.hex_d3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SRatOfIsotInternal
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SRatOfIsotInternal
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T11:02:54.629743+00:00
-- url     : https://prove2.me/theorems/d3e941b9-9af5-521e-a07d-ef169b7c47a1
-- title:
--   SRat Of Isot Internal
-- statement:
--   Definitions and structural lemmas for SRat Of Isot Internal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SRatOfIsotInternal.lean

import Mathlib
import Definitions.hex_4f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowSetFinite
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_86.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RhoStabChiInLL0
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitOffDetection
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_77.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsCAtState
import Definitions.hex_e3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseLevelCharacterEqProdSuperdiagonalSum
import Definitions.hex_04.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHeckeAtZeroOne
import Definitions.hex_ec.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterPsiConditionStatement
import Definitions.hex_ff.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigSpanOfIsotInternal
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
  Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.RecTie Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP
  NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting
  GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option genInjectivity false
set_option genSizeOfSpec false
set_option maxHeartbeats 2000000
namespace GlobalTheory.HeightCounting.RatSide
end GlobalTheory.HeightCounting.RatSide
end


