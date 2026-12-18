-- Prove2me | Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StableHeckeLevelCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StableHeckeLevelCharacter
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T10:14:08.16151+00:00
-- url     : https://prove2.me/theorems/3873674c-f284-55a5-b554-64b9d62b3951
-- title:
--   Stable Hecke Level Character
-- statement:
--   Definitions and structural lemmas for Stable Hecke Level Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StableHeckeLevelCharacter.lean

import Mathlib
import Definitions.hex_4f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowSetFinite
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitOffDetection
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_3b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodRowHeckeOfOcc
import Definitions.hex_c9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBlockTriangularTwoBlockSizesOfLe
import Definitions.hex_41.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadWMemGoodW
import Definitions.hex_e3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DescentJointEigenvectorsComplexReadingStatement
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodLineIffEigenSpanStatement
import Definitions.hex_18.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenSpanInclusionInjectiveStatement
import Definitions.hex_64.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHeckeDataSplitPlaceStatement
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.RecTie Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.RatSide
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.EigSpanDesc
section Core
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
end Core
end GlobalTheory.EigSpanDesc


