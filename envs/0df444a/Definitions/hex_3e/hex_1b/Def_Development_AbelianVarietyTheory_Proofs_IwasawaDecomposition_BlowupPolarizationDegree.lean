-- Prove2me | Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupPolarizationDegree
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupPolarizationDegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:57:08.575962+00:00
-- url     : https://prove2.me/theorems/3e1bbf41-f2da-5311-9c59-c5a44f8a9b92
-- title:
--   Blowup Polarization Degree
-- statement:
--   Definitions and structural lemmas for Blowup Polarization Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupPolarizationDegree.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_4c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptySabMapOfCompatibleStatement
import Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonomialLevelFormDvrPointStatement
import Definitions.hex_6a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PhiDivisorBaseChangeBlowupStatement
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_ac.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfIsHausdorff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
namespace GlobalTheory.MixedUpper
end GlobalTheory.MixedUpper


