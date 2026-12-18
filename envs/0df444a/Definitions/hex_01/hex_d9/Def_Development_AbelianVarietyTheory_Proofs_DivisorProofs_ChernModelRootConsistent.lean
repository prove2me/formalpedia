-- Prove2me | Definitions.hex_01.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernModelRootConsistent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernModelRootConsistent
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-17T22:43:45.057427+00:00
-- url     : https://prove2.me/theorems/01d9a687-28de-5b5a-90d9-20483a1531c7
-- title:
--   Chern Model Root Consistent
-- statement:
--   Definitions and structural lemmas for Chern Model Root Consistent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernModelRootConsistent.lean

import Mathlib
import Definitions.hex_96.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasChainW
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_4c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleModelCommutesStatement
import Definitions.hex_76.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousCollapseQ
import Definitions.hex_fc.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteLengthOfIsTorsion
import Definitions.hex_be.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernEvaluationCollapseVerticalStatement
import Definitions.hex_e2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportional
import Definitions.hex_87.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimComponent
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_21.hex_ad.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsSum
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
namespace GlobalTheory.ConsAll
noncomputable def ch {D : D7} (O : Setup D) : MvPolynomial (Rt D.what₂.Tau O.N) ℝ →ₗ[ℝ] ℝ := O.Y.chern
end GlobalTheory.ConsAll


