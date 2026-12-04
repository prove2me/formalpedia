-- Prove2me | Definitions.hex_dc.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorRepOfEmbeddingsIsIrreducible
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorRepOfEmbeddingsIsIrreducible
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T02:06:33.260631+00:00
-- url     : https://prove2.me/theorems/dc1993e1-53dd-53d9-b187-e6413644ebd6
-- title:
--   Weight Tensor Rep Of Embeddings Is Irreducible
-- statement:
--   Definitions and structural lemmas for Weight Tensor Rep Of Embeddings Is Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightTensorRepOfEmbeddingsIsIrreducible.lean

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_dd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryRationalPointMatrixHomSurjectiveOntoStatement
import Definitions.hex_b8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightActionMatrixCoeffPolynomialInEntriesStatement
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryExtensionOfCmTypeFamilyStatement
import Definitions.hex_ba.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualWeylModuleSimpleCharZeroStatement
import Definitions.hex_05.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NablaSqEndomorphismEqSumGLOperatorsStatement
import Definitions.hex_52.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientSpaceStableEqBotOrTopStatement
import Definitions.hex_dd.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialWeylCoefficientSpaceStatement
import Definitions.hex_bf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ZariskiDenseRationalPointsDefiniteUnitaryCharZerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct


