-- Prove2me | Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSphericalWhittakerTorusElementNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSphericalWhittakerTorusElementNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:45:45.026829+00:00
-- url     : https://prove2.me/theorems/87f2dd7c-aba4-54ad-b97a-c4ae409eed74
-- title:
--   Exists Spherical Whittaker Torus Element Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Spherical Whittaker Torus Element Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSphericalWhittakerTorusElementNeZero.lean

import Mathlib
import Definitions.hex_1a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CondExpEqZeroOfNotMem
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_73.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSphericalCuspFormWhittakerNeZero
import Definitions.hex_75.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaCellsDisjointOffFinset
import Definitions.hex_f6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaDecompositionOffFinset
import Definitions.hex_3c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalWhittakerDiagonalShiftRamifiedCharacterStatement
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaledLocalCharacterUnitConductorConductorExponeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun
noncomputable section
namespace GlobalTheory.JSW.NzSphRam
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.MultiplicityOne GlobalTheory.JSW.NzSph
variable {E : Type} [Field E] [NumberField E]
variable [IsTotallyComplex E]
end GlobalTheory.JSW.NzSphRam
namespace GlobalTheory.JSW.NzSphRam
open GlobalTheory.JSW.NzSph
end GlobalTheory.JSW.NzSphRam


