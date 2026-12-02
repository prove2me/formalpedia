-- Prove2me | Definitions.hex_b8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountDirectLiftingProof
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountDirectLiftingProof
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:07:19.373217+00:00
-- url     : https://prove2.me/theorems/b890dfeb-e07b-51a1-ae14-4354faded6f3
-- title:
--   Local Count Direct Lifting Proof
-- statement:
--   Definitions and structural lemmas for Local Count Direct Lifting Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalCountDirectLiftingProof.lean

import Mathlib
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_d7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenModSpanSUnionLeOfDirectedStatement
import Definitions.hex_c2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenModMonoLeftStatement
import Definitions.hex_ec.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMergedModulePushoutsContainBothStatement
import Definitions.hex_99.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorLocalFieldIsCrystallineOverFamilyFieldStatement
import Definitions.hex_76.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatticeRankBoundStatement
import Definitions.hex_c1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTateDualLocalGaloisRepAtPlaceStatement
import Definitions.hex_ce.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftAllOfBlochKatoLiftingFamilyAtPlaceStatement
import Definitions.hex_b1.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PushoutsMemSpanLocalSelmerPushoutsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Pass.LocDirect
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
end GlobalTheory.Pass.LocDirect


