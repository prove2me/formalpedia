-- Prove2me | Definitions.hex_07.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameOfFrobeniusDense
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameOfFrobeniusDense
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:22:21.347154+00:00
-- url     : https://prove2.me/theorems/07cdde5a-284d-4760-b83b-07751618cd1f
-- title:
--   Tame Of Frobenius Dense
-- statement:
--   Definitions and structural lemmas for Tame Of Frobenius Dense, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameOfFrobeniusDense.lean

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameFixedAway
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_25.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootsCharpolyPowEqMapPow
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCharpolyEqStatement
import Definitions.hex_c5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReductionTeichmullerEmbeddingAtLocalisatioStatement
import Definitions.hex_35.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildEqOneOfCharpolyUnipotentModLStatement
import Definitions.hex_04.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualRepKerIsOpenStatement
import Definitions.hex_67.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOrderPreservingPowerHomAlgClosurePrimeFielStatement
import Definitions.hex_74.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameGeneratorImageEqCoprimePowStatement
import Definitions.hex_5a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCompatibleConjugationRepresentationStatement
import Definitions.hex_82.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameAnyAtPlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TypeLeaf.ConjPlace
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.TameLabels GlobalTheory.AntiRamConj GlobalTheory.TwistDet
open scoped Pointwise
section Galois
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
end Galois
section Alg
variable {g : ℕ} [Fact g.Prime]
end Alg
def chiBar (D : D7) (i : D.nd.Loc) : G D.host.E D.nd.Om →* (Formalism.CyclotomicNorms.Fbar (D.nd.l i))ˣ :=
  (Units.map ((D.naut.kFbar i).comp (IsLocalRing.residue (D.nd.O i))).toMonoidHom).comp (D.nd.chi i 1)
end GlobalTheory.TypeLeaf.ConjPlace


