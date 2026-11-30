-- Prove2me | Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H2QuotientFiniteCard
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H2QuotientFiniteCard
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:49:17.208396+00:00
-- url     : https://prove2.me/theorems/86d6a7eb-2db7-45e4-b830-7a8402dd765b
-- title:
--   H2 Quotient Finite Card
-- statement:
--   Definitions and structural lemmas for H2 Quotient Finite Card, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H2QuotientFiniteCard.lean

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
import Definitions.hex_f6.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCyclotomicCharacterLocalGaloisStatement
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH2LeCardLocalStatement
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotPowMaximalIdealDiscreteFiniteStatement
import Definitions.hex_46.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH2EqSameActionStatement
import Definitions.hex_f7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCardH2CompEquivStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 GlobalTheory.FunctorialityH2
namespace GlobalTheory.QuotientH2Count
def zmodScalarRep (n : ℕ) {O Γ M : Type} [CommRing O] [Group Γ] [AddCommGroup M] [Module O M]
    [Module (ZMod n) M] (χ : Γ →* Oˣ) : Representation (ZMod n) Γ M where
  toFun g := (DistribMulAction.toAddMonoidHom M ((χ g : Oˣ) : O)).toZModLinearMap n
  map_one' := LinearMap.ext fun x => by
    show ((χ 1 : Oˣ) : O) • x = x
    rw [map_one, Units.val_one, one_smul]
  map_mul' g h := LinearMap.ext fun x => by
    show ((χ (g * h) : Oˣ) : O) • x = ((χ g : Oˣ) : O) • (((χ h : Oˣ) : O) • x)
    rw [map_mul, Units.val_mul, mul_smul]
end GlobalTheory.QuotientH2Count


