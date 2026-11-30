-- Prove2me | Definitions.hex_c0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleFormsSpanOddResidueChar
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleFormsSpanOddResidueChar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:54:28.858869+00:00
-- url     : https://prove2.me/theorems/c0e4c949-1b31-4938-8ccd-ae49a92fe0fb
-- title:
--   Cocycle Forms Span Odd Residue Char
-- statement:
--   Definitions and structural lemmas for Cocycle Forms Span Odd Residue Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleFormsSpanOddResidueChar.lean

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_cc.hex_27.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_SkolemNoether
import Definitions.hex_6b.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnramifiedNoJump
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ResSel.SpanOddPf
open Matrix
section Algebra
variable {G K : Type} [Group G] [Field K] {r : ℕ}
end Algebra
section Main
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedNoJump (conjHom conjElt_apply conj_conj conj_symm)
def matOf {Γ O : Type} [Group Γ] [CommRing O] {r : ℕ} (ρ : Γ →* GL (Fin r) O) (K : Type) [Field K] [Algebra O K] :
    Γ →* Matrix (Fin r) (Fin r) K :=
  (algebraMap O K).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp ρ)
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
end Main
end GlobalTheory.ResSel.SpanOddPf


