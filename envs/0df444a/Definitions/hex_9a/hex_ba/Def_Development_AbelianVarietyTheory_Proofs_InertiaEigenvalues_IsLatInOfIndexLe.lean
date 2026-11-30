-- Prove2me | Definitions.hex_9a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatInOfIndexLe
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatInOfIndexLe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:55:32.917169+00:00
-- url     : https://prove2.me/theorems/9ababbe5-efd5-5099-9821-3d7540ca956c
-- title:
--   Is Lat In Of Index Le
-- statement:
--   Definitions and structural lemmas for Is Lat In Of Index Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLatInOfIndexLe.lean

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_c2.hex_95.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_MemTypeSubspaceIffUnipotentCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
namespace GlobalTheory.ExportFromInputs
section Algebra
section Tower
variable {O R S W : Type} [CommRing O] [CommRing R] [CommRing S] [Algebra O R] [Algebra R S] [Algebra O S]
  [IsScalarTower O R S] [AddCommGroup W] [Module O W]
end Tower
end Algebra
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
open GlobalTheory.TwistInputsTest
def fam (i : X.Tw) (z : Bool → MonoidAlgebra (X.O i) (G0g N)) (S : ∀ (j : ℕ) (b : Bool), Finset (Y.Dat i j b)) :
    RFam Y i :=
  ⟨Mall Y i, fun _ b => z b, fun j b => Mall Y i j b ⊓ (V0 Y i j b).restrictScalars (X.O i), S⟩
end GlobalTheory.ExportFromInputs
end


