-- Prove2me | Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeltaPsi
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeltaPsi
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T13:34:43.034433+00:00
-- url     : https://prove2.me/theorems/7b0c00ca-be87-5d52-806e-b61927159339
-- title:
--   Exists Delta Psi
-- statement:
--   Definitions and structural lemmas for Exists Delta Psi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsDeltaPsi.lean

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_f4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedConjugatePlaceUniformiser
import Definitions.hex_23.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFinWeil
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum Formalism.IndefR.Mult
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
namespace GlobalTheory.InertLoc
open Formalism.UG (intL IsUnramInv UJ GLint cT bc)
section Local
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {ϖ : L} {σ : L →+* L} {q : ℕ}
end Local
section CM
open GlobalTheory.PlaceComp GlobalTheory.SelfDualGenus GlobalTheory.InertDoubleCoset
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
end CM
section Host
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
abbrev LP (D : D7) (P : HeightOneSpectrum (𝓞 D.host.E)) : Type := P.adicCompletion D.host.E
variable {P : HeightOneSpectrum (𝓞 D.host.E)}
def Chart (e : AE D) (σ : LP D P →+* LP D P) (π : AE D →+* LP D P) : Prop :=
  (e * e = e ∧ cA D e = e ∧ infPart D e = 0) ∧ Function.Surjective π ∧ (∀ a, π a = 0 ↔ e * a = 0) ∧
    (∀ x : D.host.E, π (incA D x) = algebraMap D.host.E (LP D P) x) ∧ (∀ z, π (cA D z) = σ (π z)) ∧
    ∀ a, finPart D (e * a) ∈ intAE D ↔ π a ∈ intL (LP D P)
def Frame (V : HSp D) (e : AE D) (σ : LP D P →+* LP D P) (π : AE D →+* LP D P) (β : GL (Fin V.rank) (LP D P)) : Prop :=
  cT σ β.1 * V.gram.map (algebraMap D.host.E (LP D P)) * β.1 = 1 ∧
    ∀ y : Fin V.rank → AE D, (fun i => finPart D (e * y i)) ∈ LamHat V ↔
      ∀ i, ((β⁻¹).1 *ᵥ fun k => π (y k)) i ∈ intL (LP D P)
def GrpChart (V : HSp D) (e : AE D) (σ : LP D P →+* LP D P) (π : AE D →+* LP D P) (β : GL (Fin V.rank) (LP D P))
    (ι : UJ σ (1 : Matrix (Fin V.rank) (Fin V.rank) (LP D P)) →* GA D V) : Prop :=
  (∀ g, SuppF V e (ι g)) ∧ (∀ g, (Formalism.L2.Theta.mt V (ι g)).map π = β.1 * g.1.1 * (β⁻¹).1) ∧
    (∀ x, SuppF V e x → ∃ g, ι g = x) ∧ ∀ g, ι g ∈ KsphC V ∅ ↔ g.1 ∈ GLint (Fin V.rank) (intL (LP D P))
end Host
end GlobalTheory.InertLoc


