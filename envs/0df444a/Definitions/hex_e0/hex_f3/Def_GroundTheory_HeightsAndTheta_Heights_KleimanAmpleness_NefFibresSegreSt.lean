-- Prove2me | Definitions.hex_e0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_NefFibresSegreSt
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_NefFibresSegreSt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T23:12:59.031748+00:00
-- url     : https://prove2.me/theorems/e0f32f21-237f-4b63-a77d-9e06e390f320
-- title:
--   Nef Fibres Segre St
-- statement:
--   Definitions and structural lemmas for Nef Fibres Segre St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/NefFibresSegreSt.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_61.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_NefGenericDVRSt
import Theorems.hex_a4.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isModelOver_projectiveSpace_b39ad6b0fb36

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
def NefFibresSegre.Statement : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (K : Type) [Fintype K]
    [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (NumbersDVR.MRing ι O)) (d : ℕ)
    (β : K → ℤ), NumbersDVR.IsModelOver P d →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra O Ω) (_ : Algebra (FractionRing O) Ω)
      (_ : IsScalarTower O (FractionRing O) Ω) (N : ℕ) (x : Fin (N + 1) → Ω) (M : Kleiman.LineBundle O x),
      (Kleiman.NefAbove M.toSubSystem ((IsLocalRing.maximalIdeal O).map (C : O →+* Kleiman.Poly O N)) ↔
        IndefiniteRowSideFullHecke.Kleiman2.IsNefIdeal (IsLocalRing.ResidueField O) (NumbersDVR.specialIdeal P) β) ∧
      (Kleiman.Nef (M.toSubSystem.extend (FractionRing O)) ↔
        IndefiniteRowSideFullHecke.Kleiman2.IsNefIdeal (FractionRing O) (NumbersDVR.genFib P) β)
theorem NefFibresSegre.hyps :
    NumbersDVR.IsModelOver (⊥ : Ideal (NumbersDVR.MRing (fun _ : Unit => Fin 2) exO)) 1 :=
  NumbersDVR.isModelOver_projectiveSpace 1
example (h : NefFibresSegre.Statement) :=
  h exO Unit (fun _ => Fin 2) ⊥ 1 (fun _ => 1) NefFibresSegre.hyps
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


