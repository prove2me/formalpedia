-- Prove2me | Definitions.hex_cc.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMemSteps
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMemSteps
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T14:25:07.462975+00:00
-- url     : https://prove2.me/theorems/ccc694a4-936f-55a0-a407-127cbab1b84c
-- title:
--   RCocompact Pf Mem Steps
-- statement:
--   Definitions and structural lemmas for RCocompact Pf Mem Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RCocompactPfMemSteps.lean

import Mathlib
import Definitions.hex_ff.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPf
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
namespace Formalism.L2.SG.TermOp.Vanish
def MemIsomOf : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (g : GL (Fin X.B.I.n) X.B.I.E), g ∈ Formalism.UG.UJ (starRingEnd X.B.I.E) X.B.I.J →
    ∃ n : (VS D).V ≃ₗ[D.host.E] (VS D).V, n ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT ∧
      ∀ y, X.crd (n y) = (g : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) *ᵥ X.crd y
def MemFlagOf : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (Z : Matrix (Kap X) (Kap X) X.B.I.E)
    (n : (VS D).V ≃ₗ[D.host.E] (VS D).V), InPat (lvk X) 1 Z → (∀ y, X.crd (n y) = gE X Z *ᵥ X.crd y) →
    (∀ j, ∀ x ∈ Xflag (lf D (X.Fu u)) (j + 1), n x - x ∈ Xflag (lf D (X.Fu u)) j) ∧
      ∀ x ∈ orth (VS D) (Xsp (lf D (X.Fu u))), n x - x ∈ Xsp (lf D (X.Fu u))
def MemLatOf : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Λ : Submodule (𝓞 D.host.E) (VS D).V), Submodule.IsLattice D.host.E Λ →
    ∃ d : ℕ, 1 ≤ d ∧ ∀ (Z : Matrix (Kap X) (Kap X) X.B.I.E) (n : (VS D).V ≃ₗ[D.host.E] (VS D).V),
      InPat (lvk X) 1 Z → (∃ A : Matrix (Kap X) (Kap X) (𝓞 X.B.I.E), Z = (d : X.B.I.E) • A.map (fun a => (a : X.B.I.E))) →
      (∀ y, X.crd (n y) = gE X Z *ᵥ X.crd y) → Formalism.HermitianLatticesTheory.gmap n Λ = Λ
def MemConjOf : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (M : GL (Fin X.B.I.n) X.B.I.E), M ∈ Formalism.UG.UJ (starRingEnd X.B.I.E) X.B.I.J →
    (∀ Z : Matrix (Kap X) (Kap X) X.B.I.E, (↑M⁻¹ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) * gE X Z *
      (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) =
        gE X (Gr X (↑M⁻¹ : Matrix _ _ _) * Z * Gr X (M : Matrix _ _ _))) ∧
    (∀ Z : Matrix (Kap X) (Kap X) X.B.I.E, Zᴴ * JB X = -(JB X * Z) →
      (Gr X (↑M⁻¹ : Matrix _ _ _) * Z * Gr X (M : Matrix _ _ _))ᴴ * JB X =
        -(JB X * (Gr X (↑M⁻¹ : Matrix _ _ _) * Z * Gr X (M : Matrix _ _ _)))) ∧
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (d : ℕ) (A : Matrix (Kap X) (Kap X) (𝓞 X.B.I.E)),
      ∃ A' : Matrix (Kap X) (Kap X) (𝓞 X.B.I.E),
        Gr X (↑M⁻¹ : Matrix _ _ _) * (((c * d : ℕ) : X.B.I.E) • A.map (fun a => (a : X.B.I.E))) *
          Gr X (M : Matrix _ _ _) = (d : X.B.I.E) • A'.map (fun a => (a : X.B.I.E))
def MemPtOf : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Z : Matrix (Kap X) (Kap X) X.B.I.E) (n : (VS D).V ≃ₗ[D.host.E] (VS D).V),
    n ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT → (∀ y, X.crd (n y) = gE X Z *ᵥ X.crd y) →
    ∃ x : X.B.I.GA, RatLink X x n ∧ ∀ v, Mv X v x.1 = (cay (2 * D.R.rS + 2) Z).map (X.B.I.φ v)
end Formalism.L2.SG.TermOp.Vanish


