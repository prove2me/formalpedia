-- Prove2me | Definitions.hex_d2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfBoundOnSets
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfBoundOnSets
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T07:42:14.265403+00:00
-- url     : https://prove2.me/theorems/d21897de-fc8c-54fb-a559-751bcb0b5c91
-- title:
--   Residual Bound Of Bound On Sets
-- statement:
--   Definitions and structural lemmas for Residual Bound Of Bound On Sets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualBoundOfBoundOnSets.lean

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualBoundAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open GlobalTheory.IndefiniteRowSideFullHecke.ResidualBoundAdmissible
namespace GlobalTheory.TwSys.ResidualCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (bkP : BKPh X)
def AtLevel₁ (i : X.Tw) (T : Set (X.Sig i)) (R n M : ℕ) : Prop :=
  ∀ H S d, AdmFam X i M H S d → ∀ z, IsTameInertiaElementAtTwistPrime X i z → ∀ (H' : Subgroup (GE N)), IsOpen (H' : Set (GE N)) → H'.Normal →
    ∀ A : Finset (PlE D.host), ∃ P : Fin R ⊕ Fin R → PlE D.host,
      SlopeTestRemainingChoices X i M A P (fun q => d (P q)) ∧ Steps X i M H' z P (fun q => d (P q)) ∧
      ∀ s ∈ T, ∀ Q, IsQ P Q → ∀ (a : ℕ) (Φ : Matrix (Fin a) (Fin a) (abelian₂ X i M (Fin R ⊕ Fin R))),
        Computes bkP i s M (fun q => d (P q)) Q Φ → ∀ F, toLam X i M (Fin R ⊕ Fin R) F = Φ.det →
        ∃ m : Fin R ⊕ Fin R →₀ ℕ, m.degree ≤ n ∧ IsDiscreteValuationRing.addVal (X.O0 i) (F.coeff m) ≤ 0
def AtLevel₂ (i : X.Tw) (T : Set (X.Sig i)) (R n M : ℕ) : Prop :=
  ∀ (H : Subgroup (GE N)) (S : Finset (PlE D.host))
    (d : PlE D.host → (GE N →* Multiplicative (ZMod (X.l i ^ M)))), AdmFam X i M H S d →
    ∀ z : GE N, IsTameInertiaElementAtTwistPrime X i z →
    ∀ H' : Subgroup (GE N), IsOpen (H' : Set (GE N)) → H'.Normal →
    ∀ A : Finset (PlE D.host),
      ∃ (P : Fin R ⊕ Fin R → PlE D.host) (Q : Finset (PlE D.host)),
        (∀ q, AdmPl H S (P q)) ∧
        SlopeTestRemainingChoices X i M A P (fun q => d (P q)) ∧
        Steps X i M H' z P (fun q => d (P q)) ∧
        IsQ P Q ∧
        ∀ s ∈ T, ∀ (a : ℕ) (Φ : Matrix (Fin a) (Fin a) (abelian₂ X i M (Fin R ⊕ Fin R))),
          Computes bkP i s M (fun q => d (P q)) Q Φ → OrdLE X i M (Fin R ⊕ Fin R) n Φ.det
end GlobalTheory.TwSys.ResidualCompare
end


