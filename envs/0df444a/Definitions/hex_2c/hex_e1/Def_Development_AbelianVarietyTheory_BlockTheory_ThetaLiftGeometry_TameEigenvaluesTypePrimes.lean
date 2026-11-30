-- Prove2me | Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TameEigenvaluesTypePrimes
-- name    : Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TameEigenvaluesTypePrimes
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T18:24:27.769937+00:00
-- url     : https://prove2.me/theorems/2ce1b9cc-404b-4f4b-bc26-e1f0b5ac12f7
-- title:
--   Tame Eigenvalues Type Primes
-- statement:
--   Definitions and structural lemmas for Tame Eigenvalues Type Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/TameEigenvaluesTypePrimes.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes
open Polynomial Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable (D : D7)
abbrev plBar (k : Fin 2) (v : D.nd.PlG k) : ValuationSubring D.nd.Om :=
  D.nd.plOm.1 (D.naut.plGw k v)
def Guard (σ : D.what₂.FT) (i : D.nd.Loc) (k : Fin 2) : Prop :=
  D.nd.goodRow σ ∧ D.ntypes.cuspidal σ ∧ D.what₂.isot (D.nd.j i) σ ≠ ⊥ ∧ D.nd.l i ≠ D.host.g k
def IsFrobAtType (k : Fin 2) (v : D.nd.PlG k) (φ : G D.host.E D.nd.Om) : Prop :=
  IsFrob (F := D.host.E) (plBar D k v) (normV (D.naut.plGw k v)) φ
def IsWildAtType (k : Fin 2) (v : D.nd.PlG k) (s : G D.host.E D.nd.Om) : Prop :=
  ∀ y : D.nd.Om, y ≠ 0 → (plBar D k v).valuation (s y / y - 1) < 1
def TameEigenvalues (σ : D.what₂.FT) (i : D.nd.Loc) (k : Fin 2) (v : D.nd.PlG k) : Prop :=
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  ((D.ntypes.rbar σ (D.nd.w i) (D.ntypes.tg k v) : GL (Fin D.R.r) _) :
      Matrix (Fin D.R.r) (Fin D.R.r)
        (Fb (D.what₂.places.resChar (D.nd.w i)) (D.what₂.places.resChar_prime (D.nd.w i)))).charpoly =
    ((Formalism.CyclotomicNorms.rootsBar (D.nd.lab k σ v)).map fun x =>
      X - C (D.ntypes.iota k v (D.nd.w i) (Formalism.CyclotomicNorms.primeToPart (D.nd.l i) x))).prod
def FrobConj (σ : D.what₂.FT) (i : D.nd.Loc) (k : Fin 2) (v : D.nd.PlG k)
    (φ : G D.host.E D.nd.Om) : Prop :=
  D.ntypes.rbar σ (D.nd.w i) (φ * D.ntypes.tg k v * φ⁻¹) =
    D.ntypes.rbar σ (D.nd.w i) (D.ntypes.tg k v) ^ D.host.g k
def TameGeneratorAtTypePrime : Prop :=
  ∀ (σ : D.what₂.FT) (i : D.nd.Loc) (k : Fin 2), Guard D σ i k → ∀ v : D.nd.PlG k,
    TameEigenvalues D σ i k v ∧ ∃ φ : G D.host.E D.nd.Om, IsFrobAtType D k v φ ∧ FrobConj D σ i k v φ
def TameAtTypePrimeStrong : Prop :=
  ∀ (σ : D.what₂.FT) (i : D.nd.Loc) (k : Fin 2), Guard D σ i k → ∀ v : D.nd.PlG k,
    (∀ s : G D.host.E D.nd.Om, IsWildAtType D k v s → D.ntypes.rbar σ (D.nd.w i) s = 1) ∧
    TameEigenvalues D σ i k v ∧
    ∀ φ : G D.host.E D.nd.Om, IsFrobAtType D k v φ → FrobConj D σ i k v φ
example (i : D.nd.Loc) : D.what₂.places.resChar (D.nd.w i) = D.nd.l i := D.nd.w_l i
end GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes
end


