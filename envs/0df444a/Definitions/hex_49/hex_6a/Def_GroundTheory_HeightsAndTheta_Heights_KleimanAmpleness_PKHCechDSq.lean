-- Prove2me | Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDSq
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDSq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:21:07.534628+00:00
-- url     : https://prove2.me/theorems/496a7fe7-4154-5435-a083-c1f4e5f119b9
-- title:
--   PKHCech DSq
-- statement:
--   Definitions and structural lemmas for PKHCech DSq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace KHCechDSq
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
def rem (I : ∀ k, Finset (ι k)) (p : Σ k, ι k) : ∀ k, Finset (ι k) :=
  fun l => (I l).filter fun j => (⟨l, j⟩ : Σ k, ι k) ≠ p
def sg (I : ∀ k, Finset (ι k)) (p : Σ k, ι k) : ℤ := KH.faceSign I p.1 p.2
variable (S : Type) [CommRing S] (M : Type) [AddCommGroup M] [Module (MRingOver S ι) M]
def val (n : ℕ) (φ : KH.CechC S ι M n) (X : ∀ k, Finset (ι k)) : LocalizedModule (KH.cellMon S X) M :=
  if h : (∀ l, (X l).Nonempty) ∧ ∑ l, ((X l).card - 1) = n then φ ⟨X, h⟩ else 0
def pairTerm (n : ℕ) (φ : KH.CechC S ι M n) (I : ∀ k, Finset (ι k)) (p q : Σ k, ι k) :
    LocalizedModule (KH.cellMon S I) M :=
  if (∀ l, (rem (rem I p) q l).Nonempty) ∧ ∑ l, ((rem (rem I p) q l).card - 1) = n then
    (sg I p * sg (rem I p) q) • KH.cellRes S M (rem (rem I p) q) I (val S M n φ (rem (rem I p) q)) else 0
end KHCechDSq
end
end GroundTheory.Heights₂.Heights.Kleiman


