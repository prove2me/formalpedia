-- Prove2me | Definitions.hex_b7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpExistsEqAdd
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpExistsEqAdd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:29:40.091283+00:00
-- url     : https://prove2.me/theorems/b72e330f-1b7e-5774-ad91-99696fa9914a
-- title:
--   Op Exists Eq Add
-- statement:
--   Definitions and structural lemmas for Op Exists Eq Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/OpExistsEqAdd.lean

import Mathlib
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_90.hex_25.Def_ReciprocityTheory_DualLattices_ProdDvdOfIso
import Definitions.hex_62.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_LieMatrixCoordinates
import Definitions.hex_b4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotIsUnitNatCastOfIsLocalHom
import Definitions.hex_1c.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscriminantGramUnit
import Definitions.hex_73.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniqueMaximalAbovePlace
import Definitions.hex_17.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DifferentPowerUnramifiedIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField
namespace GlobalTheory.AvChartCompare
open GlobalTheory.IndefiniteRowSideFullHecke.SplitUnramifiedPlaces
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
def IsPrimeUnder (w : Place p R) (P : Ideal R) : Prop :=
  P.IsMaximal ∧ (p : R) ∈ P ∧ (P.map w.toOw).IsMaximal ∧
    ∀ Q : Ideal R, Q.IsMaximal → Q ≠ P → Q.map w.toOw = ⊤
def liftOw (w : Place p R) {S : Type} [CommRing S] (ψ : Op p R →+* S) (h : ψ w.e = 1) :
    w.Ow →+* S :=
  Ideal.Quotient.lift _ ψ (by
    intro z hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    simp [h])
namespace IsPrimeUnder
variable {w : Place p R} {P : Ideal R}
variable [IsDedekindDomain R] [CharZero R]
variable [Module.Finite ℤ R]
end IsPrimeUnder
end GlobalTheory.AvChartCompare


