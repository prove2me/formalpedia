-- Prove2me | Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieLatticeCompatibility
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieLatticeCompatibility
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:35:35.739319+00:00
-- url     : https://prove2.me/theorems/eaeadf84-2c35-567a-a180-7e6e162a5661
-- title:
--   Datum Tie Lattice Compatibility
-- statement:
--   Definitions and structural lemmas for Datum Tie Lattice Compatibility, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DatumTieLatticeCompatibility.lean

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_43.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichKernelRangeExactStatement
import Definitions.hex_c4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFunctionalExtensionStatement
import Definitions.hex_ef.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieNumberFieldPointStatement
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenspacesOfRingHomsIndependent
import Definitions.hex_f5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMapsEigenspaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.PDivGroup Matrix TensorProduct NumberField CategoryTheory
namespace GlobalTheory.DetInv.Duality
section Abstract
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] {h q : ℕ}
end Abstract
section Datum
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] (C : Type) [Field C] [Algebra O C]
  {ε : PreTilt O p} {h : ℕ} {Γ : Type} [CommRing Γ] [Algebra ℤ_[p] Γ] (D : Datum ε h Γ)
end Datum
section Pt
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C NNReal} {O : Type}
  [CommRing O] [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] [Algebra ℤ_[p] C]
  [IsAlgClosed C] [CharZero C] (P : Point p v O Λ)
variable [Algebra ℤ_[p] O] [IsScalarTower ℤ_[p] O C]
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
  {ε : PreTilt O p} {h : ℕ} {Γ : Type} [CommRing Γ] [Algebra ℤ_[p] Γ] {P} {D : Datum ε h Γ}
  {j : Λ →+* Γ} {φ : P.V ≃ₗ[C] (Fin h → C)}
end Pt
end GlobalTheory.DetInv.Duality


