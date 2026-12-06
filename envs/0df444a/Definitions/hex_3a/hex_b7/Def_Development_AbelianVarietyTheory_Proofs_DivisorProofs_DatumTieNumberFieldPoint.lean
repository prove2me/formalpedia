-- Prove2me | Definitions.hex_3a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieNumberFieldPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieNumberFieldPoint
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:40:15.336394+00:00
-- url     : https://prove2.me/theorems/3ab7f344-c511-5471-bea9-5a6328d6db35
-- title:
--   Datum Tie Number Field Point
-- statement:
--   Definitions and structural lemmas for Datum Tie Number Field Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DatumTieNumberFieldPoint.lean

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_17.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankEqFinrankEigenInter
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichKernelRangeExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.PDivGroup Matrix TensorProduct NumberField CategoryTheory
namespace GlobalTheory.DetInv.PadicInclusionHoms
section Homs
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {Λ : Type} [CommRing Λ]
noncomputable abbrev padicIncl (p : ℕ) [Fact p.Prime] (Λ : Type) [CommRing Λ] : Λ →+* ℤ_[p] ⊗[ℤ] Λ :=
  (Algebra.TensorProduct.includeRight : Λ →ₐ[ℤ] ℤ_[p] ⊗[ℤ] Λ).toRingHom
end Homs
section Comparison₂
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C]
  [IsScalarTower ℤ_[p] O C] {Λ : Type} [CommRing Λ] [StarRing Λ] {P : Point p v O Λ}
  {ε : PreTilt O p} {h : ℕ} {D : Datum ε h (ℤ_[p] ⊗[ℤ] Λ)} {φ : P.V ≃ₗ[C] (Fin h → C)}
end Comparison₂
end GlobalTheory.DetInv.PadicInclusionHoms


