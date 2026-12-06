-- Prove2me | Definitions.hex_53.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeSpan
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeSpan
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:58:55.316531+00:00
-- url     : https://prove2.me/theorems/53a98e8f-8800-5d23-a6b5-6a2f9c237299
-- title:
--   Hodge Tate Lattice Span
-- statement:
--   Definitions and structural lemmas for Hodge Tate Lattice Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateLatticeSpan.lean

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteDualNumber
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilCharSurjectiveAndMapRangeAl
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompHt.DualHT
section
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v O Λ)
def omLin {n : ℕ} (e : (Fin n → O) ≃ LieG P.Gt) (he1 : ∀ x y, e (x + y) = lieAdd (e x) (e y))
    (he2 : ∀ (a : O) x, e (a • x) = AvDefs.lieScale P.Gt a (e x)) (F : omega P.Gt) :
    (Fin n → O) →ₗ[O] O where
  toFun x := F.1 (e x)
  map_add' x y := by rw [he1]; exact omega_lieAdd F _ _
  map_smul' a x := by rw [he2]; exact omega_lieScale F a _
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
variable [IsAlgClosed C] [CharZero C] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C]
end
end GlobalTheory.CompHt.DualHT


