-- Prove2me | Definitions.hex_77.hex_39.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AgreementOfOrders
-- name    : Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AgreementOfOrders
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:36:27.973363+00:00
-- url     : https://prove2.me/theorems/7739e7db-8a47-5036-b673-3dac9130f608
-- title:
--   Agreement Of Orders
-- statement:
--   Definitions and structural lemmas for Agreement Of Orders, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/AgreementOfOrders.lean

import Mathlib
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_ba.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegularityR2Quotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.AgreementOfOrders
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
def ptK (q : QPt Xo c) : Sp q.T.Fr ⟶ Xo.XF c :=
  letI := q.ι.toAlgebra
  pullback.lift q.y.1.x (spMap q.ι) (by
    rw [q.y.1.x_over, sOf, ← Spec.map_comp]
    rfl)
def LiesOn (Z : Comp Xo c) (q : QPt Xo c) : Prop :=
  ∀ p : Sp q.T.Fr, ptK q p ∈ (Z : Set (Xo.XF c))
def OrdersAgree (h : GenFrEx Xo c) (Z : Comp Xo c) (ord : WTZ E → AC Z → ℤ) (q : QPt Xo c) : Prop :=
  ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), ∀ f ∈ sec Xo c a n,
    (evC h Z f ≠ 0 → ordQ Xo c q f = (((ord (wtZ a n) (valC h a n f Z) : ℤ) : ℝ) : EReal)) ∧
    (evC h Z f = 0 → ordQ Xo c q f = ⊤)
def OrdTieTriv [Fintype (Comp Xo c)] (h : GenFrEx Xo c)
    (d : Data c.F (Comp Xo c) (fun Z => Om Z) (WTZ E) (fun Z => AC Z)) : Prop :=
  ∀ (Z : Comp Xo c) (v : AddValuation (Om Z) (WithTop ℤ)), d.admitted Z v → IsTrivOn c.F v →
    ∃ q : QPt Xo c, LiesOn Z q ∧ OrdersAgree h Z (d.ord Z v) q
end GlobalTheory.IndefiniteRowSideFullHecke.AgreementOfOrders


