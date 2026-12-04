-- Prove2me | Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineCert
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineCert
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T04:15:12.103309+00:00
-- url     : https://prove2.me/theorems/dfe4dae5-cfcf-5172-804a-b539ec85bdf8
-- title:
--   Line Cert
-- statement:
--   Definitions and structural lemmas for Line Cert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineCert.lean

import Mathlib
import Definitions.hex_db.hex_2b.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DRChainStdSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IwLevel
open GlobalTheory.UPel.HT
def HTIw.LineCert {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
    {A : Type} [CommRing A] {σ : R →+* A} {o : Obj b N (spMap σ)} {w : Ideal (𝓞 D.F)} (c : HTIw o w)
    (i : Fin D.a) (ε : A ⊗[ℤ] D.O) {a : 𝓞 D.F} (ha : a ∈ w) (f : A) : Prop :=
  ∀ j, ∃ s ∈ (c.drChain i ε ha).ω j, ∃ l : (c.drChain i ε ha).M j →ₗ[A] A, l s = f ∧
    ∀ z ∈ (c.drChain i ε ha).ω j, ∃ (n : ℕ) (r : A), f ^ n • z = r • s
end GlobalTheory.IwLevel


