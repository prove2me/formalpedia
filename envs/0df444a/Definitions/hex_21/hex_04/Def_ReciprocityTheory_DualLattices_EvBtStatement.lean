-- Prove2me | Definitions.hex_21.hex_04.Def_ReciprocityTheory_DualLattices_EvBtStatement
-- name    : ReciprocityTheory_DualLattices_EvBtStatement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T15:17:00.618918+00:00
-- url     : https://prove2.me/theorems/2104cdbd-63d3-49d3-906e-8b5a2fb6a5d2
-- title:
--   Ev Bt Statement
-- statement:
--   Definitions and structural lemmas for Ev Bt Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/EvBtStatement.lean

import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct IsLocalRing Matrix
namespace ReciprocityTheory.PGsh.Be2
open ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2
variable {R₀ : Type} [CommRing R₀]
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {B : BX R₀} {Tw : ATowerL R₀ p} {Dt : DualTower Tw}
  [Algebra ℤ_[p] (Tw.O : Type)] {Oe : Type} [CommRing Oe] [Algebra ℤ_[p] Oe] {σ : Oe ≃ₐ[ℤ_[p]] Oe}
  {cp : (Tw.O : Type)}
def EvBtStatement (D : Dat p g B Tw Dt Oe σ cp) : Prop :=
  ∀ (C : Type) [Field C] [Algebra (Tw.O : Type) C], ∀ k : Fin g, ∃ f ∈ D.evImg C, ∀ t : TT p g,
    ∃ r : (Tw.O : Type), algebraMap (Tw.O : Type) C
      ((D.H.Bt *ᵥ (algebraMap ℤ_[p] (Tw.O : Type) ∘ t)) k) - f (red p g t) =
        algebraMap (Tw.O : Type) C (p * r)
end ReciprocityTheory.PGsh.Be2


