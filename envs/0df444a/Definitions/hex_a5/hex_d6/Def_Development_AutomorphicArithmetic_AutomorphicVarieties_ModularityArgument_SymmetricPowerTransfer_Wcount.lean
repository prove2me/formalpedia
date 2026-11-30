-- Prove2me | Definitions.hex_a5.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_Wcount
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_Wcount
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:01:55.413171+00:00
-- url     : https://prove2.me/theorems/a5d6fc21-571d-55d3-a68b-0797b6fe9f6c
-- title:
--   Wcount
-- statement:
--   Definitions and structural lemmas for Wcount, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/Wcount.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Z.Sym
open MulAction
def gcount (H : Type) {Y : Type} [Group H] [MulAction H Y] (k : Y → ℂ) : ℂ :=
  ∑ᶠ o : orbitRel.Quotient H Y, k o.out / (Nat.card (stabilizer H o.out) : ℂ)
def wcount {T Y : Type} [Group T] [MulAction T Y] (C : Subgroup T) (k : Y → ℂ) : ℂ :=
  ∑ᶠ o : orbitRel.Quotient T Y, ((stabilizer T o.out).relIndex C : ℂ) * k o.out
def orb {T G : Type} [Group T] [Group G] (ι : T →* G) (C : Subgroup T) (θ : G →* G) (U : Subgroup G) (f : G → ℂ) (δ : G) : ℂ :=
  letI : MulAction T (G ⧸ U) := MulAction.compHom _ ι
  wcount C fun y : G ⧸ U => f (y.out⁻¹ * δ * θ y.out)
abbrev Etau (R : Type) [CommRing R] (τ : R) : Type := QuadraticAlgebra R (-1) τ
abbrev Lsq (R : Type) [CommRing R] (Δ : R) : Type := QuadraticAlgebra R Δ 0
example : gcount PUnit (fun _ : PUnit => (1 : ℂ)) = gcount PUnit (fun _ : PUnit => (1 : ℂ)) := rfl
end UpperTheory.V.Z.Sym


