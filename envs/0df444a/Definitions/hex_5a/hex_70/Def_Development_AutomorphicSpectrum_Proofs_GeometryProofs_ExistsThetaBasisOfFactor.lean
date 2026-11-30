-- Prove2me | Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:01:14.907531+00:00
-- url     : https://prove2.me/theorems/5a7048e5-db5d-46c5-9fbe-3608063a4ffa
-- title:
--   Exists Theta Basis Of Factor
-- statement:
--   Definitions and structural lemmas for Exists Theta Basis Of Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsThetaBasisOfFactor.lean

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.SecTheta
section Charts
variable {X Y : Scheme.{0}}
end Charts
section Frames
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
def lp (x : 𝟙_ (Over (Sp ℂ)) ⟶ A) : Sp ℂ ⟶ (A.hom ⁻¹ᵁ ⊤).toScheme :=
  IsOpenImmersion.lift (A.hom ⁻¹ᵁ ⊤).ι x.left (by
    rw [Scheme.Opens.range_ι]
    intro _ _
    trivial)
variable (u : HolUnif A L g)
variable {u}
end Frames
end GlobalTheory.CompanionTheory.Ar.SecTheta


