-- Prove2me | Definitions.hex_05.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerPullbackSectionExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerPullbackSectionExists
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:37:02.220613+00:00
-- url     : https://prove2.me/theorems/05c94b81-9ac2-4279-a9c3-35f9404c58fe
-- title:
--   Power Pullback Section Exists
-- statement:
--   Definitions and structural lemmas for Power Pullback Section Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerPullbackSectionExists.lean

import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
noncomputable section
namespace GlobalTheory.QuotSec
variable {X : Scheme.{0}}
abbrev rs {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) := (X.presheaf.map (homOfLE h).op).hom
def GenRel (P Q : LB X) (a : ∀ p₁ q, Γ(X, P.U p₁ ⊓ Q.U q)ˣ) : Prop :=
  ∀ p₁ q p₁' q', res (inf_le_left : (P.U p₁ ⊓ Q.U q) ⊓ (P.U p₁' ⊓ Q.U q') ≤ P.U p₁ ⊓ Q.U q) (a p₁ q) =
    res (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) :
        (P.U p₁ ⊓ Q.U q) ⊓ (P.U p₁' ⊓ Q.U q') ≤ P.U p₁ ⊓ P.U p₁') (P.g p₁ p₁') *
      (res (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right) :
        (P.U p₁ ⊓ Q.U q) ⊓ (P.U p₁' ⊓ Q.U q') ≤ Q.U q ⊓ Q.U q') (Q.g q q'))⁻¹ *
      res (inf_le_right : (P.U p₁ ⊓ Q.U q) ⊓ (P.U p₁' ⊓ Q.U q') ≤ P.U p₁' ⊓ Q.U q') (a p₁' q')
end GlobalTheory.QuotSec
namespace GlobalTheory.HomFixMat
end GlobalTheory.HomFixMat


