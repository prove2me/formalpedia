-- Prove2me | Definitions.hex_7d.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VeryAmpleUnionSections
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VeryAmpleUnionSections
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:30:28.024369+00:00
-- url     : https://prove2.me/theorems/7d5b35a8-76aa-4bb4-8df2-63719b5297c7
-- title:
--   Very Ample Union Sections
-- statement:
--   Definitions and structural lemmas for Very Ample Union Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VeryAmpleUnionSections.lean

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
namespace GlobalTheory.CompanionTheory.VeryAmpleUnion
variable {R : Type} [CommRing R] {X : Scheme.{0}}
def ChartBy (f : X ⟶ Spec (CommRingCat.of R)) (H : LB X) (a : LB.Sec H) {m : ℕ}
    (s : Fin (m + 1) → LB.Sec H) : Prop :=
  IsAffineOpen (nonzeroLocus a) ∧
    ∃ r : Fin (m + 1) → Γ(X, nonzeroLocus a),
      (∀ j k, rs X (inf_le_right : nonzeroLocus a ⊓ H.U k ≤ H.U k) ((s j).f k) =
        rs X (inf_le_left : nonzeroLocus a ⊓ H.U k ≤ nonzeroLocus a) (r j) *
          rs X (inf_le_right : nonzeroLocus a ⊓ H.U k ≤ H.U k) (a.f k)) ∧
      Function.Surjective (MvPolynomial.eval₂Hom (cst f (nonzeroLocus a)) r)
end GlobalTheory.CompanionTheory.VeryAmpleUnion


