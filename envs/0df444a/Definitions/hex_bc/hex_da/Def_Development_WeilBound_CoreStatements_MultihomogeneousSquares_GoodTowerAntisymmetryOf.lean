-- Prove2me | Definitions.hex_bc.hex_da.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_GoodTowerAntisymmetryOf
-- name    : Development_WeilBound_CoreStatements_MultihomogeneousSquares_GoodTowerAntisymmetryOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T05:45:12.148007+00:00
-- url     : https://prove2.me/theorems/bcda3d76-bc11-5989-be12-d81211faf320
-- title:
--   Good Tower Antisymmetry Of
-- statement:
--   Definitions and structural lemmas for Good Tower Antisymmetry Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/GoodTowerAntisymmetryOf.lean

import Definitions.hex_1a.hex_5e.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_ChooseTwoAdd
import Definitions.hex_4c.hex_b6.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SqOf
import Definitions.hex_19.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AntisymmetryStatement
import Definitions.hex_8e.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AgreementPositiveStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SquareStatements
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
def GoodTowerAntisymmetry : Prop :=
  Cmp.CmpSt → Given → Out.WeilSt →
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l)
    (l : Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) [DecidableEq (CMType H)]
    (T : RootTower (CMType H) (D.p + D.q)) (o : GoodOrigin Y T) (II : IntersectionSystem),
    o.Extra → IsFullIntersectionSystem II → 1 ≤ D.p → 1 ≤ D.q → T.I8 II (hhFl (CMType H) (D.p + D.q) II)
end SquareStatements


