-- Prove2me | Definitions.hex_98.hex_01.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExists
-- name    : Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExists
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:56:18.457648+00:00
-- url     : https://prove2.me/theorems/9801997d-0465-5a21-8102-7eb8eb0034fd
-- title:
--   Good Tower Exists
-- statement:
--   Definitions and structural lemmas for Good Tower Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/TowerExistence/GoodTowerExists.lean

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Theorems.hex_0a.hex_c1.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_bad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Top
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
def GoodTowerExists : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l)
    (l : Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) [DecidableEq (CMType H)],
    IsGlobal Xo l c Y → SplitComps Y → 1 ≤ D.p → 1 ≤ D.q →
      ∃ T : RootTower (CMType H) (D.p + D.q), Nonempty (GoodOrigin Y T)
def VolumeTheorem : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (H : Host E) (D : Datum H)
      (Xo : ∀ l : Level H, Moduli D l) (l : Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F))
      [DecidableEq (CMType H)] (T : RootTower (CMType H) (D.p + D.q)) (II : IntersectionSystem),
      IsGlobal Xo l c Y → Nonempty (GoodOrigin Y T) → IsFullIntersectionSystem II → 1 ≤ D.q →
      3 * D.q + 1 ≤ D.p + D.q → T.bad.card ≤ 4 * Fintype.card (CMType H) * (D.p + D.q) ^ 2 →
        T.Proportional ∧ T.VolEq ∧ T.T1 II ∧ T.ThmB II (hhFl (CMType H) (D.p + D.q) II) ∧
          T.T2 II C (hostRd E) (hostLval H) ∧ T.MeanSlope II C (hostRd E) (hostLval H)
end GlobalTheory.CompanionTheory.Ar.Top


