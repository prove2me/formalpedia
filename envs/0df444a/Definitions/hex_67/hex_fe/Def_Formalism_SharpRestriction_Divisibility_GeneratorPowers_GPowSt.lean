-- Prove2me | Definitions.hex_67.hex_fe.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowSt
-- name    : Formalism_SharpRestriction_Divisibility_GeneratorPowers_GPowSt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T16:36:34.779091+00:00
-- url     : https://prove2.me/theorems/67fee2f6-87e9-4380-b7fb-5c2ee4f6d896
-- title:
--   GPow St
-- statement:
--   Definitions and structural lemmas for GPow St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/GPowSt.lean

import Definitions.hex_06.hex_af.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LemmaBStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
def PowOActSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (t : SAB H (Sp V)) (P : PELUnif (maximalIdeal V) t)
    (n : ℕ) (D' : DegData V (maximalIdeal V)) (pD : IsPowDeg D'.toPre P.D.toPre n),
    letI := H.starRing
    ∃ M : Module (𝓞 E) D'.toPre.X,
      letI := M
      ∃ oD' : D'.toPre.OAct (𝓞 E),
        (∀ (a : 𝓞 E) (x : D'.toPre.X) (i : Fin n), pD.xe (a • x) i = a • pD.xe x i) ∧
        ∀ (a : 𝓞 E) (i : Fin n), oD'.onB.act a ≫ pD.pw.pr i = pD.pw.pr i ≫ P.oD.onB.act a
end Formalism.MainNotions.ModuliIntegralCharts.H1


