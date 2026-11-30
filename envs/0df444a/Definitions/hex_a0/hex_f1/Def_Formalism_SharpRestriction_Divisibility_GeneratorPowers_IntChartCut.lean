-- Prove2me | Definitions.hex_a0.hex_f1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartCut
-- name    : Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartCut
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T12:40:53.508609+00:00
-- url     : https://prove2.me/theorems/a0f18c84-6897-44a0-acc5-eb4713742c4c
-- title:
--   Int Chart Cut
-- statement:
--   Definitions and structural lemmas for Int Chart Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/IntChartCut.lean

import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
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
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (FGLaw)
def ChartDataGSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X0 : Scheme.{0}) (t : SAB H X0)
    (S : Type) [CommRing S] [IsLocalRing S] (x0 : Sp S ⟶ X0) {κ : Type} [Fintype κ]
    (tg : κ → (Sp (DualNumber S) ⟶ t.G.left)),
    (∀ ℓ, IsTanAtG t x0 (tg ℓ)) →
    (∀ w, IsTanAtG t x0 w →
      ∃! a : κ → S, IsCombAtG t x0 (m := Fintype.card κ)
        (fun i => tg ((Fintype.equivFin κ).symm i)) (fun i => a ((Fintype.equivFin κ).symm i)) w) →
    ∃ (d : ℕ) (G : FGLaw S d) (A : Germ.OAct (𝓞 E) G) (uvec : κ → Fin d → S) (x : ∀ m, jOG x0 d m 1 ⟶ t.G),
      d = Fintype.card κ ∧ (∀ ℓ (j : Fin d), uvec ℓ j = if (j : ℕ) = (Fintype.equivFin κ ℓ : ℕ) then 1 else 0) ∧
      IsChartG t x0 d G.F A.act tg uvec x
end Formalism.MainNotions.ModuliIntegralCharts.H1


