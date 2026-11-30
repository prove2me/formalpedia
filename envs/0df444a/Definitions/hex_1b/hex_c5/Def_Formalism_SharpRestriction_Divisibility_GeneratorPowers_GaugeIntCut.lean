-- Prove2me | Definitions.hex_1b.hex_c5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeIntCut
-- name    : Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeIntCut
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T20:57:08.047534+00:00
-- url     : https://prove2.me/theorems/1bc55d44-1026-5084-aae0-9d76ec1f9300
-- title:
--   Gauge Int Cut
-- statement:
--   Definitions and structural lemmas for Gauge Int Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/GaugeIntCut.lean

import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_ec.hex_d8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GermExCut
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_57.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonB
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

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
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.GaugeIntCut
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB Formalism.L2.Pj
def IntBelow (T : CDVR) (g : ℕ) {σ : Type} (f : MvPowerSeries σ T.Fr) : Prop :=
  ∀ m : σ →₀ ℕ, m.degree < g → coeff m f ∈ (algebraMap T.V T.Fr).range
def SmallUnits (T : CDVR) (g : ℕ) : Prop := ∀ n : ℕ, 0 < n → n < g → IsUnit ((n : ℕ) : T.V)
def ExpLogIntSt : Prop :=
  ∀ (T : CDVR) (g : ℕ), SmallUnits T g → ∀ {σ : Type} [Fintype σ] (f : MvPowerSeries σ T.Fr),
    (constantCoeff f = 0 → IntBelow T g f → IntBelow T g (PowerSeries.subst f (PowerSeries.exp T.Fr))) ∧
    (constantCoeff f = 1 → IntBelow T g f → IntBelow T g (PowerSeries.subst (f - 1) (PowerSeries.log T.Fr)))
def LawLogIntSt : Prop :=
  ∀ (T : CDVR) (g : ℕ), SmallUnits T g → ∀ (d : ℕ) (G : FGLaw T.V d) (ℓ : Pt T.Fr 1 d),
    (∀ i, constantCoeff (ℓ i) = 0) → dLin ℓ = 1 →
    comp1 ℓ ((FBMap.mapG (algebraMap T.V T.Fr) G).add (pt T.Fr (n := 2) d 0) (pt T.Fr (n := 2) d 1)) =
      comp1 ℓ (pt T.Fr (n := 2) d 0) + comp1 ℓ (pt T.Fr (n := 2) d 1) →
    (∀ i, IntBelow T g (ℓ i)) ∧ ∀ ε : Pt T.Fr 1 d, IsInvPair ε ℓ → ∀ i, IntBelow T g (ε i)
def EvIntSt : Prop :=
  ∀ (T : CDVR) (g : ℕ) {d m n : ℕ} (a : Fin m → Pt T.Fr n d) (f : PS T.Fr m d), (∀ j i, constantCoeff (a j i) = 0) →
    (∀ j i, IntBelow T g (a j i)) → IntBelow T g f → IntBelow T g (ev a f)
end Formalism.MainNotions.ModuliIntegralCharts.H1.GaugeIntCut


