-- Prove2me | Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
-- name    : Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:31:12.431488+00:00
-- url     : https://prove2.me/theorems/e1ec1b0a-2033-454c-b9cd-c6de2ebdd8d6
-- title:
--   FBId Ad
-- statement:
--   Definitions and structural lemmas for FBId Ad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/FBIdAd.lean

import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Definitions.hex_ec.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ChartSer
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.TB.Canon Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdPh
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
variable {S : Type} [CommRing S] {d n n' k : ℕ} (m : ℕ)
def jQ (b : Fin k → Q S d n) : Jet S (Fin k × Fin d) m →ₐ[S] Jet S (Fin n × Fin d) m :=
  jetMap (fun s => psTrunc m ((b s.1).1 s.2)) fun s => FBIdJet.psTrunc_mem_orig m _ ((b s.1).2 s.2)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0} {x0 : Sp S ⟶ X0}
  (x : ∀ m, jOG x0 d m 1 ⟶ t.G)
def PP (u : Q S d n) : jOG x0 d m n ⟶ t.G := homAt x0 (jQ m ![u]) ≫ x m
def VV (y : (jOG x0 d m n).left) (f : PS S n d) : (jOG x0 d m n).left.presheaf.stalk y :=
  cst (𝟙 (Sp (Jet S (Fin n × Fin d) m))) y (psJet m f)
variable {m} {y : (jOG x0 d m n).left} {J : ((jOG x0 d m n).left ⟶ t.G.left) → t.PP.L.ι} (hJ : Good t.PP.L y J)
def ee (e : ∀ m, FrTyG t x0 d x m) (y : (jOG x0 d m n).left) (J : ((jOG x0 d m n).left ⟶ t.G.left) → t.PP.L.ι)
    (u v : Q S d n) : ((jOG x0 d m n).left.presheaf.stalk y)ˣ :=
  val (L := t.PP.L) (φ := cφG t ![jptG t x0 d x m (0 : Fin 2), jptG t x0 d x m (1 : Fin 2)]) (ε := cε 2) (e m)
    (homAt x0 (jQ m ![u, v])).left y J
section Dict
variable {G : FGLaw S d} {A : Germ.OAct (𝓞 E) G} {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber S) ⟶ t.G.left)}
  {uvec : κ → Fin d → S} {x} (hc : IsChartG t x0 d G.F A.act tg uvec x)
variable (G) in

abbrev FQ : Q S d 2 := ⟨G.F, G.const⟩
variable (A) in

abbrev AQ (a : 𝓞 E) : Q S d 1 := ⟨A.act a, A.const a⟩
include hc
omit hc
variable {e : ∀ m, FrTyG t x0 d x m} {ph1 ph2 : PS S 3 d} {sy : PS S 2 d} {ad : 𝓞 E → PS S 2 d}
  (hf : IsFrameG t x0 d x G.F A.act ph1 ph2 sy ad e)
include hJ
include hf
end Dict
section Law
variable {G : FGLaw S d} {A : Germ.OAct (𝓞 E) G}
end Law
end Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd


