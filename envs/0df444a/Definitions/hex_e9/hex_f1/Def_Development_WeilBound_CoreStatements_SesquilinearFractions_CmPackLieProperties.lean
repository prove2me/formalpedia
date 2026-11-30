-- Prove2me | Definitions.hex_e9.hex_f1.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_CmPackLieProperties
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_CmPackLieProperties
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:50:35.068525+00:00
-- url     : https://prove2.me/theorems/e9f1f742-1b51-56de-9465-bba3d90a5c85
-- title:
--   Cm Pack Lie Properties
-- statement:
--   Definitions and structural lemmas for Cm Pack Lie Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/CmPackLieProperties.lean

import Definitions.hex_d0.hex_5c.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_IntegralLieModel
import Theorems.hex_a5.hex_62.Thm_PositivityTheory_Xgf_isogeny_decomposition_product
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
namespace PositivityTheory.Xgf.cm_lie_model_action
open PositivityTheory.Xgf.isogeny_decomposition_product
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty} {i : Fin FU.n}
  {Z : ∀ b : Bool, Curve0 H (sgnRt H b)} {P : (FU.Di i).La →+ (Fin g → ℂ)} {hP : IsPeriod (FU.Di i) ty P}
def ImageIff (X : CMPack Z c FU i hP) : Prop := ∀ b a u, X.IsImage b a u ↔ u = (Mm X).pt (lam X b a)
def LamSmul (X : CMPack Z c FU i hP) : Prop := ∀ b (s : 𝓞 E) a, lam X b (s • a) = ρm X s (lam X b a)
def LamAdd (X : CMPack Z c FU i hP) : Prop := ∀ b a a', lam X b (a + a') = lam X b a + lam X b a'
def LamRt (X : CMPack Z c FU i hP) : Prop :=
  ∀ b (s : X.K) a, (s : ℂ) = sgnRt H b → ρm X H.rt (lam X b a) = s • lam X b a
def CMVecIff (X : CMPack Z c FU i hP) : Prop :=
  ∀ b (τ : E →+* ℂ) a v, X.IsCMVec b τ a v ↔ v = (Mm X).pt (HT.eigProj (ρm X) (X.β.comp (tauE c τ)) (lam X b a))
end PositivityTheory.Xgf.cm_lie_model_action
namespace PositivityTheory.Xgf
end PositivityTheory.Xgf
end


