-- Prove2me | Definitions.hex_8b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
-- name    : Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:59:18.210817+00:00
-- url     : https://prove2.me/theorems/8b91f2bc-9763-4a07-9239-a36b9ecdffa4
-- title:
--   Prim An
-- statement:
--   Definitions and structural lemmas for Prim An, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/PrimAn.lean

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ArcCM
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) [StarRing (𝓞 E)]
def AbDat (A : AnArc (𝓞 E)) (DB : Datum H) (tyB : Fin A.gB → (E →+* ℂ)) (eB : DB.La ≃+ A.abelian₂) : Prop :=
  (∀ a z i, A.F a z i = tyB i (a : E) * z i) ∧ IsTypeFn H DB.p DB.q tyB ∧
    (∀ (a : 𝓞 E) x, eB (a • x) = A.FLam a (eB x)) ∧ (∀ x x', DB.EF x x' = A.Ef (eB x) (eB x')) ∧
    IsPeriod DB tyB (A.abelian₂.subtype.toAddMonoidHom.comp eB.toAddMonoidHom)
def PrimAn (A : AnArc (𝓞 E)) : Prop :=
  (∀ l, A.chi l = (-1) ^ A.Ef (A.FLam H.w0 l) l) ∧ ∀ x, (A.psi x : ℂ) = eTwoPi (A.T x (H.w0 • x))
omit [IsCMField E] [NumberField E] in

def NormAn (A : AnArc (𝓞 E)) (n : ℕ) : Prop :=
  (∀ y, n • A.ct y ∈ A.abelian₂) ∧
    ∀ y y', eTwoPi (A.T (n • y) (n • y')) * Complex.exp (Real.pi * A.H (n • A.ct y) (n • A.ct y')) = 1
end GlobalTheory.ArcCM


