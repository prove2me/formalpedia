-- Prove2me | Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtFJQOver
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtFJQOver
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:24:44.034476+00:00
-- url     : https://prove2.me/theorems/3fc6c7f3-b9d7-51d5-b6b9-1ce4e33e7630
-- title:
--   Pt FJQOver
-- statement:
--   Definitions and structural lemmas for Pt FJQOver, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PtFJQOver.lean

import Mathlib
import Definitions.hex_9c.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordAtConstMulIff
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open ReciprocityTheory.ChartRestriction.G.FD
namespace GlobalTheory.ShFam.Horiz
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
def frameCast {Z : Model Xo c β} {R : Type} [CommRing R] {φ : c.F →+* R} {x x' : Sp R ⟶ Z.X} (h : x = x')
    (g : EigFrame Z φ x) : EigFrame Z φ x' := h ▸ g
theorem ptF_jQ_over (Z : Model Xo c β) {σ : c.F →+* ℂ} (P : FrPt Xo c (CAt σ)) :
    (GlobalTheory.AllWt.ptF (S := CAt σ) P ≫ Z.jQ) ≫ genStr Z = spMap σ := by
  rw [Category.assoc, Z.jQ_over]
  exact pullback.lift_snd _ _ _
def cxOf (Z : Model Xo c β) {σ : c.F →+* ℂ} (P : FrPt Xo c (CAt σ)) : CxFr Z σ :=
  ⟨⟨GlobalTheory.AllWt.ptF (S := CAt σ) P ≫ Z.jQ, ptF_jQ_over Z P⟩,
    frameCast (φ := σ) (Category.assoc _ _ _).symm (frameOf (R := CAt σ) Z P)⟩
end GlobalTheory.ShFam.Horiz


