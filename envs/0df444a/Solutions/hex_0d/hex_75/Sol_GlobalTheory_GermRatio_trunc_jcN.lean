-- Prove2me | solution 1 for GlobalTheory.GermRatio.trunc_jcN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:18:49.508585+00:00
-- url     : https://prove2.me/submissions/b9cdb13d-a55b-4655-85ba-35f48a39b377

import Mathlib
import Definitions.hex_4b.hex_95.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GCorCut
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValCongr
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameNStHolds
import Definitions.hex_ee.hex_68.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValCastProdAlong
import Theorems.hex_ea.hex_28.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_JetTr_jetCoef_trunc
import Theorems.hex_c0.hex_39.Thm_GlobalTheory_GermBasic_spMap_comp_eq
import Theorems.hex_98.hex_57.Thm_GlobalTheory_PowGerm_FrameN_coef_cpy
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PowGerm_FrameN_trunc_cpy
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GCorCut Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GermRatio
open GlobalTheory.BoxFamily GlobalTheory.PowGerm.FrameN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {V : Type} [CommRing V]
namespace GlobalTheory.GermRatio
theorem _root_.solution (F : Type) [Field F] [Algebra V F] (d n m : ℕ) (i : Fin n) :
    spMap ((jetTrunc : Jet F (Fin n × Fin d) (m + 1) →ₐ[F] Jet F (Fin n × Fin d) m) :
        Jet F (Fin n × Fin d) (m + 1) →+* Jet F (Fin n × Fin d) m) ≫ jcN V F d n (m + 1) i =
      jcN V F d n m i ≫ (GermD.ρT (𝟙 (Sp V)) d m).left := by
  rw [← coef_cpy, ← coef_cpy, ← Category.assoc, GermBasic.spMap_comp_eq, JetTr.jetCoef_trunc,
    ← GermBasic.spMap_comp_eq, Category.assoc, trunc_cpy, Category.assoc]
  rfl
end GlobalTheory.GermRatio
