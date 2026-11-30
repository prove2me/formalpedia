-- Prove2me | solution 1 for GlobalTheory.FrameCompatOfGerms.tr_VV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:07:38.659037+00:00
-- url     : https://prove2.me/submissions/dd6ada7b-36b7-4cff-8967-91ed85775d14

import Mathlib
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjBySmoothIsProperGeometricallyIntegral
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_7b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NilpotentSubOrigin
import Theorems.hex_2c.hex_b9.Thm_GlobalTheory_FrameCompatOfGerms_trunc_psJet
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap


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
open GlobalTheory GlobalTheory.FrameCompatOfGerms
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.H1 Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0}
variable {S : Type} [CommRing S] {x0 : Sp S ⟶ X0} {d n : ℕ} {x : ∀ m, jOG x0 d m 1 ⟶ t.G}
namespace GlobalTheory.FrameCompatOfGerms
theorem _root_.solution (m : ℕ) (y : (jOG x0 d m n).left) (f : PS S n d) :
    ((tr x0 d m n).left.stalkMap y).hom (VV (m + 1) ((tr x0 d m n).left y) f) = VV m y f := by
  refine (gs_stalkMap (tr x0 d m n).left y ⊤ trivial _).symm.trans ?_
  rw [VV, ← trunc_psJet m f]
  refine Eq.trans ?_ (cst_comp (𝟙 _) ((jetTrunc : Jet S (Fin n × Fin d) (m + 1) →ₐ[S] Jet S (Fin n × Fin d) m) :
    Jet S (Fin n × Fin d) (m + 1) →+* Jet S (Fin n × Fin d) m) y _)
  rw [Category.id_comp]; rfl
end GlobalTheory.FrameCompatOfGerms
