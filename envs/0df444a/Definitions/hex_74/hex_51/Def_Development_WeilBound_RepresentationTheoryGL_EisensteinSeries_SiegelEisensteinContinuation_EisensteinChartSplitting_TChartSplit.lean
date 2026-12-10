-- Prove2me | Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
-- name    : Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T08:30:21.491486+00:00
-- url     : https://prove2.me/theorems/745108a3-85a5-5f62-b2d6-29940a1c70fc
-- title:
--   TChart Split
-- statement:
--   Definitions and structural lemmas for TChart Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinContinuation/EisensteinChartSplitting/TChartSplit.lean

import Definitions.hex_0a.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_SphericalEisensteinContinuation
import Definitions.hex_8f.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinResidues_AnisotropicGlobalForms_SectionTrace_SecOf
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal Matrix TensorProduct
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.EisCont GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine PositivityTheory.RgEis ResidueKilled.Tr
open GlobalTheory.Core.Rk.SWLaw (zeroSp)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PositivityTheory.RgEis.Sp
def ChartSplit : Prop :=
  ∀ (D : D7) (χ : (AE D)ˣ →* Circle) (T : HSp D) (r : ℕ) (d : HypDec T (zeroSp D) r)
    (L : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (a : GL (Fin T.rank) (AE D)),
    IsAdapted D.sp.cm.sig T.gram d.e d.e' L a → ∃ (ε : ℤˣ) (Φ : GA D T ≃ₜ* (adCM D.sp.cm.sig χ).U ε (Fin r)) (p : GlobalTheory.RegSW.stab d),
    (∀ g, g ∈ GQ T ↔ Φ g ∈ (adCM D.sp.cm.sig χ).uΓ ε (Fin r)) ∧
    (∀ g, g ∈ GlobalTheory.RegSW.stab d ↔ Φ g ∈ (adCM D.sp.cm.sig χ).uQ ε (Set.univ : Set (Fin r))) ∧
    (∀ k, k ∈ lev T L a ↔ Φ ((p : GA D T)⁻¹ * k * p) ∈ (adCM D.sp.cm.sig χ).uK ε (Fin r)) ∧
    (∀ q : GlobalTheory.RegSW.stab d, bdet (Sum.inl '' (Set.univ : Set (Fin r))) (Φ q).1 = Matrix.GeneralLinearGroup.det (GlobalTheory.RegSW.onX d q)) ∧
    ∀ x : (AE D)ˣ, (adCM D.sp.cm.sig χ).lg x = Real.log (absA D x)
def ContAd : Prop :=
  ∀ (D : D7) (T : HSp D) (r : ℕ) (d : HypDec T (zeroSp D) r) (L : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
    (a : GL (Fin T.rank) (AE D)), IsAdapted D.sp.cm.sig T.gram d.e d.e' L a → IsIwasawa (absDet d) (lev T L a) →
    ∀ (μ : (AE D)ˣ →* Circle) (b : ℕ), IsHeckeChar D μ → ResEta D μ b → ∀ (t s₁ : ℂ),
    ∀ φ ∈ indSpace (absDet d) (lev T L a) (detChar d μ) t,
      ContMod T fun s g => GlobalTheory.Eis.cosetSum (GlobalTheory.RegSW.stab d) (GQ T) (flatSec (absDet d) (lev T L a) φ s₁ s) g
def TContAd : Prop := CMGood → GrpTop → BdetLaw → ExtLaw → ParLaw → SgAll → ChartSplit → Scal → Div → ContAd
def TContSplit : Prop := ContAd → ContSplit
def TChartSplit : Prop := Dict → DictInf → ChartSplit
end PositivityTheory.RgEis.Sp


