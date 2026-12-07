-- Prove2me | solution 2 for GlobalTheory.AdTh.CcModel.ccIs_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:26:09.172534+00:00
-- url     : https://prove2.me/submissions/0f79949c-57cf-4419-9c41-159e67938bdc

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_6e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionary
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkings
import Definitions.hex_1e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibreUnitFrameUniformisation
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_42.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGenReads
import Theorems.hex_f2.hex_9b.Thm_GlobalTheory_AdTh_CcModel_exists_genReads
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.CcModel
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {θ : InfFam D} {V W : HSp D} {r : ℕ} {hr : W.rank = r} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E}
    {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {U : Unf Xo c σ r}
    {dict : GA D W → Σ k, Frame (U.X k).Ψ r} {mu : GA D W → ℂ} {x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ}
    {om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {f₀ : WO V W → ℂ} {cc cc' : U.Comp → ℂ}
namespace GlobalTheory.AdTh.CcModel
theorem _root_.solution (hσ : GoodEmb c σ) (hU : IsUnf U) (h1 : 1 ≤ r) (h : CcIs θ V W hr U dict mu x₀ om f₀ cc)
    (h' : CcIs θ V W hr U dict mu x₀ om f₀ cc') (g γ : GA D W) (hg : AtComp θ W hr U.X dict x₀ g γ)
    (hd : (dict g).2 ∈ (U.X (dict g).1).dom) (hu : IsUnitFr (U.X (dict g).1) (dict g).2) (w : WO V W)
    (hw : w.map (finPart D) = 0) (hne : om (1, γ * g) f₀ w ≠ 0) : cc (dict g).1 = cc' (dict g).1 := by
  obtain ⟨n, bas, idx, e, ϑ, hs, hi, hϑ, -⟩ := exists_genReads U hσ hU h1 (dict g).1 ⟨_, hd⟩ hu
  have e1 := h.2 g γ hg hd n bas idx e hs hi ϑ hϑ w hw
  have e2 := h'.2 g γ hg hd n bas idx e hs hi ϑ hϑ w hw
  rw [mul_assoc, mul_assoc] at e1 e2
  have hB := right_ne_zero_of_mul (e1 ▸ hne)
  exact mul_right_cancel₀ hB (e1.symm.trans e2)
end GlobalTheory.AdTh.CcModel
