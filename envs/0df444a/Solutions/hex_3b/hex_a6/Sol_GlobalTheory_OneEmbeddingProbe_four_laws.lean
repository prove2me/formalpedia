-- Prove2me | solution 1 for GlobalTheory.OneEmbeddingProbe.four_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:54:07.386841+00:00
-- url     : https://prove2.me/submissions/303f3c55-4202-4bcd-a2e1-ae9a5ce9e277

import Mathlib
import Definitions.hex_59.hex_2a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreExists
import Definitions.hex_49.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadQuot
import Definitions.hex_a2.hex_42.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_MemSSgtOfZeroOnDom
import Definitions.hex_e8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReadingLinearIndependentAndInjective
import Definitions.hex_27.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdelEqZeroOfOffDom
import Theorems.hex_ad.hex_f9.Thm_GlobalTheory_OneEmbeddingProbe_indep_of_isUnf
import Theorems.hex_9e.hex_7b.Thm_GlobalTheory_OneEmbeddingProbe_adelAut_of_dominant
import Theorems.hex_cc.hex_ae.Thm_GlobalTheory_OneEmbeddingProbe_meas_of_aut
import Theorems.hex_58.hex_b1.Thm_GlobalTheory_OneEmbeddingProbe_aeZero_of_aut
import Theorems.hex_c7.hex_fe.Thm_Formalism_L2_Pj_finVol_of_volTie
import Theorems.hex_46.hex_30.Thm_Formalism_L2_Pj_quotSupp_of
import Theorems.hex_4d.hex_ff.Thm_Formalism_L2_Pj_volPair_of_tie
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneEmbeddingProbe
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
variable (U : Unf Xo c σ r) {V : HSp D} {dict : GA D V → Σ k, Frame (U.X k).Ψ r} {mu : GA D V → ℂ}
  {Kf : Subgroup (GA D V)} {th : ∀ k, (U.X k).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {hr : V.rank = r}
namespace GlobalTheory.OneEmbeddingProbe
theorem _root_.solution (hS : Out.SecBaseChangeSt) (hU : IsUnf U)
    (hχ : ∀ a n, Dom a n → ∀ k, ∀ γ ∈ (U.X k).Γ, (U.X k).χ (laU U a n k) γ = 1)
    (hd : DictIsUnif V dict Kf th hr) (hm : MuUnit V dict mu) (hc : Continuous mu)
    (hL : ∀ g₀ : GA D V, ∃ N ∈ 𝓝 g₀, ∃ (k : U.Comp) (x : GA D V → Frame (U.X k).Ψ r), ContinuousOn x N ∧
      ∀ g ∈ N, x g ∈ (U.X k).dom ∧ ∃ γ ∈ (U.X k).Γ, dict g = ⟨k, lact γ (x g)⟩)
    (hT : VolTieG D) (hs : V.SigOK) :
    RdIndep1 U ∧ RdDomInj1 U ∧ AdelMeas1 U V dict mu ∧ AeDom1 U V dict mu :=
  have hA := adelAut_of_dominant U hχ hd hm hc hL
  ⟨(indep_of_isUnf hS U hU).1, (indep_of_isUnf hS U hU).2, meas_of_aut U hA,
    aeZero_of_aut U hA (quotSupp_of V (finVol_of_volTie hT V hs) (volPair_of_tie hT V hs)) hm hd⟩
end GlobalTheory.OneEmbeddingProbe
