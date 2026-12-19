-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_GlueP__xlaws_661d6c0640f9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T05:49:12.872363+00:00
-- url     : https://prove2.me/submissions/e6896227-596c-48d2-a808-19a9033f62e4

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtMapP
import Definitions.hex_d6.hex_8b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_PairingFirstChernValue
import Definitions.hex_74.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_LimOneEx
import Definitions.hex_9f.hex_be.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernCompatGlue
import Definitions.hex_ec.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernClassUnique
import Definitions.hex_cd.hex_d1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_EtaleMapFirstChern
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
import Definitions.hex_df.hex_8a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_LimOneExAlt
import Theorems.hex_5b.hex_50.Thm_P2M_CrystallineSemistableComparison_GlueP__one_ex_31ae00fa4aee
import Theorems.hex_ae.hex_3e.Thm_P2M_CrystallineSemistableComparison_GlueP__b_one_99d3febe449b
import Theorems.hex_0d.hex_a3.Thm_P2M_CrystallineSemistableComparison_GlueP__b_cup_17fbe9bd4c94
import Theorems.hex_93.hex_f7.Thm_P2M_CrystallineSemistableComparison_GlueP__cup_ex_e674c921fe8c
import Theorems.hex_79.hex_21.Thm_CrystallineSemistableComparison_AdicCoh_cup_ex
import Theorems.hex_56.hex_30.Thm_CrystallineSemistableComparison_GlueLim_cup_ex
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_41.hex_a1.Thm_P2M_CrystallineSemistableComparison_GlueL__cup_ex_18760caccdef
import Theorems.hex_3a.hex_6b.Thm_P2M_CrystallineSemistableComparison_GlueL__first_chern_class_unique_e83006a584fd
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueP'
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (Amp : ∀ M : Model l K, E.LineData M.X → Prop)
variable (r : Res l K) (ζ : E.Roots l) (μ : r.Cup)
namespace CrystallineSemistableComparison.GlueP'
theorem _root_.solution (hR : E.RIn l) (hU : E.FirstChernUniqueEtale) (hCH : B.CompatH l) (hMain : B.Main l) (hC : B.Compat l) (h1 : B.FirstChernCompatible l)
    (e : E.EtFam l K) (he : e.Good) (hone : ∀ (M : Model l K) n, e M n 0 (GlobalTheory.EtC.one (l ^ n) _) = CH.oneH _)
    (hc1 : ∀ (M : Model l K) D v, HT.IsEtaleFirstChernUntwisted ζ D v → E.IsFirstChernClassOfLineBundle M.p (okToOC l K) D (e.tMul M v))
    (F : FMap Model.Sm r.perC r.iso (dat Amp) (datPull Amp)) (hF : FPlus (r.xmid ζ μ Amp) F) :
    XLaws (r.xmid ζ μ Amp) (GlueE.emap Amp e he) (GlueB'.bmap Amp hMain hC h1) (GlueB'.bphi Amp hMain hC h1) F where
  e_one := fun {M} _ _ v hv n => (congrArg (e M n 0) (hv n)).trans (hone M n)
  etale_firstChern := fun {M} _ _ L v hv => hc1 M L.1 v hv
  first_chern_class_unique := fun {M} _ _ L x y hx hy => Subtype.ext (hU l hR (OK l K) M.X M.p (okToOC l K) L.1 L.2.1 _ _ hx hy)
  one_ex := fun {M} _ _ => one_ex hCH M
  cup_ex := fun {M} _ _ _ _ x y => cup_ex hCH M x y
  first_chern_class_exists := fun {M} a hM L => (hF.first_chern_class_exists a hM L).1
  β_one := fun {M} _ _ x hx => b_one hC M x hx
  β_cup := fun {M} _ _ _ _ x y z hz => b_cup hC M x y z hz
  beta_firstChern := fun {M} _ _ L x hx => h1 M.p (okToOC l K) true L.1 _ hx
  ψ_one := fun {M} a hM x y hx hy f => hF.one a hM x y hx hy f
  ψ_cup := fun {M} a hM _ _ x y z hz _ _ b b' f => hF.cup a hM x y z hz b b' f
  psi_firstChern := fun {M} a hM L x y hx hy f => hF.c1 a hM L x y hx hy f
end CrystallineSemistableComparison.GlueP'
