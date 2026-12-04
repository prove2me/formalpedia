-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.TameConj.cA_mem_idealHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:09:13.109841+00:00
-- url     : https://prove2.me/submissions/d8eb0feb-499e-403c-8120-f8ff2feecadd

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProduct
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GeoActCompare_TameConj_bar_coe
import Theorems.hex_7f.hex_e8.Thm_GlobalTheory_GeoActCompare_TameConj_sigR_mem_intAE
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_8d.hex_12.Thm_GlobalTheory_IdemSupport_finPart_cA_mem
import Theorems.hex_c8.hex_83.Thm_GlobalTheory_IdemSupport_mem_intAE_iff
import Theorems.hex_9f.hex_02.Thm_GlobalTheory_IdemSupport_parts_cA
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.GeoActCompare GlobalTheory.GeoActCompare.TameConj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (idealHat CongMod)
open GlobalTheory.IdemSupport (mem_intAE_iff parts_cA finPart_cA_mem)
variable {D : D7}
namespace GlobalTheory.GeoActCompare.TameConj
theorem _root_.solution (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) {I J : Ideal (𝓞 D.host.E)}
    (h : ∀ b ∈ I, H.bar b ∈ J) {z : AE D} (hz : finPart D z ∈ idealHat D I) :
    finPart D (cA D z) ∈ idealHat D J := by
  rw [(parts_cA z).2]
  have : idealHat D I ≤ (idealHat D J).comap (sigR (Af D.host.F) D.sp.cm.sig).toAddMonoidHom := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨b, hb, y, hy, rfl⟩
    refine AddSubgroup.subset_closure ⟨H.bar b, h b hb, _, sigR_mem_intAE H hy, ?_⟩
    refine ((sigR (Af D.host.F) D.sp.cm.sig).map_mul _ _).trans (congrArg (· * _) ?_)
    exact congrArg ((1 : Af D.host.F) ⊗ₜ[D.host.F] ·) (bar_coe H b)
  exact this hz
end GlobalTheory.GeoActCompare.TameConj
