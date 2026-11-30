-- Prove2me | solution 1 for GlobalTheory.Ker.Grp.exists_equiv_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:45:25.07103+00:00
-- url     : https://prove2.me/submissions/b69f94b1-e529-4160-a57f-28f26cf46639

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_c5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneSubSmulPeirceCut
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Theorems.hex_d3.hex_ae.Thm_GlobalTheory_Ker_Grp_cA_incA
import Theorems.hex_ba.hex_39.Thm_GlobalTheory_Ker_Grp_exists_equiv
import Theorems.hex_ca.hex_9d.Thm_P2M_GlobalTheory_Ker_Grp_cc_cc__0210be103688
import Theorems.hex_98.hex_ff.Thm_GlobalTheory_Ker_Grp_map_sg_sg
import Theorems.hex_4a.hex_8b.Thm_GlobalTheory_Ker_Grp_conj_unit
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Grp
variable {D : D7}
namespace GlobalTheory.Ker.Grp
theorem _root_.solution (S : HSp D) (hS : S.gram = 1) :
    ∃ e : {h : Matrix (Fin S.rank) (Fin S.rank) D.host.E // ccT h * h = 1} ≃ GQ S,
      ∀ h, cM (mt S (e h).1) = h.1.map (incA D) := by
  obtain ⟨e, he⟩ := exists_equiv S
  have hm : ∀ g : GL (Fin S.rank) D.host.E, g ∈ UQ S ↔ Formalism.UG.cT (sg D) g.1 * g.1 = 1 := fun g => by
    change Formalism.UG.cT (sg D) g.1 * S.gram * g.1 = S.gram ↔ _
    rw [hS, Matrix.mul_one]
  let e0 : {h : Matrix (Fin S.rank) (Fin S.rank) D.host.E // ccT h * h = 1} ≃ UQ S :=
    { toFun := fun h => ⟨⟨h.1.map (sg D), Formalism.UG.cT (sg D) (h.1.map (sg D)),
          mul_eq_one_comm.1 (conj_unit h.1 h.2), conj_unit h.1 h.2⟩, (hm _).2 (conj_unit h.1 h.2)⟩
      invFun := fun g => ⟨g.1.1.map (sg D), conj_unit _ ((hm _).1 g.2)⟩
      left_inv := fun h => Subtype.ext (map_sg_sg _)
      right_inv := fun g => Subtype.ext (Units.ext (map_sg_sg _)) }
  refine ⟨e0.trans e, fun h => ?_⟩
  have : mt S (e (e0 h)).1 = (h.1.map (sg D)).map (incA D) := he (e0 h)
  change cM (mt S (e (e0 h)).1) = _
  rw [this]
  ext i j
  exact (cA_incA _).trans (congrArg (incA D) (cc_cc' _))
end GlobalTheory.Ker.Grp
