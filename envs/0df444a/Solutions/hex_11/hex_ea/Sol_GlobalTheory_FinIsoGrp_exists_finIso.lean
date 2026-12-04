-- Prove2me | solution 1 for GlobalTheory.FinIsoGrp.exists_finIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:00:10.642378+00:00
-- url     : https://prove2.me/submissions/1212d050-0e9e-4e6b-9733-fb1129325565

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Theorems.hex_b7.hex_27.Thm_GlobalTheory_FinIsoGrp_exists_iso
import Theorems.hex_e2.hex_62.Thm_GlobalTheory_FinIsoGrp_gram_map
import Theorems.hex_04.hex_ad.Thm_GlobalTheory_FinIsoGrp_proj_inj
import Theorems.hex_40.hex_9d.Thm_GlobalTheory_FinIsoGrp_proj_surj
import Theorems.hex_a1.hex_bc.Thm_GlobalTheory_FinIsoGrp_pInf_sig
import Theorems.hex_7f.hex_ef.Thm_GlobalTheory_FinIsoGrp_qFin_sig
import Theorems.hex_22.hex_95.Thm_GlobalTheory_FinIsoGrp_topRing
import Theorems.hex_86.hex_35.Thm_GlobalTheory_FinIsoGrp_finE_val
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.FinIsoGrp
namespace GlobalTheory.FinIsoGrp
theorem _root_.solution : ∀ {D : D7} (V V' : HSp D) (j : Matrix (Fin V'.rank) (Fin V.rank) (EAf D)) (j' : Matrix (Fin V.rank) (Fin V'.rank) (EAf D)), HMul.hMul j j' = 1 → HMul.hMul j' j = 1 → HMul.hMul (HMul.hMul (Formalism.UG.cT (Formalism.UG.sigR D.sp.cm.sig (Formalism.L2.Herm.Af D.host.F)) j) (V'.gram.map (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)))) j = V.gram.map (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)) → ∃ Φ : GfC V ≃ₜ* GfC V', ∀ g : GfC V, HMul.hMul (finE V' (Φ g : GA D V')).val j = HMul.hMul j (finE V (g : GA D V)).val := by
  intro D V V' j j' h1 h2 hJ
  haveI := topRing D
  rw [← gram_map, ← gram_map] at hJ
  have key := exists_iso (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF D.host.F) D.sp.cm.sig)
    (Formalism.UG.sigR D.sp.cm.sig (Formalism.L2.Herm.Af D.host.F)) (pInf D) (qFin D) (proj_inj D) (proj_surj D) (pInf_sig D) (qFin_sig D)
    (JR (AF D.host.F) V.gram) (JR (AF D.host.F) V'.gram) j j' h1 h2 hJ
  obtain ⟨Φ, hΦ⟩ := key
  refine ⟨Φ, fun g => ?_⟩
  rw [finE_val, finE_val]
  exact hΦ g
end GlobalTheory.FinIsoGrp
