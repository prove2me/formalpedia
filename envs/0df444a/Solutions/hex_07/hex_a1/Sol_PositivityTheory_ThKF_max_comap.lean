-- Prove2me | solution 1 for PositivityTheory.ThKF.max_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:49:23.633139+00:00
-- url     : https://prove2.me/submissions/3605a926-8bf7-46a8-9458-999350182725

import Definitions.hex_f0.hex_40.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RadOfZero
import Definitions.hex_95.hex_79.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_AdmDef
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped ComplexConjugate
namespace PositivityTheory.ThKF
theorem _root_.solution {Q : Type} [AddCommGroup Q] [Module ℂ Q] (S : Submodule ℂ Q) (St : Submodule ℂ Q → Prop)
    (St' : Submodule ℂ S → Prop) (hle : ∀ N, St N → N ≤ S) (h : ∀ P : Submodule ℂ S, St' P ↔ St (P.map S.subtype))
    (N : Submodule ℂ Q) (hN : Maximal (fun N => St N ∧ N ≠ S) N) (hu : ∀ N', Maximal (fun N => St N ∧ N ≠ S) N' → N' = N) :
    Maximal (fun P => St' P ∧ P ≠ ⊤) (N.comap S.subtype) ∧
      ∀ P, Maximal (fun P => St' P ∧ P ≠ ⊤) P → P = N.comap S.subtype := by
  have mc : ∀ N, N ≤ S → (N.comap S.subtype).map S.subtype = N := fun N hN => by
    rw [Submodule.map_comap_subtype, inf_eq_right.2 hN]
  have inj := Submodule.map_injective_of_injective S.injective_subtype
  have ne : ∀ P : Submodule ℂ S, P ≠ ⊤ ↔ P.map S.subtype ≠ S := fun P => by
    constructor
    · intro h e; exact h (inj (e.trans (Submodule.map_subtype_top S).symm))
    · intro h e; exact h (e ▸ Submodule.map_subtype_top S)
  refine ⟨⟨⟨(h _).2 (by rw [mc N (hle N hN.prop.1)]; exact hN.prop.1), (ne _).2 (by rw [mc N (hle N hN.prop.1)]; exact hN.prop.2)⟩,
    fun P hP hge x hx => hN.le_of_ge ⟨(h P).1 hP.1, (ne P).1 hP.2⟩
      ((mc N (hle N hN.prop.1)).symm.le.trans (Submodule.map_mono hge)) ⟨x, hx, rfl⟩⟩, fun P hP => ?_⟩
  have := hu (P.map S.subtype) ⟨⟨(h P).1 hP.prop.1, (ne P).1 hP.prop.2⟩, fun N' hN' hge => by
    have h1 : N'.comap S.subtype ≤ P := hP.le_of_ge ⟨(h _).2 (by rw [mc N' (hle N' hN'.1)]; exact hN'.1),
      (ne _).2 (by rw [mc N' (hle N' hN'.1)]; exact hN'.2)⟩ (Submodule.map_le_iff_le_comap.1 hge)
    exact (mc N' (hle N' hN'.1)).symm.le.trans (Submodule.map_mono h1)⟩
  rw [← this, Submodule.comap_map_eq_of_injective S.injective_subtype]
end PositivityTheory.ThKF
