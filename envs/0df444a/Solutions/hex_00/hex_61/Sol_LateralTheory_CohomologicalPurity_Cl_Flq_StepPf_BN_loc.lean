-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.BN_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:02.913336+00:00
-- url     : https://prove2.me/submissions/79dc28f3-6871-408f-921d-b641f545d7cb

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
import Theorems.hex_01.hex_31.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_res_sub
import Theorems.hex_e3.hex_ce.Thm_P2M_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_map_sub__d8451ca4d13f
import Theorems.hex_62.hex_86.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_van_rs
import Theorems.hex_c0.hex_89.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_rs_rs
import Theorems.hex_27.hex_95.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_map_rs
import Theorems.hex_11.hex_c1.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_rs_sub
import Theorems.hex_4e.hex_d4.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_bd_of_BN
import Theorems.hex_ee.hex_23.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_BN_of_bd
import Theorems.hex_94.hex_5a.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_d_shift
import Theorems.hex_44.hex_73.Thm_LateralTheory_CohomologicalPurity_Cl_mem_Zc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
variable {R : Type} [CommRing R]
namespace LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
theorem _root_.solution (hZ : LateralTheory.CohomologicalPurity.Cl.LeafZorn) (hSep : LeafSep) (hL : LeafSNloc) {K : Cx R} {X : Scheme.{0}}
    {U : X.Opens} {n : ℤ} (hOK : OK (ZN K U (n - 1))) (W : X.Opens) (a : Sec (K.X n) W.toScheme)
    (H : ∀ x ∈ W, ∃ (V : X.Opens) (h : V ≤ W), x ∈ V ∧ rs h a ∈ BN K U n V) : a ∈ BN K U n W := by
  have H' : ∀ k : {x : X // x ∈ W}, ∃ (V : X.Opens) (h : V ≤ W), k.1 ∈ V ∧ ∃ b : Sec (K.X (n - 1)) V.toScheme,
      Sec.res (V.ι ⁻¹ᵁ U).ι b = 0 ∧ Sec.map (K.d (n - 1) n) b = rs h a := by
    intro k
    obtain ⟨V, h, hx, hb⟩ := H k.1 k.2
    obtain ⟨b, hb0, hbd⟩ := bd_of_BN hb
    exact ⟨V, h, hx, b, hb0, hbd⟩
  choose V h hx b hb0 hbd using H'
  obtain ⟨c, hc⟩ := hZ R (K.X (n - 1)) X (ZN K U (n - 1)) hOK.1 hOK.2.1 hOK.2.2 W _ V h b
    (fun x hxW => ⟨⟨x, hxW⟩, hx _⟩) (fun k l => by
      refine (mem_Zc _).2 ⟨?_, ?_⟩
      · rw [res_sub, van_rs _ _ (hb0 k), van_rs _ _ (hb0 l), sub_zero]
      · rw [d_shift, map_sub', map_rs, map_rs, hbd, hbd, rs_rs, rs_rs]
        exact sub_self _)
  have hvan : Sec.res (W.ι ⁻¹ᵁ U).ι c = 0 := hL R (K.X (n - 1)) X U W c fun x hxW => ⟨V ⟨x, hxW⟩, h _, hx _, by
      have := ((mem_Zc _).1 (hc ⟨x, hxW⟩)).1
      rw [res_sub, hb0, sub_zero] at this
      exact this⟩
  have hd : Sec.map (K.d (n - 1) n) c = a := by
    rw [← sub_eq_zero]
    apply hSep R (K.X n) X W
    intro x hxW
    refine ⟨V ⟨x, hxW⟩, h _, hx _, ?_⟩
    have hz := (d_shift _).1 ((mem_Zc _).1 (hc ⟨x, hxW⟩)).2
    rw [map_sub', map_rs, hbd] at hz
    rw [rs_sub]
    exact hz
  exact BN_of_bd ⟨c, hvan, hd⟩
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
