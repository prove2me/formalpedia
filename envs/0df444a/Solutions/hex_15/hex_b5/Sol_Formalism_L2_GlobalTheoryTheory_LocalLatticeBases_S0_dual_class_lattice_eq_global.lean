-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.dual_class_lattice_eq_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:58:15.289266+00:00
-- url     : https://prove2.me/submissions/8990cd2d-39fb-4396-89f3-d493986dcaf7

import Definitions.hex_0f.hex_f0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PKerAtP
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
import Theorems.hex_1a.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_class_lattice_le_dual
import Theorems.hex_3c.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_Comp_eq_glob_of_hat
import Theorems.hex_8c.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_Comp_glob_dl_le
import Theorems.hex_69.hex_89.Thm_Formalism_L2_GlobalTheoryTheory_Comp_glob_glob_inv
import Theorems.hex_90.hex_ff.Thm_Formalism_L2_GlobalTheoryTheory_Comp_glob_inv_glob
import Theorems.hex_49.hex_8d.Thm_Formalism_L2_GlobalTheoryTheory_Comp_glob_mono
import Theorems.hex_25.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_coordFacts
import Theorems.hex_42.hex_5b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_tld_isLat
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms Matrix Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable {D : D7} {u : D.what₂.Word} {i : ℕ} {hi : i ≤ D.R.m}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (K : ClsTied u i hi) (c : (D.mem u).C.cls i) :
    Ld D u i hi c = Formalism.UG.CS.globLat (K.y c).1
      (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) K.lev.Lb) := by
  have hLb : Formalism.L2.GlobalTheoryTheory.Comp.IsLat K.lev.Lb := ⟨K.lev.Lb_fin, K.lev.Lb_span⟩
  have hLc := tld_isLat (D := D) (u := u) i hi c
  have hLd : Formalism.L2.GlobalTheoryTheory.Comp.IsLat (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (clsCrd D u i hi c)) := by
    refine ⟨Module.Finite.iff_fg.2 ((rlv_coordFacts (D := D) (u := u) i hi).2.1 c), ?_⟩
    rw [eq_top_iff, ← hLc.2]
    exact Submodule.span_mono (fun x hx => class_lattice_le_dual K c hx)
  have hg := (K.y c).2
  have hc : clsCrd D u i hi c = Formalism.UG.CS.globLat (K.y c).1 K.lev.Lb :=
    Formalism.L2.GlobalTheoryTheory.Comp.eq_glob_of_hat hLc _ (fun x => K.y_lat c x)
  apply le_antisymm
  · have hle1 := Formalism.L2.GlobalTheoryTheory.Comp.glob_dl_le (sigD D) (gramN D i hi) (clsCrd D u i hi c) (K.y c).1⁻¹
      (inv_mem hg)
    have e1 : Formalism.UG.CS.globLat (K.y c).1⁻¹ (clsCrd D u i hi c) = K.lev.Lb := by
      rw [hc]; exact Formalism.L2.GlobalTheoryTheory.Comp.glob_glob_inv hLb _
    rw [e1] at hle1
    have h2 := Formalism.L2.GlobalTheoryTheory.Comp.glob_mono (K.y c).1 hle1
    rwa [Formalism.L2.GlobalTheoryTheory.Comp.glob_inv_glob hLd] at h2
  · have h := Formalism.L2.GlobalTheoryTheory.Comp.glob_dl_le (sigD D) (gramN D i hi) K.lev.Lb (K.y c).1 hg
    rw [← hc] at h
    exact h
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
