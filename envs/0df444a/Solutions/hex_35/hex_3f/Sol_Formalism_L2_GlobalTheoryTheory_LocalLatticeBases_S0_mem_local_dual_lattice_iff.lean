-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.mem_local_dual_lattice_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:31:13.961483+00:00
-- url     : https://prove2.me/submissions/7c243913-064e-44db-8004-ee2ded7ec098

import Definitions.hex_0f.hex_f0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PKerAtP
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
import Theorems.hex_d4.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_dual_base_lattice_full
import Theorems.hex_15.hex_b5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_dual_class_lattice_eq_global
import Theorems.hex_8e.hex_cb.Thm_Formalism_L2_GlobalTheoryTheory_Comp_mem_hat_glob
import Theorems.hex_82.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_yloc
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
theorem _root_.solution (K : ClsTied u i hi) (c : (D.mem u).C.cls i)
    (v : HeightOneSpectrum (𝓞 D.host.F)) (x : Fin (D.R.N i) → D.host.E ⊗[D.host.F] v.adicCompletion D.host.F) :
    x ∈ latS (F := D.host.F) (v.adicCompletion D.host.F) (intV D.host.E v) (Ld D u i hi c) ↔
      ((bc (prV (E := D.host.E) v) (K.y c).1⁻¹ : GL (Fin (D.R.N i)) _) :
          Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) _) *ᵥ x ∈
        latS (F := D.host.F) (v.adicCompletion D.host.F) (intV D.host.E v)
          (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) K.lev.Lb) :=
  rlv_yloc v (K.y c).1 (fun x => by
    rw [dual_class_lattice_eq_global K c]
    exact Formalism.L2.GlobalTheoryTheory.Comp.mem_hat_glob (dual_base_lattice_full K) _ x) x
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
