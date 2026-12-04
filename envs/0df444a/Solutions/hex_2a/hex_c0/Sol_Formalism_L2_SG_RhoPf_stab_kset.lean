-- Prove2me | solution 1 for Formalism.L2.SG.RhoPf.stab_kset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:00:16.606785+00:00
-- url     : https://prove2.me/submissions/eb6534ea-ee6d-4150-8d53-00acc8c20d2c

import Mathlib
import Definitions.hex_de.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GlOfUnitary
import Definitions.hex_f2.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabKset
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a1.hex_9a.Thm_Formalism_L2_SG_RhoPf_mem_kR_iff
import Theorems.hex_30.hex_d2.Thm_Formalism_L2_SG_RhoPf_mem_map_conj
import Theorems.hex_b8.hex_6f.Thm_P2M_Formalism_L2_SG_RhoPf_kset_inv__d6ceb8a0e217


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RhoPf
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.RhoPf
theorem _root_.solution {h g : Hfin X u} (hg : g ∈ (kR X u).map (MulAut.conj h).toMonoidHom) :
    ((h⁻¹ * g⁻¹ * h : Hfin X u) : X.B.I.Gf) ∈ X.B.I.Kset := by
  rw [mem_map_conj, mem_kR_iff] at hg
  have e : h⁻¹ * g⁻¹ * h = (h⁻¹ * g * h)⁻¹ := by group
  rw [e, Subgroup.coe_inv]
  exact kset_inv' X.B.I hg
end Formalism.L2.SG.RhoPf
