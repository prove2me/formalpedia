-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.Br.stab_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:46:39.887305+00:00
-- url     : https://prove2.me/submissions/fdc3c857-9ce2-43b3-a3c1-dfc65a84f2ad

import Definitions.hex_a8.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DualLStable
import Definitions.hex_ab.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LatSOfMem
import Definitions.hex_4d.hex_a0.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_PrVTensInt
import Theorems.hex_66.hex_62.Thm_Formalism_L2_GlobalTheoryTheory_Br_stab_lat_le
import Theorems.hex_cc.hex_2b.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_mul
import Theorems.hex_2f.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_Br_mulLat_mulLat
import Theorems.hex_79.hex_b2.Thm_Formalism_L2_GlobalTheoryTheory_Br_mulLat_one
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (Tf : FormsTiedSym D u Ch chOf) (hLG : LatLocGlob) (hAL : AdLocLat) (c : (D.fm u).clsP)
    (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D D.R.m le_rfl))
    (hγ : γ ∈ ((Tf.cls D.R.m le_rfl (Or.inr rfl)).stabI ((D.fm u).til c)).range) :
    mulLat γ.1.1 (clsCrd D u D.R.m le_rfl ((D.fm u).til c)) = clsCrd D u D.R.m le_rfl ((D.fm u).til c) := by
  apply le_antisymm (stab_lat_le Tf hLG hAL c γ hγ)
  have h2 := stab_lat_le Tf hLG hAL c γ⁻¹ (Subgroup.inv_mem _ hγ)
  have e : γ.1.1 * (γ⁻¹).1.1 = 1 := by rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
  calc clsCrd D u D.R.m le_rfl ((D.fm u).til c) = mulLat (γ.1.1 * (γ⁻¹).1.1) (clsCrd D u D.R.m le_rfl ((D.fm u).til c)) := by
        rw [e, mulLat_one]
    _ = mulLat γ.1.1 (mulLat (γ⁻¹).1.1 (clsCrd D u D.R.m le_rfl ((D.fm u).til c))) := by rw [mulLat_mulLat]
    _ ≤ mulLat γ.1.1 (clsCrd D u D.R.m le_rfl ((D.fm u).til c)) := Submodule.map_mono h2
end Formalism.L2.GlobalTheoryTheory.Br
