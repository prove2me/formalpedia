-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.stab_lat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:32:07.332672+00:00
-- url     : https://prove2.me/submissions/abdbe5bb-5ab7-41a9-8f3e-fa2765595807

import Definitions.hex_a8.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DualLStable
import Definitions.hex_ab.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LatSOfMem
import Definitions.hex_4d.hex_a0.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_PrVTensInt
import Theorems.hex_2f.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_Br_mulLat_mulLat
import Theorems.hex_79.hex_b2.Thm_Formalism_L2_GlobalTheoryTheory_Br_mulLat_one
import Theorems.hex_66.hex_62.Thm_Formalism_L2_GlobalTheoryTheory_Br_stab_lat_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
theorem solution (Tf : FormsTiedSym D u Ch chOf) (hLG : LatLocGlob) (hAL : AdLocLat) (c : (D.fm u).clsP)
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
