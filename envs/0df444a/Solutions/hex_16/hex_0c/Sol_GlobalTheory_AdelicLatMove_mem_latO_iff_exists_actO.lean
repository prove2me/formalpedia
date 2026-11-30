-- Prove2me | solution 1 for GlobalTheory.AdelicLatMove.mem_latO_iff_exists_actO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:49:40.860973+00:00
-- url     : https://prove2.me/submissions/77526a7f-1e35-4efe-9097-1f8d48f2dc8c

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Theorems.hex_d0.hex_5b.Thm_GlobalTheory_AdelicLatMove_actO_mem_latO
import Theorems.hex_e8.hex_54.Thm_GlobalTheory_AdelicLatMove_frame_inv
import Theorems.hex_14.hex_21.Thm_GlobalTheory_AdelicLatMove_actO_actO_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.AdelicLatMove
variable {D : D7}
namespace GlobalTheory.AdelicLatMove
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (g : GA D S) (h : GA D T) (ΛS ΛS' : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT ΛT' : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (βS βS' : GL (Fin S.rank) (EAf D)) (βT βT' : GL (Fin T.rank) (EAf D)), Formalism.L2.DIV.IsFrame βS ΛS → Formalism.L2.DIV.IsFrame βS' ΛS' → Formalism.L2.DIV.IsFrame βT ΛT → Formalism.L2.DIV.IsFrame βT' ΛT' → Submodule.IsLattice D.host.E ΛS → Submodule.IsLattice D.host.E ΛS' → Submodule.IsLattice D.host.E ΛT → Submodule.IsLattice D.host.E ΛT' → βS'.val = (mt S g).map (toEAf D) * βS.val → βT'.val = (mt T h).map (toEAf D) * βT.val → ∀ u : WO S T, u ∈ (latO S T (ΛS' : Set (Fin S.rank → D.host.E)) (ΛT' : Set (Fin T.rank → D.host.E)) fun _ => True) ↔ ∃ u₀ ∈ (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True), u = actO S T g h u₀ := by
  intro D S T g h ΛS ΛS' ΛT ΛT' βS βS' βT βT' hS hS' hT hT' _ _ _ _ hg hh u
  constructor
  · intro hu
    exact ⟨_, actO_mem_latO S T g⁻¹ h⁻¹ ΛS' ΛS ΛT' ΛT βS' βS βT' βT hS' hS hT' hT (frame_inv S g _ _ hg)
      (frame_inv T h _ _ hh) u hu, (actO_actO_inv S T g h u).symm⟩
  · rintro ⟨u₀, hu, rfl⟩
    exact actO_mem_latO S T g h ΛS ΛS' ΛT ΛT' βS βS' βT βT' hS hS' hT hT' hg hh u₀ hu
end GlobalTheory.AdelicLatMove
