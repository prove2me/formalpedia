-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.FK.shape_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:25:59.709138+00:00
-- url     : https://prove2.me/submissions/06583e58-9250-46f4-b8df-efd448a4cba4

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKLoc
import Theorems.hex_df.hex_99.Thm_UpperTheory_V_Z_Sym_Glob_FK_lmap_star
import Theorems.hex_5f.hex_1f.Thm_UpperTheory_V_Z_Sym_Glob_FK_lmap_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Glob.FK
open Matrix Loc
variable {K K' : Type} [Field K] [Field K'] {Δ : K}
namespace UpperTheory.V.Z.Sym.Glob.FK
theorem _root_.solution (f : K →+* K') {m : Matrix (Fin 2) (Fin 2) (Lsq K Δ)} (h : Shape (m.map (lmap f Δ))) : Shape m := by
  obtain ⟨h1, h2⟩ := h
  simp only [Matrix.map_apply, ← lmap_star, ← map_neg] at h1 h2
  exact ⟨lmap_inj f h1, lmap_inj f h2⟩
end UpperTheory.V.Z.Sym.Glob.FK
