-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.FK.lam_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:28:46.512028+00:00
-- url     : https://prove2.me/submissions/1d78fc06-3f42-46ba-9098-7c527c788fb1

import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKLoc
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_40.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKGlob
import Theorems.hex_24.hex_2a.Thm_UpperTheory_V_Z_Sym_Glob_FK_mem_RR
import Theorems.hex_46.hex_f4.Thm_UpperTheory_V_Z_Sym_Glob_FK_pl_ne
import Theorems.hex_42.hex_77.Thm_UpperTheory_V_Z_Sym_Glob_FK_shape_of_map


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
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F]
variable {Δ : F}
variable (Δ)
variable {Δ}
namespace UpperTheory.V.Z.Sym.Glob.FK
theorem _root_.solution {y : Matrix (Fin 2) (Fin 2) (Lsq F Δ)} (h : y ∈ (RR Δ).comap (jj Δ)) : Shape y := by
  obtain ⟨v⟩ := pl_ne (F := F)
  exact shape_of_map (cv v) (mem_RR.1 h v).1
end UpperTheory.V.Z.Sym.Glob.FK
