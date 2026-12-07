-- Prove2me | solution 2 for GlobalTheory.T.mem_wachN_of_map_mem_saturated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:24:19.216631+00:00
-- url     : https://prove2.me/submissions/9d0b9e35-2a0a-4b61-80bb-56e1f41c3db3

import Mathlib
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNOfMapMemSaturated
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_18.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNOfMapMemSaturatedStatement
import Theorems.hex_3d.hex_2c.Thm_GlobalTheory_NL_KerSat_mem_N_of_map_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; ∀ (T₀ T₁ T₂ : Lt K LL) (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L), IsCrys ((D.loc l).PD K) T₀.ρ → IsCrys ((D.loc l).PD K) T₁.ρ → IsCrys ((D.loc l).PD K) T₂.ρ → IsSESLat (Qp := ℚ_[l]) ι π → ∀ x : W.DD T₀, W.map ι x ∈ W.N T₁ → x ∈ W.N T₀ := by
  first | exact @GlobalTheory.NL.KerSat.mem_N_of_map_mem | exact GlobalTheory.NL.KerSat.mem_N_of_map_mem | (intros; apply GlobalTheory.NL.KerSat.mem_N_of_map_mem <;> assumption)
end _root_.GlobalTheory.T
