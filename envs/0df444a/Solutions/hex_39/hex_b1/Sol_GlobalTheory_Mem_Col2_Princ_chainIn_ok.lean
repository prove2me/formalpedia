-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Princ.chainIn_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:22:08.290381+00:00
-- url     : https://prove2.me/submissions/d5739aed-a932-4e58-afc8-d5d3151b3a9d

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_7c.hex_bc.Thm_GlobalTheory_Mem_Col2_stepY_ok
import Theorems.hex_73.hex_2b.Thm_GlobalTheory_Mem_Col2_stepY_dvd_chain
import Theorems.hex_92.hex_38.Thm_GlobalTheory_Mem_Col2_Princ_top_ok
import Theorems.hex_4a.hex_32.Thm_GlobalTheory_Mem_Col2_Princ_free
import Theorems.hex_b1.hex_66.Thm_Formalism_L2_Col_posStar_of_ok
import Theorems.hex_85.hex_bd.Thm_Formalism_L2_DIV_CSD_DGam_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
open GlobalTheory.Mem.Col2.Princ
variable (X : Fields) (Pr : Primes X) (R : Ranks) (u : Pr.Word)
variable (Jt : ∀ i, (Formalism.L2.Ker.DVar X.Tau (R.N i) (R.N (i + 1)) →₀ ℕ) → ℂ)
variable {X Pr R}
namespace GlobalTheory.Mem.Col2.Princ
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) : (chainIn X Pr R u Jt).Ok where
  step i := stepY_ok _ _ _ _ _ hX (fun _ => (top_ok X Pr R).idx i) (fun _ => (top_ok X Pr R).root i)
    fun _ _ => Set.finite_singleton _
  rho_norm _ _ _ := norm_one
  rho'_norm _ _ _ := norm_one
  DG_pos := DGam_pos (posStar_of_ok hX) R
  dvd_DG i hi c := stepY_dvd_chain hX i hi _ _ _ _ _ (by rintro rfl; exact free u Jt hX hPr hbig) c
end GlobalTheory.Mem.Col2.Princ
