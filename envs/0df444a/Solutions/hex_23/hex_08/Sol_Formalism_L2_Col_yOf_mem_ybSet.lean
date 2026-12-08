-- Prove2me | solution 1 for Formalism.L2.Col.yOf_mem_ybSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T05:40:56.238135+00:00
-- url     : https://prove2.me/submissions/a5fe6706-e930-4ed9-a90e-8a846517b0a8

import Definitions.hex_6c.hex_81.Def_Formalism_LocalToGlobal_Columns_RefXi1Above
import Definitions.hex_56.hex_43.Def_Formalism_LocalToGlobal_Columns_ExistsYOfOfMemYbSet
import Theorems.hex_f9.hex_1e.Thm_Formalism_L2_Col_Deco_yOf_eq_of_mem
import Theorems.hex_92.hex_32.Thm_Formalism_L2_Col_Deco_Ok_yOf_nonempty
import Theorems.hex_88.hex_dd.Thm_Formalism_L2_Col_pc_mem_locLat_zero
import Theorems.hex_e6.hex_04.Thm_Formalism_L2_Col_yOf_nonempty
import Theorems.hex_af.hex_55.Thm_Formalism_L2_Col_Deco_Ok_hasLift
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_1a.hex_84.Thm_Formalism_L2_Col_ciQ_notMem_sq
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hQ : ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs) {n : ℕ}
    {ST : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E n ST Pr.vGs) (v : ∀ w : Pr.vGs, Fin n → 𝓞 X.E ⧸ w.1.asIdeal) :
    d.1.yOf v ∈ ybSet sel mu cst d.1.N := by
  classical
  obtain ⟨y, hy⟩ := yOf_nonempty hPr d.2 v
  refine ⟨y, ?_, ?_⟩
  · rw [mem_locLat]
    intro P
    rw [if_pos (hQ P), _root_.zpow_neg, zpow_one, inv_inv]
    exact (hy ⟨P.1, hQ P⟩).1
  · rw [Deco.yOf_eq_of_mem (fun w => d.2.hasLift w) (fun w => ciQ_notMem_sq hX hPr w.2) hy]
    ext z
    exact (pc_mem_locLat_zero (cst := cst) hQ d.1.N (z - y)).symm
end Formalism.L2.Col
