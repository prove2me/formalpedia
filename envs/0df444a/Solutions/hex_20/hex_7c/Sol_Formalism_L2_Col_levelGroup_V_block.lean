-- Prove2me | solution 1 for Formalism.L2.Col.levelGroup_V_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:22:22.528091+00:00
-- url     : https://prove2.me/submissions/0519b7d6-4102-44c1-bc37-c27f813bd031

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
import Theorems.hex_aa.hex_1a.Thm_Formalism_L2_Col_LevFam_mem_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (j : ℕ) (h : ↥(mtTyKK Ch sel mu j).inv.grp) (w : rowSG Pr sel mu) (hw : w.1 ∈ Pr.vGs) :
    h.1 w ∈ HK R.nV _ R.r [R.t] := by
  have hm : h.1 w ∈ ((mtTyKK Ch sel mu j).inv w).H := (mtTyKK Ch sel mu j).inv.mem_at h w
  have e : ((mtTyKK Ch sel mu j).inv w).H = HK R.nV _ R.r [R.t] := by
    show (mtTyKK Ch sel mu j w).H = _
    rw [mtTyKK, LevFam.glue_of_mem _ _ w hw]
    rfl
  rw [e] at hm
  exact hm
end Formalism.L2.Col
