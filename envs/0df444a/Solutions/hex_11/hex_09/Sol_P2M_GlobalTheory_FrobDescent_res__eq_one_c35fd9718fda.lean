-- Prove2me | solution 1 for P2M_GlobalTheory_FrobDescent_res__eq_one_c35fd9718fda
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:32:28.428487+00:00
-- url     : https://prove2.me/submissions/b8a933a1-6892-419f-8cd4-62d8067b6026

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Theorems.hex_d5.hex_01.Thm_GlobalTheory_Cyc_cyc_basic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrobDescent
open GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.FrobDescent
theorem _root_.solution (P : LocPrime l) (K LL : FinExt l) (W : Wach P K LL) (g : ↥(GK K))
    (hg : (g : GQ l) ∈ Hinf K) : W.resΓ g = 1 := by
  have hK0 : (g : GQ l) ∈ (K0 K).fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone (inf_le_left : K0 K ≤ K.1) g.2
  have h1 : P.χQ (g : GQ l) = 1 := ((cyc_basic l P.χQ P.χQ_cyc).2.2 K g hK0).2.1 hg
  apply W.χΓ_inj
  rw [map_one]
  apply Units.ext
  apply Subtype.ext
  have := W.χΓ_res g
  rw [P.PD_χ, h1, Units.val_one, map_one] at this
  exact this
end GlobalTheory.FrobDescent
