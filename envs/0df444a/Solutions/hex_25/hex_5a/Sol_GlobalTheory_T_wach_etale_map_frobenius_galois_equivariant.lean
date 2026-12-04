-- Prove2me | solution 1 for GlobalTheory.T.wach_etale_map_frobenius_galois_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:08:21.767782+00:00
-- url     : https://prove2.me/submissions/b08f3073-7151-495c-9ca8-20e59815dcf1

import Mathlib
import Definitions.hex_93.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachEtaleMapFrobeniusGaloisEquivariant
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_5e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachEtaleMapFrobeniusGaloisEquivariantStatement
import Theorems.hex_b6.hex_e2.Thm_GlobalTheory_NL_ioLaws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; IoLaws E := by
  first | exact @GlobalTheory.NL.ioLaws | exact GlobalTheory.NL.ioLaws | (intros; apply GlobalTheory.NL.ioLaws <;> assumption)
end _root_.GlobalTheory.T
