-- Prove2me | solution 1 for Formalism.L2.Col.free_point_block_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:03:54.060907+00:00
-- url     : https://prove2.me/submissions/474cb83a-e701-4c5d-8d01-8796668078f3

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Theorems.hex_5c.hex_6e.Thm_Formalism_L2_Col_clS_single_eN
import Theorems.hex_f0.hex_d3.Thm_Formalism_L2_Col_free_point_embedding
import Theorems.hex_14.hex_52.Thm_Formalism_L2_Col_ciEN
import Theorems.hex_24.hex_ca.Thm_Formalism_L2_Col_ciInX_castAdd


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {K : Type} [Field K] {n' n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (yj : HomE E n' n) (u : Loc.FC n' (c + 1) n c → E) (s : Fin n') (l : Fin n) :
    Loc.xx1 yj u (Pi.single (Fin.castAdd (c + 1) s) 1) (Fin.castAdd c l) = yj (Pi.single s 1) l := by
  rw [clS_single_eN, show (Fin.castAdd (c + 1) s).1 = s.1 from rfl, ciEN s.2, free_point_embedding, ciInX_castAdd]
end Formalism.L2.Col
