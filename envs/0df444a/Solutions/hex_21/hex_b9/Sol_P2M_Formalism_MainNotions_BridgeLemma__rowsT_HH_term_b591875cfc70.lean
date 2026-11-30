-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rowsT_HH_term_b591875cfc70
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:27.846946+00:00
-- url     : https://prove2.me/submissions/cdbd4521-fe63-4057-a641-223c726a72c3

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_fb.hex_25.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_RelZ_term_439abeb07ed6
import Theorems.hex_16.hex_0a.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_isTermF_fb805f0e3153

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
include Y
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 A CH : ℝ} (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hHH : VanishingOnXAndXPlus.HerrCocycleExtensionClass D large₂ u u' C' Cl Cg cb Cu cT CT C0 A CH) (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0)
    (hrel : D.s.relevant t) :
    NT D u ≤ HHZ D large₂.sc.b CH (termGramMatrix X t) ∧
    ∏ τ, max 1 (Gz D (Tu D u) (Tu D u') (termGramMatrix X t) τ) ≤ HHZ D large₂.sc.b CH (termGramMatrix X t) ∧
    ∏ τ, max 1 (Gz D (Tu D u) (Tu D u') (termGramMatrix X t) τ)⁻¹ ≤ HHZ D large₂.sc.b CH (termGramMatrix X t) ∧
    ∃ Z : GramM D, ZEquiv (termGramMatrix X t) Z ∧
      ∀ (j : ℕ) (I J : Fin j ↪o Fin (D.R.rS + 1)), (Z.submatrix I J).det ≠ 0 →
        ∏ τ, max 1 (UnitaryVolumeMass.absMinor D Z I J τ) ≤ HHZ D large₂.sc.b CH (termGramMatrix X t) ∧
        ∏ τ, max 1 (UnitaryVolumeMass.absMinor D Z I J τ)⁻¹ ≤ HHZ D large₂.sc.b CH (termGramMatrix X t) := by
  have key := hHH hH Y.F0 Y.flag_e_eq_hyperbolic Y.formsAtZero (X.abelian₂ t) (Y.isRows.1 _ (Y.Lam_mem t)) (X.fl' t)
  rw [← Y.fl_eq t] at key
  exact key (rowsT_isTermF Y t hG) (rows_RelZ_term X t hG hrel)
end Formalism.MainNotions.BridgeLemma₂
