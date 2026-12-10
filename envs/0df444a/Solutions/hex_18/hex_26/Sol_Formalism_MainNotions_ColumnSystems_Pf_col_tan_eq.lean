-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.col_tan_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:13:29.491261+00:00
-- url     : https://prove2.me/submissions/ea8970ac-f7fa-496d-9b63-910ea4bcb9dd

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_2c.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProd
import Theorems.hex_36.hex_f4.Thm_Formalism_MainNotions_ColumnSystems_Pf_colPsiS_X
import Theorems.hex_2e.hex_8a.Thm_Formalism_MainNotions_ColumnSystems_Pf_col_ioD_X
import Theorems.hex_ec.hex_bb.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_KG_congr
import Theorems.hex_53.hex_15.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_lev_succ
import Theorems.hex_09.hex_18.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_phiS_succ
import Theorems.hex_93.hex_8b.Thm_Formalism_MainNotions_LemmaBAlt_B2_Kcol_eq_KG
import Theorems.hex_e2.hex_bb.Thm_Formalism_MainNotions_LemmaBAlt_B2_map_KG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2 Formalism.MainNotions.ColumnSystems.Pf.Col Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {β : GlobalTheory X} (j : Fin (numSeg X.TT))
  (ka : Fin (2 * segS X.TT j + 1 + 1) → Fin X.m → ℤ) (I'' : ℤ → Finset (Fin X.m))
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (c : ℤ) (J : Finset (Fin X.m)) :
    ioD O C0 CE1 CE2 mu X β j (rename (chainEmb _ X.m _) (Kcol (KK O) ka c (2 * segS X.TT j + 1) J)) =
      KG c (hsOf ka c) (fun a b => colPsiS X O j (xOf O (2 * segS X.TT j + 1 + 1) (1 + X.m) (a + 1) (Fin.natAdd 1 b)))
        (2 * segS X.TT j + 1) J := by
  rw [Kcol_eq_KG (KK O) ka c (2 * segS X.TT j + 1) le_rfl]
  have e1 := map_KG ((ioD O C0 CE1 CE2 mu X β j).toRingHom.comp
      (rename (chainEmb (2 * segS X.TT j + 1) X.m (BDk C0 CE1 CE2 mu X β j).T.t)).toRingHom) c
    (hsOf ka c) (xOf (KK O) (2 * segS X.TT j + 1) X.m) (2 * segS X.TT j + 1) J
  have e1' : ioD O C0 CE1 CE2 mu X β j (rename (chainEmb (2 * segS X.TT j + 1) X.m (BDk C0 CE1 CE2 mu X β j).T.t)
      (KG c (hsOf ka c) (xOf (KK O) (2 * segS X.TT j + 1) X.m) (2 * segS X.TT j + 1) J)) = _ := e1
  rw [e1']
  refine congrFun (KG_congr c (2 * segS X.TT j + 1) (fun _ _ => rfl) (fun a ha => ?_)) J
  funext b
  have ha' : a + 1 < 2 * segS X.TT j + 1 + 1 := by omega
  show ioD O C0 CE1 CE2 mu X β j (rename (chainEmb (2 * segS X.TT j + 1) X.m (BDk C0 CE1 CE2 mu X β j).T.t)
      (xOf (KK O) (2 * segS X.TT j + 1) X.m a b)) = _
  unfold xOf
  rw [dif_pos ha, dif_pos ha', rename_X, col_ioD_X]
  have e2 : (⟨a + 1, ha'⟩ : Fin (2 * segS X.TT j + 1 + 1)) = (⟨a, ha⟩ : Fin (2 * segS X.TT j + 1)).succ := rfl
  rw [e2, colPsiS_X, phiS_succ X j C0 CE1 CE2 ⟨a, ha⟩ b]
  unfold PS
  rw [lev_succ X j C0 CE1 CE2 ⟨a, ha⟩ b]
  rfl
end Formalism.MainNotions.ColumnSystems.Pf
