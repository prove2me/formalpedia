-- Prove2me | solution 1 for GlobalTheory.RowReal.pathLift_row_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:30:17.088232+00:00
-- url     : https://prove2.me/submissions/243d761e-53d7-4a50-a925-cc79d242f3e9

import Mathlib
import Definitions.hex_33.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefPerEqGenPer
import Definitions.hex_0a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenPerMultilinear
import Theorems.hex_f4.hex_3f.Thm_GlobalTheory_RowReal_kerA_right_add
import Theorems.hex_c4.hex_9f.Thm_GlobalTheory_RowReal_liftA_datum_add
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_28.hex_3e.Thm_GlobalTheory_FunObj_liftA_add
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.RowReal
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowReal
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (W : G.Weil) (M : Vol G)
namespace GlobalTheory.RowReal
theorem _root_.solution (k : ℕ) : ∀ (n : ℕ) (f f' f'' : ∀ i : Fin n, Sch G (.right i k)) (j0 : Fin n),
    (∀ j, j ≠ j0 → f j = f'' j ∧ f' j = f'' j) → f'' j0 = f j0 + f' j0 → ∀ F : Fn G (.grid 0 k),
    PathConv W M (rowPath T k n) (rowFam k n f) F → PathConv W M (rowPath T k n) (rowFam k n f') F →
    liftP W M (rowPath T k n) (rowFam k n f'') F =
      liftP W M (rowPath T k n) (rowFam k n f) F + liftP W M (rowPath T k n) (rowFam k n f') F
  | 0, _, _, _, j0, _, _, _, _, _ => j0.elim0
  | n + 1, f, f', f'', j0, hne, h0, F, h1, h2 => by
    have h1a : PathConv W M (rowPath T k n) (rowFam k n fun j => f j.castSucc) F := h1.1
    have h2a : PathConv W M (rowPath T k n) (rowFam k n fun j => f' j.castSucc) F := h2.1
    have h1b : LiftConv W M (.right n k) (f (Fin.last n)) (liftP W M (rowPath T k n) (rowFam k n fun j => f j.castSucc) F) := h1.2
    have h2b : LiftConv W M (.right n k) (f' (Fin.last n)) (liftP W M (rowPath T k n) (rowFam k n fun j => f' j.castSucc) F) := h2.2
    change liftA W M (.right n k) (f'' (Fin.last n)) (liftP W M (rowPath T k n) (rowFam k n fun j => f'' j.castSucc) F) =
      liftA W M (.right n k) (f (Fin.last n)) (liftP W M (rowPath T k n) (rowFam k n fun j => f j.castSucc) F) +
      liftA W M (.right n k) (f' (Fin.last n)) (liftP W M (rowPath T k n) (rowFam k n fun j => f' j.castSucc) F)
    by_cases hj : j0 = Fin.last n
    · subst hj
      have e1 : (fun j : Fin n => f j.castSucc) = fun j : Fin n => f'' j.castSucc :=
        funext fun j => (hne _ (Fin.castSucc_lt_last j).ne).1
      have e2 : (fun j : Fin n => f' j.castSucc) = fun j : Fin n => f'' j.castSucc :=
        funext fun j => (hne _ (Fin.castSucc_lt_last j).ne).2
      rw [e1] at h1b ⊢
      rw [e2] at h2b ⊢
      exact liftA_datum_add W M (fun g h => by rw [h0]; exact kerA_right_add W n k _ _ g h) h1b h2b
    · obtain ⟨j1, rfl⟩ := Fin.exists_castSucc_eq.2 hj
      have el : f (Fin.last n) = f'' (Fin.last n) := (hne _ (Ne.symm hj)).1
      have el' : f' (Fin.last n) = f'' (Fin.last n) := (hne _ (Ne.symm hj)).2
      have ih := solution k n (fun j => f j.castSucc) (fun j => f' j.castSucc) (fun j => f'' j.castSucc) j1
        (fun j hj' => hne _ (fun e => hj' (Fin.castSucc_injective _ e))) h0 F h1a h2a
      rw [el] at h1b ⊢
      rw [el'] at h2b ⊢
      rw [ih]
      exact liftA_add W M h1b h2b
end GlobalTheory.RowReal
