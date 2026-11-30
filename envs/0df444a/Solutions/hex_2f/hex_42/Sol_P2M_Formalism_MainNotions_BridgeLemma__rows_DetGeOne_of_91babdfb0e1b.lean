-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_DetGeOne_of_91babdfb0e1b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:07:39.360479+00:00
-- url     : https://prove2.me/submissions/b7fcbfa2-9c50-410a-a146-0f7d2da62939

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
import Theorems.hex_87.hex_56.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_latDet_5005bf0781c7
import Theorems.hex_01.hex_2a.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Lsub_integral_879ee2aa045a
import Theorems.hex_2d.hex_66.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_iIdx_68b9c1b9e47f
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_13.hex_17.Thm_Formalism_MainNotions_VanishingOnXAndXPlus_primeHyp_of_stand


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
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : TermTie D} {u u' : D.what₂.Word}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hSt : Cnt.Stand D u u') : wordPairDeterminantGeOne X u u' := by
  intro p hG1 hG2
  have hP := Formalism.MainNotions.VanishingOnXAndXPlus.primeHyp_of_stand D u u' hSt
  have hF := X.fixed (D.s.pfst p)
  have hne : ∀ t : D.s.Term u u', D.s.Gterm t ≠ 0 → Gval (X.fl t) (X.fl' t) ≠ 0 := by
    intro t hG
    rw [← X.G_eq t]
    exact (map_ne_zero_iff _ (algebraMap D.host.F D.host.E).injective).2 hG
  have hT1 : IsTerm (X.abelian₂ (D.s.pfst p)) (gS D) (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p)) :=
    ⟨X.lift' _, X.adm _, hne _ hG1⟩
  have hT2 : IsTerm (X.abelian₂ (D.s.pfst p)) (gS D) (X.fl (D.s.pfst p)) (X.fl' (D.s.psnd p)) := by
    rw [X.pLam p, X.pfl p]
    exact ⟨X.lift' _, X.adm _, hne _ hG2⟩
  have h1 := rows_one_le_iIdx hP _ _ _ hF hT1
  have h2 := rows_one_le_iIdx hP _ _ _ hF hT2
  have hLa : La (X.abelian₂ (D.s.pfst p)) (gS D) (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p)) ≤
      Lsub (X.abelian₂ (D.s.pfst p)) (X.fl (D.s.pfst p)) := by
    unfold La
    rw [Submodule.span_le]
    intro x hx
    exact hx.2.1.1
  have h3 : 1 ≤ latDet (hS D) (Mlat (X.abelian₂ (D.s.pfst p)) (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p))
      (X.fl' (D.s.psnd p)) (X.beta p) (gS D)) :=
    rows_one_le_latDet _ fun x hx y hy =>
      rows_Lsub_integral _ hF.2.1 _ x (hLa hx.1) y (hLa hy.1)
  unfold pairDeterminant
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 h1) h2
end Formalism.MainNotions.BridgeLemma₂
