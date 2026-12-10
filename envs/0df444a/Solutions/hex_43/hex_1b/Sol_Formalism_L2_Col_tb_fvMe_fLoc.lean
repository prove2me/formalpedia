-- Prove2me | solution 1 for Formalism.L2.Col.tb_fvMe_fLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T15:21:04.151811+00:00
-- url     : https://prove2.me/submissions/452011af-cbf2-4f8b-8cf8-b8875317b31b

import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
import Definitions.hex_84.hex_ab.Def_Formalism_LocalToGlobal_Columns_TiedXpB
import Theorems.hex_b3.hex_eb.Thm_Formalism_L2_Col_tb_psi_incl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6e.hex_55.Thm_Formalism_L2_Col_BasePi_over_unique
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_60.hex_93.Thm_Formalism_L2_Col_basePi_of_ok
import Theorems.hex_f8.hex_b2.Thm_Formalism_L2_Col_fvMeL_fLoc
import Theorems.hex_e4.hex_c6.Thm_Formalism_L2_Col_tieEV_over


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
variable (c₀ : DiaG X.E (Pr.vT u))
namespace Formalism.L2.Col
theorem _root_.solution (P : Pr.vT u) (hc₀ : (c₀ P).1 = Ideal.Quotient.mk P.1.asIdeal (cO X.E (Pr.piT u)))
    (t : baseDualV hc n (Pr.vT u) (tieEV hc hX hPr u P).1) (x : Fin n → X.E) (r : 𝓞 X.E)
    (ht : t.1 = fun a => inclE (F := X.F) ((tieEV hc hX hPr u P).1.adicCompletion X.F) (x a))
    (hr : algebraMap (𝓞 X.E) X.E r = star (algebraMap (𝓞 X.E) X.E (Pr.piT u)) * x (lastIdx n)) :
    fvMe hc hX hPr u c₀ P (fLoc hc n (Pr.vT u) (tieEV hc hX hPr u P).1 t) = Ideal.Quotient.mk P.1.asIdeal r := by
  have h1 : Ideal.Quotient.mk P.1.asIdeal (cO X.E (Pr.piT u)) * Ideal.Quotient.mk P.1.asIdeal (tieInv hPr u P) = 1 := by
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk P.1.asIdeal), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (tieInv_spec hPr u P)
  have ha : (c₀ P).1 * Ideal.Quotient.mk P.1.asIdeal (tieInv hPr u P) = 1 := (congrArg (· * _) hc₀).trans h1
  have hp := tb_psi_incl hc n (tieEV hc hX hPr u P).1 (basePi_of_ok hX hPr u) (tieEV_over hc hX hPr u P) t x r ht hr
  refine (fvMeL_fLoc hc n (tieEV hc hX hPr u P).1 (basePi_of_ok hX hPr u) P.2 (tieEV_over hc hX hPr u P)
    ((basePi_of_ok hX hPr u).over_unique hc P.2 (tieEV_over hc hX hPr u P)) _ _ (fv_unit hPr u c₀ P) t).trans ?_
  exact ((congrArg (· * rll_psi hc n (tieEV hc hX hPr u P).1 (basePi_of_ok hX hPr u) P.1 t) ha).trans (one_mul _)).trans hp
end Formalism.L2.Col
