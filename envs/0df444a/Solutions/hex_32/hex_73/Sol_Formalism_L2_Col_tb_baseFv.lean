-- Prove2me | solution 1 for Formalism.L2.Col.tb_baseFv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T20:59:55.789821+00:00
-- url     : https://prove2.me/submissions/e8c47ecb-a7a6-479a-bbba-d75098a7b207

import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
import Definitions.hex_84.hex_ab.Def_Formalism_LocalToGlobal_Columns_TiedXpB
import Theorems.hex_47.hex_c0.Thm_Formalism_L2_Col_hermForm_lastVector_apply
import Theorems.hex_43.hex_1b.Thm_Formalism_L2_Col_tb_fvMe_fLoc
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_ba.hex_b6.Thm_Formalism_L2_Col_Val_lat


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
variable (s : DecoCl n (Pr.vT u) Pr.vGs Λ.grp → DecoSet X.E n (Pr.vT u) Pr.vGs)
  (hS : DecoPtSurj hc n (Pr.vT u) Pr.vGs) (hs : ∀ c, decoCls n (Pr.vT u) Pr.vGs Λ.grp (s c) = c)
  (Q : StepCrd Pr σ₀ n fun c => (s c).1.L)
set_option maxHeartbeats 1000000
namespace Formalism.L2.Col
theorem _root_.solution (P : Pr.vT u) (hc₀ : (c₀ P).1 = Ideal.Quotient.mk P.1.asIdeal (cO X.E (Pr.piT u)))
    (t : latS (F := X.F) ((tieEV hc hX hPr u P).1.adicCompletion X.F) (intV X.E (tieEV hc hX hPr u P).1)
      (Submodule.span (𝓞 X.E) (dualSet (hc.sig : X.E →+* X.E) Q.J (clsG hc hX hPr σ₀ u Λ c₀ s hS hs Q).lev.Lb)))
    (x : Fin n → X.E) (r : 𝓞 X.E)
    (ht : t.1 = fun a => inclE (F := X.F) ((tieEV hc hX hPr u P).1.adicCompletion X.F) (x a))
    (hr : algebraMap (𝓞 X.E) X.E r =
      hform (hc.sig : X.E →+* X.E) Q.J (Pi.single (lastIdx n) (algebraMap (𝓞 X.E) X.E (Pr.piT u))) x) :
    tieFMe hc hX hPr σ₀ u Λ c₀ s hS hs Q P
      ((clsG hc hX hPr σ₀ u Λ c₀ s hS hs Q).lev.fT (tieEV hc hX hPr u P).1 (tieEV hc hX hPr u P).2 t) =
        Ideal.Quotient.mk P.1.asIdeal r := by
  obtain ⟨J, f, bad, emb, lat, l0, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Q
  exact tb_fvMe_fLoc hc hX hPr u c₀ P hc₀ t x r ht (hr.trans (hermForm_lastVector_apply hc u x))
end Formalism.L2.Col
