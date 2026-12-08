-- Prove2me | solution 1 for Formalism.L2.Col.DetChrOf.chiDetTie_of_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:57:53.142633+00:00
-- url     : https://prove2.me/submissions/4d951525-5d86-4490-a4c8-4045271a8791

import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Definitions.hex_01.hex_fe.Def_Formalism_LocalToGlobal_Columns_DetChrOf
import Definitions.hex_63.hex_3b.Def_Formalism_LocalToGlobal_Columns_DetChrOfChi
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.DetChrOf
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
namespace Formalism.L2.Col.DetChrOf
theorem _root_.solution (σ₀ : X.K →+* ℂ) (Dc : DetChr X R.m) (hc : Formalism.BasicNotions.CMData X.F X.E) (Am : Formalism.L2.Ker.Amb X)
    (u : Pr.Word) (f : ∀ a : ℕ, Submodule (𝓞 X.E) (Sp X.E a) → ℂ)
    (hF : ∀ a b N N', Am.chiF a b N N' = f a N ^ (((b / 2 : ℕ) : ℤ)) * f b N' ^ (-((a / 2 : ℕ) : ℤ)))
    (hpt : ∀ j (cl : StCl W Λ u j), σ₀ ((Formalism.L2.DIV.detTw hc.sig Dc.chi (repPt W Λ hc u j cl) : X.Kˣ) : X.K) =
      f (R.N j) (repN W Λ u j cl)) :
    ChiDetTie W Λ σ₀ Dc hc Am u := by
  intro i _ c c'
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, map_zpow₀, hpt, hpt, hF]
  have ha : f (R.N i) (repN W Λ u i c) ≠ 0 := by
    rw [← hpt]; exact (map_ne_zero σ₀).mpr (Units.ne_zero _)
  have hb : f (R.N (i + 1)) (repN W Λ u (i + 1) c') ≠ 0 := by
    rw [← hpt]; exact (map_ne_zero σ₀).mpr (Units.ne_zero _)
  rw [zpow_neg, zpow_neg]
  field_simp
end Formalism.L2.Col.DetChrOf
