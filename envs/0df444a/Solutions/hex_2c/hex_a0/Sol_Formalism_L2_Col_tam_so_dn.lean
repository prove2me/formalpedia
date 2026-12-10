-- Prove2me | solution 1 for Formalism.L2.Col.tam_so_dn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:46:40.620437+00:00
-- url     : https://prove2.me/submissions/b297bbe6-2616-414f-804b-925b97878847

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Theorems.hex_b7.hex_a1.Thm_Formalism_L2_Col_moveHyp_of_ok
import Theorems.hex_e4.hex_c6.Thm_Formalism_L2_Col_tieEV_over
import Theorems.hex_9e.hex_d5.Thm_Formalism_L2_Col_tud_sameOff_dn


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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word) (i : ℕ)
variable (Q : StepCrd Pr σ₀ (R.N i) fun c : StCl W Λ u i => (tudR W Λ u i c).1.L)
omit Q
include hX
namespace Formalism.L2.Col
theorem _root_.solution (P : Pr.vT u) (c : StCl W Λ u i) (g : Module.Dual (𝓞 X.E ⧸ P.1.asIdeal) ((tudR W Λ u i c).lk P)) (hg : g ≠ 0) :
    Deco.SameOff (Pr.vT u) Pr.vGs (tieEV hc hX hPr u P).1 (tudR W Λ u i c).1 ((tudR W Λ u i c).dnL P g).1 :=
  tud_sameOff_dn hc (tudR W Λ u i c) P (moveHyp_of_ok hPr u P) hg (tieEV_over hc hX hPr u P)
end Formalism.L2.Col
