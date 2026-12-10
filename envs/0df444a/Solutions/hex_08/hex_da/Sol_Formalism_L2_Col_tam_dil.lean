-- Prove2me | solution 1 for Formalism.L2.Col.tam_dil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:13:23.363152+00:00
-- url     : https://prove2.me/submissions/7b89a4db-4ac2-4ce9-bcd0-c2766e88ff2f

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Theorems.hex_58.hex_56.Thm_Formalism_L2_Col_tam_diaL
import Theorems.hex_89.hex_f1.Thm_Formalism_L2_Col_tam_lat
import Theorems.hex_5e.hex_9d.Thm_Formalism_L2_Col_Deco_IsDnA_dia1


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
namespace Formalism.L2.Col
theorem _root_.solution (P : Pr.vT u) (a : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) (c : StCl W Λ u i) :
    Formalism.L2.Forms.mulLat (tamG hc Q (tamMv W Λ u i ((tudR W Λ u i c).dia1 P a))).1.1 (Q.lat (tamDil W Λ u i P a c)) = Q.lat c ∧
      (∀ (x : ↥(dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat (tamDil W Λ u i P a c))))
        (hx : (tamG hc Q (tamMv W Λ u i ((tudR W Λ u i c).dia1 P a))).1.1 *ᵥ x.1 ∈ dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c)),
        (tudR W Λ u i (tamDil W Λ u i P a c)).fv P (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P (tamDil W Λ u i P a c) x) =
          a.1 * (tudR W Λ u i c).fv P (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P c ⟨_, hx⟩)) ∧
      ∀ P' : Pr.vT u, P' ≠ P → ∀ (x : ↥(dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat (tamDil W Λ u i P a c))))
        (hx : (tamG hc Q (tamMv W Λ u i ((tudR W Λ u i c).dia1 P a))).1.1 *ᵥ x.1 ∈ dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c)),
        (tudR W Λ u i (tamDil W Λ u i P a c)).fv P' (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P' (tamDil W Λ u i P a c) x) =
          (tudR W Λ u i c).fv P' (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P' c ⟨_, hx⟩) := by
  have hfv := tie_fv hc hPr σ₀ u (tudR W Λ u i) Q
  obtain ⟨hL, -, hf⟩ := tam_lat W Λ hc σ₀ u i Q ((tudR W Λ u i c).dia1 P a)
  obtain ⟨h1, h2, h3⟩ := tam_diaL (tudR W Λ u i c) P a
  have hlat : Q.lat c = (tudR W Λ u i c).1.L := congrFun Q.hlat c
  refine ⟨?_, ?_, ?_⟩
  · exact hL.trans (h1.trans hlat.symm)
  · intro x hx
    rw [hfv, hfv]
    exact (hf P x.1).trans (h2 _)
  · intro P' hP' x hx
    rw [hfv, hfv]
    exact (hf P' x.1).trans (congrFun (h3 P' hP') _)
end Formalism.L2.Col
