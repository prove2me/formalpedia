-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Princ.perIn_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:32:13.236463+00:00
-- url     : https://prove2.me/submissions/b1861ce6-757a-4faa-b513-d86b44002093

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_ef.hex_28.Thm_GlobalTheory_Mem_Col2_tilH_N
import Theorems.hex_a5.hex_a3.Thm_GlobalTheory_Mem_Col2_tilH_f
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_bb.hex_15.Thm_Formalism_L2_Col_piT_notMem_vGs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
open GlobalTheory.Mem.Col2.Princ
variable (X : Fields) (Pr : Primes X) (R : Ranks) (u : Pr.Word)
variable (Jt : ∀ i, (Formalism.L2.Ker.DVar X.Tau (R.N i) (R.N (i + 1)) →₀ ℕ) → ℂ)
variable {X Pr R}
namespace GlobalTheory.Mem.Col2.Princ
theorem _root_.solution (hPr : Pr.Ok) (sg : X.Tau → DomWeight (R.N R.m - 1)) (psi : ∀ P : Pr.vT u, AddChar (Res P.1) ℂ) :
    (perIn X Pr R u Jt sg).Over (atIn X Pr R u Jt psi) where
  norm_tz := by
    show star (star ((Pr.piT u : 𝓞 X.E) : X.E)) * star ((Pr.piT u : 𝓞 X.E) : X.E) = (Pr.T u : X.E)
    rw [star_star]
    have h := congrArg (algebraMap (𝓞 X.E) X.E) (hPr.piT_norm u)
    rw [map_mul, map_natCast] at h
    exact h
  N_til _ p x := tilH_N _ p.1.1.deco (conj_piT_notMem hPr u) (piT_notMem_vGs hPr u) x
  f_til _ p P x hx := tilH_f _ p.1.1.deco (conj_piT_notMem hPr u) (piT_notMem_vGs hPr u) P x hx
end GlobalTheory.Mem.Col2.Princ
