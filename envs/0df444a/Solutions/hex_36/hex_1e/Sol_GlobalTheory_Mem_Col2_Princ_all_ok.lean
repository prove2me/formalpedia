-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Princ.all_ok
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:46:21.054031+00:00
-- url     : https://prove2.me/submissions/1d2a7105-f769-4d48-a379-a532094f844f

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_a0.hex_85.Thm_GlobalTheory_Mem_Col2_Law_Fi_ne_bot
import Theorems.hex_a6.hex_4c.Thm_GlobalTheory_Mem_Col2_Law_atLaws
import Theorems.hex_05.hex_00.Thm_GlobalTheory_Mem_Col2_Princ_atIn_ok
import Theorems.hex_39.hex_b1.Thm_GlobalTheory_Mem_Col2_Princ_chainIn_ok
import Theorems.hex_16.hex_0a.Thm_GlobalTheory_Mem_Col2_Princ_cl_nonempty
import Theorems.hex_b0.hex_e6.Thm_GlobalTheory_Mem_Col2_Princ_perIn_ok
import Theorems.hex_26.hex_81.Thm_GlobalTheory_Mem_Col2_Princ_perIn_over
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
theorem solution (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (hf : X.f = R.f) (u : Pr.Word)
    (sg : X.Tau → DomWeight (R.N R.m - 1)) (hc : X.Tau → HCParam R) (Pl : Rows.Places X.K) :
    ∃ (σ : X.K →+* ℂ) (I : ChainIn X.E X.K X.Tau R) (J : AtIn I) (Q : PerIn I), FOk X.emb σ ∧ I.Ok ∧ J.Ok ∧ Q.Ok ∧ Q.Over J ∧
      J.Laws X.emb σ hc ∧ Nonempty (FmIn J Pl) ∧ (∀ i, Nonempty (I.S i).Cl) ∧ (I.S 0).Fi X.emb σ (lamT hc 0) ≠ ⊥ ∧
      I.DG = DGam X.E R := by
  obtain ⟨σ, hσ⟩ := hX.conjK
  obtain ⟨psi, hJ⟩ := atIn_ok u (fun _ _ => 1) hX hPr hbig hf
  have hI := chainIn_ok u (fun _ _ => 1) hX hPr hbig
  obtain ⟨c⟩ := cl_nonempty (R := R) u (fun _ _ => 1) 0
  refine ⟨σ, _, _, perIn X Pr R u _ sg, ⟨hX.conjE, hX.emb_star, hσ⟩, hI, hJ, perIn_ok u _ hX hPr sg, perIn_over u _ hPr sg psi,
    Law.atLaws _ _ _ hI hJ hc, ⟨fmIn _ Pl (Fintype.equivOfCardEq ?_)⟩, cl_nonempty u _, Law.Fi_ne_bot _ hJ.free0 c _ _ _, rfl⟩
  exact (Fintype.card_coe _).trans (hPr.vT_card u)
