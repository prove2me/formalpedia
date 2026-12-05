-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Princ.cl_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:07:28.488048+00:00
-- url     : https://prove2.me/submissions/d8c87b7e-1c1d-40e2-825c-6a49647ef478

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_0d.hex_59.Thm_GlobalTheory_Mem_Col2_ptY_nonempty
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
theorem solution (i : ℕ) : Nonempty ((chainIn X Pr R u Jt).S i).Cl := by
  have : NeZero (R.N i) := ⟨(R.N_pos i).ne'⟩
  obtain ⟨p⟩ := ptY_nonempty (ST := Pr.vT u) (SG := Pr.vGs) (Q := ∅) (Ys.triv X (R.N i)) ⟨∅, rfl⟩
  exact ⟨((chainIn X Pr R u Jt).S i).cl () p⟩
