-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.finrank_cForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:48:05.301512+00:00
-- url     : https://prove2.me/submissions/2689d27f-1db2-4be8-a450-936c8d57f4a2

import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RightTranslationActionApply
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Theorems.hex_b8.hex_88.Thm_GlobalTheory_Mem_Col2_rank_cForms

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (σ : X.K →+* ℂ) (lam : X.Tau → DomWeight n)
variable (L : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (hX : X.Ok) :
    Module.finrank ℂ (cForms ST σ lam Λ) = Module.finrank X.K (formGSD (squarePk X lam L) Λ).EqFun :=
  congrArg Cardinal.toNat (rank_cForms σ lam L Λ hX)
end GlobalTheory.Mem.Col2
