-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.IsSubLev.rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:19:05.601971+00:00
-- url     : https://prove2.me/submissions/6c1fe7d0-fe87-4881-921e-d0c754a16d52

import Mathlib
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanMapNabKDelK
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RightTranslationActionApply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))} (σ : X.K →+* ℂ) (lam : X.Tau → DomWeight n)
namespace GlobalTheory.Mem.Col2
namespace IsSubLev
theorem _root_.solution {Λ Λ' : LevFam X.E X.K n SG} {Θ : LevQFam X.E X.K n Q} {H : Subgroup (FrmG Λ Θ)} (h : IsSubLev Λ Λ' Θ H)
    (γ : UF X.E n) : ((γ, 1) : FrmG Λ Θ) ∈ H := (h.mem _).2 (one_mem _)
end IsSubLev
end GlobalTheory.Mem.Col2
