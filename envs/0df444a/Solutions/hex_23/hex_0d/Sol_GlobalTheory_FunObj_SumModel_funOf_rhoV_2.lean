-- Prove2me | solution 2 for GlobalTheory.FunObj.SumModel.funOf_rhoV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:22.348369+00:00
-- url     : https://prove2.me/submissions/9504071b-1341-402e-87bf-3b6c384b28f1

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FrameSignSimple
import Theorems.hex_ec.hex_99.Thm_GlobalTheory_FunObj_SumModel_readOK
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_1e.hex_02.Thm_GlobalTheory_FunObj_funForm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.SumModel
open GlobalTheory.ChiGrid Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
namespace GlobalTheory.FunObj.SumModel
theorem _root_.solution {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] {n : ℕ} (emb : ι → E →+* ℂ) (σ : ι → DomWeight n)
    (γ : GL (Fin n) E) (F : VV ℂ σ) :
    funOf σ (rhoK σ (embGL emb γ) F) = rhoK (fun τ => (σ τ).dual) (invTrK (embGL emb γ)) (funOf σ F) := by
  obtain ⟨Φ, h, h', -⟩ := funForm (K := ℂ) σ
  rw [(h _ _).1 ((readOK σ).1 F), (h _ _).1 ((readOK σ).1 _), h']
end GlobalTheory.FunObj.SumModel
