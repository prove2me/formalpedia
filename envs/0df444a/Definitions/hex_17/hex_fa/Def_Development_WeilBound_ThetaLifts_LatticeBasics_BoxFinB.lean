-- Prove2me | Definitions.hex_17.hex_fa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinB
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinB
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:16:31.940323+00:00
-- url     : https://prove2.me/theorems/17fa4771-6e49-5723-9100-da86e765e44a
-- title:
--   Box Fin B
-- statement:
--   Definitions and structural lemmas for Box Fin B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinB.lean

import Mathlib
import Definitions.hex_93.hex_b2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinA
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
def nf (z : κ → AF F) : κ → mixedEmbedding.mixedSpace F := fun i => evI F (z i)
def fn (z : κ → AF F) : κ → Af F := fun i => (z i).2
def DP (a : κ → mixedEmbedding.mixedSpace F) (L : (κ → mixedEmbedding.mixedSpace F) →L[ℝ] ℝ) (Φ : (κ → AF F) → ℂ) :
    (κ → AF F) → ℂ :=
  fun z => fderiv ℝ (fun x => Φ (pt x (fn z))) (nf z) a + (-(2 * Real.pi * Complex.I) * (L (nf z) : ℂ)) * Φ z
def D (w : (κ → AF F) × (κ → AF F)) : ((κ → AF F) → ℂ) → (κ → AF F) → ℂ := DP (nf w.1) (linForm (nf w.2))
structure Imp (ψ : AddChar (AF F) ℂ) (T : Module.End ℂ ((κ → AF F) → ℂ)) (g : (κ → AF F) × (κ → AF F) → (κ → AF F) × (κ → AF F)) :
    Prop where
  pres : ∀ φ ∈ schA F κ, T φ ∈ schA F κ
  adm : ∀ l ∈ (adeleClass F).adm κ, l ∘ₗ T ∈ (adeleClass F).adm κ
  add : ∀ w w', g (w + w') = g w + g w'
  smul : ∀ (c : AF F) w, g (c • w) = c • g w
  impl : ∀ w, ∀ φ ∈ schA F κ, T (schr ψ w φ) = schr ψ (g w) (T φ)
variable {T : Module.End ℂ ((κ → AF F) → ℂ)} {g : (κ → AF F) × (κ → AF F) → (κ → AF F) × (κ → AF F)}
end GlobalTheory.ThK.Dbl.Box
end


