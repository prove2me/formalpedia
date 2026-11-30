-- Prove2me | Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T05:19:11.725725+00:00
-- url     : https://prove2.me/theorems/cb617465-52c0-5ca0-b6b1-764f32b75d37
-- title:
--   Jump Set Distinct Of Real Place Facts
-- statement:
--   Definitions and structural lemmas for Jump Set Distinct Of Real Place Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/JumpSetDistinctOfRealPlaceFacts.lean

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
structure JFacts (L : SizeData₂ D) (j : ℕ) (ρ : D.what₂.Tau) : Prop where
  hj1 : 1 ≤ j
  hjm : j ≤ D.R.m
  t_pos : 1 ≤ D.R.t
  t_odd : Odd D.R.t
  k_pos : 1 ≤ D.R.k - 1
  v_nonneg : ∀ a, 0 ≤ (D.hc ρ).v a
  v_le : ∀ a, (((D.hc ρ).v a : ℚ) : ℝ) ≤ L.Sc
  v_anti : ∀ a a' : Fin (D.R.k - 1), a.1 < a'.1 → (D.hc ρ).v a' < (D.hc ρ).v a
  b_mono : ∀ i i' : Fin D.R.m, i.1 < i'.1 → (D.hc ρ).b i < (D.hc ρ).b i'
  low_pos : ∀ i : Fin D.R.m, i.1 < j → ((D.R.t : ℚ) + 3) / 2 ≤ sz D j ρ - (D.hc ρ).b i
  low_neg : ∀ i : Fin D.R.m, j ≤ i.1 → sz D j ρ - (D.hc ρ).b i ≤ -(((D.R.t : ℚ) + 3) / 2)
  low_le : ∀ i, (((|sz D j ρ - (D.hc ρ).b i| : ℚ)) : ℝ) ≤ L.etaSz
  s_gt : L.etaSz + D.R.t + L.Sc < ((sz D j ρ : ℚ) : ℝ)
  s_le : ((sz D j ρ : ℚ) : ℝ) ≤ L.sc.b + L.etaSz + 1
  s_thick : (D.eTau ρ : D.R.GG) ∈ D.host.thickPlaces → L.sc.b ≤ ((sz D j ρ : ℚ) : ℝ)
  par_b : L.etaSz + D.R.t + L.Sc ≤ L.sc.b
  t_le_eta : (D.R.t : ℝ) ≤ L.etaSz
  Sc_pos : 0 < L.Sc
  eta_pos : 0 < L.etaSz
end GlobalTheory.JumpSets
end
noncomputable section
namespace GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
section HC
variable {R : Ranks} (P : HCParam R)
end HC
end GlobalTheory.JumpSets
end
noncomputable section
namespace GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
end GlobalTheory.JumpSets
end
noncomputable section
namespace GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
section JB
variable {L : SizeData₂ D} {j : ℕ} {ρ : D.what₂.Tau}
end JB
end GlobalTheory.JumpSets
end
noncomputable section
namespace GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
section Core
variable {L : SizeData₂ D} {j : ℕ} {ρ : D.what₂.Tau}
end Core
end GlobalTheory.JumpSets
end
noncomputable section
namespace GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Classical
variable {D : D7}
end GlobalTheory.JumpSets
end
noncomputable section
namespace GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
end GlobalTheory.JumpSets
end


