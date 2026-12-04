-- Prove2me | Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T15:52:15.816058+00:00
-- url     : https://prove2.me/theorems/c3441ac2-9f52-5fc5-adee-0e7b7d9d0919
-- title:
--   Pairs Of Square Triple
-- statement:
--   Definitions and structural lemmas for Pairs Of Square Triple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PairsOfSquareTriple.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_75.hex_af.Thm_UpperTheory_MUQ_even
import Theorems.hex_28.hex_be.Thm_UpperTheory_MU_even

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.Inhab
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
section General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
  {X : Chars F E}
example : BorelSpace (AE F E)ˣ := ⟨rfl⟩
example {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (K : Subgroup (UA σ J)) : BorelSpace K :=
  haveI : BorelSpace (UA σ J) := ⟨rfl⟩
  Subtype.borelSpace _
example {a a' : ℕ} {G : Geo σ a a'} (h : G.IsGood B) : 2 * ((a - a') / 2) + a' = a ∧ 2 ≤ (a - a') / 2 := by
  obtain ⟨k, hk⟩ := h.even
  have h1 := h.lt
  have h2 := h.eBig
  omega
example : (9 - (1 + 2)) / 2 + 1 = 4 ∧ (7 + 2 - 3) / 2 = 3 := by decide
end General
section Grid
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil
  GlobalTheory.StdFrames Formalism.L2.DIV GlobalTheory.FunObj
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
end Grid
end GlobalTheory.ThK.Inhab
end


