-- Prove2me | Definitions.hex_a0.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_AbsMain
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_AbsMain
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:34:41.01426+00:00
-- url     : https://prove2.me/theorems/a0aab32c-949f-5dd4-9306-32fb951534e4
-- title:
--   Abs Main
-- statement:
--   Definitions and structural lemmas for Abs Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/AbsMain.lean

import Definitions.hex_42.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_IntegralityGoodReduction
import Definitions.hex_15.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_Acyclic
import Definitions.hex_9f.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_ShiftUp
import Definitions.hex_c9.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_ShiftOne
import Definitions.hex_78.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_ShiftZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Dr
def UpperTheory.V.Lit.Dr.kerRep {Γ A B : Type} [Group Γ] [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (ρ : Representation ℂ Γ A) (σ : Representation ℂ Γ B) (f : A →ₗ[ℂ] B) (hf : ∀ γ x, f (ρ γ x) = σ γ (f x)) :
    Representation ℂ Γ (LinearMap.ker f) where
  toFun γ := (ρ γ).restrict (fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hf, hx, map_zero])
  map_one' := by ext x; simp
  map_mul' γ δ := by ext x; simp


