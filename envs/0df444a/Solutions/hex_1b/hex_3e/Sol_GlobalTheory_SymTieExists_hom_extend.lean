-- Prove2me | solution 1 for GlobalTheory.SymTieExists.hom_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:53:01.835647+00:00
-- url     : https://prove2.me/submissions/5bda0cc1-b99c-47e5-a4b0-04e3cfc2d91a

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_17.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsSymmetricPositionLevel
import Definitions.hex_8e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAddChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymTieExists
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
namespace GlobalTheory.SymTieExists
theorem _root_.solution {A B C : Type} [AddCommGroup A] [AddCommGroup B] [CommGroup C]
    (hC : ∀ n : ℕ, n ≠ 0 → ∀ c : C, ∃ d : C, d ^ n = c) (i : A →+ B) (hi : Function.Injective i)
    (f : A →+ Additive C) : ∃ g : B →+ Additive C, ∀ a, g (i a) = f a := by
  letI : DivisibleBy (Additive C) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn u => by
    obtain ⟨d, hd⟩ := hC n hn (Additive.toMul u)
    exact ⟨Additive.ofMul d, congrArg Additive.ofMul hd⟩
  letI : DivisibleBy (Additive C) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible (Additive C)).extension_property_addMonoidHom i hi f
  exact ⟨g, fun a => DFunLike.congr_fun hg a⟩
end GlobalTheory.SymTieExists
