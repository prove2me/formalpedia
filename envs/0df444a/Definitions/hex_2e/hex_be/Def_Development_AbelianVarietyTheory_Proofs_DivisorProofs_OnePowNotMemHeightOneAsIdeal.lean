-- Prove2me | Definitions.hex_2e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnePowNotMemHeightOneAsIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnePowNotMemHeightOneAsIdeal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:13:23.755157+00:00
-- url     : https://prove2.me/theorems/2ebe649a-7e76-5921-aba7-6c522781f095
-- title:
--   One Pow Not Mem Height One As Ideal
-- statement:
--   Definitions and structural lemmas for One Pow Not Mem Height One As Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnePowNotMemHeightOneAsIdeal.lean

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
namespace GlobalTheory.WtInterlaceC
open Finset GlobalTheory.SignedHC
def cnt (p : ℚ → Bool) (A B : Finset ℚ) : ℤ := ((A.filter fun x => p x).card : ℤ) - (B.filter fun x => p x).card
def IsUp (p : ℚ → Bool) : Prop := ∀ a b, a ≤ b → p a = true → p b = true
def Good (lo hi tot : ℤ) (A B : Finset ℚ) : Prop :=
  Disjoint A B ∧ (A.card : ℤ) - B.card = tot ∧ ∀ p, IsUp p → lo ≤ cnt p A B ∧ cnt p A B ≤ hi
end GlobalTheory.WtInterlaceC
namespace GlobalTheory.WtInterlaceC
open Finset GlobalTheory.SignedHC
end GlobalTheory.WtInterlaceC
namespace GlobalTheory.WtInterlaceC
open Finset GlobalTheory.SignedHC
end GlobalTheory.WtInterlaceC
namespace GlobalTheory.WtInterlaceC
open Finset GlobalTheory.SignedHC GlobalTheory.FunObj GlobalTheory.ChiGrid
section Num
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
end Num
end GlobalTheory.WtInterlaceC
namespace GlobalTheory.WtInterlaceC
open Finset GlobalTheory.SignedHC GlobalTheory.FunObj GlobalTheory.ChiGrid
end GlobalTheory.WtInterlaceC
namespace GlobalTheory.WtInterlaceC
open Finset GlobalTheory.SignedHC GlobalTheory.FunObj GlobalTheory.ChiGrid
section Min
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
end Min
end GlobalTheory.WtInterlaceC


