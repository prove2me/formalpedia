-- Prove2me | Definitions.hex_0e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInducedTypeCharEqProductList
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInducedTypeCharEqProductList
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:13:16.090463+00:00
-- url     : https://prove2.me/theorems/0e38ae69-1ec3-5514-95a8-8e8b596b7c08
-- title:
--   Harish Chandra Induced Type Char Eq Product List
-- statement:
--   Definitions and structural lemmas for Harish Chandra Induced Type Char Eq Product List, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInducedTypeCharEqProductList.lean

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypeCharacterConjugateInverse
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel GlobalTheory.GLq
open scoped Classical
namespace GlobalTheory.TypeCharProduct
section Abstract
variable {G L : Type} [Group G] [Fintype G] [Group L] [Fintype L]
def ind (P : G → Prop) (f : G → ℂ) (x : G) : ℂ :=
  ((Finset.univ.filter P).card : ℂ)⁻¹ * ∑ y : G, if P (y⁻¹ * x * y) then f (y⁻¹ * x * y) else 0
end Abstract
variable {p : ℕ} [Fact p.Prime]
def stdP (L : List (Pc p)) : (n : ℕ) → Mt p n → Prop :=
  List.rec (motive := fun _ => (n : ℕ) → Mt p n → Prop) (fun _ _ => True)
    (fun q L ih _ M => InPar q.1 M ∧ ih (degL L) (br q.1 (degL L) M)) L
def stdF (L : List (Pc p)) : (n : ℕ) → Mt p n → ℂ :=
  List.rec (motive := fun _ => (n : ℕ) → Mt p n → ℂ) (fun _ _ => 1)
    (fun q L ih _ M => q.2 (toG (tl q.1 M)) * ih (degL L) (br q.1 (degL L) M)) L
end GlobalTheory.TypeCharProduct
end


