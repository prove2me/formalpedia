-- Prove2me | Definitions.hex_8d.hex_03.Def_VojtaConjecture_Arithmetic_TowerBounds_Data
-- name    : VojtaConjecture_Arithmetic_TowerBounds_Data
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:25.525662+00:00
-- url     : https://prove2.me/theorems/8d037ca2-4053-5df1-be29-50242871b3a3
-- title:
--   Data for explicit Vojta bounds
-- statement:
--   A structure packaging an atlas, equations for the canonical, boundary and ample divisors, and sections witnessing bigness, all of size bounded by $g$.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:294

import Mathlib
import Definitions.hex_03.hex_65.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Atlas_IsEquation
import Definitions.hex_05.hex_1e.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Atlas_Size
import Definitions.hex_51.hex_3d.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsBigBy
import Definitions.hex_da.hex_58.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Divisor_IsDivisorOf

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
noncomputable section
namespace Arithmetic.TowerBounds
open NumberField Module TopologicalSpace Arithmetic.VojtaInequality.EffectiveForm Arithmetic.CompleteVarieties Variety
section
variable {k : Type} [Field k] [NumberField k] {V : Variety k}

structure Data (K D A : V.Divisor) (g : ℕ) where
  q : ℕ
  s : ℕ
  atlas : V.Atlas q s
  φ : V.K
  κ : Fin (q + 1) → V.K
  h : Fin (q + 1) → V.K
  a : Fin (q + 1) → V.K
  m : ℕ
  σ : Fin (V.dim + 1) → V.K
  nonempty : ∀ i, ∃ x, x ∈ (atlas.U i).1
  size : atlas.Size g
  form : K.IsDivisorOf (φ • wedge atlas.τ) ∧ Common.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g atlas.τ φ
  equations : ∀ i, atlas.IsEquation g K i (κ i) ∧ atlas.IsEquation g D i (h i) ∧ atlas.IsEquation g A i (a i)
  sections : A.IsBigBy m σ ∧ m ≤ g ∧ ∀ l, Common.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g atlas.τ (σ l)


