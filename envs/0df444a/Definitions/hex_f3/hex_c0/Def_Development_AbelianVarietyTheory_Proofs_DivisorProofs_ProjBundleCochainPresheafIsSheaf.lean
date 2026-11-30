-- Prove2me | Definitions.hex_f3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjBundleCochainPresheafIsSheaf
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjBundleCochainPresheafIsSheaf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:40:20.044569+00:00
-- url     : https://prove2.me/theorems/f3c087f8-5819-57c3-9ab0-6ec3838057c6
-- title:
--   Proj Bundle Cochain Presheaf Is Sheaf
-- statement:
--   Definitions and structural lemmas for Proj Bundle Cochain Presheaf Is Sheaf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjBundleCochainPresheafIsSheaf.lean

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
namespace GlobalTheory.EtC.CotSheaf
def evF (p : ℕ) (V : Scheme.{0}) : Spc ⥤ Type :=
  (evaluation SimplexCategoryᵒᵖ PSh).obj (op (SimplexCategory.mk p)) ⋙ (evaluation Scheme.{0}ᵒᵖ Type).obj (op V)
instance (A B : Spc) (p : ℕ) (V : Scheme.{0}) : PreservesLimit (pair A B) (evF p V) := by
  unfold evF; infer_instance
def prodEquiv (A B : Spc) (p : ℕ) (V : Scheme.{0}) : Sx (A ⨯ B) p V ≃ Sx A p V × Sx B p V :=
  ((PreservesLimitPair.iso (evF p V) A B) ≪≫ Types.binaryProductIso _ _).toEquiv
variable {p : ℕ}
def mkS {A B : Spc} {V : Scheme.{0}} (a : Sx A p V) (b : Sx B p V) : Sx (A ⨯ B) p V := (prodEquiv A B p V).symm (a, b)
def mk1 {F : Spc} {W : Scheme.{0}} (z : Sx F p W) : Sx (sch.obj W ⨯ F) p W := mkS (A := sch.obj W) (𝟙 W) z
end GlobalTheory.EtC.CotSheaf
end


