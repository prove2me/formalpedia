-- Prove2me | Definitions.hex_c8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIso
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:39:55.171696+00:00
-- url     : https://prove2.me/theorems/c8ecb7fa-a3bc-550c-8907-423e6ac73558
-- title:
--   Unitary Iso
-- statement:
--   Definitions and structural lemmas for Unitary Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryIso.lean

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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
noncomputable section
namespace GlobalTheory.EtC.GlueDisc
def pe (k : ℕ) (V : Scheme.{0}) : Spc ⥤ Type :=
  (evaluation _ _).obj (op (SimplexCategory.mk k)) ⋙ (evaluation _ _).obj (op V)
instance (k : ℕ) (V : Scheme.{0}) : PreservesLimitsOfShape (Discrete WalkingPair) (pe k V) := by
  unfold pe; infer_instance
def pairE (A B : Spc) (k : ℕ) (V : Scheme.{0}) : Sx (A ⨯ B) k V ≃ Sx A k V × Sx B k V :=
  ((PreservesLimitPair.iso (pe k V) A B) ≪≫ Types.binaryProductIso _ _).toEquiv
def mk {A B : Spc} {k : ℕ} {V : Scheme.{0}} (a : Sx A k V) (b : Sx B k V) : Sx (A ⨯ B) k V :=
  (pairE A B k V).symm (a, b)
variable {F : PSh} {B : Spc}
def lift {k : ℕ} {V : Scheme.{0}} (z : Sx (disc.obj F ⨯ B) k V) : Sx (sch.obj V ⨯ B) k V :=
  mk (show Sx (sch.obj V) k V from 𝟙 V) (Sx.map prod.snd z)
end GlobalTheory.EtC.GlueDisc
namespace GlobalTheory.EtC
open GlueDisc
end GlobalTheory.EtC


