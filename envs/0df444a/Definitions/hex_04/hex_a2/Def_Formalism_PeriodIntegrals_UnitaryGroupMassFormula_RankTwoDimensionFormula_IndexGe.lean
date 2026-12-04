-- Prove2me | Definitions.hex_04.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IndexGe
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IndexGe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T13:02:41.953571+00:00
-- url     : https://prove2.me/theorems/04a2b051-5c00-5e09-8b67-e929b7d42def
-- title:
--   Index Ge
-- statement:
--   Definitions and structural lemmas for Index Ge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IndexGe.lean

import Mathlib
import Definitions.hex_6d.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DimFormCOfThree
import Theorems.hex_7f.hex_95.Thm_Formalism_L2_SG_GGMirabolic_isUni_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.MainNotions.S.Cnt
namespace PI.UnitaryDimensionFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def cj {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (s : Hfin X u) : X.B.I.Gf :=
  (X.xu u)⁻¹ * (s : X.B.I.Gf) * X.xu u
def UniSub : Prop :=
  ∀ (F : Type) [Field F] (k : ℕ) (x y : GL (Fin k) F), Formalism.L2.SG.GGMirabolic.IsUni k x →
    Formalism.L2.SG.GGMirabolic.IsUni k y →
      Formalism.L2.SG.GGMirabolic.IsUni k (x * y) ∧ Formalism.L2.SG.GGMirabolic.IsUni k x⁻¹
def IdxHom : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), Formalism.L2.SG.RowsConc.ConcTie X Y →
    levi Y.TR (1 : X.B.I.Gf) = 1 ∧
    (∀ s t : Hfin X u, cj X u s ∈ X.B.I.Kset → cj X u t ∈ X.B.I.Kset →
      levi Y.TR (cj X u (s * t)) = levi Y.TR (cj X u s) * levi Y.TR (cj X u t)) ∧
    ∀ s : Hfin X u, cj X u s ∈ X.B.I.Kset → s ∈ Ku X u Y.hK →
      ∀ v, Formalism.L2.SG.GGMirabolic.IsUni D.R.k (levi Y.TR (cj X u s) v)
def IdxSurj : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), Formalism.L2.SG.RowsConc.ConcTie X Y →
    ∀ A : Iof Y.TR, ∃ s : Hfin X u, cj X u s ∈ X.B.I.Kset ∧ levi Y.TR (cj X u s) = A
variable {D : D7} {X : HidaSetting D}
def Uprod (hU : UniSub) (TR : TypedRed X) : Subgroup (Iof TR) where
  carrier := {x | ∀ v, Formalism.L2.SG.GGMirabolic.IsUni D.R.k (x v)}
  one_mem' := fun _ => Formalism.L2.SG.GGMirabolic.isUni_one
  mul_mem' := fun {a b} ha hb v => (hU _ _ _ _ (ha v) (hb v)).1
  inv_mem' := fun {a} ha v => (hU _ _ _ _ (ha v) (ha v)).2
end PI.UnitaryDimensionFormula


