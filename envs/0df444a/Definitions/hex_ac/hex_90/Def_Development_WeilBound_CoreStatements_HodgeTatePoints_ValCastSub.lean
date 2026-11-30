-- Prove2me | Definitions.hex_ac.hex_90.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ValCastSub
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_ValCastSub
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:27:58.256124+00:00
-- url     : https://prove2.me/theorems/ac90a121-3bb6-5c31-b111-aa61a53b778b
-- title:
--   Val Cast Sub
-- statement:
--   Definitions and structural lemmas for Val Cast Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ValCastSub.lean

import Mathlib
import Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CompMemAddFun
import Definitions.hex_32.hex_38.Def_ReciprocityTheory_DualLattices_HasLenLeOfSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
namespace PositivityTheory.HtPt.Sgp
variable {R : Type} [CommRing R]
def qq (p : ℕ) (R : Type) [CommRing R] (g : ℕ) : LieDualModP p R g →ₗ[R] (Fin g → R ⧸ Ideal.span {(p : R)}) :=
  Submodule.liftQ _ (LinearMap.pi fun i => (Ideal.span {(p : R)}).mkQ ∘ₗ LinearMap.proj i)
    (Submodule.smul_le.2 fun _ hr _ _ => LinearMap.mem_ker.2 (funext fun _ =>
      (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mul_mem_right _ _ hr)))
variable {C : Type} [Field C] [Algebra R C] {v : Valuation C NNReal}
theorem aug_le {N : Type} [AddCommGroup N] (M : Submodule R (N → C)) : augIdeal M ≤ M := fun _ h => h.1
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
end PositivityTheory.HtPt.Sgp


