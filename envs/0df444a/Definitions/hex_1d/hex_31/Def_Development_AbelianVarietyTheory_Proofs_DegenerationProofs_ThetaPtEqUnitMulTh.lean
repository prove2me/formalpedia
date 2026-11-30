-- Prove2me | Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:00:48.292387+00:00
-- url     : https://prove2.me/theorems/1d315061-9942-4d27-96ce-06ab1e5f7e40
-- title:
--   Theta Pt Eq Unit Mul Th
-- statement:
--   Definitions and structural lemmas for Theta Pt Eq Unit Mul Th, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaPtEqUnitMulTh.lean

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ThetaCompare
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T : Over S}
def Reg (L : LB A.left) (y : T.left) (J : (T.left ⟶ A.left) → L.ι)
    (w : ∀ (U : Type) [CommGroup U], ((T ⊗ A ⟶ A) → U) → U) (F : (T ⟶ A) → (T.left.presheaf.stalk y)ˣ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (φ : K → ((T ⊗ A).left ⟶ A.left)) (ε : K → ℤ) (u : LB.Gen (LB.LinComb L φ ε)),
    u.IsGen ∧ (∀ (U : Type) [CommGroup U] (h : ((T ⊗ A).left ⟶ A.left) → U),
      ∏ k, h (φ k) ^ ε k = w U (fun m => h m.left)) ∧ ∀ a, val u (ptSecT A a).left y J = F a
section
variable {y : T.left} {J : (T.left ⟶ A.left) → L.ι}
  {w w' : ∀ (U : Type) [CommGroup U], ((T ⊗ A ⟶ A) → U) → U} {F F' : (T ⟶ A) → (T.left.presheaf.stalk y)ˣ}
theorem Reg.pull (hJ : Good L y J) (h : Reg L y J w F) (m : T ⊗ A ⟶ A) :
    Reg L y J (fun U _ h => w U (fun q => h (lift (fst T A) m ≫ q))) (fun z => F (ptSecT A z ≫ m)) := by
  obtain ⟨K, _, φ, ε, u, hu, hw, hF⟩ := h
  refine ⟨_, _, _, _, LB.pullGen L _ _ u (lift (fst T A) m).left, DVR.pullGen_isGen _ _ _ _ hu _,
    fun U _ h => hw U (fun q => h ((lift (fst T A) m).left ≫ q)), fun a => (val_pull hJ _ _ _).trans ?_⟩
  refine Eq.trans ?_ (hF _)
  rw [← Over.comp_left, comp_lift]
  simp only [ptSecT, lift_fst]
end
end GlobalTheory.ThetaCompare
namespace GlobalTheory
end GlobalTheory


