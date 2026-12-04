-- Prove2me | solution 1 for GlobalTheory.AbPartSym.sym_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:07:03.063835+00:00
-- url     : https://prove2.me/submissions/d0ea7a55-55c3-4c34-b66e-3a7199a36cb6

import Mathlib
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_d8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_3e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartIsoCarriesSymmetryValues
import Theorems.hex_d6.hex_84.Thm_GlobalTheory_AbPartSym_val_sym_move
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_02.hex_3d.Thm_GlobalTheory_ThetaInValues_sU_val
import Theorems.hex_ed.hex_cf.Thm_GlobalTheory_ThetaInValues_sym_eq
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_79.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStk_valF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.Ex.AbPartIso
noncomputable section
open GlobalTheory GlobalTheory.AbPartSym
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R}
open GlobalTheory.ThetaInValues
namespace GlobalTheory.AbPartSym
theorem _root_.solution : GlobalFnsSt → AllIso fun {_} _ _ {_} {_} {F} _ _ {N} {N'} ν ν' {_} w f =>
    ∀ x, (N'.σ (f x) : F) * wVal ν ν' w f x = (N.σ x : F) * wVal ν ν' w f x⁻¹ := by
  intro hG R _ _ D D' F _ _ N N' ν ν' φ w f hφ hw hf x
  obtain ⟨y⟩ : Nonempty (TF (R := R) F).left := inferInstanceAs (Nonempty (PrimeSpectrum F))
  have c : ∀ a, lift (𝟙 _) (ν.eA a) ≫ φ.hom ≫ snd _ _ = ν'.eA (f a) := fun a => by
    rw [← Category.assoc, hf a, lift_snd]
  have v : ∀ a, sR y (wVal ν ν' w f a) = (gw w (lift (𝟙 (TF (R := R) F)) (ν.eA a)).left y
      (ν'.J (ν'.eA (f a)).left) (fun _ => ν.J (ν.eA a).left)).val := fun a => by
    refine toStk_valF _ _ y ?_ _
    refine ⟨mem_pull.2 ?_, mem_pull.2 ?_⟩
    · have := good ν' y (ν'.eA (f a)).left
      conv at this => enter [2]; rw [← c a]
      exact this
    · have := good ν y (ν.eA a).left
      conv at this => enter [2]; rw [← lift_snd (𝟙 (TF (R := R) F)) (ν.eA a)]
      exact this
  have key := val_sym_move hG (φ.hom ≫ snd _ _) hφ.2 w hw (𝟙 _) (ν.eA x) (good ν y) (good ν' y)
  rw [← map_inv ν.eA, c, c, sym_eq, sym_eq] at key
  refine (sR (R := R) y).injective ?_
  rw [map_mul, map_mul, v, v, ← sU_val, ← sU_val, key, ← Units.val_mul, ← Units.val_mul]
  congr 1
  rw [mul_right_comm, inv_mul_cancel_right, mul_comm]
end GlobalTheory.AbPartSym
