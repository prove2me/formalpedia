-- Prove2me | solution 1 for GlobalTheory.Ex.GtValues.isNsmul_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:29:55.427068+00:00
-- url     : https://prove2.me/submissions/c290a0d0-c060-4ea0-b4a3-00723f7a11db

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Theorems.hex_53.hex_ef.Thm_GlobalTheory_Ex_GtValues_exists_val
import Theorems.hex_38.hex_ab.Thm_GlobalTheory_Ex_GtValues_val_unique
import Theorems.hex_99.hex_2c.Thm_GlobalTheory_Ex_GtValues_exists_pt
import Theorems.hex_6a.hex_0b.Thm_GlobalTheory_Ex_GtValues_pt_unique
import Theorems.hex_2c.hex_b6.Thm_GlobalTheory_Ex_GtValues_isZero_val
import Theorems.hex_f9.hex_5e.Thm_GlobalTheory_Ex_GtValues_isAdd_val
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_db.hex_ff.Thm_GlobalTheory_Ex_NumOf_pt_unique
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_00.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_unique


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.GtValues
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {N : NumD F} (ν : NumOf D F N) (y : Sp F)
omit y
namespace GlobalTheory.Ex.GtValues
theorem _root_.solution (k : ℕ) {g g' : GtPtF D F} {c c' : N.Gt} (h : ν.Pt g c) (h' : ν.Pt g' c') :
    GtPtF.IsNsmul k g g' ↔ c' = c ^ k := by
  constructor
  · rintro ⟨gs, g₀, st, rfl⟩
    choose cs hcs using fun i => exists_val ν (gs i)
    have : ∀ (i : ℕ) (hi : i < k + 1), cs ⟨i, hi⟩ = c ^ i := fun i hi => by
      induction i with
      | zero => exact ((isZero_val ν (hcs _)).1 g₀).trans (pow_zero c).symm
      | succ i ih =>
        exact ((isAdd_val ν (hcs _) h (hcs _)).1 (st ⟨i, by omega⟩)).trans (by rw [pow_succ, ← ih (by omega)]; rfl)
    exact (val_unique ν h' (hcs _)).trans (this k (Nat.lt_succ_self k))
  · rintro rfl
    choose gs hgs using fun i : ℕ => exists_pt ν (c ^ i)
    exact ⟨fun i => gs i, (isZero_val ν (hgs 0)).2 (pow_zero c),
      fun i => (isAdd_val ν (hgs i) h (hgs (i + 1))).2 (pow_succ c i), pt_unique ν (hgs k) h'⟩
end GlobalTheory.Ex.GtValues
