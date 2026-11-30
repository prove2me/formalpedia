-- Prove2me | Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:46:46.481237+00:00
-- url     : https://prove2.me/theorems/8e9b0bcb-1717-4656-9157-fd9f075a81c3
-- title:
--   Eq Of Agree On Torsion
-- statement:
--   Definitions and structural lemmas for Eq Of Agree On Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/EqOfAgreeOnTorsion.lean

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.EndOnTorsion
open CechPic LBGerm TorsionZero
section Sections
variable {X Y : Scheme.{0}}
def tensSec {A B : LB X} (s : A.Sec) (t : B.Sec) : (tens A B).Sec :=
  secOfGerm (fun p => resG X (inf_le_left : A.U p.1 ⊓ B.U p.2 ≤ _) (s.f p.1) *
      resG X (inf_le_right : A.U p.1 ⊓ B.U p.2 ≤ _) (t.f p.2)) fun y p q hp hq => by
    have e : ∀ p : A.ι × B.ι, y ∈ A.U p.1 ⊓ B.U p.2 →
        gs (𝟙 X) y _ (resG X (inf_le_left : A.U p.1 ⊓ B.U p.2 ≤ _) (s.f p.1) *
          resG X (inf_le_right : A.U p.1 ⊓ B.U p.2 ≤ _) (t.f p.2)) =
        gs (𝟙 X) y _ (s.f p.1) * gs (𝟙 X) y _ (t.f p.2) := fun p hp =>
      (gs_mul _ y _ hp _ _).trans (congrArg₂ (· * ·) (gs_res _ y _ hp _) (gs_res _ y _ hp _))
    refine (e p hp).trans (Eq.trans ?_ (congrArg₂ (· * ·)
      (congrArg Units.val (gm_tens A B (𝟙 X) y p q hp hq)) (e q hq)).symm)
    rw [gs_compat s (𝟙 X) y hp.1 hq.1, gs_compat t (𝟙 X) y hp.2 hq.2, Units.val_mul]
    exact mul_mul_mul_comm _ _ _ _
def subSec {A : LB X} (s t : A.Sec) : A.Sec where
  f i := s.f i - t.f i
  compat i j := by rw [map_sub, map_sub, s.compat i j, t.compat i j, mul_sub]
def IsLocus (c : Pic X) (W : X.Opens) : Prop :=
  ∃ (L : LB X) (hL : L.IsLB) (s : L.Sec), cls L hL = c ∧ nonzeroLocus s = W
def minor {M : LB X} (f f' : Y ⟶ X) (s t : M.Sec) : (tens (M.pull f) (M.pull f')).Sec :=
  subSec (tensSec (secPull s f) (secPull t f')) (tensSec (secPull t f) (secPull s f'))
variable {F : Type} [Field F]
end Sections
section Classes
variable {K : Type} [Field K] (P : PolAV (Sp K))
variable {O : Type} [Ring O] [StarRing O] (ρ : P.OAct O)
end Classes
end GlobalTheory.EndOnTorsion
namespace GlobalTheory
end GlobalTheory


