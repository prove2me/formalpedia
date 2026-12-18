-- Prove2me | Definitions.hex_77.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationDataNsmulRescaleKeepsLaws
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationDataNsmulRescaleKeepsLaws
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T00:00:35.386903+00:00
-- url     : https://prove2.me/theorems/77cbabec-f4a4-501b-a93a-c159eeadeeaa
-- title:
--   Degeneration Data Nsmul Rescale Keeps Laws
-- statement:
--   Definitions and structural lemmas for Degeneration Data Nsmul Rescale Keeps Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerationDataNsmulRescaleKeepsLaws.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_30.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_pt2
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UCanon.MulDeg
variable {R : Type} [CommRing R] [IsDomain R]
def tau3 (D : DegPre R) (s a b : D.X) :=
  LB.mulGen D.P.L _ _ _ _
    (LB.mulGen D.P.L _ _ _ _
      (LB.mulGen D.P.L _ _ _ _ (D.psi s) (LB.invGen D.P.L _ _ (D.psi a)))
      (LB.invGen D.P.L _ _ (D.psi b)))
    (LB.invGen D.P.L _ _ D.rigK)
theorem corr_balanced_degenerationData_rosati (D : DegPre R) (f g : D.P.A ⟶ D.P.A) (p q : D.X → D.X) (h : D.TauBal f g p q)
    (u : LB.Gen (LB.LinComb D.P.L (rosatiφ D.P.A f g) rosatiε)) (hu : u.IsGen)
    (h1 : LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u (zero2 D.P.A)) (LB.oneGen D.P.L))
    (y y' a a' s t : D.X) (ha : a = p y) (ha' : a' = q y') (hs : s = p y + y') (ht : t = y + q y') :
    LB.Gen.Corr D.P.L _ _ _ _
      (LB.mulGen D.P.L _ _ _ _ (tau3 D s a y') (LB.pullGen D.P.L _ _ u (D.pt2 y y')))
      (tau3 D t y a') := by
  subst ha ha' hs ht
  exact h u hu h1 y y'
variable {O : Type} [CommRing O] [StarRing O]
local instance modMul (D : DegPre R) [h : Module O D.X] (n : ℕ) : Module O (mulDeg D n).X := h
def mulAct (D : DegPre R) [Module O D.X] (oa : D.OAct O) (n : ℕ) : (mulDeg D n).OAct O where
  onB := oa.onB
  c_lin := fun a (y : D.X) => by
    show D.c (n • (a • y)) = D.c (n • y) ≫ oa.onB.act a
    rw [smul_comm n a y, oa.c_lin]
  tau_bal := fun a u hu h1 (y y' : D.X) =>
    corr_balanced_degenerationData_rosati D _ _ _ _ (oa.tau_bal a) u hu h1 (n • y) (n • y') (n • (a • y)) (n • (star a • y'))
      (n • (a • y + y')) (n • (y + star a • y')) (smul_comm n a y) (smul_comm n (star a) y')
      (by rw [nsmul_add, smul_comm n a y]) (by rw [nsmul_add, smul_comm n (star a) y'])
end GlobalTheory.UCanon.MulDeg


