-- Prove2me | solution 1 for GlobalTheory.Mum.PolTens.ros_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:39:54.372934+00:00
-- url     : https://prove2.me/submissions/49ba2a93-4b3b-4f3d-91c5-031df10f692a

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_82.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgIdemBinv
import Definitions.hex_cc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosVec
import Definitions.hex_33.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStronglyTrivialCubicalThetaFinsuppTensor
import Definitions.hex_6e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedGeneratorUniqueGlobalFunctionsBase
import Definitions.hex_7a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTrivialMumfordFormalSumLatticeAdditivityRelati
import Theorems.hex_69.hex_8b.Thm_GlobalTheory_Mum_PolTens_vecHom_add
import Theorems.hex_7a.hex_ea.Thm_GlobalTheory_Mum_PolTens_vecHom_zero
import Theorems.hex_a0.hex_8c.Thm_GlobalTheory_Mum_PolTens_ros_pr
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9c.hex_1b.Thm_GlobalTheory_TensBal_vecHom_add
import Theorems.hex_b1.hex_c5.Thm_GlobalTheory_TensBal_vecHom_zero
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.PolTens
open GlobalTheory.TensBal
variable {R : Type} [CommRing R] [IsDomain R] {r : ℕ} {Q : Data R} {D' : DegPre R} {pr : Fin r → (D'.P.A ⟶ Q.B)}
  (hl : IsLimit (Fan.mk D'.P.A pr))
namespace GlobalTheory.Mum.PolTens
theorem _root_.solution (hpr : ∀ i, IsMonHom (pr i)) (A A' : Matrix (Fin r) (Fin r) ℤ) (a : Fin 6) (i j : Fin r) (s : Fin 4) :
    rosatiφ D'.P.A (PowLim.act pr hl A) (PowLim.act pr hl A') a ≫ GlobalTheory.PolDeg.lamPts (pr i) (pr j) s =
      (vecHom pr (lamV (rosVec A A' a i) (rosVec A A' a j) s)).left := by
  obtain ⟨q, hq, hk⟩ := ros_pr hl hpr A A' a
  rw [hq]
  fin_cases s
  · show q.left ≫ (pr i * pr j).left = _
    rw [← Over.comp_left, MonObj.comp_mul, hk, hk]
    show _ = (vecHom pr (rosVec A A' a i + rosVec A A' a j)).left
    rw [vecHom_add]
  · show q.left ≫ (pr i).left = _
    rw [← Over.comp_left, hk]; rfl
  · show q.left ≫ (pr j).left = _
    rw [← Over.comp_left, hk]; rfl
  · show q.left ≫ (1 : D'.P.A ⟶ Q.B).left = _
    rw [← Over.comp_left, MonObj.comp_one]
    show _ = (vecHom pr 0).left
    rw [vecHom_zero]
end GlobalTheory.Mum.PolTens
