-- Prove2me | solution 1 for GlobalTheory.FramePull.lin_at_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:10:22.067932+00:00
-- url     : https://prove2.me/submissions/dd693131-91e5-439c-9410-244a856a1c0c

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FramePull
open GlobalTheory.ConstFam
variable {S Z : Scheme.{0}} {G₀ : Over S} {G : Over Z} {L₀ : LB G₀.left} {L : LB G.left} {F : G.left ⟶ G₀.left}
  {π : Z ⟶ S} {N : ℕ}
variable {w : LB.Iso L (L₀.pull F)}
namespace GlobalTheory.FramePull
theorem _root_.solution {T T' : Over Z} {T₀ T₀' : Over S} {h : T' ⟶ T} {h₀ : T₀' ⟶ T₀}
    {Φ : (T ⊗ G).left ⟶ (T₀ ⊗ G₀).left} {Φ' : (T' ⊗ G).left ⟶ (T₀' ⊗ G₀).left}
    (hc : Φ' ≫ (h₀ ▷ G₀).left = (h ▷ G).left ≫ Φ) {n : ℕ} {b : Fin n → LB.Sec (LPow G L (N : ℤ) T)}
    {b₀ : Fin n → LB.Sec (LPow G₀ L₀ (N : ℤ) T₀)} (hb : ∀ i, TransportedAlt w Φ (b i) (b₀ i))
    {s : LB.Sec (LPow G L (N : ℤ) T')} {s₀ : LB.Sec (LPow G₀ L₀ (N : ℤ) T₀')} (hs : TransportedAlt w Φ' s s₀)
    {W : Scheme.{0}} (r : W ⟶ (T' ⊗ G).left) (z : W) {J₀ J} (hJ₀ : Good L₀ z J₀) (hJ : Good L z J)
    (c : Fin n → W.presheaf.stalk z) :
    sv s₀ (r ≫ Φ') z J₀ = ∑ i, c i * sv (b₀ i) ((r ≫ Φ') ≫ (h₀ ▷ G₀).left) z J₀ ↔
      sv s r z J = ∑ i, c i * sv (b i) (r ≫ (h ▷ G).left) z J := by
  have e : ∀ i, sv (b₀ i) ((r ≫ Φ') ≫ (h₀ ▷ G₀).left) z J₀ =
      (wVal w z J₀ J (r ≫ (snd T' G).left) ^ (N : ℤ)).val * sv (b i) (r ≫ (h ▷ G).left) z J := fun i => by
    rw [Category.assoc, hc, ← Category.assoc, hb i W _ z J₀ J hJ₀ hJ, Category.assoc, ← Over.comp_left,
      whiskerRight_snd]
  rw [hs W r z J₀ J hJ₀ hJ]
  simp only [e, mul_left_comm (c _), ← Finset.mul_sum]
  exact Units.mul_right_inj _
end GlobalTheory.FramePull
