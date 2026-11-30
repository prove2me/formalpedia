-- Prove2me | solution 1 for GlobalTheory.LN.LocalFrames.exists_isFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:10:21.997894+00:00
-- url     : https://prove2.me/submissions/dadef753-9af8-4606-943d-78a9d6aa70a9

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Definitions.hex_9b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalBasisAlong
import Definitions.hex_0e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAmplifyingFrames
import Theorems.hex_87.hex_6e.Thm_GlobalTheory_LN_LocalFrames_IsPull_lin
import Theorems.hex_0b.hex_fc.Thm_GlobalTheory_LN_LocalFrames_basisAlong_id
import Theorems.hex_6f.hex_e9.Thm_GlobalTheory_FrameGen_exists_lift
import Theorems.hex_0c.hex_98.Thm_GlobalTheory_FrameGen_exists_pull
import Theorems.hex_34.hex_86.Thm_GlobalTheory_FrameGen_hom_unique
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_SectionLimit_exists_pull
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.LN GlobalTheory.LN.LocalFrames
open GlobalTheory.FrameGen
variable {Z : Scheme.{0}} {G : Over Z} {L : LB G.left} {N : ℕ}
namespace GlobalTheory.LN.LocalFrames
theorem _root_.solution (hL : L.IsLB) {n : ℕ} (b : Fin n → LB.Sec (LPow G L (N : ℤ) (Over.mk (⊤ : Z.Opens).ι)))
    (hb : ∀ (W : Type) [CommRing W] (χ : Sp W ⟶ (⊤ : Z.Opens).toScheme),
      BasisAlong G L N (Over.homMk χ rfl : Over.mk (χ ≫ (⊤ : Z.Opens).ι) ⟶ Over.mk (⊤ : Z.Opens).ι) b)
    {R : Type} [CommRing R] [IsDomain R] (x : Sp (FractionRing R) ⟶ Z) :
    ∃ f : Fin n → LB.Sec (LPow G L (N : ℤ) (Over.mk x)), IsFrame G L N x f := by
  obtain ⟨yx⟩ := exists_lift x ⊤ (fun _ => trivial)
  choose f hf using fun i => exists_pull hL yx (b i)
  refine ⟨f, fun W _ _ _ _ φ gam _ χ h => ?_⟩
  obtain ⟨χ₀, rfl⟩ : ∃ χ₀ : Sp W ⟶ (⊤ : Z.Opens).toScheme, χ₀ ≫ (⊤ : Z.Opens).ι = χ :=
    (exists_lift χ ⊤ (fun _ => trivial)).elim fun y => ⟨y.left, Over.w y⟩
  obtain ⟨y⟩ := exists_lift (jK W ≫ χ₀ ≫ (⊤ : Z.Opens).ι) ⊤ (fun _ => trivial)
  choose b' hb' using fun i =>
    exists_pull hL (Over.homMk χ₀ rfl : Over.mk (χ₀ ≫ (⊤ : Z.Opens).ι) ⟶ Over.mk (⊤ : Z.Opens).ι) (b i)
  refine ⟨b', basisAlong_id hb' (hb W χ₀), fun i => ?_⟩
  obtain ⟨s, hs⟩ := exists_pull hL y (b i)
  exact ⟨s, IsPull.lin _ (hom_unique _ _) (hf i) hs, IsPull.lin _ (hom_unique _ _) (hb' i) hs⟩
end GlobalTheory.LN.LocalFrames
