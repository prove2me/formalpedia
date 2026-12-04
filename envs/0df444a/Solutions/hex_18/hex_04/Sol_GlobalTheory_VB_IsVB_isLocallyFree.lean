-- Prove2me | solution 1 for GlobalTheory.VB.IsVB.isLocallyFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:16:15.397483+00:00
-- url     : https://prove2.me/submissions/8831196d-b43e-4d45-aa59-f3af30edc0d5

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_ad.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFrobGBaseChange
import Definitions.hex_3c.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFrameOfForallExists
import Theorems.hex_8f.hex_48.Thm_GlobalTheory_VB_isVB_iff_restrict
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res homOfLinear homOfLinear_app isoOfLinear toMod fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover germ_resM)
open GlobalTheory.QCoh (IsFiniteQC appLinear appLinear_apply stalkLinear freeModule)
open GlobalTheory GlobalTheory.VB
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens} {ι : Type} [Fintype ι]
variable {r s : ℕ}
open GlobalTheory.VB.IsVB
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.VB.IsVB
theorem _root_.solution (h : IsVB F r) : F.IsLocallyFree := by
  choose U hx he using isVB_iff_restrict.1 h
  have φ (x : X) : SheafOfModules.free (R := X.ringCatSheaf.over (U x)) (Fin r) ≅ F.over (U x) :=
    let e := Scheme.Modules.overEquiv (U x)
    Sigma.mapIso (fun _ : Fin r =>
      ((U x).sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm) ≪≫
    (PreservesCoproduct.iso e.inverse fun _ : Fin r => structureModule (U x).toScheme).symm ≪≫
    e.inverse.mapIso (he x).some ≪≫
    e.inverse.mapIso ((Scheme.Modules.overFunctorEquiv (U x)).app F).symm ≪≫
      (e.unitIso.app (F.over (U x))).symm
  let q : SheafOfModules.LocalGeneratorsData.{0} F :=
    { I := X
      X := U
      coversTop := by
        rw [Opens.coversTop_iff]
        exact top_le_iff.1 fun x _ => Opens.mem_iSup.2 ⟨x, hx x⟩
      generators x := (SheafOfModules.free.generatingSections (Fin r)).ofEpi (φ x).hom }
  haveI : q.IsLocallyFreeData := ⟨fun x => LB.isIso_ofEpi_π (φ x)⟩
  exact q.isLocallyFree
end GlobalTheory.VB.IsVB
