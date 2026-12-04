-- Prove2me | solution 1 for Formalism.L2.S.S7.ZsCovFin.finCond_brg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:31.118395+00:00
-- url     : https://prove2.me/submissions/ff39b077-621f-4eb1-95b0-cc8243a87f62

import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasLev
import Definitions.hex_63.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovFin
import Theorems.hex_4a.hex_5b.Thm_Formalism_L2_S_S7_ZsCovFin_stab_iff
import Theorems.hex_92.hex_e1.Thm_Formalism_L2_S_S7_ZsCovFin_hermitianSpaceBaseLattice_eq_frameLattice
import Theorems.hex_96.hex_22.Thm_Formalism_IndefR_Eqv_finE_brg
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovFin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace Formalism.L2.S.S7.ZsCovFin
theorem _root_.solution (fr : Formalism.IndefR.Eqv.UI.Frames D V) (hΛ : fr.Λ = Formalism.IndefR.Eqv.UI.Lv D V)
    (x : (Formalism.IndefR.Eqv.UI.instV fr).GA) :
    (∀ y, y ∈ latHat D.host.F D.host.E (L0c D V) ↔
      (finMat D.sp.cm.sig V.gram (Formalism.IndefR.Eqv.UI.brg fr x)).mulVec y ∈ latHat D.host.F D.host.E (L0c D V)) ↔
    x.2 ∈ (Formalism.IndefR.Eqv.UI.instV fr).Kset := by
  have hfin := Formalism.IndefR.Eqv.finE_brg fr x
  have hM : ((x.2.1 : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)).val : Matrix (Fin V.rank) (Fin V.rank) (Formalism.IndefR.Lev.EAf D)) =
      (finMat D.sp.cm.sig V.gram (Formalism.IndefR.Eqv.UI.brg fr x)).map swp := by
    have := congrArg (fun g : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D) => g.val) hfin
    exact this.symm
  have hL : L0c D V = ((fr.Λ : Submodule _ _) : Set (Fin V.rank → D.host.E)) := by
    rw [hΛ]; exact hermitianSpaceBaseLattice_eq_frameLattice
  rw [hL]
  exact stab_iff fr.Λ _ _ hM
end Formalism.L2.S.S7.ZsCovFin
