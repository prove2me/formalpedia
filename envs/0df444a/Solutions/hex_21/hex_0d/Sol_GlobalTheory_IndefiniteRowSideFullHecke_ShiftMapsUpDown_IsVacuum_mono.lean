-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ShiftMapsUpDown.IsVacuum.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:34:19.170106+00:00
-- url     : https://prove2.me/submissions/a63f944d-55b8-4998-8e14-6e1baa10d924

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_04.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ShiftMapsUpDown

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ShiftMapsUpDown
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}
namespace GlobalTheory.IndefiniteRowSideFullHecke.ShiftMapsUpDown
namespace IsVacuum
theorem _root_.solution (Wl : WeilTied D X T) (V W : HSp D) {S S' : Finset (HeightOneSpectrum (𝓞 D.host.F))} (hS : S ⊆ S')
    {Φ : X.Sch V W} (h : IsVacuum Wl V W S Φ) : IsVacuum Wl V W S' Φ :=
  fun l hl => h l ⟨⟨hl.1.1, fun v hv => hl.1.2 v (hS hv)⟩, hl.2⟩
end IsVacuum
end GlobalTheory.IndefiniteRowSideFullHecke.ShiftMapsUpDown
