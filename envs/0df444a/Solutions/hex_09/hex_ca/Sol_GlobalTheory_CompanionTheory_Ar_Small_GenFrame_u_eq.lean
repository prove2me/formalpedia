-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.GenFrame.u_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:27:38.231858+00:00
-- url     : https://prove2.me/submissions/3052b86c-8289-4a49-96c5-40adbf3240c3

import Mathlib
import Definitions.hex_71.hex_89.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsCombAt
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_6b.hex_5c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjEmbRtOfNe
import Theorems.hex_51.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Small_u_eq_of_tanY_eq
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open Formalism.L2.Pj (FrPt FrMap Rul evR sOf embK Ix FromTest EvalWD IsNatural TRing)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
variable {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {RM : Top.RootModel (CMType H) (D.p + D.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))} {Fx : FixedData Y Sys}
open GlobalTheory.CompanionTheory.Ar.Small.GenFrame
variable {Or : RootOrigin Y S RM Fx} (Fr : GenFrame Or)
namespace GlobalTheory.CompanionTheory.Ar.Small.GenFrame
theorem _root_.solution (Fr' : GenFrame Or) : letI := cstAlg Or; Fr.y₀.u = Fr'.y₀.u := by
  letI := cstAlg Or
  funext σ i
  obtain ⟨s, rfl⟩ := (labelC_bijective H).2 σ
  exact u_eq_of_tanY_eq Y (Fr.pt_eq.trans Fr'.pt_eq.symm)
    ((Fr.tan_eq s (Fin.cast (mult_labelC D s) i)).trans (Fr'.tan_eq s (Fin.cast (mult_labelC D s) i)).symm)
end GlobalTheory.CompanionTheory.Ar.Small.GenFrame
