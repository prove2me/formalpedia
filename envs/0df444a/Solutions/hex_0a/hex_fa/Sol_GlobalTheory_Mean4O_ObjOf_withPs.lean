-- Prove2me | solution 1 for GlobalTheory.Mean4O.ObjOf.withPs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:02:02.43763+00:00
-- url     : https://prove2.me/submissions/1d1275c7-9647-4b46-8c7f-4a9dafc3d850

import Mathlib
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgAtlasAtlasOf
import Definitions.hex_94.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GeometrySectionsEqRiemannRoch
import Definitions.hex_87.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NormDetAtConstOfPlacewise
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_45.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToShimXEqShimXOfPkg
import Definitions.hex_68.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreimageConnectedComponentMem
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
namespace ObjOf
theorem _root_.solution {D : D7} {Tr : Setup D → Prop} {Y : DV.ShimX D.what₂.Tau} {A : SlopeTestRemainingChoices Y} {T : Real0 Y} {H : Ht Y}
    (o : ObjOf Tr Y A T H) (Ps : ℝ → Y.Comp → MvPolynomial (Option (D.what₂.Tau × Fin Y.N)) ℝ) :
    ObjOf Tr Y { A with Ps := Ps } T H := by
  obtain ⟨O, tr, r⟩ := o
  exact .mk O tr (r.withPs Ps)
end ObjOf
end GlobalTheory.Mean4O
