-- Prove2me | solution 1 for ModelDimension.Near.gc_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:57:10.454832+00:00
-- url     : https://prove2.me/submissions/312322c8-3269-4aa4-be2e-62f65ce884b5

import Mathlib
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Definitions.hex_ec.hex_46.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CombComb
import Theorems.hex_00.hex_b0.Thm_ReciprocityTheory_ChartRestriction_G_Chart_comb_push


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
variable {G : Over X} [GrpObj G] {G' : Over X'} [GrpObj G'] {f : X' ⟶ X} {φ : G'.left ⟶ G.left}
variable [IsCommMonObj G] {x : Sp R ⟶ X} {n : ℕ} {V : Fin n → (Sp (DualNumber R) ⟶ G.left)}
omit [IsCommMonObj G]
namespace ModelDimension.Near
theorem _root_.solution {A : Over (Sp R)} [GrpObj A] {φ : A.left ⟶ G.left} (h : IsGrpPullback A G x φ) {m : ℕ} (c : Fin m → R)
    (v : Fin m → (epsR R ⟶ A)) (w : epsR R ⟶ A) :
    IsLieComb c v w ↔ GC G x (fun i => (v i).left ≫ φ) c (w.left ≫ φ) :=
  ReciprocityTheory.ChartRestriction.G.Chart.comb_push h c v w
end ModelDimension.Near
