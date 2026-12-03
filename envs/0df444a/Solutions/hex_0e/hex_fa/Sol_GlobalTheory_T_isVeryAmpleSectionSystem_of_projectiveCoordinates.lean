-- Prove2me | solution 1 for GlobalTheory.T.isVeryAmpleSectionSystem_of_projectiveCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:35:26.80902+00:00
-- url     : https://prove2.me/submissions/8ad5fe78-4f24-441d-962d-a87424dd2b6e

import Mathlib
import Definitions.hex_5e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsVeryAmpleSectionSystemOfProjectiveCoordinates
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_f5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsVeryAmpleSectionSystemOfProjectiveCoordinatesStatement
import Theorems.hex_ae.hex_23.Thm_GlobalTheory_ZV_CoordEmbed_vAmp_of_projRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZV
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K σ : Type) [Field K] [Finite σ] (I : Ideal (MvPolynomial σ K)) (Z : Scheme.{0}) (p : Z ⟶ Sp K) (M : LB Z) (th : σ → M.Sec), ProjRep I p M th → VAmp p M th := by
  first | exact @GlobalTheory.ZV.CoordEmbed.vAmp_of_projRep | exact GlobalTheory.ZV.CoordEmbed.vAmp_of_projRep | (intros; apply GlobalTheory.ZV.CoordEmbed.vAmp_of_projRep <;> assumption)
end _root_.GlobalTheory.T
