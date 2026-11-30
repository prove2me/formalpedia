-- Prove2me | solution 1 for GlobalTheory.LamF.EigLine.ringHom_ext_ringOfIntegers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:12:46.85441+00:00
-- url     : https://prove2.me/submissions/b6381ca9-1db0-41d2-95fa-59573cd37131

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasisStatement
import Definitions.hex_f7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieRepresentationEigenLatticesStatement
import Definitions.hex_6e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingHomExtRingOfIntegers
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
open GlobalTheory GlobalTheory.LamF GlobalTheory.LamF.EigLine
namespace GlobalTheory.LamF.EigLine
theorem _root_.solution {E K : Type} [Field E] [NumberField E] [Field K] {f g : E →+* K}
    (h : ∀ a : 𝓞 E, f (a : E) = g (a : E)) : f = g :=
  IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 E)) (RingHom.ext h)
end GlobalTheory.LamF.EigLine
