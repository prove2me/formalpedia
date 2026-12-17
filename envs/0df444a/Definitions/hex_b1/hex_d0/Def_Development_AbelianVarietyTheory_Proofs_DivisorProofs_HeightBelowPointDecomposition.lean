-- Prove2me | Definitions.hex_b1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBelowPointDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBelowPointDecomposition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:38:44.073307+00:00
-- url     : https://prove2.me/theorems/b1d04cc6-797a-5ed0-bed5-3d8d3f594950
-- title:
--   Height Below Point Decomposition
-- statement:
--   Definitions and structural lemmas for Height Below Point Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBelowPointDecomposition.lean

import Mathlib
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
namespace GlobalTheory.LieSmooth.HtEmb
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {K : Type} [Field K] [NumberField K] {φ : F →+* K}
  (p : Sp K ⟶ Y.X) (hp : p ≫ Y.str = spMap φ)
end GlobalTheory.LieSmooth.HtEmb
end


