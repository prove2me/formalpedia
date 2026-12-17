-- Prove2me | Definitions.hex_06.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointsPullbackAbelianScheme
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointsPullbackAbelianScheme
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:00:34.829476+00:00
-- url     : https://prove2.me/theorems/060e598a-1c6d-5d99-9acf-31cea88f70ea
-- title:
--   Torsion Points Pullback Abelian Scheme
-- statement:
--   Definitions and structural lemmas for Torsion Points Pullback Abelian Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointsPullbackAbelianScheme.lean

import Mathlib
import Definitions.hex_93.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeomOver
import Definitions.hex_af.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocallyOfFiniteTypeKer
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_8d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasePointOfFiniteEtaleOverAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.Et GlobalTheory.Et.CovChar
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory.AV GlobalTheory.AV.AbVar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.KerConst
open GlobalTheory.LevelCompare
end GlobalTheory.KerConst
namespace GlobalTheory.KerConst
open GlobalTheory.LevelCompare
end GlobalTheory.KerConst


