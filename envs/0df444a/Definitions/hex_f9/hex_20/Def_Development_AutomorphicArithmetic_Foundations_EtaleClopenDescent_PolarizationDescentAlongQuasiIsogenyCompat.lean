-- Prove2me | Definitions.hex_f9.hex_20.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_PolarizationDescentAlongQuasiIsogenyCompat
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_PolarizationDescentAlongQuasiIsogenyCompat
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T03:23:17.771455+00:00
-- url     : https://prove2.me/theorems/f9208af6-39be-5e96-a982-318670161b07
-- title:
--   Polarization Descent Along Quasi Isogeny Compat
-- statement:
--   Definitions and structural lemmas for Polarization Descent Along Quasi Isogeny Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/PolarizationDescentAlongQuasiIsogenyCompat.lean

import Mathlib
import Definitions.hex_1e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInv
import Definitions.hex_6c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowCompMonHomOverSchemeGrpObj
import Definitions.hex_6a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveOfTrivAxes
import Definitions.hex_ff.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSurjectiveQcPow
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
namespace UpperTheory.Cb.PowerClasses
open GlobalTheory.AbDual GlobalTheory.CechPic
end UpperTheory.Cb.PowerClasses


