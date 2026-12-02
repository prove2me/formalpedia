-- Prove2me | Definitions.hex_ac.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleChernClassEqKummerClass
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleChernClassEqKummerClass
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T10:26:08.559563+00:00
-- url     : https://prove2.me/theorems/ac132bc0-b896-5973-bdc1-11e290a4d326
-- title:
--   Etale Chern Class Eq Kummer Class
-- statement:
--   Definitions and structural lemmas for Etale Chern Class Eq Kummer Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleChernClassEqKummerClass.lean

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
namespace GlobalTheory.CompanionTheory.EtaleChernClass
open GlobalTheory.CatH (face toLast)
universe w
section Cochains
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{w} R)
end Cochains
end GlobalTheory.CompanionTheory.EtaleChernClass


