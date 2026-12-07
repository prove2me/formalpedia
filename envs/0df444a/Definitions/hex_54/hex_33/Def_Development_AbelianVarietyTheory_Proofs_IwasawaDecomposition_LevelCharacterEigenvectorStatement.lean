-- Prove2me | Definitions.hex_54.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterEigenvectorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterEigenvectorStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:18:47.98823+00:00
-- url     : https://prove2.me/theorems/54332295-174d-5584-a236-81548b58e92a
-- title:
--   Level Character Eigenvector Statement
-- statement:
--   Definitions and structural lemmas for Level Character Eigenvector Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelCharacterEigenvectorStatement.lean

import Mathlib
import Definitions.hex_a4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterEigenvector
import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts


