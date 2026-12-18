-- Prove2me | Definitions.hex_64.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedFiniteNormAlmostAll
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedFiniteNormAlmostAll
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T06:30:55.513791+00:00
-- url     : https://prove2.me/theorems/64929d2f-232b-533a-a57a-a967c737245e
-- title:
--   Bounded Finite Norm Almost All
-- statement:
--   Definitions and structural lemmas for Bounded Finite Norm Almost All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedFiniteNormAlmostAll.lean

import Mathlib
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QDivBdQ
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_38.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleModelsOfHtBound
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CovHt.Link.BdFin
section General
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.TrueGeo.SmallSec
  GlobalTheory.TrueGeo.BddFin GlobalTheory.LineNorm
variable {F : Type} [Field F] [NumberField F]
end General
end GlobalTheory.CovHt.Link.BdFin
namespace GlobalTheory.CovHt.Link.BdFin
open GlobalTheory.LineNorm
end GlobalTheory.CovHt.Link.BdFin
namespace GlobalTheory.CovHt.Link
open GlobalTheory.LineNorm GlobalTheory.CovHt.Link.BdFin
end GlobalTheory.CovHt.Link


