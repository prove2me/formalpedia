-- Prove2me | Definitions.hex_d2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeightOffBoundaryDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeightOffBoundaryDecomposition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:38:16.003563+00:00
-- url     : https://prove2.me/theorems/d25d3b24-33d9-5d2a-a1f9-fa9b97fac441
-- title:
--   Adelic Height Off Boundary Decomposition
-- statement:
--   Definitions and structural lemmas for Adelic Height Off Boundary Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicHeightOffBoundaryDecomposition.lean

import Mathlib
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_9a.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLgOfDetSymSubLe
import Definitions.hex_21.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierRatioLocalNorm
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
open NumberField Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Cartier CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Toroidal GlobalTheory.CxPts
open scoped Classical
namespace GlobalTheory.DetMet
end GlobalTheory.DetMet


