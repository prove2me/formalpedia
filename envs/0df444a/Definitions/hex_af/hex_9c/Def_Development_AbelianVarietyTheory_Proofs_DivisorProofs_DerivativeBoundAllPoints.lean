-- Prove2me | Definitions.hex_af.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeBoundAllPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeBoundAllPoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T22:44:16.257874+00:00
-- url     : https://prove2.me/theorems/af9c5133-ed87-5990-b1ea-427c4ac82108
-- title:
--   Derivative Bound All Points
-- statement:
--   Definitions and structural lemmas for Derivative Bound All Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivativeBoundAllPoints.lean

import Mathlib
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtNonneg
import Definitions.hex_84.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtPointSpecializingOutsideBasicOpen
import Definitions.hex_89.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicApproxAlgebraicPointStatement
import Definitions.hex_48.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicPointAffineApproxStatement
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
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open AlgebraicGeometry CategoryTheory
namespace GlobalTheory.CovHt.Link.DenseBound
end GlobalTheory.CovHt.Link.DenseBound


