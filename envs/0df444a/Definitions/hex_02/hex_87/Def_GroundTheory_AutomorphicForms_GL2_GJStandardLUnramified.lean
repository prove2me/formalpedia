-- Prove2me | Definitions.hex_02.hex_87.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLUnramified
-- name    : GroundTheory_AutomorphicForms_GL2_GJStandardLUnramified
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T09:01:49.889787+00:00
-- url     : https://prove2.me/theorems/02874c01-1d8f-52a9-8893-de5eb3ddc3eb
-- title:
--   GJStandard LUnramified
-- statement:
--   Definitions and structural lemmas for GJStandard LUnramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLUnramified.lean

import Mathlib
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology Metric
open scoped ValuativeRel
namespace GroundTheory.Automorphic
noncomputable section
namespace GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Polynomial Spherical HeckeAlgebra
def homSum (m : ℕ) (b : Fin m → ℂ) (k : ℕ) : ℂ :=
  ∑ l ∈ Finset.Nat.antidiagonalTuple m k, ∏ i, b i ^ l i
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
end GodementJacquet
end
end GroundTheory.Automorphic


