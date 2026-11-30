-- Prove2me | Definitions.hex_dc.hex_5b.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundGroup
-- name    : GroundTheory_IdeleRoots_TorusPowers_SatakeBoundGroup
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T15:33:12.721704+00:00
-- url     : https://prove2.me/theorems/dc5b88b7-931d-5518-8b2b-f277ab7d3479
-- title:
--   Satake Bound Group
-- statement:
--   Definitions and structural lemmas for Satake Bound Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/TorusPowers/SatakeBoundGroup.lean

import Mathlib
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Definitions.hex_c2.hex_42.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundGauss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.BlockD
namespace SatakeBound
open GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GLnLocal Iwasawa Finset Matrix
open scoped ValuativeRel
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
def lowSet (N k : ℕ) : Finset (Fin N) := univ.filter fun i => (i : ℕ) < k
def famW (N m k : ℕ) : Fin (N + 1) → ℤ := Fin.cons (m : ℤ) (lamS (lowSet N k))
section Values
variable {n : ℕ} {ω : GL (Fin n) F → ℂ}
  (hR : ∀ g, ∀ k ∈ integralGL F n, ω (g * k) = ω g)
  (hL : ∀ g, ∀ k ∈ integralGL F n, ω (k * g) = ω g)
include hR hL
end Values
section ValuesCons
variable {N : ℕ} {ω : GL (Fin (N + 1)) F → ℂ}
  (hR : ∀ g, ∀ k ∈ integralGL F (N + 1), ω (g * k) = ω g)
  (hL : ∀ g, ∀ k ∈ integralGL F (N + 1), ω (k * g) = ω g)
include hR hL
end ValuesCons
variable {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
omit [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] in

def heckeEig (ω : GL (Fin n) F → ℂ) (r : ℕ) : ℂ :=
  ∑ S ∈ powersetCard r (univ : Finset (Fin n)), ∑ c : Pairs S → 𝓀[F], ω (gMat S c)
end SatakeBound
end GroundTheory.BlockD


