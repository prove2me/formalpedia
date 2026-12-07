-- Prove2me | Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:02.820155+00:00
-- url     : https://prove2.me/theorems/320a707d-f5f8-54d0-8067-1574d86b0eb0
-- title:
--   Local Functional Section Nonvanishing
-- statement:
--   Definitions and structural lemmas for Local Functional Section Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalSectionNonvanishing.lean

import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel Topology
namespace GlobalTheory.CompanionTheory.LFNe
open Ad3 Ad3.LFS
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def lev (m : ℕ) : Fin 3 → ℤ := ![(m : ℤ), (m : ℤ), 0]
variable (F) in

def tBox (m : ℕ) : Set (Matrix (Fin 2) (Fin 3) F) :=
  {X | ∀ i j, X i j - blk (0 : Fin 2 → F) i j ∈ valBall F (lev m j)}
variable (F) in

def cong (m : ℕ) : Set (GL (Fin 2) F) :=
  {h | ∀ i j, (h : Matrix (Fin 2) (Fin 2) F) i j - (1 : Matrix (Fin 2) (Fin 2) F) i j ∈ valBall F m}
end
end GlobalTheory.CompanionTheory.LFNe


