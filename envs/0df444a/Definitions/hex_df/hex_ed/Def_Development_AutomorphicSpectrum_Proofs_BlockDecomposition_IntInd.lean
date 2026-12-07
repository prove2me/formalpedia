-- Prove2me | Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:29:54.634737+00:00
-- url     : https://prove2.me/theorems/dfed3f7c-83ae-588d-805a-ce3053d34499
-- title:
--   Int Ind
-- statement:
--   Definitions and structural lemmas for Int Ind, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntInd.lean

import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.LocalField
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.SphTheta
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
open Classical in

def intInd (x : F) : ℂ := if x ∈ 𝒪[F] then 1 else 0
def phiS (p : F × F) : ℂ := intInd p.1 * intInd p.2
open Classical in

def mRow (g : GL (Fin 2) F) : F :=
  if modulus (g.val 1 0) < modulus (g.val 1 1) then g.val 1 1 else g.val 1 0
open Classical in

def xRow (g : GL (Fin 2) F) : F :=
  if modulus (g.val 1 0) < modulus (g.val 1 1) then g.val 0 1 / g.val 1 1 else g.val 0 0 / g.val 1 0
end
end GlobalTheory.CompanionTheory.SphTheta


