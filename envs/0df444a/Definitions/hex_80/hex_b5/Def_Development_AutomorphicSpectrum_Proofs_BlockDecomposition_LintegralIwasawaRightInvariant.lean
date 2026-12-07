-- Prove2me | Definitions.hex_80.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralIwasawaRightInvariant
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralIwasawaRightInvariant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:33.539434+00:00
-- url     : https://prove2.me/theorems/80b5b1aa-b808-5070-bc20-a1e0dff87656
-- title:
--   Lintegral Iwasawa Right Invariant
-- statement:
--   Definitions and structural lemmas for Lintegral Iwasawa Right Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralIwasawaRightInvariant.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_6c.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gauge
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Theorems.hex_be.hex_20.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_secondCountable_GL2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2ZetaUnfolding
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.IwaRinv
section Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
attribute [local instance] GlobalTheory.CompanionTheory.IwaHaar.secondCountable_units GlobalTheory.CompanionTheory.LocalTestVectors.secondCountable_GL2
  GlobalTheory.CompanionTheory.IwaHaar.haar_inst GlobalTheory.CompanionTheory.IwaHaar.right_inst
open Classical in

def secX (h : GL (Fin 2) F) : F :=
  if h.val 1 1 = 0 then h.val 0 0 / h.val 1 0 else h.val 0 1 / h.val 1 1
def beta (ψ : AddChar F Circle) (h : GL (Fin 2) F) : ENNReal :=
  (𝒪[F] : Set F).indicator (fun _ => (selfDualMeasure ψ (𝒪[F] : Set F))⁻¹) (secX h)
end Loc
end GlobalTheory.CompanionTheory.IwaRinv


