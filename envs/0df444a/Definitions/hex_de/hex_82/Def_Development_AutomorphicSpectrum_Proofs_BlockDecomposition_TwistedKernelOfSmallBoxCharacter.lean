-- Prove2me | Definitions.hex_de.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelOfSmallBoxCharacter
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelOfSmallBoxCharacter
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T06:33:28.264555+00:00
-- url     : https://prove2.me/theorems/de827878-9ba7-5839-a550-086478364089
-- title:
--   Twisted Kernel Of Small Box Character
-- statement:
--   Definitions and structural lemmas for Twisted Kernel Of Small Box Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelOfSmallBoxCharacter.lean

import Mathlib
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix GlobalTheory.CompanionTheory.MirFourier
namespace GlobalTheory.CompanionTheory.MirFourier.FiniteInversion
open GlobalTheory.CompanionTheory.TwistedAverage
section Abstract
variable {G V : Type} [CommGroup G] [AddCommGroup V] [Module ℂ V]
end Abstract
section Box
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle}
variable (ψ)
def ev {n : ℕ} (x : Multiplicative (Fin n → k)) (a : Multiplicative (Fin n → k)) : ℂ :=
  (((chi k ψ a.toAdd x)⁻¹ : ℂˣ) : ℂ)
variable {ψ}
end Box
end GlobalTheory.CompanionTheory.MirFourier.FiniteInversion
end


