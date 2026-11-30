-- Prove2me | Definitions.hex_f8.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMuFrames
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PMuFrames
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T05:59:03.639774+00:00
-- url     : https://prove2.me/theorems/f8bf1ff8-1e3a-4837-9364-ad80949af3c8
-- title:
--   PMu Frames
-- statement:
--   Definitions and structural lemmas for PMu Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMuFrames.lean

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Theorems.hex_92.hex_ff.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_finPl_ne_bot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
section Frames
variable {K : Type} [Field K] [NumberField K]
def toH (p : FinPl K) : HeightOneSpectrum (𝓞 K) := ⟨p.1, p.2.isPrime, Formalism.LFunctionChainParameters.slopeLatticeData.finPl_ne_bot p⟩
def ellP (p : FinPl K) : ℝ := Real.log (Ideal.absNorm p.1 : ℝ) / (finrank ℚ K : ℝ)
def finPart (d : FinPl K → K) : ℝ := 2 * ∑ᶠ p : FinPl K, ellP p * (vAdd (toH p) (d p) : ℝ)
def infPart (G : InfinitePlace K → ℝ) : ℝ := (1 / (nPl K : ℝ)) * ∑ v, Real.log (G v)
variable [StarRing K]
def gramJ (A : HLat K) {J : Type} (e : J → A.V) (v : InfinitePlace K) : Matrix J J ℂ :=
  Matrix.of fun a c => majAt A.b A.X v (e a) (e c)
structure FrameData (A : HLat K) (J : Type) [Fintype J] [DecidableEq J] where
  e : Basis J K A.V
  Γ : FinPl K → Matrix J J K
  det_ne : ∀ p, (Γ p).det ≠ 0
  loc : ∀ p, localization₂ (toH p).asIdeal A.L = localization₂ (toH p).asIdeal (latOf (K := K) (famOf e (Γ p)))
variable [IsTotallyComplex K]
end Frames
section Functor
variable {K : Type} [Field K] [NumberField K]
variable [StarRing K] [IsTotallyComplex K]
end Functor
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


