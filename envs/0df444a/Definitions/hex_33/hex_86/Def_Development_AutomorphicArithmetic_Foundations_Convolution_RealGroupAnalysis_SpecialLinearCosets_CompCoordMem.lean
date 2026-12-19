-- Prove2me | Definitions.hex_33.hex_86.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_CompCoordMem
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_CompCoordMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:40:46.968481+00:00
-- url     : https://prove2.me/theorems/33861d83-5ac4-5358-b141-31fac5f21fbb
-- title:
--   Comp Coord Mem
-- statement:
--   Definitions and structural lemmas for Comp Coord Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/SpecialLinearCosets/CompCoordMem.lean

import Definitions.hex_e7.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_GoodU
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H UpperTheory.ConvolutionTheory.R2.I
open scoped Classical
section Gen
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
def ptMat (c c' : Fin 2 → K) : Matrix (Fin 2) (Fin 2) K := !![c 0, c' 0; c 1, c' 1]
variable [MeasurableSpace K] [BorelSpace K]
noncomputable def PG (ψ : AddChar K Circle) (a : Matrix (Fin 2) (Fin 2) K → ℂ)
    (X : Matrix (Fin 2) (Fin 2) K) : ℂ :=
  localFourierPi ψ (fun c' => a (ptMat (fun i => X i 1) c')) ![-X 1 0, X 0 0]
noncomputable def outF (ψ : AddChar K Circle) (g : Fin 2 × Fin 2 → K → ℂ) : Fin 2 × Fin 2 → K → ℂ :=
  fun p => ![![GroundTheory.LocalField.localFourier (GroundTheory.LocalField.selfDualMeasure ψ) ψ (g (1, 1)), g (0, 0)],
    ![fun x => GroundTheory.LocalField.localFourier (GroundTheory.LocalField.selfDualMeasure ψ) ψ (g (0, 1)) (-x), g (1, 0)]] p.1 p.2
end Gen


