-- Prove2me | Definitions.hex_d3.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_MixApply
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_MixApply
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:05:51.691831+00:00
-- url     : https://prove2.me/theorems/d3fd2be7-5572-539b-a9b7-e4e9cc6c06aa
-- title:
--   Mix Apply
-- statement:
--   Definitions and structural lemmas for Mix Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/MixApply.lean

import Definitions.hex_fc.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_XApply
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Fo
open scoped Classical
noncomputable def UpperTheory.ConvolutionTheory.R2.Fo.mix {F : Type} [Field F] [NumberField F] (g h : G1 F) : G1 F :=
  ⟨Matrix.of fun i j => ((g i j).1, (h i j).2), by
    have hg := g.det_coe
    have hh := h.det_coe
    rw [Matrix.det_fin_two] at hg hh ⊢
    have h1 := congrArg Prod.fst hg
    have h2 := congrArg Prod.snd hh
    exact Prod.ext h1 h2⟩


