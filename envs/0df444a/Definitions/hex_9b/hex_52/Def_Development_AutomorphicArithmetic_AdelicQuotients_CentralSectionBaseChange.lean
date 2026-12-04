-- Prove2me | Definitions.hex_9b.hex_52.Def_Development_AutomorphicArithmetic_AdelicQuotients_CentralSectionBaseChange
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_CentralSectionBaseChange
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:23:02.576693+00:00
-- url     : https://prove2.me/theorems/9b529af3-73f8-559a-87f0-ee901baeb5b6
-- title:
--   Central Section Base Change
-- statement:
--   Definitions and structural lemmas for Central Section Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/CentralSectionBaseChange.lean

import Definitions.hex_5b.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SelmerRankBoundLaurent
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.IdeleGroup
noncomputable section
open Classical in

def psi {K : Type} [Field K] (w : InfinitePlace K) : ℝ →+* w.Completion :=
  if hw : w.IsReal then ((ringEquivRealOfIsReal hw).symm : ℝ ≃+* w.Completion).toRingHom
  else ((ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.1 hw)).symm : ℂ ≃+* w.Completion).toRingHom.comp
    Complex.ofRealHom
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]


