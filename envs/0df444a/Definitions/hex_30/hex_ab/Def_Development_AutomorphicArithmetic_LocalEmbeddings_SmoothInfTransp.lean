-- Prove2me | Definitions.hex_30.hex_ab.Def_Development_AutomorphicArithmetic_LocalEmbeddings_SmoothInfTransp
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_SmoothInfTransp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:16:30.889342+00:00
-- url     : https://prove2.me/theorems/30ab2aac-a69e-5ca2-ae27-4a83a76c881c
-- title:
--   Smooth Inf Transp
-- statement:
--   Definitions and structural lemmas for Smooth Inf Transp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/SmoothInfTransp.lean

import Mathlib
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspAlt
import Definitions.hex_58.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedRepLocalFactorFirst
import Definitions.hex_ae.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DopEqSum
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_1f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslationStatement
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThKCentreTransp
section Inst
open NumberField Matrix Formalism.MainNotions.S Formalism.REAL GlobalTheory.Dec
open scoped ContDiff
variable {I : AutInst}
end Inst
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThKAdm GlobalTheory.ThK.SquareIntegrability GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.Dec GlobalTheory.ThKAdmAut
open Formalism.MainNotions.S (AutInst uMat)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d : ℕ}
  {B : Base F E} {W : Spc F E d} {L : Subgroup (UA σ W.J)} {I : AutInst} {g : ℕ} {e : I.GA →* UA σ W.J}
end GlobalTheory.ThKCentreTransp
end


