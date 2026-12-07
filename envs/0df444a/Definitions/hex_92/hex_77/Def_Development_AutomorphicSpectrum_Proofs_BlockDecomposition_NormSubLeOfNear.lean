-- Prove2me | Definitions.hex_92.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSubLeOfNear
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSubLeOfNear
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:03:36.168038+00:00
-- url     : https://prove2.me/theorems/9277f5eb-73e6-5d5a-91ee-c565e608871f
-- title:
--   Norm Sub Le Of Near
-- statement:
--   Definitions and structural lemmas for Norm Sub Le Of Near, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSubLeOfNear.lean

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Definitions.hex_46.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalEmbeddingRangeEqField
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniformizerGaloisAction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
namespace GlobalTheory.CompanionTheory.LTPer.Tilt
variable {l : ℕ} [Fact l.Prime]
def sh (x : Tl l) : ℂ_[l] := ((PreTilt.untilt x : GroundTheory.PAdicHodge.normInteger ℂ_[l]) : ℂ_[l])
def omC : Om l →+* ℂ_[l] := algebraMap (Om l) ℂ_[l]
def oc (K : FinExt l) : ↥(OL K) →+* ℂ_[l] :=
  (omC (l := l)).comp ((K.1.val : ↥K.1 →+* Om l).comp (algebraMap ↥(OL K) ↥K.1))
section Near
variable {ρ : ℝ}
end Near
end GlobalTheory.CompanionTheory.LTPer.Tilt


