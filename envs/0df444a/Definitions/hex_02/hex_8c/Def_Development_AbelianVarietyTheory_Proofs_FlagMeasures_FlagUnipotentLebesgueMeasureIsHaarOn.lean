-- Prove2me | Definitions.hex_02.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOn
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOn
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:28:53.311564+00:00
-- url     : https://prove2.me/theorems/028c0f1a-2fb4-5e5e-8f12-629283ec67b9
-- title:
--   Flag Unipotent Lebesgue Measure Is Haar On
-- statement:
--   Definitions and structural lemmas for Flag Unipotent Lebesgue Measure Is Haar On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagUnipotentLebesgueMeasureIsHaarOn.lean

import Mathlib
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorphStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.Amp.NHaar
def lmat {r : ℕ} (x0 : UT r → ℂ) : Matrix (UT r) (UT r) ℂ := fun p q =>
  if p.1.2 = q.1.2 then upper x0 p.1.1 q.1.1 else 0
instance borelST (r : ℕ) : BorelSpace ((UT r → ℂ) × (Fin r → ℝ)) := inferInstance
instance borelPPar (k r : ℕ) : BorelSpace (PPar k r) := Prod.borelSpace
instance secondPPar (k r : ℕ) : SecondCountableTopology (PPar k r) := inferInstance
instance borelAll (k r : ℕ) : BorelSpace ((UT r → ℂ) × PPar k r) := Prod.borelSpace
instance sigmaST (r : ℕ) : SigmaFinite (volume : Measure ((UT r → ℂ) × (Fin r → ℝ))) := inferInstance
instance sigmaPPar (k r : ℕ) : SigmaFinite (volume : Measure (PPar k r)) := Measure.prod.instSigmaFinite
instance sigmaAll (k r : ℕ) : SigmaFinite (volume : Measure ((UT r → ℂ) × PPar k r)) := Measure.prod.instSigmaFinite
abbrev coord (k r : ℕ) (q : (UT r → ℂ) × PPar k r) : Mat k r := uEmb k r (upper q.1) * pOf k r q.2
end GlobalTheory.Amp.NHaar


