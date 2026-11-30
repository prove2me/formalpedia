-- Prove2me | Definitions.hex_bc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixCharpolySmul
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixCharpolySmul
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:28:21.271673+00:00
-- url     : https://prove2.me/theorems/bcb56374-a0fb-5185-82b0-d59f849cec9e
-- title:
--   Matrix Charpoly Smul
-- statement:
--   Definitions and structural lemmas for Matrix Charpoly Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MatrixCharpolySmul.lean

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_f7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalParameterLawsOfWeilDeligneIdentificationStatement
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
namespace GlobalTheory.RowTieLP
open GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {B : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver B w}
end GlobalTheory.RowTieLP


