-- Prove2me | Definitions.hex_b7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjReferenceChartIndex
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjReferenceChartIndex
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T05:57:36.307772+00:00
-- url     : https://prove2.me/theorems/b719e192-200e-538f-8d57-c999a7317ba8
-- title:
--   Exists Conj Reference Chart Index
-- statement:
--   Definitions and structural lemmas for Exists Conj Reference Chart Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConjReferenceChartIndex.lean

import Mathlib
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalCondMoveDecoratedLattice
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_ca.hex_75.Def_Formalism_LocalToGlobal_Columns_ChainLawLev
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_e9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfoldedDatumNeZeroIffDoubleCosetStatement
import Definitions.hex_6e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DoubleCosetRepsConjugateLevelGroupsStatement
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.ChTw.Match.IdxMatch
section Gen
variable {Xf : Fields} {Pr : Primes Xf} {R : Ranks} {Ch : Chars Xf Pr R.m}
  {sel : HeightOneSpectrum (𝓞 Xf.F) → HeightOneSpectrum (𝓞 Xf.E)} {S : Set ℕ} {mu : Tup Xf.F Xf.E Xf.K S}
  {cst : LocCst Xf (rowSG Pr sel mu)} {L : ChIdx Xf Pr R (QE sel (mu : Chr Xf.F Xf.E Xf.K))} {G : ChGlob Xf R.m} {m2 : ℕ}
end Gen
end GlobalTheory.Mem.Col2.TC.ChTw.Match.IdxMatch
namespace GlobalTheory.Mem.Col2.TC.ChTw.Match.IdxMatch
end GlobalTheory.Mem.Col2.TC.ChTw.Match.IdxMatch


