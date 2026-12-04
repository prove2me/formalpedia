-- Prove2me | Definitions.hex_92.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLubinTateCharacterUnitary
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLubinTateCharacterUnitary
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:23:22.620575+00:00
-- url     : https://prove2.me/theorems/92cf5cc3-02e7-5eee-8e79-05211a294dd2
-- title:
--   Exists Lubin Tate Character Unitary
-- statement:
--   Definitions and structural lemmas for Exists Lubin Tate Character Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLubinTateCharacterUnitary.lean

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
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
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge
open scoped Classical
namespace GlobalTheory.CompanionTheory.LTHodge
end GlobalTheory.CompanionTheory.LTHodge


