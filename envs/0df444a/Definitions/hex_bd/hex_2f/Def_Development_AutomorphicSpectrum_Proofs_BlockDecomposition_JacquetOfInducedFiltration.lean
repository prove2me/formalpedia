-- Prove2me | Definitions.hex_bd.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetOfInducedFiltration
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetOfInducedFiltration
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:46:37.987811+00:00
-- url     : https://prove2.me/theorems/bd2f3bfd-9ee9-5636-9cc9-7f871c41c9be
-- title:
--   Jacquet Of Induced Filtration
-- statement:
--   Definitions and structural lemmas for Jacquet Of Induced Filtration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetOfInducedFiltration.lean

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_cb.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictBlockOrderStatement
import Definitions.hex_f1.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicEqBlockUpperStatement
import Definitions.hex_cc.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviBlockHomeomorphStatement
import Definitions.hex_69.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicLeviProjectionStatement
import Definitions.hex_c7.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusCharacterLeviStatement
import Definitions.hex_29.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleLeviTransportStatement
import Definitions.hex_13.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleDeterminantTwistStatement
import Definitions.hex_a6.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleEquivStatement
import Definitions.hex_a3.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationTransportEquivStatement
import Definitions.hex_12.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BernsteinZelevinskyGeometricLemmaStatement
import Definitions.hex_9e.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PermutationBlockCountsStatement
import Definitions.hex_8c.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleCosetBlockMatrixStatement
import Definitions.hex_37.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermBlockMatrixStatement
import Definitions.hex_99.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIntersectionConjugateStatement
import Definitions.hex_75.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellLeviTensorDecompositionStatement
import Definitions.hex_80.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothCompContinuousStatement
import Definitions.hex_05.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InductionReindexEquivStatement
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
namespace GlobalTheory.CompanionTheory.GeoAssembly
def equivComp {G H V V' : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'}
    (e : ρ.Equiv ρ') (ψ : H →* G) : Representation.Equiv (ρ.comp ψ) (ρ'.comp ψ) :=
  Representation.Equiv.mk' ⟨e.toLinearEquiv.toLinearMap, fun h => by
      ext x; exact LinearMap.congr_fun (e.isIntertwining' (ψ h)) x⟩ e.invFun
    e.left_inv e.right_inv
end GlobalTheory.CompanionTheory.GeoAssembly


