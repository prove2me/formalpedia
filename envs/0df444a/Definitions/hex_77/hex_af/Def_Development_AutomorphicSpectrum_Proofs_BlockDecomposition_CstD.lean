-- Prove2me | Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:10.932457+00:00
-- url     : https://prove2.me/theorems/77af331a-4356-5a23-8dbf-5b49841d9e8c
-- title:
--   Cst D
-- statement:
--   Definitions and structural lemmas for Cst D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CstD.lean

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open scoped NumberField.AdeleRing ENNReal
namespace GlobalTheory.CompanionTheory.UnfoldingAlt
def dl2 : GL (Fin 2) ℚ := dg2 1 (-1)
def dl3 : GL (Fin 3) ℚ := dg 1 (-1) 1
def tr (W : G3 → ℂ) (g : G3) : ℂ := dualWhittakerAdelicGL3 W (dia dl3 * g)
def trL : (G3 → ℂ) →ₗ[ℂ] (G3 → ℂ) where
  toFun := tr
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def tV (V : Submodule ℂ (G3 → ℂ)) : Submodule ℂ (G3 → ℂ) := V.map trL
def cstD (Cst : G2 → ℂ) (h : G2) : ℂ := Cst (w2 * ti h)
def wtD (Wt : G2 → ℂ) (h : G2) : ℂ := dualWhittakerAdelic Wt (dia2 dl2 * h)
end GlobalTheory.CompanionTheory.UnfoldingAlt


