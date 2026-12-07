-- Prove2me | Definitions.hex_be.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TauL
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TauL
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:05:43.009624+00:00
-- url     : https://prove2.me/theorems/be4a29ca-7f2a-5b66-a02f-752d4b13ce96
-- title:
--   Tau L
-- statement:
--   Definitions and structural lemmas for Tau L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TauL.lean

import Mathlib
import Definitions.hex_85.hex_7a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteGlobalStability_GenStable
import Definitions.hex_1c.hex_02.Def_GroundTheory_AutomorphicForms_GL2_FiniteAdeleDecomp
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
open GroundTheory.Automorphic.GodementSection
open scoped NumberField.AdeleRing ValuativeRel ENNReal
open Ad3 Ad3.K Ad3.K.GPK
namespace GlobalTheory.CompanionTheory.GPKIntB
variable {K : Type} [Field K] [NumberField K]
def cU (a : (InfiniteAdeleRing K)ˣ) : ℂˣ :=
  Units.map (InfinitePlace.Completion.extensionEmbedding (wC K)).toMonoidHom
    (Units.map (Pi.evalMonoidHom (fun w : InfinitePlace K => w.Completion) (wC K)) a)
def cA (u : InfiniteAdeleRing K) : ℂ := InfinitePlace.Completion.extensionEmbedding (wC K) (u (wC K))
def wF (Wf : ∀ v : PlK K, GL (Fin 3) (Kv K v) → ℂ) (b : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (u : FiniteAdeleRing (𝓞 K) K) : ℂ :=
  ∏ᶠ v : PlK K, Wf v (mm (finUnitAt v b) (u v))
open scoped Classical in

def Qf (D : DatK K) (S : Finset (PlK K)) (b : (FiniteAdeleRing (𝓞 K) K)ˣ) : ℂ :=
  ∏ᶠ v : PlK K, if v ∈ S then 1 else sph D v (dg 1 1 (finUnitAt v b))
section Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def tauL (W : GL (Fin 3) F → ℂ) (t : Fˣ) : ℝ≥0∞ :=
  (∫⁻ u, ‖W (mm t u)‖ₑ ∂haarIntegers F) * ENNReal.ofReal ((modulus (t : F) : ℝ) ^ (-(5 / 2 : ℝ)))
end Loc
end GlobalTheory.CompanionTheory.GPKIntB


