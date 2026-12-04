-- Prove2me | Definitions.hex_aa.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MeanPair
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_MeanPair
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T17:33:50.57017+00:00
-- url     : https://prove2.me/theorems/aaf0ebba-0961-5cb3-9065-5d6061b70e03
-- title:
--   Mean Pair
-- statement:
--   Definitions and structural lemmas for Mean Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/MeanPair.lean

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RegSch
variable {D : D7}
def ConjBy {G : Type} [Group G] (q : G) (K K' : Subgroup G) : Prop := ∀ k, k ∈ K ↔ q⁻¹ * k * q ∈ K'
def gelfT (θ : InfFam D) (V : HSp D) (τ : D.what₂.Tau) (k : ℕ) (f : GA D V → ℂ) : GA D V → ℂ :=
  (-1 : ℂ) ^ (k + 1) • ∑ idx : Fin (k + 1) → Fin V.rank,
    (List.ofFn fun a : Fin (k + 1) => RderC θ V τ (Matrix.single (idx a) (idx (a + 1)) 1)).reverse.foldr (fun A acc => A acc) f
def wordDer (θ : InfFam D) (V : HSp D) (τ : D.what₂.Tau) (w : List (Matrix (Fin V.rank) (Fin V.rank) ℂ)) (f : GA D V → ℂ) :
    GA D V → ℂ := w.foldr (fun Z g => RderC θ V τ Z g) f
def meanPair (V : HSp D) (m : Measure (GA D V)) (F E : GA D V → ℂ) : ℂ :=
  ⨍ q, descend (GQ V) (fun h => F h * E h) q ∂autMeasure V m
structure Pass (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (A B : HSp D) (χ : (AE D)ˣ →* Circle)
    (om : GA D (dblSp A) × GA D B →* Module.End ℂ (WO (dblSp A) B → ℂ)) (ν : Measure (WO A B)) (𝓨 : Set (WO A B))
    (μ : D.host.E) (κ : GA D (dblSp A) ≃* StdUnn.G D A.rank)
    (omS : StdUnn.G D A.rank →* Module.End ℂ (schwartzA θ B.rank A.rank)) : Prop where
  weil : IsWeilDatumO ψ (dblSp A) B 1 χ om
  cov : IsCovolOne (ratL B A) ν 𝓨
  inf : IsInfFam θ
  skew : StdUnn.IsSkew μ
  chart : StdUnn.IsChart A μ κ
  trans : StdUnn.IsTransport ψ θ A B ν 𝓨 om κ omS
end GlobalTheory.RegSch
end


