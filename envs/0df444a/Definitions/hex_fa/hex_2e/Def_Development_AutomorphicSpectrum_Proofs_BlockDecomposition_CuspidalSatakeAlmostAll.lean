-- Prove2me | Definitions.hex_fa.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSatakeAlmostAll
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSatakeAlmostAll
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:52:14.476659+00:00
-- url     : https://prove2.me/theorems/fa2ee8c3-7b3e-52ff-a996-beafd540045b
-- title:
--   Cuspidal Satake Almost All
-- statement:
--   Definitions and structural lemmas for Cuspidal Satake Almost All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalSatakeAlmostAll.lean

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_ce.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyMemFixed
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_f4.hex_7c.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCT
import Definitions.hex_15.hex_a7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.LFun.SatCompare GlobalTheory.LocGL GlobalTheory.WeylGL
namespace GlobalTheory.CompanionTheory.SatAe
section Cusp
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end Cusp
section Hecke
variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ G V} {K : Subgroup G}
def IsBiSimple (π : Representation ℂ G V) : Prop :=
  ∀ S : Submodule ℂ V, (∀ g, ∀ x ∈ S, π g x ∈ S) →
    (∀ b : Module.End ℂ V, (∀ g, b * π g = π g * b) → ∀ x ∈ S, b x ∈ S) → S = ⊥ ∨ S = ⊤
end Hecke
section Main
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
variable [IsTotallyComplex E] {a : ℕ}
end Main
end GlobalTheory.CompanionTheory.SatAe


