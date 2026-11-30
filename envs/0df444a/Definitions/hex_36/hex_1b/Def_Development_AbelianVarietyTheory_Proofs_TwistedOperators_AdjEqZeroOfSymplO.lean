-- Prove2me | Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:35:23.792324+00:00
-- url     : https://prove2.me/theorems/361bf86a-2c02-5f7c-b765-94dc1c4646ca
-- title:
--   Adj Eq Zero Of Sympl O
-- statement:
--   Definitions and structural lemmas for Adj Eq Zero Of Sympl O, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjEqZeroOfSymplO.lean

import Mathlib
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.UnipMean
section Ring
variable {K S : Type} [CommRing K] [Ring S] [Algebra K S] {p q x : S}
def levi (t t' : K) (p q : S) : S := 1 + (t - 1) • p + (t' - 1) • q
end Ring
section Mean
variable {D : D7} {m n : ℕ}
end Mean
section Levi
variable {D : D7} (W : HSp D) {s : ℕ}
structure IsDualPair (C : Matrix (Fin W.rank) (Fin s) D.host.E) (C' : Matrix (Fin W.rank) (Fin s) D.host.E)
    (L B : Matrix (Fin s) (Fin W.rank) D.host.E) : Prop where
  hB : B = Cᴴ * W.gram
  hL : Lᴴ = W.gram * C'
  LC : L * C = 1
  LC' : L * C' = 0
  BC : B * C = 0
  BC' : B * C' = 1
variable {W}
variable {C C' : Matrix (Fin W.rank) (Fin s) D.host.E} {L B : Matrix (Fin s) (Fin W.rank) D.host.E}
end Levi
section Sc
variable {D : D7} {V W : HSp D} {s : ℕ} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}
def meanL (C : Mx D W.rank s) (μ : Measure (Mx D s V.rank)) (𝓐 : Set (Mx D s V.rank)) (f : WO V W → ℂ) : ℂ :=
  ∫ a in 𝓐, f (C ⬝ a) ∂μ
def Sc (ψ : AddChar (AF D.host.F) ℂ) (ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)) (C : Mx D W.rank s)
    (μ : Measure (Mx D s V.rank)) (𝓐 : Set (Mx D s V.rank)) (g : GA D W) (c : ℂ) : Prop :=
  ∀ f, IsThetaFunO ψ V W f → meanL C μ 𝓐 (ω (1, g) f) = c * meanL C μ 𝓐 f
variable {C : Mx D W.rank s} {μ : Measure (Mx D s V.rank)} {𝓐 : Set (Mx D s V.rank)} {g g' : GA D W} {c d : ℂ}
end Sc
section Unip
variable {D : D7} {V W : HSp D} {s : ℕ} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {μ : Measure (Mx D s V.rank)} {𝓐 : Set (Mx D s V.rank)}
  {C C' : Matrix (Fin W.rank) (Fin s) D.host.E} {L B : Matrix (Fin s) (Fin W.rank) D.host.E}
end Unip
section Final
variable {D : D7} {V W : HSp D} {s : ℕ} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {μ : Measure (Mx D s V.rank)} {𝓐 : Set (Mx D s V.rank)}
end Final
end GlobalTheory.UnipMean
end


