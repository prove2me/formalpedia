-- Prove2me | Definitions.hex_b5.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_ConclSubseq
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_ConclSubseq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:40:35.101459+00:00
-- url     : https://prove2.me/theorems/b57e9ad3-3d8b-5c98-a3b5-bcad76b4d270
-- title:
--   Concl Subseq
-- statement:
--   Definitions and structural lemmas for Concl Subseq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TwistStripLimits/ConclSubseq.lean

import Definitions.hex_88.hex_c5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_Bounds
import Definitions.hex_07.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PAscAll
import Definitions.hex_db.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpFin
import Definitions.hex_bb.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpTw
import Definitions.hex_95.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PChord
import Definitions.hex_00.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_ProjOf
import Definitions.hex_f9.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceTens
import Definitions.hex_85.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSlice
import Definitions.hex_91.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PrHolds
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
import Definitions.hex_f6.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SqIntCritHolds
import Definitions.hex_d9.hex_a0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_TopNeg
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_cf.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_DiagonalInfinityValues_InfGLValDiag
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def Gap {N : ℕ} (ε : ℝ) (V : Submodule ℂ (Sm E N)) : Prop :=
  ∀ r, 0 < r → r < N → ∀ c ∈ ExpV r V, pE E N r c ≤ -ε * (r * ((N : ℝ) - r))
variable (E) in

def RepAll : Prop :=
  ∀ (M : ℕ) [MeasurableSpace (GA E M)] [BorelSpace (GA E M)] (ν : Measure (GA E M)) [ν.IsHaarMeasure]
    (K' : Subgroup (GL (Fin M) (Af E))) (W' : Submodule ℂ (Kinf E M → ℂ)) (R' : ℝ),
    IsOpen (K' : Set (GL (Fin M) (Af E))) → FiniteDimensional ℂ W' → Repro ν K' W' R'
def Concl {N : ℕ} (Ω : ∀ M : ℕ, Set (Submodule ℂ (Kinf E M → ℂ))) (Θ : ∀ M : ℕ, Set (Subgroup (GL (Fin M) (Af E))))
    (V : ℕ → Submodule ℂ (Sm E N)) : Prop :=
  ∃ (φ : ℕ → ℕ) (t : ℕ → Tr E N) (t₀ : Tr E N), StrictMono φ ∧ Tr.Pos t₀ ∧ (∀ z ∈ t₀.twists, z.re = 0) ∧
    (∀ k, Tr.Pos (t k)) ∧ (∀ k, (t k).strip = t₀.strip) ∧
    t₀.AllLeaves (fun M V => ∃ K' ∈ Θ M, ∃ W' ∈ Ω M, HasType K' W' V) ∧
    (∀ i, Tendsto (fun k => ((t k).twists.getD i 0)) atTop (𝓝 (t₀.twists.getD i 0))) ∧
    ∀ k, Emb (V (φ k)) (· ∈ (t k).space)
def Seq (N : ℕ) (W : Submodule ℂ (Kinf E N → ℂ)) (K : Subgroup (GL (Fin N) (Af E)))
    (Ω : ∀ M : ℕ, Set (Submodule ℂ (Kinf E M → ℂ))) (Θ : ∀ M : ℕ, Set (Subgroup (GL (Fin M) (Af E)))) : Prop :=
  ∀ R : ℝ, 0 < N → RepAll E → ∀ V : ℕ → Submodule ℂ (Sm E N), (∀ k, IsDiscrete (V k)) → (∀ k, HasType K W (V k)) →
    (∀ k, InfBdd R (V k)) → Concl Ω Θ V
end PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
end


