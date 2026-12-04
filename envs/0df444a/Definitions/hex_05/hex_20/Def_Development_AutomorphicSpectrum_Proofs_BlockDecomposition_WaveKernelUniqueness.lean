-- Prove2me | Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:14:24.957003+00:00
-- url     : https://prove2.me/theorems/0520a859-f592-59e7-8c1d-168500148ddd
-- title:
--   Wave Kernel Uniqueness
-- statement:
--   Definitions and structural lemmas for Wave Kernel Uniqueness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelUniqueness.lean

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_c7.hex_69.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_ContinuousIteratedFDerivPartial
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_29.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarRightInvariantCompact
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ContDiff InnerProductSpace
namespace GlobalTheory.CompanionTheory.KerUniq
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
abbrev UK (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ
def msK (n : ℕ) : MeasurableSpace (UK n) := borel _
attribute [local instance] msK
local instance _p2m_local_instance_de6f66a273_27 : BorelSpace (UK n) := ⟨rfl⟩
local instance _p2m_local_instance_de6f66a273_28 : CompactSpace (UK n) := GlobalTheory.compactSpace_unitaryGroup (Fin n) ℂ
local instance _p2m_local_instance_de6f66a273_29 : SecondCountableTopology (Mat n) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
local instance _p2m_local_instance_de6f66a273_31 : LocallyCompactSpace (Mat n) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
local instance _p2m_local_instance_de6f66a273_33 : SecondCountableTopology (G n) :=
  have : SecondCountableTopology (Mat n)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology
local instance _p2m_local_instance_de6f66a273_36 : LocallyCompactSpace (G n) := inferInstanceAs (LocallyCompactSpace (Mat n)ˣ)
local instance _p2m_local_instance_de6f66a273_37 : SecondCountableTopology (UK n) :=
  (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ unitaryGroup (Fin n) ℂ)).secondCountableTopology
def emb : UK n →* G n := Unitary.toUnits
def nu (n : ℕ) : Measure (UK n) := Measure.haar
local instance _p2m_local_instance_de6f66a273_117 : (nu n).IsHaarMeasure := by unfold nu; infer_instance
local instance _p2m_local_instance_de6f66a273_118 : IsFiniteMeasure (nu n) := CompactSpace.isFiniteMeasure
section Sec
variable (E : KMod n)
def sec (β : Mat n → ℝ) (v : E.V) : Mat n → E.V := fun y => ∫ κ : UK n, β (y * κ.1) • E.ρ κ v ∂nu n
variable {E}
variable {β : Mat n → ℝ} {v : E.V}
end Sec
section Main
variable {E : KMod n} {β : Mat n → ℝ} {v : E.V} {k : Mat n → (E.V →L[ℂ] E.V)}
def hf (β : Mat n → ℝ) (k : Mat n → (E.V →L[ℂ] E.V)) (v : E.V) : G n → E.V :=
  fun y => β y.val • k y.val v
end Main
end GlobalTheory.CompanionTheory.KerUniq


