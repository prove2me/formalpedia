-- Prove2me | Definitions.hex_ac.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTwistIdentity
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTwistIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T05:46:42.136484+00:00
-- url     : https://prove2.me/theorems/acbfc120-e3b0-567d-af41-cde2913adc0d
-- title:
--   Theta Twist Identity
-- statement:
--   Definitions and structural lemmas for Theta Twist Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaTwistIdentity.lean

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_f4.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCovariance
import Definitions.hex_0f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantWeylInvolution
import Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
import Definitions.hex_10.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixInjective
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw GlobalTheory.CompanionTheory.EisCovar PositivityTheory.GramSchwartzFunctions.EC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.ThTw
variable {D : D7} {n ρ p : ℕ} {hn : ρ + p = n}
def Pp (b₀ : HermE D ρ) (u v : Mx D ρ p) : AF D.host.F := trA (Matrix.trace (pr b₀ u v))
def glR (a : Matrix (Fin p) (Fin p) D.host.E) (ha : IsUnit a.det) : GL (Fin p) (AE D) :=
  ⟨rat a, rat a⁻¹, by rw [← rat_mul, Matrix.mul_nonsing_inv _ ha, rat_one],
    by rw [← rat_mul, Matrix.nonsing_inv_mul _ ha, rat_one]⟩
def St (M : Maps D hn) (ψ : AddChar (AF D.host.F) ℂ) (b₀ : HermE D ρ) (Ω : G D p → Mx D ρ p → ℂ) (γ : G D p) : Prop :=
  ∀ (h : G D p) (z : hermA D ρ) (x y : Mx D ρ p), ∃ (z' : hermA D ρ) (x' y' : Mx D ρ p),
    M.emb γ * (M.nzx z x * M.sh y) = M.nzx z' x' * M.sh y' * M.emb γ ∧
    th ψ b₀ (Ω h) z x y = th ψ b₀ (Ω (γ * h)) z' x' y'
end GlobalTheory.CompanionTheory.ThTw


