-- Prove2me | Definitions.hex_1b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationSurjective
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationSurjective
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:11:11.067514+00:00
-- url     : https://prove2.me/theorems/1b9b375d-6ee5-5247-bdab-e7dfecbc31ef
-- title:
--   Closed Evaluation Surjective
-- statement:
--   Definitions and structural lemmas for Closed Evaluation Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedEvaluationSurjective.lean

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_96.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationMapsLinearStatement
import Definitions.hex_c6.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationInducedStatement
import Definitions.hex_6f.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulMemBall
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_5d.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothSubrepCompactInductionSpanStatement
import Definitions.hex_92.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupOpenCompactStatement
import Definitions.hex_b6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupsBasisNhdsStatement
import Definitions.hex_09.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftedEmbeddingMemCongruenceIffStatement
import Definitions.hex_e5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentCongruenceFactorizationStatement
import Definitions.hex_fe.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentBallMemCongruenceStatement
import Definitions.hex_8b.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BumpSectionValueLocalIntegralStatement
import Definitions.hex_0c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedNearIdentityStatement
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_72.hex_ba.Thm_GlobalTheory_T_evaluation_maps_linear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CompanionTheory.BZPhiPG.Onto
open ValuativeRel Topology
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def rtr {i t : ℕ} {τ : MRep k (i + 1)} {σ : GRep k (t + 1)} (g : Mir k ((i + 1) + t)) (f : XS τ σ) : XS τ σ :=
  cInd (HPG k (i + 1) (t + 1)) (sigX τ σ) (sEmb k ((i + 1) + t) g) f
section Ev
variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup W] [Module ℂ W]
  (H : Subgroup G) (ρ : Representation ℂ H W)
theorem ev_add (a b : cIndSpace H ρ) : (a + b).1.1.1 = a.1.1.1 + b.1.1.1 := rfl
theorem ev_zero : (0 : cIndSpace H ρ).1.1.1 = 0 := rfl
theorem ev_smul (c : ℂ) (a : cIndSpace H ρ) : (c • a).1.1.1 = c • a.1.1.1 := rfl
end Ev
section Gen
variable {G W X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] (H : Subgroup G) (ρ : Representation ℂ H W) (e : X → G → W)
def imGen (he1 : ∀ f g, e (f + g) = e f + e g) (he2 : ∀ (c : ℂ) f, e (c • f) = c • e f) :
    Submodule ℂ (cIndSpace H ρ) where
  carrier := {y | ∃ f, e f = y.1.1.1}
  add_mem' := by
    rintro a b ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f + g, by rw [he1, hf, hg, ev_add]⟩
  zero_mem' := ⟨0, by
    have := he2 0 0
    rw [zero_smul, zero_smul] at this
    rw [this, ev_zero]⟩
  smul_mem' := by
    rintro z a ⟨f, hf⟩
    exact ⟨z • f, by rw [he2, hf, ev_smul]⟩
end Gen
def imC {i t : ℕ} (ψ : AddChar k Circle) (hψ : Continuous ψ) (τ : MRep k (i + 1)) (σ : GRep k (t + 1))
    (hτ : IsSmooth τ.ρ) (hσ : IsSmooth σ.ρ) : Submodule ℂ (cIndSpace (MirabolicParabolic k (i + 1) t) (sigC τ σ)) :=
  imGen (MirabolicParabolic k (i + 1) t) (sigC τ σ) (eC ψ (τ := τ) (σ := σ))
    (fun f g => (GlobalTheory.T.evaluation_maps_linear k i t ψ hψ τ σ hτ hσ f g 0).1)
    (fun c f => (GlobalTheory.T.evaluation_maps_linear k i t ψ hψ τ σ hτ hσ f f c).2.1)
section Local
variable {i t : ℕ} {τ : MRep k (i + 1)} {σ : GRep k (t + 1)} {s : kˣ} {hs : valuation k (s : k) ≤ 1} {w : τ.V ⊗[ℂ] σ.V}
  {F : XS τ σ}
structure IsBump (s : kˣ) (hs : valuation k (s : k) ≤ 1) (w : τ.V ⊗[ℂ] σ.V) (F : XS τ σ) : Prop where
  one : ∀ (a : HPG k (i + 1) (t + 1)), ∀ x ∈ congM k s hs ((i + 1) + t + 1),
    evX F ((a : Mir k ((i + 1) + (t + 1))) * 1 * x) = sigX τ σ a w
  zero : ∀ g : Mir k ((i + 1) + t + 1), (¬ ∃ a : HPG k (i + 1) (t + 1), ∃ x ∈ congM k s hs ((i + 1) + t + 1),
    g = (a : Mir k ((i + 1) + (t + 1))) * 1 * x) → evX F g = 0
end Local
def LocB {i t : ℕ} (ψ : AddChar k Circle) (hψ : Continuous ψ) (τ : MRep k (i + 1)) (σ : GRep k (t + 1))
    (hτ : IsSmooth τ.ρ) (hσ : IsSmooth σ.ρ) (v : (psiN τ).V ⊗[ℂ] σ.V) (O : Set (Mir k ((i + 1) + t))) : Prop :=
  ∃ K : Subgroup (Mir k ((i + 1) + t)), IsOpen (K : Set (Mir k ((i + 1) + t))) ∧ (K : Set (Mir k ((i + 1) + t))) ⊆ O ∧
    ∃ B ∈ imC ψ hψ τ σ hτ hσ,
      (∀ (a : MirabolicParabolic k (i + 1) t), ∀ x ∈ K, B.1.1.1 ((a : Mir k ((i + 1) + t)) * x) = sigC τ σ a v) ∧
      ∀ g, (¬ ∃ a : MirabolicParabolic k (i + 1) t, ∃ x ∈ K, g = (a : Mir k ((i + 1) + t)) * x) → B.1.1.1 g = 0
end GlobalTheory.CompanionTheory.BZPhiPG.Onto
end


