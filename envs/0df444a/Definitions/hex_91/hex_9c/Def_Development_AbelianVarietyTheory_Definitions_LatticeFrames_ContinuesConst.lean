-- Prove2me | Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T21:02:22.492428+00:00
-- url     : https://prove2.me/theorems/919c2773-3ab5-5314-b9e5-7700d07bba18
-- title:
--   Continues Const
-- statement:
--   Definitions and structural lemmas for Continues Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ContinuesConst.lean

import Mathlib
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open Set Metric Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.EisCont
def Dominated {G : Type} [Group G] (K : Subgroup G) (φ ψ : G → ℂ) : Prop :=
  ∀ c : K →₀ ℂ, (∀ g, (c.sum fun k z => z * φ (g * k)) = 0) → ∀ g, (c.sum fun k z => z * ψ (g * k)) = 0
def domSet {G : Type} [Group G] {P : Subgroup G} (δ : P →* ℝ≥0) (K : Subgroup G) (χ : P →* Circle) (t : ℂ) (φ : G → ℂ) :
    Set (G → ℂ) := {ψ | IndLaw δ χ t ψ ∧ Dominated K φ ψ}
variable {D : D7}
def RegAt (T : HSp D) (e : ℂ → GA D T → ℂ) (s₀ : ℂ) (k : ℕ) : Prop :=
  ∃ (r : ℝ) (H : ℂ → GA D T → ℂ), 0 < r ∧
    (∀ s ∈ ball s₀ r, s ≠ s₀ → ∀ g, H s g = (s - s₀) ^ k * cont (fun z => e z g) s) ∧
    (∀ g, DifferentiableOn ℂ (H · g) (ball s₀ r)) ∧
    ContinuousOn (fun x : ℂ × GA D T => H x.1 x.2) (ball s₀ r ×ˢ univ) ∧
    ∃ (C : ℝ) (N : ℕ), ∀ s ∈ ball s₀ r, ∀ g, ‖H s g‖ ≤ C * Grow.height T g ^ N
def ContMod (T : HSp D) (e : ℂ → GA D T → ℂ) : Prop := (∀ g, Continues fun z => e z g) ∧ ∀ s₀, ∃ k, RegAt T e s₀ k
def detChar {T T₀ : HSp D} {r : ℕ} (d : HypDec T T₀ r) (μ : (AE D)ˣ →* Circle) : stab d →* Circle :=
  μ.comp (Matrix.GeneralLinearGroup.det.comp (onX d))
abbrev lev (T : HSp D) (L : Submodule (NumberField.RingOfIntegers D.host.E) (Fin T.rank → D.host.E))
    (a : GL (Fin T.rank) (AE D)) : Subgroup (GA D T) := AdelicU.levelAll D.sp.cm.sig T.gram L a
structure IsLevel (T : HSp D) (L : Submodule (NumberField.RingOfIntegers D.host.E) (Fin T.rank → D.host.E))
    (a : GL (Fin T.rank) (AE D)) : Prop where
  lat : Submodule.IsLattice D.host.E L
  dual : ∀ v, AdelicU.IsSelfDualAt D.sp.cm.sig T.gram L v
  maj : AdelicU.IsMajorantFrame D.sp.cm.sig T.gram a
end GlobalTheory.EisCont
end


