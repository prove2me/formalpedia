-- Prove2me | solution 1 for GlobalTheory.AdelicOrthFrame.isLattice_of_commensurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:19:20.446458+00:00
-- url     : https://prove2.me/submissions/96cc03ac-ece9-4756-88af-c5b2011479c6

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_57.hex_13.Thm_GlobalTheory_LocalConjugacy_isLattice_coordLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.AdelicOrthFrame
open GlobalTheory.SelfDualGenus ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
local notation "𝔽" => maximalRealSubfield E
local notation "𝔸" => E ⊗[maximalRealSubfield E] Formalism.L2.Herm.Af (maximalRealSubfield E)
local notation "𝕆" => Formalism.L2.Herm.intAf (maximalRealSubfield E) E
variable {n : ℕ}
namespace GlobalTheory.AdelicOrthFrame
theorem _root_.solution (V : HSpace E) {Λ : Submodule (𝓞 E) (Fin V.rank → E)} {N : ℕ} (hN : 0 < N)
    (h1 : ∀ x : Fin V.rank → E, ∑ i, x i • V.frame i ∈ V.L0 → (N : E) • x ∈ Λ)
    (h2 : ∀ x ∈ Λ, ∑ i, ((N : E) • x) i • V.frame i ∈ V.L0) : ReciprocityTheory.MultiplicativeHeights.IsLattice Λ := by
  obtain ⟨hfg, hsp⟩ := GlobalTheory.LocalConjugacy.isLattice_coordLat V V.L0 V.standardTuple_isLattice
  have hN' : (N : E) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have mem : ∀ x : Fin V.rank → E, x ∈ GlobalTheory.LocalConjugacy.coordLat V V.L0 ↔ ∑ i, x i • V.frame i ∈ V.L0 := by
    intro x
    rw [← Module.Basis.equivFun_symm_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : V.frame.equivFun.symm (V.frame.equivFun y) = y := V.frame.equivFun.symm_apply_apply y
      exact this.symm ▸ hy
    · exact fun hx => ⟨_, hx, V.frame.equivFun.apply_symm_apply x⟩
  constructor
  · let f : (Fin V.rank → E) →ₗ[𝓞 E] (Fin V.rank → E) :=
      (((N : E)⁻¹ • LinearMap.id : (Fin V.rank → E) →ₗ[E] (Fin V.rank → E))).restrictScalars (𝓞 E)
    refine (hfg.map f).of_le fun x hx => ⟨_, (mem _).2 (h2 x hx), ?_⟩
    change (N : E)⁻¹ • (N : E) • x = x
    rw [smul_smul, inv_mul_cancel₀ hN', one_smul]
  · rw [eq_top_iff, ← hsp]
    refine Submodule.span_le.2 fun x hx => ?_
    have := Submodule.smul_mem (Submodule.span E (Λ : Set (Fin V.rank → E))) (N : E)⁻¹
      (Submodule.subset_span (h1 x ((mem x).1 hx)))
    rwa [smul_smul, inv_mul_cancel₀ hN', one_smul] at this
end GlobalTheory.AdelicOrthFrame
