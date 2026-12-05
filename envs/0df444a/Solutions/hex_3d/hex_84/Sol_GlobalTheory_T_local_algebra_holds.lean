-- Prove2me | solution 1 for GlobalTheory.T.local_algebra_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:34:15.685435+00:00
-- url     : https://prove2.me/submissions/20b4723d-269b-48a2-b5ff-6791ec53f929

import Mathlib
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_6e.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHoldsStatement
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Theorems.hex_f4.hex_98.Thm_GlobalTheory_CompanionTheory_LocHecke_isHecke_add
import Theorems.hex_72.hex_7e.Thm_GlobalTheory_CompanionTheory_LocHecke_isHecke_conv
import Theorems.hex_fa.hex_cc.Thm_GlobalTheory_CompanionTheory_LocHecke_isHecke_smul
import Theorems.hex_ae.hex_97.Thm_GlobalTheory_CompanionTheory_LocHecke_isHecke_star
import Theorems.hex_6b.hex_f1.Thm_GlobalTheory_CompanionTheory_LocHecke_levOp_conv
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_CompanionTheory_LocHecke_locOp_val
import Theorems.hex_05.hex_a1.Thm_GlobalTheory_LFun_IntPtsUnitary_isCompact_GLint
import Theorems.hex_31.hex_f9.Thm_GlobalTheory_LocFinU_isClosed_UL
import Theorems.hex_63.hex_4b.Thm_GlobalTheory_TwTrLin_finite_out_support
import Theorems.hex_85.hex_f0.Thm_GlobalTheory_TwTrLin_levOp_add
import Theorems.hex_04.hex_d6.Thm_GlobalTheory_TwTrLin_levOp_smul_fun
import Theorems.hex_6e.hex_8b.Thm_GlobalTheory_TwTrLin_levOp_unit
import Theorems.hex_a0.hex_f2.Thm_GlobalTheory_TwTrLin_mem_fixed_iff
import Theorems.hex_38.hex_f0.Thm_GlobalTheory_TwTrLin_relIndex_ne_zero_of_isOpen
import Theorems.hex_fd.hex_32.Thm_GlobalTheory_TwTrUnit_isHecke_indicator
import Theorems.hex_d7.hex_12.Thm_GlobalTheory_TwTrUnit_trace_eq_zero_of_finrank_eq_zero
import Theorems.hex_37.hex_26.Thm_GlobalTheory_TwTrUnit_twTr_indicator
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct Pointwise
namespace GlobalTheory.LocFinU
theorem isCompact_KL {E : Type} [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E) :
    IsCompact (KL n w : Set (UL n w)) := by
  rw [Subtype.isCompact_iff]
  have hK : IsCompact (GlobalTheory.LFun.KGL w n : Set (GLw n w)) :=
    GlobalTheory.LFun.IntPtsUnitary.isCompact_GLint _ (PI.AdicCompletionValuation.isCompact_adicCompletionIntegers E w)
  have : (Subtype.val '' (KL n w : Set (UL n w))) = (GlobalTheory.LFun.KGL w n : Set (GLw n w)) ∩ (UL n w : Set (GLw n w)) := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨g, h2⟩, h1, rfl⟩
  rw [this]
  exact hK.inter_right (isClosed_UL n w)
end GlobalTheory.LocFinU
end
section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.TwTrUnit
theorem twTr_unit : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E) (K' : Subgroup (UL n w)), IsLevel (MonoidHom.id (UL n w)) (KL n w) K' → ∀ σ : SmIrr (UL n w), IsHecke K' ((K' : Set (UL n w)).indicator 1) ∧ K'.relIndex (KL n w) ≠ 0 ∧ twTr σ.ρ (KL n w) K' ((K' : Set (UL n w)).indicator 1) LinearMap.id = ((K'.relIndex (KL n w) : ℕ) : ℂ)⁻¹ * (Module.finrank ℂ (fixed σ.ρ K') : ℂ) ∧ (Module.finrank ℂ (fixed σ.ρ K') = 0 → ∀ g, twTr σ.ρ (KL n w) K' g LinearMap.id = 0) := by
  intro E _ _ _ n w K' hlev σ
  have hKc := GlobalTheory.LocFinU.isCompact_KL n w
  refine ⟨isHecke_indicator hKc hlev.1 hlev.2.1, GlobalTheory.TwTrLin.relIndex_ne_zero_of_isOpen hKc hlev.1,
    twTr_indicator _ _ _, fun h g => ?_⟩
  unfold twTr
  split_ifs with hm
  · exact trace_eq_zero_of_finrank_eq_zero _ h _
  · rfl
end GlobalTheory.TwTrUnit
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.TwTrLin PositivityTheory.Rg.BcB.F.Eig
open scoped Classical Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CompanionTheory.LocHecke
theorem locAlg : LocAlg := by
  intro E iF iN iC n w σ K' hlev f₁ f₂ h₁ h₂
  have hunit := GlobalTheory.TwTrUnit.twTr_unit E n w K' hlev σ
  obtain ⟨ho, hle, -⟩ := hlev
  have hidx : K'.relIndex (KL n w) ≠ 0 := hunit.2.1
  have hc : IsHecke K' (lconv f₁ f₂) := GlobalTheory.CompanionTheory.LocHecke.isHecke_conv ho hle hidx h₁ h₂
  have hsum : ∀ z : ℂ, IsHecke K' (f₁ + z • f₂) := fun z =>
    GlobalTheory.CompanionTheory.LocHecke.isHecke_add h₁ (GlobalTheory.CompanionTheory.LocHecke.isHecke_smul z h₂)
  have hind : ((K' : Set (UL n w)).indicator fun _ => ((K'.relIndex (KL n w) : ℕ) : ℂ)) =
      ((K'.relIndex (KL n w) : ℕ) : ℂ) • (K' : Set (UL n w)).indicator 1 := by
    funext x
    by_cases hx : x ∈ (K' : Set (UL n w))
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hI : IsHecke K' ((K' : Set (UL n w)).indicator fun _ => ((K'.relIndex (KL n w) : ℕ) : ℂ)) := by
    rw [hind]
    exact GlobalTheory.CompanionTheory.LocHecke.isHecke_smul _ hunit.1
  refine ⟨?_, fun v => GlobalTheory.CompanionTheory.LocHecke.locOp_val σ ho h₁ v, hc,
    GlobalTheory.CompanionTheory.LocHecke.isHecke_star h₁, ?_, ?_, hI, ?_⟩
  · unfold GlobalTheory.BCT.twTr PositivityTheory.Rg.BcB.F.Eig.locOp
    split_ifs with h
    · rfl
    · simp
  · refine LinearMap.ext fun v => Subtype.ext ?_
    show (locOp σ K' (lconv f₁ f₂) v).1 = (locOp σ K' f₁ (locOp σ K' f₂ v)).1
    rw [GlobalTheory.CompanionTheory.LocHecke.locOp_val σ ho hc, GlobalTheory.CompanionTheory.LocHecke.locOp_val σ ho h₁,
      GlobalTheory.CompanionTheory.LocHecke.locOp_val σ ho h₂]
    exact GlobalTheory.CompanionTheory.LocHecke.levOp_conv σ.ρ ho hle hidx h₁ h₂ v.2
  · intro z
    refine LinearMap.ext fun v => Subtype.ext ?_
    show (locOp σ K' (f₁ + z • f₂) v).1 = (locOp σ K' f₁ v).1 + z • (locOp σ K' f₂ v).1
    rw [GlobalTheory.CompanionTheory.LocHecke.locOp_val σ ho (hsum z), GlobalTheory.CompanionTheory.LocHecke.locOp_val σ ho h₁,
      GlobalTheory.CompanionTheory.LocHecke.locOp_val σ ho h₂,
      GlobalTheory.TwTrLin.levOp_add σ.ρ (KL n w) K' f₁ (z • f₂) LinearMap.id
        (GlobalTheory.TwTrLin.finite_out_support ho h₁.1)
        (GlobalTheory.TwTrLin.finite_out_support ho (GlobalTheory.CompanionTheory.LocHecke.isHecke_smul z h₂).1),
      GlobalTheory.TwTrLin.levOp_smul_fun]
    rfl
  · refine LinearMap.ext fun v => Subtype.ext ?_
    rw [GlobalTheory.CompanionTheory.LocHecke.locOp_val σ ho hI, hind, GlobalTheory.TwTrLin.levOp_smul_fun]
    obtain ⟨x₀, hx₀, hx⟩ := GlobalTheory.TwTrLin.levOp_unit σ.ρ (KL n w) K'
    rw [hx]
    have hv : σ.ρ x₀ v.1 = v.1 := (GlobalTheory.TwTrLin.mem_fixed_iff σ.ρ K' v.1).mp v.2 x₀ hx₀
    have hne : ((K'.relIndex (KL n w) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hidx
    simp only [LinearMap.smul_apply, hv, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rfl
end GlobalTheory.CompanionTheory.LocHecke
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.BcB.F.Eig
set_option maxHeartbeats 1000000
theorem solution : LocAlg := by
  first | exact @GlobalTheory.CompanionTheory.LocHecke.locAlg | exact GlobalTheory.CompanionTheory.LocHecke.locAlg | (intros; apply GlobalTheory.CompanionTheory.LocHecke.locAlg <;> assumption)
