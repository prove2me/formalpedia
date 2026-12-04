-- Prove2me | solution 1 for GlobalTheory.HeckeInfExp.eq_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:57:56.960813+00:00
-- url     : https://prove2.me/submissions/9df4a958-5850-4141-8f2b-d4fff480a130

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_6a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqOneOfTrivialFinitePartOne
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoInfMulProd
import Theorems.hex_99.hex_0f.Thm_GlobalTheory_HeckeInfExp_tendsto_inf_mul_prod
import Theorems.hex_03.hex_2a.Thm_GlobalTheory_HeckeInfExp_finite_bad
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_73.hex_32.Thm_GlobalTheory_CharLocProd_char_eq_prod_locK
import Theorems.hex_5c.hex_21.Thm_GlobalTheory_CharLocProd_evalAt_algebraMap
import Theorems.hex_82.hex_f3.Thm_GlobalTheory_CharLocProd_val_algebraMap
import Theorems.hex_de.hex_8c.Thm_GlobalTheory_HostAdeleIso_exists_finiteAdele_equiv
import Theorems.hex_73.hex_df.Thm_GlobalTheory_PlaceIdem_exists_isPlIdem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeInfExp
namespace GlobalTheory.HeckeInfExp
theorem _root_.solution (D : D7) (c : (AE D)ˣ →* Circle) (χ : HChar D.host.E) (hc : ChrEq c χ) (k : D.host.Eˣ)
    (x y : (AE D)ˣ) (hxy : Units.map (incA D).toMonoidHom k = x * y) (hy : infPart D (y : AE D) = 1)
    (hy' : finPart D (y : AE D) = (1 : Af D.host.F) ⊗ₜ[D.host.F] (k : D.host.E)) :
    ((c x : Circle) : ℂ) = ((χ.inf k : ℂˣ) : ℂ) := by
  obtain ⟨ι, hι1, hι2, hι3⟩ := GlobalTheory.HostAdeleIso.exists_finiteAdele_equiv D
  have hid := GlobalTheory.PlaceIdem.exists_isPlIdem D ι hι1 hι2 hι3
  obtain ⟨N, hN, hprod⟩ := GlobalTheory.CharLocProd.char_eq_prod_locK D ι hι1 hι2 hid c χ hc
  have hfin := finite_bad k N hN
  have hcomp : ∀ P : HeightOneSpectrum (𝓞 D.host.E),
      ι (finPart D (y : AE D)) P = algebraMap D.host.E (P.adicCompletion D.host.E) (k : D.host.E) := by
    intro P
    rw [hy', hι1]
    exact GlobalTheory.CharLocProd.evalAt_algebraMap P (k : D.host.E)
  have hval : ∀ P : HeightOneSpectrum (𝓞 D.host.E),
      Valued.v (ι (finPart D (y : AE D)) P) = P.valuation D.host.E (k : D.host.E) := by
    intro P
    rw [hcomp]
    exact GlobalTheory.CharLocProd.val_algebraMap P _
  have hT : ∀ T : Finset (HeightOneSpectrum (𝓞 D.host.E)), hfin.toFinset ⊆ T →
      ((c y : Circle) : ℂ) = ∏ P ∈ T, ((χ.locK P k : ℂˣ) : ℂ) := by
    intro T hsub
    refine hprod y hy T (fun _ => k) (fun P _ => ⟨hval P, ?_⟩) (fun P hP => ?_)
    · rw [hcomp, sub_self, map_zero]
      exact zero_le
    · have hP' : P ∉ hfin.toFinset := fun h => hP (hsub h)
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hP'
      exact ⟨(hval P).trans hP'.1, hP'.2⟩
  have hev : (fun T : Finset (HeightOneSpectrum (𝓞 D.host.E)) =>
      ((χ.inf k : ℂˣ) : ℂ) * ∏ P ∈ T, ((χ.locK P k : ℂˣ) : ℂ)) =ᶠ[Filter.atTop]
      fun _ => ((χ.inf k : ℂˣ) : ℂ) * ((c y : Circle) : ℂ) := by
    filter_upwards [Filter.eventually_ge_atTop hfin.toFinset] with T hsub
    rw [hT T hsub]
  have h1 : ((χ.inf k : ℂˣ) : ℂ) * ((c y : Circle) : ℂ) = 1 :=
    tendsto_nhds_unique tendsto_const_nhds ((tendsto_inf_mul_prod χ k).congr' hev)
  have h2 : ((c x : Circle) : ℂ) * ((c y : Circle) : ℂ) = 1 := by
    have h := hc.1.2 k
    rw [hxy, map_mul] at h
    rw [← Circle.coe_mul, h, Circle.coe_one]
  exact mul_right_cancel₀ (Circle.coe_ne_zero _) (h2.trans h1.symm)
end GlobalTheory.HeckeInfExp
