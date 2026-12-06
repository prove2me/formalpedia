-- Prove2me | solution 1 for GlobalTheory.T.regular_centralizer_noncompact
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:41:05.35071+00:00
-- url     : https://prove2.me/submissions/13799cd7-66a0-479c-b6e0-42fb5d6fbdd2

import Mathlib
import Definitions.hex_cd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularCentralizerNoncompact
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_56.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularCentralizerNoncompactStatement
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_c5.hex_7b.Thm_GlobalTheory_AdelicU_placeOf_bijective
import Theorems.hex_9a.hex_0e.Thm_GlobalTheory_ArchVanish_archKerEquiv_apply
import Theorems.hex_d3.hex_3b.Thm_GlobalTheory_ArchVanish_exists_tensor_conj_archKerEquiv
import Theorems.hex_7b.hex_3d.Thm_GlobalTheory_ArchVanish_isMulCommutative_cent_projArch_ratEmb
import Theorems.hex_59.hex_15.Thm_GlobalTheory_ArchVanish_isMulCommutative_cent_ratEmb
import Theorems.hex_47.hex_6f.Thm_GlobalTheory_ArchVanish_quotInt_cent_eq_zero_of_arch
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_da.hex_22.Thm_GlobalTheory_Orb_continuous_of_mem_ccAd
import Theorems.hex_5e.hex_4e.Thm_GlobalTheory_Orb_eventually_conj_mem_stabLoc
import Theorems.hex_ef.hex_0c.Thm_GlobalTheory_Orb_integrable_descend
import Theorems.hex_91.hex_e3.Thm_GlobalTheory_Orb_isMulRightInvariant_cent
import Theorems.hex_61.hex_b3.Thm_GlobalTheory_Orb_isProperOrbit_GAd_of_local
import Theorems.hex_c2.hex_4b.Thm_GlobalTheory_Orb_isProperOrbit_GArch
import Theorems.hex_f6.hex_56.Thm_GlobalTheory_Orb_isProperOrbit_GLoc
import Theorems.hex_6c.hex_09.Thm_GlobalTheory_Orb_isRegSS_archMat_iff
import Theorems.hex_99.hex_d6.Thm_GlobalTheory_Orb_isRegSS_projArch_ratEmb
import Theorems.hex_8b.hex_f9.Thm_GlobalTheory_Orb_isRegSS_proj_ratEmb
import Theorems.hex_4c.hex_23.Thm_GlobalTheory_Orb_tensor_mem_ccAd
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG
section Embedding
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E)
end Embedding
end GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
end
end
section
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG
section Embedding
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E)
end Embedding
end GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
end
end
section
noncomputable section
namespace GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (L : Submodule (𝓞 E) (Fin n → E))
section Record
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable (a : GL (Fin V.rank) (AE D))
end Record
end GlobalTheory.Doubling
end
end
section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
namespace GlobalTheory.Orb
section Orbital
variable {H : Type} [Group H]
end Orbital
end GlobalTheory.Orb
end
end
section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
namespace GlobalTheory.Orb
section Orbital
variable {H : Type} [Group H]
variable [MeasurableSpace H]
variable {dh : Measure H} {γ : H} {dt : Measure (cent γ)} {f f' : H → ℂ} {c c' : ℂ}
variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
omit [MeasurableSpace H]
end Orbital
end GlobalTheory.Orb
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct Matrix RestrictedProduct
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
omit [NumberField E]
end GlobalTheory.AdelicU
end
end
section
open Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic krylov_map)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology Pointwise
noncomputable section
namespace GlobalTheory.Orb
section Points
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem isProperOrbit_ratEmb (h : IsCMExt F E σ) (hJ : IsHermND σ J) {γ : GRat σ J} (hγ : IsRegSS γ.1.1) :
    IsProperOrbit (cent (ratEmb σ J γ)) (ratEmb σ J γ) :=
  have := isLattice_stdLattice (E := E) (n := n)
  isProperOrbit_GAd_of_local (stdLattice E n) (eventually_conj_mem_stabLoc h hJ _ hγ)
    (fun w => isProperOrbit_GArch h hJ (isRegSS_projArch_ratEmb hγ w))
    fun v => isProperOrbit_GLoc h hJ (isRegSS_proj_ratEmb hγ v)
end Points
end GlobalTheory.Orb
end
end
section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
namespace GlobalTheory.Orb
section Orbital
variable {H : Type} [Group H]
end Orbital
end GlobalTheory.Orb
end
end
section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
namespace GlobalTheory.ArchVanish
set_option maxHeartbeats 400000
theorem hasQuotInt_weighted_eq_zero : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w)) (fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ) (ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ), (∀ w, (μa w).IsHaarMeasure) → IsTestArchG M μa fa → IsFinFamily D.sp.cm.sig V.gram (frameLat V) ff → ∀ γ : GF V, IsRegSS γ.1.1 → ∀ w, ¬ IsCompact (cent (projArch D.sp.cm.sig V.gram w (rat V γ)) : Set (GArch D.sp.cm.sig V.gram w)) → ∀ b : GA D V → ℂ, Continuous b → LeftInv (cent (rat V γ)) b → (∀ g x, b (embArch D.sp.cm.sig V.gram w g * x) = b x) → ∀ (μ : Measure (GA D V)) [μ.IsHaarMeasure] (dt : Measure (cent (rat V γ))) [dt.IsHaarMeasure], HasQuotInt (cent (rat V γ)) dt μ (fun x => b x * conjFn (rat V γ) (tensor D.sp.cm.sig V.gram fa ff) x) 0 := by
  intro D V S M μa fa ff hμa hfa hff γ hγ w hnc b hb hbl hbw μ _ dt _
  have hcm := isCMExt_host D
  have hJ := GlobalTheory.Doubling.isHermND_gram V
  have hcomm : IsMulCommutative (cent (rat V γ)) := isMulCommutative_cent_ratEmb hγ
  haveI : dt.IsMulRightInvariant := isMulRightInvariant_cent hcomm dt
  have hT : IsClosed (cent (rat V γ) : Set (GA D V)) := isClosed_cent _
  have hten := continuous_of_mem_ccAd (tensor_mem_ccAd hfa.mem hff)
  have hφi : LeftInv (cent (rat V γ)) fun x => b x * conjFn (rat V γ) (tensor D.sp.cm.sig V.gram fa ff) x :=
    fun t ht x => by dsimp only; rw [hbl t ht x, leftInv_conjFn le_rfl _ t ht x]
  have hint : Integrable (descend (cent (rat V γ)) fun x => b x * conjFn (rat V γ) (tensor D.sp.cm.sig V.gram fa ff) x)
      (quotMeas (cent (rat V γ)) dt μ) := by
    obtain ⟨C, hC, h0⟩ := isProperOrbit_ratEmb hcm hJ hγ _ hten.2
    refine integrable_descend hT hφi (hb.mul (hten.1.comp (by fun_prop))) hC fun x hx => h0 x ?_
    exact subset_tsupport _ (right_ne_zero_of_mul hx)

  have horb : ∀ (ds : Measure (cent (projArch D.sp.cm.sig V.gram w (rat V γ)))) [ds.IsHaarMeasure]
      [ds.IsMulRightInvariant], HasOrbInt (μa w) (projArch D.sp.cm.sig V.gram w (rat V γ)) ds (fa w) 0 := by
    obtain ⟨ρ, rfl⟩ := (placeOf_bijective D).2 w
    intro ds _ _
    haveI := (M.ds ρ).1
    have hs : IsRegSS (matAt V ρ (projArch D.sp.cm.sig V.gram (placeOf D ρ) (rat V γ))) :=
      (isRegSS_archMat_iff hcm (embOverOf D ρ)).2 (isRegSS_projArch_ratEmb hγ _)
    have h := (hfa ρ).orb_noncompact _ hs hnc
    exact h ds
  haveI := hμa w
  obtain ⟨ds, hds1, hds2⟩ : ∃ ds : Measure (cent (projArch D.sp.cm.sig V.gram w (rat V γ))),
      ds.IsHaarMeasure ∧ ds.IsMulRightInvariant := by
    haveI : LocallyCompactSpace (cent (projArch D.sp.cm.sig V.gram w (rat V γ))) :=
      (isClosed_cent _).locallyCompactSpace
    exact ⟨Measure.haar, inferInstance, isMulRightInvariant_cent
      (isMulCommutative_cent_projArch_ratEmb (σ := D.sp.cm.sig) (J := V.gram) hγ w) _⟩
  refine ⟨hint, quotInt_cent_eq_zero_of_arch (σ := D.sp.cm.sig) (J := V.gram) w (rat V γ) hcomm μ dt (μa w) ds _ hφi
    hint fun z => ?_⟩
  obtain ⟨K, hK⟩ := exists_tensor_conj_archKerEquiv (σ := D.sp.cm.sig) (J := V.gram) fa ff w (rat V γ) z
  have e1 : (fun a => (fun x => b x * conjFn (rat V γ) (tensor D.sp.cm.sig V.gram fa ff) x)
      (archKerEquiv D.sp.cm.sig V.gram w (a, z))) =
      fun a => (b z * K) * conjFn (projArch D.sp.cm.sig V.gram w (rat V γ)) (fa w) a := funext fun a => by
    simp only [conjFn]
    rw [hK a, archKerEquiv_apply, hbw]
    ring
  rw [e1]
  have e2 := (horb ds).2
  calc quotInt _ ds (μa w) (fun a => (b z * K) * conjFn (projArch D.sp.cm.sig V.gram w (rat V γ)) (fa w) a)
      = (b z * K) * quotInt _ ds (μa w) (conjFn (projArch D.sp.cm.sig V.gram w (rat V γ)) (fa w)) :=
        integral_const_mul _ _
    _ = 0 := by rw [show quotInt _ _ _ _ = _ from e2, mul_zero]
end GlobalTheory.ArchVanish
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w)) (fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ) (ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ), (∀ w, (μa w).IsHaarMeasure) → IsTestArchG M μa fa → IsFinFamily D.sp.cm.sig V.gram (frameLat V) ff → ∀ γ : GF V, IsRegSS γ.1.1 → ∀ w, ¬ IsCompact (cent (projArch D.sp.cm.sig V.gram w (rat V γ)) : Set (GArch D.sp.cm.sig V.gram w)) → ∀ b : GA D V → ℂ, Continuous b → LeftInv (cent (rat V γ)) b → (∀ g x, b (embArch D.sp.cm.sig V.gram w g * x) = b x) → ∀ (μ : Measure (GA D V)) [μ.IsHaarMeasure] (dt : Measure (cent (rat V γ))) [dt.IsHaarMeasure], HasQuotInt (cent (rat V γ)) dt μ (fun x => b x * conjFn (rat V γ) (tensor D.sp.cm.sig V.gram fa ff) x) 0 := by
  first | exact @GlobalTheory.ArchVanish.hasQuotInt_weighted_eq_zero | exact GlobalTheory.ArchVanish.hasQuotInt_weighted_eq_zero | (intros; apply GlobalTheory.ArchVanish.hasQuotInt_weighted_eq_zero <;> assumption)
