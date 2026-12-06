-- Prove2me | solution 1 for GlobalTheory.TrEllMeas.exists_isCentProd_torus
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:51:53.289632+00:00
-- url     : https://prove2.me/submissions/82d39b9c-612c-4643-95b9-710c2b610fa4

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_db.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyUnitaryTorusOrbitalClassTrivialLocalStatement
import Definitions.hex_af.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChange
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements
import Definitions.hex_0f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTorusClassOfIrreducibleCharpolyUnitaryStatement
import Definitions.hex_00.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusEquivCentralizerWithMeasureStatement
import Definitions.hex_f6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCentralizerMeasuresFromUnitaryTorus
import Theorems.hex_e9.hex_c3.Thm_GlobalTheory_AdelicU_eventually_proj_mem_stabLoc
import Theorems.hex_26.hex_36.Thm_GlobalTheory_AdelicU_range_ratEmb
import Theorems.hex_7f.hex_db.Thm_GlobalTheory_AdelicU_ratEmb_injective
import Theorems.hex_da.hex_52.Thm_GlobalTheory_FundDomDiscrete_exists_measurable_section
import Theorems.hex_85.hex_e6.Thm_GlobalTheory_Orb_restrGroup_cent
import Theorems.hex_49.hex_81.Thm_GlobalTheory_T_eventually_unitaryTorus_orbitalClass_trivial_local
import Theorems.hex_ab.hex_89.Thm_GlobalTheory_T_exists_torusClass_of_irreducible_charpoly_unitary
import Theorems.hex_10.hex_c5.Thm_GlobalTheory_TrEll_BaseChg_exists_isom_baseChange
import Theorems.hex_cd.hex_0d.Thm_GlobalTheory_TrEllMeas_diagH_surjective
import Theorems.hex_ef.hex_e0.Thm_GlobalTheory_TrEllMeas_exists_equiv
import Theorems.hex_e8.hex_8d.Thm_GlobalTheory_TrEllMeas_isFundamentalDomain_map
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_TrEllMeas_isHaarProd_map_all
import Theorems.hex_cd.hex_7d.Thm_GlobalTheory_TrEllMeas_mapH_diagH
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
end Measure
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
end Measure
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
end Measure
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
variable {Γ} {μ : Measure G} {𝓕 : Set G}
omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [DiscreteTopology Γ]
end Measure
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Quotient
variable {G : Type*} [Group G] (Γ : Subgroup G)
variable {Γ}
end Quotient
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Quotient
variable {G : Type*} [Group G] (Γ : Subgroup G)
variable {Γ}
end Quotient
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
variable {Γ} {μ : Measure G} {𝓕 : Set G}
variable [μ.IsMulLeftInvariant]
end Measure
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
variable {Γ} {μ : Measure G} {𝓕 : Set G}
variable [μ.IsMulLeftInvariant]
end Measure
end GlobalTheory.AutomorphicL2Unitary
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEllMeas
open GlobalTheory.RestrMeas
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
variable [NumberField F] [NumberField E] {σ}
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r : ℕ) (P : PPol σ r) (J : Matrix (Fin r) (Fin r) E), IsHermND σ J → ∀ (L : Submodule (𝓞 E) (Fin r → E)) [Submodule.IsLattice E L], ∀ γ : GRat σ J, γ.1.1.charpoly = P.1 → ∀ dta dtf dt, IsTorusMeas P dta dtf dt → ∃ ea ef e, IsCentProd L (ratEmb σ J γ) ea ef e ∧ (∃ 𝓣, IsFundamentalDomain ((ratPts σ J).subgroupOf (cent (ratEmb σ J γ))) 𝓣 e ∧ e 𝓣 = torVol P dt) ∧ (∀ (v : HeightOneSpectrum (𝓞 F)) (x : plusUnits P (Fv F v)) (φ : ((Fv F v) ⊗[F] Fld P) ≃ₗ[(Fv F v) ⊗[F] E] (Fin r → (Fv F v) ⊗[F] E)) (h : IsIsom P (Fv F v) J x.1.1 φ), gam h = proj σ J v (ratEmb σ J γ) → ∀ μ f c, HasOrbInt μ (gam h) (centMeas h (dtf v)) f c ↔ HasOrbInt μ (proj σ J v (ratEmb σ J γ)) (ef v) f c) ∧ ∀ (w : InfinitePlace F) (x : plusUnits P w.Completion) (φ : (w.Completion ⊗[F] Fld P) ≃ₗ[w.Completion ⊗[F] E] (Fin r → w.Completion ⊗[F] E)) (h : IsIsom P w.Completion J x.1.1 φ), gam h = projArch σ J w (ratEmb σ J γ) → ∀ μ f c, HasOrbInt μ (gam h) (centMeas h (dta w)) f c ↔ HasOrbInt μ (projArch σ J w (ratEmb σ J γ)) (ea w) f c := by
  intro F E _ _ _ _ _ σ hσ r P J hJ L _ γ hP dta dtf dt hdt
  obtain ⟨P', hP', _, x₀, φ₀, h₀, -, hγ₀⟩ := (GlobalTheory.T.exists_torusClass_of_irreducible_charpoly_unitary F E σ hσ r J hJ).2 γ (hP ▸ P.2.2.1)
  obtain rfl : P = P' := Subtype.ext (hP.symm.trans hP')
  obtain ⟨xA, φA, hA, -, hγA, htA⟩ := GlobalTheory.TrEll.BaseChg.exists_isom_baseChange F E σ hσ r r P J hJ F (AF F) (Algebra.ofId F (AF F)) x₀ φ₀ h₀
  rw [hγ₀, mapH_diagH] at hγA
  replace hγA : gam hA = ratEmb σ J γ := hγA
  choose xf φf hf _ hγf htf using fun v : HeightOneSpectrum (𝓞 F) =>
    GlobalTheory.TrEll.BaseChg.exists_isom_baseChange F E σ hσ r r P J hJ (AF F) (Fv F v) (evFin F v) xA φA hA
  choose xa φa ha _ hγa hta using fun w : InfinitePlace F =>
    GlobalTheory.TrEll.BaseChg.exists_isom_baseChange F E σ hσ r r P J hJ (AF F) w.Completion (evInf F w) xA φA hA
  rw [hγA] at hγf hγa
  replace hγf : ∀ v, gam (hf v) = proj σ J v (ratEmb σ J γ) := hγf
  replace hγa : ∀ w, gam (ha w) = projArch σ J w (ratEmb σ J γ) := hγa
  haveI : T2Space (AF F) := by
    haveI : T2Space (InfiniteAdeleRing F) := inferInstanceAs (T2Space (∀ w : InfinitePlace F, w.Completion))
    haveI : T2Space (FiniteAdeleRing (𝓞 F) F) := inferInstanceAs (T2Space (RestrictedProduct
      (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
      (fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) cofinite))
    exact inferInstanceAs (T2Space (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F))
  obtain ⟨e, he, -⟩ := exists_equiv hσ hJ hA hγA
  choose ef hef hof using fun v => exists_equiv hσ hJ (hf v) (hγf v)
  choose ea hea hoa using fun w => exists_equiv hσ hJ (ha w) (hγa w)
  refine ⟨fun w => (dta w).map (ea w), fun v => (dtf v).map (ef v), dt.map e, ?_, ?_,
    fun v x φ h hγ => hof v _ x φ h hγ, fun w x φ h hγ => hoa w _ x φ h hγ⟩
  · refine isHaarProd_map_all hdt e ea ef (fun w t => Subtype.ext ?_) (fun v t => Subtype.ext ?_)
      (restrGroup_cent L _).isOpen_K ?_
    · rw [hea]
      exact (congrArg (projArch σ J w) (he t)).trans (hta w t).symm
    · rw [hef]
      exact (congrArg (proj σ J v) (he t)).trans (htf v t).symm
    · filter_upwards [GlobalTheory.T.eventually_unitaryTorus_orbitalClass_trivial_local F E σ hσ r P J hJ L, eventually_proj_mem_stabLoc σ J L (ratEmb σ J γ)]
        with v h1 h2 t
      rw [Subgroup.mem_subgroupOf, hef]
      exact h1.2.2.1 _ _ (hf v) (hγf v ▸ h2) t
  · have := hdt.2.2.1
    have hΓ : ∀ t, e t ∈ (ratPts σ J).subgroupOf (cent (ratEmb σ J γ)) ↔ t ∈ ratPts (star' P) (one₁ P) := by
      intro t
      rw [Subgroup.mem_subgroupOf, ← range_ratEmb, ← range_ratEmb]
      constructor
      · rintro ⟨δ, hδ⟩
        have h1 : δ * γ = γ * δ := ratEmb_injective σ J (by
          rw [map_mul, map_mul, hδ]; exact mem_cent.1 (e t).2)
        letI : TopologicalSpace F := ⊥
        haveI : DiscreteTopology F := ⟨rfl⟩
        obtain ⟨e₀, he₀, -⟩ := exists_equiv hσ hJ h₀ hγ₀
        obtain ⟨s, hs⟩ := e₀.surjective ⟨diagH σ J F δ, mem_cent.2 (by rw [← map_mul, ← map_mul, h1])⟩
        obtain ⟨s, rfl⟩ := diagH_surjective (star' P) (one₁ P) s
        refine ⟨s, e.injective (Subtype.ext ?_)⟩
        have h2 := htA (diagH _ _ F s)
        rw [← he₀, hs, mapH_diagH, mapH_diagH] at h2
        rw [he, ← hδ]
        exact h2
      · rintro ⟨s, rfl⟩
        obtain ⟨δ, hδ⟩ := diagH_surjective σ J (torEmb h₀ (diagH _ _ F s))
        have h2 := htA (diagH _ _ F s)
        rw [← hδ, mapH_diagH, mapH_diagH] at h2
        exact ⟨δ, ((he _).trans h2).symm⟩
    have hD := isFundamentalDomain_stdDom (ratPts (star' P) (one₁ P)) dt
    obtain ⟨h1, h2⟩ := isFundamentalDomain_map e hΓ hD
    exact ⟨_, h1, h2.trans (quotMeasure_univ hD).symm⟩
