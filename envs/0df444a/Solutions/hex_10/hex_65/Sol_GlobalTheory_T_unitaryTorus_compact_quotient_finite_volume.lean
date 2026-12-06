-- Prove2me | solution 1 for GlobalTheory.T.unitaryTorus_compact_quotient_finite_volume
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:28:37.496097+00:00
-- url     : https://prove2.me/submissions/e338da1e-1673-4b92-90f7-1a9ca6edbc85

import Mathlib
import Definitions.hex_6d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusCompactQuotientFiniteVolume
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_16.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusCompactQuotientFiniteVolumeStatement
import Theorems.hex_da.hex_52.Thm_GlobalTheory_FundDomDiscrete_exists_measurable_section
import Theorems.hex_6b.hex_d1.Thm_GlobalTheory_RegSS_fieldUnitBounded_of_packing
import Theorems.hex_40.hex_5b.Thm_GlobalTheory_RegSS_normOfUnitBounded_of_tensorLattice
import Theorems.hex_b3.hex_49.Thm_GlobalTheory_RegSS_normOnePacking
import Theorems.hex_28.hex_08.Thm_GlobalTheory_RegSSLattice_tensorLattice
import Theorems.hex_b5.hex_88.Thm_GlobalTheory_TorCompact_continuous_swapE
import Theorems.hex_4e.hex_43.Thm_GlobalTheory_TorCompact_sigma_invol
import Theorems.hex_35.hex_84.Thm_GlobalTheory_TorCompact_swapE_inclE
import Theorems.hex_92.hex_51.Thm_GlobalTheory_TorCompact_swapE_sigR
import Theorems.hex_6c.hex_1b.Thm_GlobalTheory_TorCompact_torUnit_injective
import Theorems.hex_75.hex_27.Thm_GlobalTheory_TorCompact_torUnit_ratOf
import Theorems.hex_c0.hex_83.Thm_GlobalTheory_TorCompact_torUnit_torOf
import Theorems.hex_2c.hex_a2.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_PlusPolynomialRoots_star__algebraMap_672790dfa340
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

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
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
section Poly
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (r : ℕ)
variable {σ r} (P : PPol σ r)
variable (k : Type) [CommRing k] [Algebra F k]
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {P k J}
end Poly
end GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
section Poly
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (r : ℕ)
variable {σ r} (P : PPol σ r)
end Poly
end GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TorCompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
theorem star'_star' (h : IsCMExt F E σ) (P : PPol σ r) (x : Fld P) : star' P (star' P x) = x := by
  have hE : ∀ e : E, star' P (star' P (algebraMap E (Fld P) e)) = algebraMap E (Fld P) e := by
    intro e
    rw [star'_algebraMap, star'_algebraMap, sigma_invol h]
  have hα : star' P (star' P (alpha P)) = alpha P := by
    rw [star'_alpha, map_inv₀, star'_alpha, inv_inv]
  obtain ⟨p, rfl⟩ : ∃ p, AdjoinRoot.mk P.1 p = x := AdjoinRoot.mk_surjective x
  let g : Fld P →+* Fld P := ((star' P).comp (star' P)).toRingHom
  have hg : g.comp (algebraMap E (Fld P)) = algebraMap E (Fld P) := RingHom.ext hE
  have hgα : g (alpha P) = alpha P := hα
  have key : AdjoinRoot.mk P.1 p = Polynomial.eval₂ (algebraMap E (Fld P)) (alpha P) p := by
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def]
    rfl
  change g (AdjoinRoot.mk P.1 p) = AdjoinRoot.mk P.1 p
  rw [key, Polynomial.hom_eval₂, hg, hgα]
end GlobalTheory.TorCompact
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TorCompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
theorem normBounded (h : IsCMExt F E σ) (P : PPol σ r) : GlobalTheory.RegSS.NormBounded F (Fld P) (star' P) :=
  GlobalTheory.RegSS.normOfUnitBounded_of_tensorLattice GlobalTheory.RegSSLattice.tensorLattice F (Fld P) (star' P)
    (GlobalTheory.RegSS.fieldUnitBounded_of_packing GlobalTheory.RegSS.normOnePacking GlobalTheory.RegSSLattice.tensorLattice
      F (Fld P) (star' P) (Field.toIsField _) (star'_star' h P))
end GlobalTheory.TorCompact
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TorCompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
end GlobalTheory.TorCompact
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TorCompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
theorem ratOf_mem (P : PPol σ r) (β : Fld P) (hβ : β * star' P β = 1) :
    ratOf P β hβ ∈ ratPts (star' P) (one₁ P) := by
  have hu : Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mkOfMulEqOne β (star' P β) hβ) ∈
      Formalism.UG.UJ (star' P : Fld P →+* Fld P) (one₁ P) :=
    scalar_mem_UJ _ _ (by simpa [mul_comm] using hβ)
  change Subtype.val (ratOf P β hβ) ∈ Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.HFin (AF F) (star' P) (one₁ P)
  rw [Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.HFin, Subgroup.mem_map]
  refine ⟨_, hu, ?_⟩
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  simp [ratOf, torOf, Formalism.UG.bc, Matrix.GeneralLinearGroup.scalar, Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.inclR]
end GlobalTheory.TorCompact
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TorCompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
end GlobalTheory.TorCompact
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TorCompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
theorem exists_compact (h : IsCMExt F E σ) (P : PPol σ r) :
    ∃ C : Set (Tor P (AF F)), IsCompact C ∧ ∀ t : Tor P (AF F), ∃ γ ∈ ratPts (star' P) (one₁ P), γ * t ∈ C := by
  obtain ⟨D, hD, hDu⟩ := normBounded h P
  letI tL : TopologicalSpace (Fld P ⊗[F] AF F) := Formalism.BasicNotions.tensTopL (F := F) (E := Fld P) (AF F)
  obtain ⟨hTR, -, hT2, -, -, -, -⟩ := GlobalTheory.RegSSLattice.tensorLattice F (Fld P)
  haveI := hTR
  haveI := hT2
  letI : Algebra (AF F) (Fld P ⊗[F] AF F) := Algebra.TensorProduct.rightAlgebra
  haveI : IsModuleTopology (AF F) (Fld P ⊗[F] AF F) := ⟨rfl⟩
  haveI : ContinuousAdd (Fld P ⊗[F] AF F) := ModuleTopology.continuousAdd (AF F) (Fld P ⊗[F] AF F)
  haveI : ContinuousSMul (AF F) (Fld P ⊗[F] AF F) := ModuleTopology.continuousSMul (AF F) (Fld P ⊗[F] AF F)
  have hsig : Continuous (Formalism.UG.sigR (star' P) (AF F)) := by
    let f : (Fld P ⊗[F] AF F) →ₗ[AF F] (Fld P ⊗[F] AF F) :=
      { toFun := Formalism.UG.sigR (star' P) (AF F)
        map_add' := map_add _
        map_smul' := fun c u => by
          rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
          congr 1
          show Formalism.UG.sigR (star' P) (AF F) ((1 : Fld P) ⊗ₜ[F] c) = (1 : Fld P) ⊗ₜ[F] c
          simp [Formalism.UG.sigR] }
    exact IsModuleTopology.continuous_of_linearMap f
  have hsw := continuous_swapE P
  let N : Set (Fld P ⊗[F] AF F) := {u | u * Formalism.UG.sigR (star' P) (AF F) u = 1}
  have hN : IsClosed N := isClosed_eq (continuous_id.mul hsig) continuous_const
  have hK : IsCompact (D ∩ N) := hD.inter_right hN
  have hmul : ∀ x : N, swapE P x.1 * swapE P (Formalism.UG.sigR (star' P) (AF F) x.1) = 1 := fun x => by
    rw [← map_mul, x.2, map_one]
  have hmul' : ∀ x : N, swapE P (Formalism.UG.sigR (star' P) (AF F) x.1) * swapE P x.1 = 1 := fun x => by
    rw [mul_comm, hmul]
  let uN : N → (AF F ⊗[F] Fld P)ˣ := fun x =>
    ⟨swapE P x.1, swapE P (Formalism.UG.sigR (star' P) (AF F) x.1), hmul x, hmul' x⟩
  have hwN : ∀ x : N, Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) (star' P) (uN x) * uN x = 1 := fun x => by
    show Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) (star' P) (swapE P x.1) * swapE P x.1 = 1
    rw [← swapE_sigR]
    exact hmul' x
  let Ψ : N → Tor P (AF F) := fun x => torOf P (uN x) (hwN x)
  have hΨ : Continuous Ψ := by
    have hsc : Continuous fun x : N => Matrix.GeneralLinearGroup.scalar (Fin 1) (uN x) := by
      refine Units.continuous_iff.2 ⟨?_, ?_⟩
      · have he : (Units.val ∘ fun x : N => Matrix.GeneralLinearGroup.scalar (Fin 1) (uN x)) =
            fun x => Matrix.diagonal fun _ => swapE P x.1 := by
          funext x
          ext i j
          fin_cases i
          fin_cases j
          simp [uN, Matrix.GeneralLinearGroup.scalar]
        rw [he]
        exact (continuous_pi fun _ => hsw.comp continuous_subtype_val).matrix_diagonal
      · have he : (fun x : N => (((Matrix.GeneralLinearGroup.scalar (Fin 1) (uN x))⁻¹ : GL (Fin 1) _) :
              Matrix (Fin 1) (Fin 1) _)) =
            fun x => Matrix.diagonal fun _ => swapE P (Formalism.UG.sigR (star' P) (AF F) x.1) := by
          funext x
          ext i j
          fin_cases i
          fin_cases j
          simp [uN, Matrix.GeneralLinearGroup.scalar]
        rw [he]
        exact (continuous_pi fun _ => hsw.comp (hsig.comp continuous_subtype_val)).matrix_diagonal
    exact hsc.subtype_mk _
  let Ks : Set N := Subtype.val ⁻¹' (D ∩ N)
  have hKs : IsCompact Ks := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_comm, Set.inter_assoc, Set.inter_self]
    exact hK
  refine ⟨Ψ '' Ks, hKs.image hΨ, fun t => ?_⟩
  have hwn := torUnit_norm t
  let u := (swapE P).symm (torUnit t).1
  have hsu : swapE P u = (torUnit t).1 := (swapE P).apply_symm_apply _
  have hu : u * Formalism.UG.sigR (star' P) (AF F) u = 1 := by
    apply (swapE P).injective
    rw [map_mul, swapE_sigR, hsu, map_one]
    exact hwn
  obtain ⟨β, hβ, hβD⟩ := hDu u hu
  have hiβ : Formalism.UG.sigR (star' P) (AF F) (Formalism.UG.inclE (F := F) (AF F) β) =
      Formalism.UG.inclE (F := F) (AF F) (star' P β) := by
    apply (swapE P).injective
    rw [swapE_sigR, swapE_inclE, swapE_inclE, sigR_inclR]
  have hmem : u * Formalism.UG.inclE (F := F) (AF F) β ∈ N := by
    show _ * _ = _
    rw [map_mul, hiβ, mul_mul_mul_comm, hu, one_mul, ← map_mul, hβ, map_one]
  refine ⟨ratOf P β hβ, ratOf_mem P β hβ, ⟨u * Formalism.UG.inclE (F := F) (AF F) β, hmem⟩, ⟨hβD, hmem⟩, ?_⟩
  apply torUnit_injective P
  rw [show Ψ ⟨u * Formalism.UG.inclE (F := F) (AF F) β, hmem⟩ = torOf P (uN ⟨_, hmem⟩) (hwN ⟨_, hmem⟩) from rfl,
    torUnit_torOf, map_mul]
  apply Units.ext
  rw [Units.val_mul]
  show swapE P (u * Formalism.UG.inclE (F := F) (AF F) β) = _
  rw [map_mul, swapE_inclE, hsu, torUnit_ratOf, mul_comm]
end GlobalTheory.TorCompact
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TorCompact
theorem torus_compact_finiteVol : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r : ℕ) (P : PPol σ r), (∃ C : Set (Tor P (AF F)), IsCompact C ∧ ∀ t : Tor P (AF F), ∃ γ ∈ ratPts (star' P) (one₁ P), γ * t ∈ C) ∧ ∀ dt : Measure (Tor P (AF F)), dt.IsHaarMeasure → torVol P dt ≠ ⊤ := by
  intro F E _ _ _ _ _ σ h r P
  refine ⟨exists_compact h P, fun dt hdt => ?_⟩
  obtain ⟨C, hC, hCt⟩ := exists_compact h P
  have hs := GlobalTheory.AutomorphicL2Unitary.isFundamentalDomain_stdDom (ratPts (star' P) (one₁ P)) dt
  haveI : Countable (ratPts (star' P) (one₁ P)) :=
    TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  rw [torVol, GlobalTheory.AutomorphicL2Unitary.quotMeasure_univ hs]
  refine ne_top_of_le_ne_top (hC.measure_lt_top (μ := dt)).ne ?_
  calc dt (GlobalTheory.AutomorphicL2Unitary.stdDom (ratPts (star' P) (one₁ P)))
      ≤ dt (⋃ g : ratPts (star' P) (one₁ P),
          (fun y => g • y) '' C ∩ GlobalTheory.AutomorphicL2Unitary.stdDom (ratPts (star' P) (one₁ P))) := by
        apply measure_mono
        intro x hx
        obtain ⟨γ, hγ, hγx⟩ := hCt x
        refine Set.mem_iUnion.2 ⟨⟨γ, hγ⟩⁻¹, ⟨γ * x, hγx, ?_⟩, hx⟩
        all_goals simp [Subgroup.smul_def]
    _ ≤ ∑' g : ratPts (star' P) (one₁ P),
          dt ((fun y => g • y) '' C ∩ GlobalTheory.AutomorphicL2Unitary.stdDom (ratPts (star' P) (one₁ P))) :=
        measure_iUnion_le _
    _ = dt C := (hs.measure_eq_tsum C).symm
end GlobalTheory.TorCompact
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
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r : ℕ) (P : PPol σ r), (∃ C : Set (Tor P (AF F)), IsCompact C ∧ ∀ t : Tor P (AF F), ∃ γ ∈ ratPts (star' P) (one₁ P), γ * t ∈ C) ∧ ∀ dt : Measure (Tor P (AF F)), dt.IsHaarMeasure → torVol P dt ≠ ⊤ := by
  first | exact @GlobalTheory.TorCompact.torus_compact_finiteVol | exact GlobalTheory.TorCompact.torus_compact_finiteVol | (intros; apply GlobalTheory.TorCompact.torus_compact_finiteVol <;> assumption)
