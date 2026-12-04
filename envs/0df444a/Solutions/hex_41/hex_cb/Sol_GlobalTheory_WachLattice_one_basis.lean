-- Prove2me | solution 1 for GlobalTheory.WachLattice.one_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:43:06.020239+00:00
-- url     : https://prove2.me/submissions/1c3b5ec3-512b-4932-b674-08f3cc743b0e

import Mathlib
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_91.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInterStatement
import Definitions.hex_7e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittTiltLatticeTensorCancelStatement
import Definitions.hex_c3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittTwistInvariantBasisChangeStatement
import Definitions.hex_f3.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachPrismOverIntegersStatement
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_2e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensorStatement
import Definitions.hex_26.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicCoordinatesOfBasisModPStatement
import Definitions.hex_4c.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBaseChangeLatticeOfBasisAfterExtensionStatement
import Definitions.hex_33.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitMatrixOfPowSmulSpanInvertStatement
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProjectiveOfFreeLatticeOverFiniteFreeRingStatement
import Definitions.hex_5e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitOfOneTmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Prism
open GlobalTheory GlobalTheory.WachLattice
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s} {R : WSer Γ}
    {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    {I : WIo R RA RW inclR φR gR πA}
namespace GlobalTheory.WachLattice
theorem _root_.solution {Z : Type} [CommRing Z] [Algebra Z O] (Γ : WGam PD LL O v n s)
    (hO : Function.Injective (algebraMap O LL)) {d : ℕ} (o : Module.Basis (Fin d) Z O) :
    letI : Module Z ↥Γ.one.L.T := Module.compHom ↥Γ.one.L.T (algebraMap Z O)
    ∃ (e₀ : ↥Γ.one.L.T) (b : Module.Basis (Fin d) Z ↥Γ.one.L.T),
      Submodule.span O {e₀} = ⊤ ∧ ∀ i, b i = o i • e₀ := by
  let _ : Module Z ↥Γ.one.L.T := Module.compHom ↥Γ.one.L.T (algebraMap Z O)
  obtain ⟨e, he, h⟩ := Γ.one_line
  let e₀ : ↥Γ.one.L.T := ⟨e, by rw [h]; exact Submodule.mem_span_singleton_self e⟩
  have hs : ∀ t : ↥Γ.one.L.T, ∃ x : O, x • e₀ = t := fun t => by
    have ht : (t : Γ.one.V) ∈ Submodule.span O {e} := h ▸ t.2
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1 ht
    exact ⟨x, Subtype.ext hx⟩
  let f : O →ₗ[Z] ↥Γ.one.L.T :=
    { toFun := fun x => x • e₀
      map_add' := fun x y => add_smul x y e₀
      map_smul' := fun z x => by rw [Algebra.smul_def, mul_smul]; rfl }
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun x hx => ?_, hs⟩
    have h1 : x • e = 0 := congrArg Subtype.val hx
    rw [← algebraMap_smul LL x e] at h1
    exact hO (((smul_eq_zero.1 h1).resolve_right he).trans (map_zero _).symm)
  exact ⟨e₀, o.map (LinearEquiv.ofBijective f hf),
    eq_top_iff.2 fun t _ => Submodule.mem_span_singleton.2 (hs t), fun i => rfl⟩
end GlobalTheory.WachLattice
