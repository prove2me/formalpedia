-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.VBGlue.finite_H_of_cochain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:57:14.974031+00:00
-- url     : https://prove2.me/submissions/5edd3c65-4046-4750-b71f-108291421e54

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSheafSecPresheaf
import Definitions.hex_42.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverCohomologyFinite
import Theorems.hex_ac.hex_81.Thm_GlobalTheory_CompanionTheory_VBGlue_symm_mem_B
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.VBGlue
open GroundTheory.Arith.SchemeCoh
universe w
variable {O : Type} [CommRing O] {Y : TopCat.{0}} {ι : Type} {P : (Opens Y)ᵒᵖ ⥤ AddCommGrpCat.{0}}
  {U : ι → Opens Y}
namespace GlobalTheory.CompanionTheory.VBGlue
theorem _root_.solution (K : Cx.{w} O) (T : ∀ n, K.X n ≃+ Cochain P U n)
    (hd : ∀ n x, T (n + 1) (K.d n x) = d P U n (T n x)) (p : ℕ) (φ : O → (P ⟶ P))
    [Module O (cechH P U p)] (hsm : ∀ c y, c • y = cechHMap U (φ c) p y)
    (hT : ∀ c x, T p (c • x) = push U (φ c) p (T p x)) [Module.Finite O (cechH P U p)] :
    Module.Finite O (K.H p) := by
  have hz : ∀ σ : cocycles P U p, K.d p ((T p).symm σ.1) = 0 := fun σ => by
    apply (T (p + 1)).injective
    rw [hd, AddEquiv.apply_symm_apply, map_zero]
    exact σ.2
  let g₀ : cocycles P U p →+ K.Z p :=
    { toFun := fun σ => ⟨(T p).symm σ.1, hz σ⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun σ τ => Subtype.ext (map_add _ _ _) }
  let f : cocycles P U p →+ K.H p := (Submodule.mkQ _).toAddMonoidHom.comp g₀
  have hf : (coboundaries P U p).addSubgroupOf (cocycles P U p) ≤ f.ker := by
    intro σ hσ
    rw [AddSubgroup.mem_addSubgroupOf] at hσ
    rw [AddMonoidHom.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero _).2 (symm_mem_B K T hd p _ hσ)
  let Ψ : cechH P U p →+ K.H p := QuotientAddGroup.lift _ f hf
  have hΨ : ∀ σ (hσ : d P U p σ = 0), Ψ (cls σ hσ) =
      K.cls ((T p).symm σ) (hz ⟨σ, (mem_cocycles σ).2 hσ⟩) := fun σ hσ => rfl
  let L : cechH P U p →ₗ[O] K.H p :=
    { toFun := Ψ
      map_add' := map_add Ψ
      map_smul' := fun c y => by
        obtain ⟨σ, hσ, rfl⟩ := exists_cls y
        have h1 : (T p).symm (push U (φ c) p σ) = c • (T p).symm σ := by
          apply (T p).injective
          rw [AddEquiv.apply_symm_apply, hT, AddEquiv.apply_symm_apply]
        rw [hsm, cechHMap_cls, hΨ, hΨ, RingHom.id_apply]
        change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        exact congrArg _ (Subtype.ext h1) }
  refine Module.Finite.of_surjective L fun y => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hσ : d P U p (T p x) = 0 := by
    rw [← hd]
    exact (congrArg (T (p + 1)) hx).trans (map_zero _)
  refine ⟨cls (T p x) hσ, ?_⟩
  exact (hΨ _ hσ).trans (congrArg _ (Subtype.ext ((T p).symm_apply_apply x)))
end GlobalTheory.CompanionTheory.VBGlue
