-- Prove2me | solution 1 for GlobalTheory.AmpleDedekind.relAmple_of_generic_of_isogenous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:15.503579+00:00
-- url     : https://prove2.me/submissions/4d1dc611-64e1-4a90-b6f1-131c80e5c739

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_55.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecNeZeroOfLbIso
import Definitions.hex_4f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RelAmpleOfGenericIsogenousDedekind
import Theorems.hex_fb.hex_a2.Thm_GlobalTheory_AmpleDedekind_range_spMap_fractionRing
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_39.hex_46.Thm_GlobalTheory_AmpleSpecialisation_relAmple_of_genericFibre
import Theorems.hex_2c.hex_81.Thm_GlobalTheory_FibreAmple_lbIso_pull_pull
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_FiniteAmple_lbIso_pull_pull
import Theorems.hex_15.hex_04.Thm_GlobalTheory_IsAmpleLB_pull_of_isFinite
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_23.hex_bc.Thm_GlobalTheory_isAmpleLB_congr
import Theorems.hex_77.hex_45.Thm_GlobalTheory_relAmple_finite_pow_iso
import Theorems.hex_d5.hex_70.Thm_GlobalTheory_relAmple_iff_isAmpleLB_of_isAffine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.AmpleDedekind
namespace GlobalTheory.AmpleDedekind
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (R K : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (P : Out.PolAV (Sp R)) (B : Over (Sp R)) [GrpObj B] (Ψ : P.A ⟶ B) (M : LB B.left) (B₀ : Over (Sp K)) [GrpObj B₀] (φ : B₀.left ⟶ B.left) (M₀ : LB B₀.left), IsAbelianScheme B → M.IsLB → M₀.IsLB → IsFinite Ψ.left → Flat Ψ.left → Surjective Ψ.left → IsGrpPullback B₀ B (spMap (algebraMap R K)) φ → LBIso M₀ (M.pull φ) → Out.RelAmple B₀ M₀ → Out.RelAmple B M := by
  intro h₁ h₂ R K _ _ _ _ _ P B _ Ψ M B₀ _ φ M₀ hB hM hM₀ hfin hfl hsurj hpb hiso hamp
  have := hB.proper
  have := P.isAb.proper
  have hsq := hpb.1
  have : IsProper B₀.hom := MorphismProperty.of_isPullback (P := @IsProper) hsq inferInstance
  have : IsLocallyNoetherian (Sp R) := inferInstance
  have a₀ : IsAmpleLB (M.pull φ) :=
    (isAmpleLB_congr hM₀ (LB.isLB_pull hM φ) hiso).1 ((relAmple_iff_isAmpleLB_of_isAffine B₀ hM₀).1 hamp)
  let x := spMap (algebraMap R K)
  let g : pullback P.A.hom x ⟶ B₀.left :=
    hsq.lift (pullback.fst P.A.hom x ≫ Ψ.left) (pullback.snd P.A.hom x)
      (by rw [Category.assoc, Over.w Ψ]; exact pullback.condition)
  have e₁ : g ≫ φ = pullback.fst P.A.hom x ≫ Ψ.left := hsq.lift_fst _ _ _
  have e₂ : g ≫ B₀.hom = pullback.snd P.A.hom x := hsq.lift_snd _ _ _
  have sq : IsPullback (pullback.fst P.A.hom x) g Ψ.left φ := by
    refine IsPullback.of_bot ?_ e₁.symm hsq
    rw [e₂, Over.w Ψ]
    exact IsPullback.of_hasPullback _ _
  have : IsFinite g := MorphismProperty.of_isPullback (P := @IsFinite) sq hfin
  have hΨ := LB.isLB_pull hM Ψ.left
  have a₁ : IsAmpleLB ((M.pull Ψ.left).pull (pullback.fst P.A.hom x)) :=
    (isAmpleLB_congr (LB.isLB_pull (LB.isLB_pull hM φ) g) (LB.isLB_pull hΨ _)
      (FiniteAmple.lbIso_pull_pull φ hM e₁)).1 (a₀.pull_of_isFinite g)
  have : IsProper ((Over.pullback x).obj P.A).hom :=
    inferInstanceAs (IsProper (pullback.snd P.A.hom x))
  have a₂ : Out.RelAmple P.A (M.pull Ψ.left) :=
    AmpleSpecialisation.relAmple_of_genericFibre h₁ h₂ (Sp R) P (M.pull Ψ.left) K x hΨ (range_spMap_fractionRing R K)
      ((relAmple_iff_isAmpleLB_of_isAffine ((Over.pullback x).obj P.A) (LB.isLB_pull hΨ _)).2 a₁)
  exact (relAmple_finite_pow_iso (Sp R) P.A B Ψ M 1 one_pos P.isAb hB hM hfin).2.2.1 hfl hsurj a₂
end GlobalTheory.AmpleDedekind
