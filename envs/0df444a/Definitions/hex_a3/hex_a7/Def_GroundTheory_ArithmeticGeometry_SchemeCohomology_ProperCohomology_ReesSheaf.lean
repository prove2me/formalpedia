-- Prove2me | Definitions.hex_a3.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheaf
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheaf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T18:35:07.418795+00:00
-- url     : https://prove2.me/theorems/a3a7ed05-4e5c-586d-9fa6-9d8c48680d23
-- title:
--   Rees Sheaf
-- statement:
--   Definitions and structural lemmas for Rees Sheaf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesSheaf.lean

import Mathlib
import Definitions.hex_ea.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSections
import Theorems.hex_ce.hex_7d.Thm_GroundTheory_Arith_Etale_openInclLE_left
import Theorems.hex_e1.hex_5d.Thm_GroundTheory_Arith_Etale_openIncl_left
import Theorems.hex_36.hex_1d.Thm_GroundTheory_Arith_SchemeCoh_IsBaseChangeAt_comp
import Theorems.hex_74.hex_34.Thm_GroundTheory_Arith_SchemeCoh_IsBaseChangeAt_span_range
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_c3.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_app_smul
import Theorems.hex_4d.hex_65.Thm_GroundTheory_Arith_SchemeCoh_reesRingHom_inr
import Theorems.hex_88.hex_38.Thm_GroundTheory_Arith_SchemeCoh_reesRingHom_mem
import Theorems.hex_3b.hex_1a.Thm_GroundTheory_Arith_SchemeCoh_reesSubmodule_eq_span
import Theorems.hex_b9.hex_38.Thm_GroundTheory_Arith_SchemeCoh_sectionLinearAt_apply
import Theorems.hex_a6.hex_b9.Thm_GroundTheory_Arith_SchemeCoh_single_zero_mem_reesSubmodule
import Theorems.hex_5c.hex_bc.Thm_GroundTheory_Arith_SchemeCoh_thetaMap_injective
import Theorems.hex_9d.hex_e7.Thm_GroundTheory_Arith_SchemeCoh_thetaMap_smul
import Theorems.hex_f1.hex_f4.Thm_GroundTheory_Arith_SchemeCoh_thetaMap_unitB
import Theorems.hex_06.hex_20.Thm_P2M_GroundTheory_Arith_SchemeCoh_injective_reesSheaf__app_5ce0e53f5600
import Theorems.hex_62.hex_11.Thm_P2M_GroundTheory_Arith_SchemeCoh_reesSheaf____a619b00ad715
import Theorems.hex_a4.hex_98.Thm_P2M_GroundTheory_Arith_SchemeCoh_surjective_reesSheaf__app_49e2b1cc92db
import Theorems.hex_85.hex_c9.Thm_P2M_GroundTheory_Arith_SchemeCoh_theta__unitPr_e656e9995f51
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Etale.openInclLE_left
attribute [local simp] GroundTheory.Arith.Etale.openIncl_left
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.sectionLinearAt_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
instance sectionsModuleA (A : Type u) [CommRing A] {X : Scheme.{u}} [X.Over (Spec (.of A))]
    (F : X.Modules) (V : X.Opens) : Module A Γ(F, V) :=
  Module.compHom _ (algV X V)
variable {A : Type u} [CommRing A] {I : Ideal A} {X : Scheme.{u}} [X.Over (Spec (.of A))]
  {F : X.Modules} {V : X.Opens}
lemma sectionsModuleA_smul (a : A) (m : Γ(F, V)) : a • m = algV X V a • m := rfl
variable (A) in

def toPolyA (q : PolynomialModule Γ(X, V) Γ(F, V)) : PolynomialModule A Γ(F, V) :=
  PolynomialModule.ofCoeff A q.coeff
@[simp] lemma coeff_toPolyA (q : PolynomialModule Γ(X, V) Γ(F, V)) (n : ℕ) :
    (toPolyA A q).coeff n = q.coeff n := rfl
lemma toPolyA_add (q q' : PolynomialModule Γ(X, V) Γ(F, V)) :
    toPolyA A (q + q') = toPolyA A q + toPolyA A q' := rfl
lemma toPolyA_injective : Function.Injective (toPolyA A (F := F) (V := V)) := fun q q' h =>
  PolynomialModule.coeff_injective (R := Γ(X, V))
    (show q.coeff = q'.coeff from congrArg (fun p : PolynomialModule A Γ(F, V) => p.coeff) h)
lemma smul_mem_pow_smul {i j : ℕ} {c : Γ(X, V)} (hc : c ∈ (I.map (algV X V)) ^ i)
    {m : Γ(F, V)} (hm : m ∈ I ^ j • (⊤ : Submodule A Γ(F, V))) :
    c • m ∈ I ^ (i + j) • (⊤ : Submodule A Γ(F, V)) := by
  rw [← Ideal.map_pow] at hc
  have hstab : ∀ (d : Γ(X, V)) {k : ℕ} {x : Γ(F, V)}, x ∈ I ^ k • (⊤ : Submodule A Γ(F, V)) →
      d • x ∈ I ^ k • (⊤ : Submodule A Γ(F, V)) := by
    intro d k x hx
    refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) (fun y y' hy hy' => ?_)
    · have : d • (a • y) = a • (d • y) := by
        rw [sectionsModuleA_smul, sectionsModuleA_smul, smul_smul, smul_smul, mul_comm]
      rw [this]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    · rw [smul_add]
      exact add_mem hy hy'
  refine Submodule.span_induction (p := fun c _ => c • m ∈ I ^ (i + j) • (⊤ : Submodule A Γ(F, V)))
    ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨a, ha, rfl⟩
    rw [← sectionsModuleA_smul, pow_add, mul_smul]
    exact Submodule.smul_mem_smul ha hm
  · simp
  · intro x y _ _ hx hy
    rw [add_smul]
    exact add_mem hx hy
  · intro d x _ hx
    rw [smul_eq_mul, mul_smul]
    exact hstab d hx
lemma toPolyA_smul_mem {p : Polynomial Γ(X, V)} (hp : p ∈ reesCoeffRing I X V)
    {q : PolynomialModule Γ(X, V) Γ(F, V)} (hq : toPolyA A q ∈ reesSubmodule I Γ(F, V)) :
    toPolyA A (p • q) ∈ reesSubmodule I Γ(F, V) := by
  intro n
  rw [coeff_toPolyA, PolynomialModule.smul_apply]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hx : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [← hx]
  exact smul_mem_pow_smul (hp x.1) (hq x.2)
lemma toPolyA_map_smul (r : reesAlgebra I) (q : PolynomialModule Γ(X, V) Γ(F, V)) :
    toPolyA A (((r : Polynomial A).map (algV X V)) • q) = r • toPolyA A q := by
  apply PolynomialModule.coeff_injective
  ext n
  change (((r : Polynomial A).map (algV X V)) • q).coeff n =
    ((r : Polynomial A) • toPolyA A q).coeff n
  rw [PolynomialModule.smul_apply, PolynomialModule.smul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Polynomial.coeff_map, coeff_toPolyA]
  rfl
variable (hF : IsCoherent F) (hV : IsAffineOpen V)
def targetToPolySec (z : Γ(reesTarget I F, reesPr I X ⁻¹ᵁ V)) : polySec I F V := z
lemma targetToPolySec_add (z z' : Γ(reesTarget I F, reesPr I X ⁻¹ᵁ V)) :
    targetToPolySec (z + z') = targetToPolySec z + targetToPolySec z' := rfl
lemma targetToPolySec_injective :
    Function.Injective (targetToPolySec (I := I) (F := F) (V := V)) := fun _ _ h => h
lemma targetToPolySec_smul (s : Γ(reesScheme I X, reesPr I X ⁻¹ᵁ V))
    (z : Γ(reesTarget I F, reesPr I X ⁻¹ᵁ V)) :
    targetToPolySec (s • z) = (reesPolyMap I X).app _ s • targetToPolySec z := rfl
lemma targetToPolySec_ι_π (y : Γ((Scheme.Modules.pullback (reesPr I X)).obj F, reesPr I X ⁻¹ᵁ V)) :
    targetToPolySec ((reesSheafι I F).app _ ((reesSheafπ I F).app _ y)) = unitB I F V y := by
  have h := congrArg (fun f => (Scheme.Modules.Hom.app f (reesPr I X ⁻¹ᵁ V)) y) (reesSheafπ_ι I F)
  exact h
variable (I) in

def reesSectionsMap (x : Γ(reesSheaf I F, reesPr I X ⁻¹ᵁ V)) : PolynomialModule A Γ(F, V) :=
  toPolyA A (thetaMap hF hV (targetToPolySec ((reesSheafι I F).app _ x)))
lemma reesSectionsMap_add (x x' : Γ(reesSheaf I F, reesPr I X ⁻¹ᵁ V)) :
    reesSectionsMap I hF hV (x + x') = reesSectionsMap I hF hV x + reesSectionsMap I hF hV x' := by
  rw [reesSectionsMap, map_add, targetToPolySec_add, map_add, toPolyA_add]
  rfl
lemma reesSectionsMap_zero : reesSectionsMap I hF hV 0 = 0 := by
  change toPolyA A (thetaMap hF hV (targetToPolySec ((reesSheafι I F).app _ 0))) = 0
  rw [map_zero, show targetToPolySec (0 : Γ(reesTarget I F, reesPr I X ⁻¹ᵁ V)) = 0 from rfl,
    map_zero]
  rfl
lemma reesSectionsMap_injective : Function.Injective (reesSectionsMap I hF hV) :=
  toPolyA_injective.comp ((thetaMap_injective hF hV).comp
    (targetToPolySec_injective.comp (injective_reesSheafι_app _)))
lemma reesSectionsMap_π (y : Γ((Scheme.Modules.pullback (reesPr I X)).obj F, reesPr I X ⁻¹ᵁ V)) :
    reesSectionsMap I hF hV ((reesSheafπ I F).app _ y) = toPolyA A (theta₁ hF hV y) := by
  rw [reesSectionsMap, targetToPolySec_ι_π, thetaMap_unitB]
lemma reesSectionsMap_mem (x : Γ(reesSheaf I F, reesPr I X ⁻¹ᵁ V)) :
    reesSectionsMap I hF hV x ∈ reesSubmodule I Γ(F, V) := by
  obtain ⟨y, rfl⟩ := surjective_reesSheafπ_app hF (hV.preimage (reesPr I X)) x
  rw [reesSectionsMap_π]
  have hy : y ∈ Submodule.span Γ(reesScheme I X, reesPr I X ⁻¹ᵁ V)
      (Set.range (unitPr I F V)) := by
    rw [(isBaseChangeAt_reesPr (I := I) hF hV).span_range]
    trivial
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m, rfl⟩ := hz
    rw [theta₁_unitPr]
    exact single_zero_mem_reesSubmodule I Γ(F, V) m
  | zero => rw [map_zero]; exact zero_mem _
  | add z z' _ _ hz hz' =>
    rw [map_add, toPolyA_add]
    exact add_mem hz hz'
  | smul s z _ hz =>
    rw [theta₁_smul]
    exact toPolyA_smul_mem (reesRingHom_mem hV s) hz
lemma reesSectionsMap_smul (r : reesAlgebra I) (x : Γ(reesSheaf I F, reesPr I X ⁻¹ᵁ V)) :
    reesSectionsMap I hF hV (reesInr I V r • x) = r • reesSectionsMap I hF hV x := by
  rw [reesSectionsMap, Scheme.Modules.Hom.app_smul, targetToPolySec_smul, thetaMap_smul,
    ← RingHom.comp_apply, ← reesRingHom, reesRingHom_inr, toPolyA_map_smul]
  rfl
lemma reesSectionsMap_surjective (p : reesSubmodule I Γ(F, V)) :
    ∃ x, reesSectionsMap I hF hV x = p := by
  obtain ⟨p, hp⟩ := p
  rw [reesSubmodule_eq_span] at hp
  change ∃ x, reesSectionsMap I hF hV x = p
  refine Submodule.span_induction (p := fun z _ => ∃ x, reesSectionsMap I hF hV x = z)
    ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨m, rfl⟩
    refine ⟨(reesSheafπ I F).app _ (unitPr I F V m), ?_⟩
    rw [reesSectionsMap_π, theta₁_unitPr]
    rfl
  · exact ⟨0, reesSectionsMap_zero hF hV⟩
  · rintro z z' _ _ ⟨x, hx⟩ ⟨x', hx'⟩
    exact ⟨x + x', by rw [reesSectionsMap_add, hx, hx']⟩
  · rintro r z _ ⟨x, hx⟩
    exact ⟨reesInr I V r • x, by rw [reesSectionsMap_smul, hx]⟩
variable (I) in

def reesSectionsEquiv : Γ(reesSheaf I F, reesPr I X ⁻¹ᵁ V) ≃+ reesSubmodule I Γ(F, V) :=
  AddEquiv.ofBijective
    ({ toFun := fun x => ⟨reesSectionsMap I hF hV x, reesSectionsMap_mem hF hV x⟩
       map_zero' := Subtype.ext (reesSectionsMap_zero hF hV)
       map_add' := fun x x' => Subtype.ext (reesSectionsMap_add hF hV x x') } :
      Γ(reesSheaf I F, reesPr I X ⁻¹ᵁ V) →+ reesSubmodule I Γ(F, V))
    ⟨fun x x' h => reesSectionsMap_injective hF hV (congrArg Subtype.val h), fun p => by
      obtain ⟨x, hx⟩ := reesSectionsMap_surjective hF hV p
      exact ⟨x, Subtype.ext hx⟩⟩
end
end GroundTheory.Arith.SchemeCoh


