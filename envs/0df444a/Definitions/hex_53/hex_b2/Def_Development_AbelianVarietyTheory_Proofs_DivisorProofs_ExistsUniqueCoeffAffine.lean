-- Prove2me | Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueCoeffAffine
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueCoeffAffine
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T12:37:59.996023+00:00
-- url     : https://prove2.me/theorems/53b296e8-6d7f-5c28-9e1c-505b949b9564
-- title:
--   Exists Unique Coeff Affine
-- statement:
--   Definitions and structural lemmas for Exists Unique Coeff Affine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueCoeffAffine.lean

import Mathlib
import Definitions.hex_34.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsBasisVerticalDerivations
import Theorems.hex_95.hex_67.Thm_GlobalTheory_InvFieldBasis_existsUnique_coeff
import Theorems.hex_57.hex_06.Thm_GlobalTheory_InvFieldBasis_existsUnique_coeff_affine
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_InvFieldBasis_existsUnique_coeff_alg
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_85.hex_4c.Thm_GlobalTheory_TangentOrigin_eq_spec_fromSpec
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS GlobalTheory.TangentOrigin GlobalTheory.SqZero GlobalTheory.LieBaseChange
open ReciprocityTheory.ChartRestriction.G.Chart (sp fstD pushR pullR fB)
open TrivSqZeroExt (inl inr)
open GlobalTheory.InvFieldBasis hiding existsUnique_coeff_alg existsUnique_coeff_affine existsUnique_coeff
noncomputable section
namespace GlobalTheory.KSUniq
variable {K : Type} [Field K] {G : Over (Sp K)} [GrpObj G] {n : ℕ}
variable {C : Type} [CommRing C] [Algebra K C]
theorem exists_openImmersion_restrict_pullback_constFn {S X A : Scheme.{0}} (x₀ : Sp K ⟶ S) (p : X ⟶ S) (h₀ : A ⟶ Sp K)
    (m : A ⟶ X) (H : IsPullback m h₀ p x₀) {U : S.Opens} (hU : IsAffineOpen U)
    (hx : ⊤ ≤ x₀ ⁻¹ᵁ U) :
    ∃ (X' : Scheme.{0}) (p' : X' ⟶ Sp Γ(S, U)) (q : X' ⟶ X) (hq : IsOpenImmersion q) (m' : A ⟶ X')
      (x₀' : Γ(S, U) →+* K), m' ≫ q = m ∧ IsPullback m' h₀ p' (spMap x₀') ∧
      @Scheme.Hom.opensRange _ _ q hq = p ⁻¹ᵁ U ∧
      ∀ (W : X.Opens), W ≤ p ⁻¹ᵁ U → ∀ r : Γ(S, U),
        (q.app W).hom (pbT p r W) = constFn p' (q ⁻¹ᵁ W) r := by

  have e : x₀ = spMap (evalPt x₀ U hx) ≫ hU.fromSpec := eq_spec_fromSpec hU x₀ hx
  refine ⟨pullback p hU.fromSpec, pullback.snd _ _, pullback.fst _ _, inferInstance,
    pullback.lift m (h₀ ≫ spMap (evalPt x₀ U hx))
      (by rw [H.w, Category.assoc]; exact congrArg (h₀ ≫ ·) e),
    evalPt x₀ U hx, pullback.lift_fst _ _ _, ?_, ?_, ?_⟩
  · refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst, ← e]
    exact H
  · rw [Scheme.Hom.opensRange_pullbackFst, hU.opensRange_fromSpec]
  · intro W hW r
    have key : p.appLE U W hW ≫ (pullback.fst p hU.fromSpec).app W =
        (Scheme.ΓSpecIso (CommRingCat.of Γ(S, U))).inv ≫
          (pullback.snd p hU.fromSpec).appLE ⊤ (pullback.fst p hU.fromSpec ⁻¹ᵁ W)
            (fun _ _ => trivial) := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      simp only [pullback.condition]
      rw [Scheme.Hom.comp_appLE, IsAffineOpen.fromSpec_app_self, Category.assoc]
      congr 1
      exact Scheme.Hom.map_appLE _ _ _
    rw [pbT, dif_pos hW, constFn]
    exact congrArg (fun φ => φ.hom r) key
theorem false_of_pullback_point_mem_preimage_of_not_univ_le {S X A T : Scheme.{0}} (x₀ : Sp K ⟶ S) (p : X ⟶ S) (h₀ : A ⟶ Sp K)
    (m : A ⟶ X) (H : IsPullback m h₀ p x₀) {U : S.Opens} (hx : ¬ ⊤ ≤ x₀ ⁻¹ᵁ U) (y : T ⟶ A)
    {W : X.Opens} (hW : W ≤ p ⁻¹ᵁ U) (t : T) (ht : t ∈ y ⁻¹ᵁ (m ⁻¹ᵁ W)) : False := by

  apply hx
  intro z _
  have h1 : p (m (y t)) ∈ U := @hW (m (y t)) ht
  have h2 : (m ≫ p) (y t) = (h₀ ≫ x₀) (y t) := by rw [H.w]
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h2
  have h3 : z = h₀ (y t) := Subsingleton.elim (α := PrimeSpectrum K) _ _
  rw [Scheme.Hom.mem_preimage, h3, ← h2]
  exact h1
theorem existsUnique_coeff_alg [Smooth G.hom] {v : Fin n → (epsR K ⟶ G)} (hv : IsLieBasis v)
    {dd : Fin n → ∀ O : G.left.Opens, Γ(G.left, O) → Γ(G.left, O)} (hd : ∀ i, IsInvDer (v i) (dd i))
    {S : Scheme.{0}} (x₀ : Sp K ⟶ S) {X : Scheme.{0}} (p : X ⟶ S) (m : G.left ⟶ X)
    (H : IsPullback m G.hom p x₀) {U : S.Opens} (hU : IsAffineOpen U) (y : sp (R₀ := K) C ⟶ G) {W : X.Opens} (hW : IsAffineOpen W) (hWU : W ≤ p ⁻¹ᵁ U)
    (h : ⊤ ≤ y.left ⁻¹ᵁ (m ⁻¹ᵁ W)) (δ : Γ(X, W) → C) (hadd : ∀ f f', δ (f + f') = δ f + δ f')
    (hmul : ∀ f f', δ (f * f') = evalPt y.left _ h ((m.app W).hom f) * δ f' +
      evalPt y.left _ h ((m.app W).hom f') * δ f)
    (hbase : ∀ r : Γ(S, U), δ (pbT p r W) = 0) :
    ∃! c : Fin n → C, ∀ f, δ f = ∑ a, c a * evalPt y.left _ h (dd a _ ((m.app W).hom f)) := by
  by_cases hx : ⊤ ≤ x₀ ⁻¹ᵁ U
  · obtain ⟨X', p', q, hq, m', x₀', rfl, H', hr, hb⟩ := exists_openImmersion_restrict_pullback_constFn x₀ p G.hom m H hU hx
    have hWq : W ≤ q.opensRange := hr ▸ hWU
    have : IsIso (q.app W) := q.isIso_app W hWq
    let e : Γ(X, W) ≃+* Γ(X', q ⁻¹ᵁ W) := (asIso (q.app W)).commRingCatIsoToRingEquiv
    have he : ∀ f, e f = (q.app W).hom f := fun _ => rfl
    have key : ∀ f, ((m' ≫ q).app W).hom f = (m'.app (q ⁻¹ᵁ W)).hom (e f) := fun _ => rfl
    obtain ⟨c, hc, hu⟩ := GlobalTheory.InvFieldBasis.existsUnique_coeff_alg hv hd x₀' p' m' H' y
      (hW.preimage_of_isOpenImmersion q hWq) h (fun f' => δ (e.symm f'))
      (fun f f' => by rw [map_add, hadd])
      (fun f f' => by
        obtain ⟨f, rfl⟩ := e.surjective f
        obtain ⟨f', rfl⟩ := e.surjective f'
        rw [← map_mul, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply, hmul, key, key]
        rfl)
      (fun r => by rw [← hb W hWU r, ← he, e.symm_apply_apply, hbase])
    refine ⟨c, fun f => ?_, fun c' hc' => hu c' fun f' => ?_⟩
    · have := hc (e f)
      rw [e.symm_apply_apply] at this
      rw [this]
      rfl
    · obtain ⟨f, rfl⟩ := e.surjective f'
      rw [e.symm_apply_apply, hc' f]
      rfl
  · have : Subsingleton C := by
      by_contra hC
      rw [not_subsingleton_iff_nontrivial] at hC
      obtain ⟨P⟩ : Nonempty (PrimeSpectrum C) := inferInstance
      exact false_of_pullback_point_mem_preimage_of_not_univ_le x₀ p G.hom m H hx y.left hWU P (@h P trivial)
    exact ⟨0, fun _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
theorem existsUnique_coeff_affine [Smooth G.hom] {v : Fin n → (epsR K ⟶ G)} (hv : IsLieBasis v)
    {dd : Fin n → ∀ O : G.left.Opens, Γ(G.left, O) → Γ(G.left, O)} (hd : ∀ i, IsInvDer (v i) (dd i))
    {S : Scheme.{0}} (x₀ : Sp K ⟶ S) {X : Scheme.{0}} (p : X ⟶ S) (m : G.left ⟶ X)
    (H : IsPullback m G.hom p x₀) {U : S.Opens} (hU : IsAffineOpen U) {T : Scheme.{0}} (y : T ⟶ G.left) {W : X.Opens} (hW : IsAffineOpen W) (hWU : W ≤ p ⁻¹ᵁ U)
    {V : T.Opens} (hV : IsAffineOpen V) (h : V ≤ y ⁻¹ᵁ (m ⁻¹ᵁ W)) (δ : Γ(X, W) → Γ(T, V))
    (hadd : ∀ f f', δ (f + f') = δ f + δ f')
    (hmul : ∀ f f', δ (f * f') = pbT y ((m.app W).hom f) V * δ f' + pbT y ((m.app W).hom f') V * δ f)
    (hbase : ∀ r : Γ(S, U), δ (pbT p r W) = 0) :
    ∃! c : Fin n → Γ(T, V), ∀ f, δ f = ∑ a, c a * pbT y (dd a _ ((m.app W).hom f)) V := by
  by_cases hx : ⊤ ≤ x₀ ⁻¹ᵁ U
  · obtain ⟨X', p', q, hq, m', x₀', rfl, H', hr, hb⟩ := exists_openImmersion_restrict_pullback_constFn x₀ p G.hom m H hU hx
    have hWq : W ≤ q.opensRange := hr ▸ hWU
    have : IsIso (q.app W) := q.isIso_app W hWq
    let e : Γ(X, W) ≃+* Γ(X', q ⁻¹ᵁ W) := (asIso (q.app W)).commRingCatIsoToRingEquiv
    have he : ∀ f, e f = (q.app W).hom f := fun _ => rfl
    have key : ∀ f, ((m' ≫ q).app W).hom f = (m'.app (q ⁻¹ᵁ W)).hom (e f) := fun _ => rfl
    obtain ⟨c, hc, hu⟩ := GlobalTheory.InvFieldBasis.existsUnique_coeff_affine hv hd x₀' p' m' H' y
      (hW.preimage_of_isOpenImmersion q hWq) hV h (fun f' => δ (e.symm f'))
      (fun f f' => by rw [map_add, hadd])
      (fun f f' => by
        obtain ⟨f, rfl⟩ := e.surjective f
        obtain ⟨f', rfl⟩ := e.surjective f'
        rw [← map_mul, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply, hmul, key, key]
        rfl)
      (fun r => by rw [← hb W hWU r, ← he, e.symm_apply_apply, hbase])
    refine ⟨c, fun f => ?_, fun c' hc' => hu c' fun f' => ?_⟩
    · have := hc (e f)
      rw [e.symm_apply_apply] at this
      rw [this]
      rfl
    · obtain ⟨f, rfl⟩ := e.surjective f'
      rw [e.symm_apply_apply, hc' f]
      rfl
  · have hV0 : V = ⊥ := eq_bot_iff.2 fun t ht => (false_of_pullback_point_mem_preimage_of_not_univ_le x₀ p G.hom m H hx y hWU t (@h t ht)).elim
    have : Subsingleton Γ(T, V) :=
      CommRingCat.subsingleton_of_isTerminal (T.sheaf.isTerminalOfEqEmpty hV0)
    exact ⟨0, fun _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
end GlobalTheory.KSUniq


