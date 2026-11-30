-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.FlatBC.flatBC_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:21:21.42893+00:00
-- url     : https://prove2.me/submissions/25b56063-2845-4ae6-b16d-93a6b2d0ffa2

import Mathlib
import Definitions.hex_c4.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBTransport
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Theorems.hex_c9.hex_d9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_flat_ker_rank_one_r
import Theorems.hex_09.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_piLeft_apply_eq
import Theorems.hex_a7.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_exists_affine_chart_cover
import Theorems.hex_e8.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_dfun_ev
import Theorems.hex_d0.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_exists_glue
import Theorems.hex_59.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_gs_sec
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_ev_inj
import Theorems.hex_77.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_eTens_tmul
import Theorems.hex_d9.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_eTens_rs
import Theorems.hex_3d.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_eTens_mul
import Theorems.hex_4b.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_ev_smulSec
import Theorems.hex_4e.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X X' : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of R)) (p' : X' ⟶ Spec (CommRingCat.of S)) (φ : X' ⟶ X)
  (H : IsPullback φ p' p (Spec.map (CommRingCat.ofHom (algebraMap R S))))
include H
namespace ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
theorem _root_.solution [Module.Flat R S] [CompactSpace X]
    (hinter : ∀ U W : X.Opens, IsAffineOpen U → IsAffineOpen W → IsAffineOpen (U ⊓ W))
    (L : LB X) (hL : L.IsLB) (θ : LB.Sec L)
    (hθ : ∀ σ : LB.Sec L, ∃! a : R, ∀ i, σ.f i = algX p (L.U i) a * θ.f i)
    (θ' : LB.Sec (L.pull φ))
    (hθ' : ∀ j (h : (L.pull φ).U j ≤ φ ⁻¹ᵁ L.U (j PUnit.unit)), θ'.f j = (φ.appLE _ _ h).hom (θ.f (j PUnit.unit))) :
    ∀ σ' : LB.Sec (L.pull φ), ∃! a : S, ∀ i, σ'.f i = algX p' ((L.pull φ).U i) a * θ'.f i := by
  classical
  obtain ⟨n, V, c, hVa, hVc, hcov⟩ := exists_affine_chart_cover L hL
  letI instV : ∀ k, Algebra R Γ(X, V k) := fun k => (algX p (V k)).toAlgebra
  letI instW : ∀ kl : Fin n × Fin n, Algebra R Γ(X, V kl.1 ⊓ V kl.2) := fun kl => (algX p _).toAlgebra
  let δ : (∀ k, Γ(X, V k)) →ₗ[R] (∀ kl : Fin n × Fin n, Γ(X, V kl.1 ⊓ V kl.2)) :=
    { toFun := fun f kl => dfun L V c hVc f kl.1 kl.2
      map_add' := fun f g => by
        funext kl
        simp only [dfun, Pi.add_apply, map_add, mul_add]
        abel
      map_smul' := fun r f => by
        funext kl
        simp only [dfun, RingHom.id_apply, Pi.smul_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        rw [rs_mul, rs_mul, rs_algX, rs_algX]
        ring }
  have hδ : ∀ m, δ m = 0 ↔ dfun L V c hVc m = 0 := fun m => by
    constructor
    · intro h; funext k l; exact congrFun h (k, l)
    · intro h; funext kl; exact congrFun (congrFun h kl.1) kl.2
  have hevsmul : ∀ (a : R) (σ : LB.Sec L), ev L V c hVc (smulSec p L a σ) = a • ev L V c hVc σ := fun a σ => by
    funext k
    rw [ev_smulSec]
    rfl
  have hker : ∀ m, δ m = 0 ↔ ∃ r : R, m = r • ev L V c hVc θ := fun m => by
    rw [hδ]
    constructor
    · intro h
      obtain ⟨σ, hσ⟩ := exists_glue L V c hVc hL hcov m h
      obtain ⟨a, ha, -⟩ := hθ σ
      have : σ = smulSec p L a θ := by
        cases σ with | mk f cp =>
        simp only [smulSec, LB.Sec.mk.injEq]
        funext i; exact ha i
      exact ⟨a, by rw [← hσ, this, hevsmul]⟩
    · rintro ⟨r, rfl⟩
      rw [← hevsmul, dfun_ev]
  have hfree : ∀ r : R, r • ev L V c hVc θ = 0 → r = 0 := fun r hr => by
    have e : smulSec p L r θ = smulSec p L 0 θ := ev_inj L V c hVc hcov (by rw [hevsmul, hevsmul, hr, zero_smul])
    have h1 : ∀ i, (smulSec p L 0 θ).f i = algX p (L.U i) r * θ.f i := fun i => by rw [← e]; rfl
    have h0 : ∀ i, (smulSec p L 0 θ).f i = algX p (L.U i) 0 * θ.f i := fun i => rfl
    exact (hθ (smulSec p L 0 θ)).unique h1 h0
  intro σ'
  have hV'c : ∀ k, φ ⁻¹ᵁ V k ⊓ p' ⁻¹ᵁ ⊤ ≤ (L.pull φ).U (fun _ => c k) := fun k y hy =>
    Set.mem_iInter.2 fun _ => hVc k hy.1
  let m' : ∀ k, Γ(X', φ ⁻¹ᵁ V k ⊓ p' ⁻¹ᵁ ⊤) := fun k => rs (hV'c k) (σ'.f (fun _ => c k))
  let t : (∀ k, Γ(X, V k)) ⊗[R] S := (TensorProduct.piLeft (R := R) (N := S) (M := fun k => Γ(X, V k))).symm
    (fun k => (eTens p p' φ H (V k) (hVa k)).symm (m' k))
  have hpt : ∀ k, (TensorProduct.piLeft (R := R) (N := S) (M := fun k => Γ(X, V k))) t k =
      (eTens p p' φ H (V k) (hVa k)).symm (m' k) := fun k => by
    simp only [t, LinearEquiv.apply_symm_apply]
  have ht : δ.rTensor S t = 0 := by
    apply (TensorProduct.piLeft (R := R) (N := S) (M := fun kl : Fin n × Fin n => Γ(X, V kl.1 ⊓ V kl.2))).injective
    rw [map_zero]
    funext kl
    obtain ⟨k, l⟩ := kl
    rw [piLeft_apply_eq, ← LinearMap.rTensor_comp_apply]
    have hdec : (LinearMap.proj (k, l) : (∀ kl : Fin n × Fin n, Γ(X, V kl.1 ⊓ V kl.2)) →ₗ[R] _).comp δ =
        (rsL p (V k) (V k ⊓ V l) inf_le_left).comp (LinearMap.proj k) -
          (mulL p (V k ⊓ V l) (res (pair_le L V c hVc k l) (L.g (c k) (c l))).val).comp
            ((rsL p (V l) (V k ⊓ V l) inf_le_right).comp (LinearMap.proj l)) := by
      ext f; rfl
    rw [hdec, LinearMap.rTensor_sub, LinearMap.sub_apply, LinearMap.rTensor_comp_apply, LinearMap.rTensor_comp_apply,
      LinearMap.rTensor_comp_apply, ← piLeft_apply_eq, ← piLeft_apply_eq, hpt, hpt]
    apply (eTens p p' φ H (V k ⊓ V l) (hinter _ _ (hVa k) (hVa l))).injective
    rw [map_sub, eTens_rs p p' φ H (V k) (V k ⊓ V l) (hVa k) _ inf_le_left, eTens_mul,
      eTens_rs p p' φ H (V l) (V k ⊓ V l) (hVa l) _ inf_le_right, RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply, Pi.zero_apply, map_zero, sub_eq_zero]
    refine ReciprocityTheory.ChartRestriction.G.Geo.Tor.fn_ext fun y hy => ?_
    have hyk : y ∈ (L.pull φ).U (fun _ => c k) := Set.mem_iInter.2 fun _ => hVc k hy.1.1
    have hyl : y ∈ (L.pull φ).U (fun _ => c l) := Set.mem_iInter.2 fun _ => hVc l hy.1.2
    have hyk' : y ∈ φ ⁻¹ᵁ V k ⊓ p' ⁻¹ᵁ ⊤ := ⟨hy.1.1, hy.2⟩
    have hyl' : y ∈ φ ⁻¹ᵁ V l ⊓ p' ⁻¹ᵁ ⊤ := ⟨hy.1.2, hy.2⟩
    have hφy : φ y ∈ V k ⊓ V l := hy.1
    simp only [m']
    rw [Geo.Tor.gs_mul _ y _ hy, Geo.Tor.gs_res _ y _ hy, Geo.Tor.gs_res _ y _ hyk', Geo.Tor.gs_res _ y _ hy,
      Geo.Tor.gs_res _ y _ hyl', Geo.Tor.gs_appLE φ _ _ _ (𝟙 _) y hy]
    erw [Category.id_comp, Geo.Tor.gs_unit _ y _ hφy, Geo.Tor.gm_res _ y _ hφy]
    erw [gs_sec (L.pull φ) σ' (fun _ => c k) (fun _ => c l) y hyk hyl,
      Geo.Tor.gm_pull_g L φ (𝟙 _) y (fun _ => c k) (fun _ => c l) hyk hyl, Category.id_comp]
  obtain ⟨a, ha, hu⟩ := flat_ker_rank_one_r δ (ev L V c hVc θ) hker hfree t ht
  let V' : Fin n → X'.Opens := fun k => φ ⁻¹ᵁ V k ⊓ p' ⁻¹ᵁ ⊤
  let c' : Fin n → (L.pull φ).ι := fun k => fun _ => c k
  have hcov' : ⨆ k, V' k = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have : φ y ∈ (⨆ k, V k : X.Opens) := by rw [hcov]; trivial
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 this
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨k, hk, trivial⟩
  have hmk : ∀ (b : S) k, ev (L.pull φ) V' c' hV'c (smulSec p' (L.pull φ) b θ') k =
      eTens p p' φ H (V k) (hVa k) (ev L V c hVc θ k ⊗ₜ[R] b) := fun b k => by
    rw [eTens_tmul]
    simp only [ev, smulSec]
    rw [rs_mul, rs_algX, mul_comm]
    congr 1
    have hle : (L.pull φ).U (c' k) ≤ φ ⁻¹ᵁ L.U (c k) := fun y hy => Set.mem_iInter.1 hy PUnit.unit
    rw [hθ' (c' k) hle]
    simp only [rs]
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  have hev' : ev (L.pull φ) V' c' hV'c σ' = m' := rfl
  have hm'eq : ∀ (b : S), t = ev L V c hVc θ ⊗ₜ[R] b → σ' = smulSec p' (L.pull φ) b θ' := fun b hb => by
    apply ev_inj (L.pull φ) V' c' hV'c hcov'
    funext k
    rw [hev', hmk]
    have h1 := hpt k
    rw [hb, piLeft_apply_eq, LinearMap.rTensor_tmul] at h1
    rw [show ((LinearMap.proj k : (∀ k, Γ(X, V k)) →ₗ[R] Γ(X, V k)) (ev L V c hVc θ)) = ev L V c hVc θ k from rfl] at h1
    rw [h1, RingEquiv.apply_symm_apply]
  refine ⟨a, fun i => ?_, fun b hb => ?_⟩
  · rw [hm'eq a ha]; rfl
  · apply hu b
    have hσ : σ' = smulSec p' (L.pull φ) b θ' := by
      cases σ' with | mk f cp =>
      simp only [smulSec, LB.Sec.mk.injEq]
      funext i; exact hb i
    apply (TensorProduct.piLeft (R := R) (N := S) (M := fun k => Γ(X, V k))).injective
    funext k
    rw [hpt k, piLeft_apply_eq, LinearMap.rTensor_tmul]
    apply (eTens p p' φ H (V k) (hVa k)).injective
    rw [RingEquiv.apply_symm_apply, LinearMap.proj_apply, ← hmk, ← hev', hσ]
end ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
