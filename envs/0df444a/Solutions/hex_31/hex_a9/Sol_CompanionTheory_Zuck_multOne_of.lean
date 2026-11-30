-- Prove2me | solution 1 for CompanionTheory.Zuck.multOne_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:47:47.069768+00:00
-- url     : https://prove2.me/submissions/8f82f8f3-c20d-4cf8-8678-cef1159b77cf

import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_6e.hex_9d.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_MultOne
import Theorems.hex_5a.hex_74.Thm_CompanionTheory_Zuck_mAct_apply
import Theorems.hex_f1.hex_eb.Thm_CompanionTheory_Zuck_mAct_mul
import Theorems.hex_74.hex_b2.Thm_CompanionTheory_Zuck_mAct_smul
import Theorems.hex_d8.hex_4a.Thm_CompanionTheory_Zuck_hom_cas
import Theorems.hex_44.hex_67.Thm_CompanionTheory_Zuck_cM_hom
import Theorems.hex_de.hex_5c.Thm_CompanionTheory_Zuck_qMat_vr
import Theorems.hex_c1.hex_47.Thm_CompanionTheory_Zuck_uM_int
import Theorems.hex_b3.hex_05.Thm_CompanionTheory_D_Upq_Sm_IsSm_add
import Theorems.hex_89.hex_08.Thm_CompanionTheory_D_Upq_Sm_IsSm_smul
import Theorems.hex_9b.hex_f4.Thm_CompanionTheory_D_Upq_Sm_SmOn_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped Kronecker
noncomputable section
open CompanionTheory CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}
namespace CompanionTheory.Zuck
theorem _root_.solution (hC : HomCat) (hM : MatHom) (hT : TensHom) (hL : HomLie) (hS : CasSplit) (hD : StdD)
    (hK : KerZero) (o1 : OKTriv) (o2 : OKVr) (o3 : OKTens) : MultOne := by
  intro k r b B T S Bt cB cT ct hR hB hTc hBt hne hinj hEnd hDS ⟨κ, hκ, hκ0⟩
  have C := hC k r
  let Φ : (M (one T) →ₗ[ℂ] M (vr k r b, B)) → (M (one B) →ₗ[ℂ] M ((vr k r b).tens (vr k r (!b)), B)) :=
    fun i => on1 i ∘ₗ (mAct (uM _) ∘ₗ κ)
  have Φap : ∀ i v c d, Φ i v (c, d) = i (fun _ => κ v d) c := by
    intro i v c d
    simp only [Φ, on1, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply]
    refine congrFun (congrArg i (funext fun u => ?_)) c
    simp [LinearMap.funLeft_apply, mAct_apply, uM]
  have Φhom : ∀ i, IsHom (one T) (vr k r b, B) i → IsHom (one B) ((vr k r b).tens (vr k r (!b)), B) (Φ i) := by
    intro i hi
    exact C.comp _ ((triv k r).tens (vr k r (!b)), T) _ _ _
      (C.comp _ (vr k r (!b), T) _ _ _ hκ (hM k r _ _ T _ fun g _ => uM_int _ g))
      (hT k r _ _ (vr k r (!b)) _ _ i hi).1
  have chom : IsHom ((vr k r b).tens (vr k r (!b)), B) (one B) (mAct (cM _)) :=
    cM_hom hM b B
  have core : ∀ i, IsHom (one T) (vr k r b, B) i → (∀ v, mAct (cM _) (Φ i v) = 0) → i = 0 := by
    intro i hi h0
    have hz : ∀ v c, (fun d => Φ i v (c, d)) = 0 := by
      intro v c
      have e1 := hom_cas hL (o1 k r) (o3 k r _ _ (o2 k r b) (o2 k r (!b))) (Φhom i hi) v
      rw [hB, hS k r _ _ B (o2 k r b) (o2 k r (!b)), hR, qMat_vr hD, mAct_smul, mAct_mul] at e1
      have e2 : cas1 (vr k r b) (vr k r (!b)) B (Φ i v) = cT • Φ i v := by
        funext ⟨c, d⟩
        have := hom_cas hL (o1 k r) (o2 k r b) hi (fun _ => κ v d)
        rw [hTc] at this
        simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul] at this
        show cas (vr k r b, B) (fun c' => Φ i v (c', d)) c = cT • Φ i v (c, d)
        simp only [Φap]
        exact (congrFun this c).symm
      have e3 : cas2 (vr k r b) (vr k r (!b)) B (Φ i v) = (2 * cB - cT) • Φ i v := by
        simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.comp_apply, h0, map_zero, smul_zero, add_zero, e2] at e1
        rw [sub_smul, two_mul, add_smul]
        rw [eq_sub_iff_add_eq] at e1
        rw [e1]; abel
      have e4 : cas (vr k r (!b), B) (fun d => Φ i v (c, d)) = (2 * cB - cT) • fun d => Φ i v (c, d) :=
        funext fun d => congrFun e3 (c, d)
      refine hinj _ fun t p hp => ?_
      have e5 := hom_cas hL (o2 k r (!b)) (o1 k r) hp (fun d => Φ i v (c, d))
      rw [e4, hBt, map_smul, LinearMap.smul_apply, LinearMap.id_apply, ← sub_eq_zero, ← sub_smul] at e5
      exact (smul_eq_zero.1 e5).resolve_left (sub_ne_zero.2 (hne t).symm)
    obtain ⟨v, hv⟩ : ∃ v, κ v ≠ 0 := by
      by_contra hn
      exact hκ0 (LinearMap.ext fun v => not_not.1 fun h => hn ⟨v, h⟩)
    obtain ⟨d, hd⟩ := Function.ne_iff.1 hv
    refine hK k r T _ i hDS hi (fun _ => κ v d) (fun h => hd (congrFun h ())) (funext fun c => ?_)
    rw [← Φap]
    exact congrFun (hz v c) d
  intro i i' hi hi'
  obtain ⟨l, hl⟩ := hEnd _ (C.comp _ _ _ _ _ (Φhom i hi) chom)
  obtain ⟨l', hl'⟩ := hEnd _ (C.comp _ _ _ _ _ (Φhom i' hi') chom)
  obtain ⟨α, β, hab, h0⟩ : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ α * l + β * l' = 0 := by
    by_cases h : l = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h]⟩
    · exact ⟨l', -l, Or.inr (neg_ne_zero.2 h), by ring⟩
  refine ⟨α, β, hab, core _ (C.add _ _ _ _ (C.smul _ _ α _ hi) (C.smul _ _ β _ hi')) fun v => ?_⟩
  have e : Φ (α • i + β • i') v = α • Φ i v + β • Φ i' v := by
    funext ⟨c, d⟩
    simp [Φap]
  have a1 := LinearMap.congr_fun hl v
  have a2 := LinearMap.congr_fun hl' v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at a1 a2
  rw [e, map_add, map_smul, map_smul, a1, a2, smul_smul, smul_smul, ← add_smul, h0, zero_smul]
end CompanionTheory.Zuck
