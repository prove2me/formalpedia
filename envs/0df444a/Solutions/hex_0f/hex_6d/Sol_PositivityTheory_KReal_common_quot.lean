-- Prove2me | solution 1 for PositivityTheory.KReal.common_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:48:23.376826+00:00
-- url     : https://prove2.me/submissions/dad4ea8a-5d0d-4487-9893-a8f446f224b3

import Definitions.hex_4b.hex_23.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCasGl
import Definitions.hex_19.hex_db.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreMain
import Theorems.hex_61.hex_34.Thm_PositivityTheory_KReal_quot_of_local
import Theorems.hex_bf.hex_cd.Thm_P2M_PositivityTheory_KReal_le_genG__33d9f57319d5
import Theorems.hex_2b.hex_77.Thm_P2M_PositivityTheory_KReal_genG_le__7406e1e366d6
import Theorems.hex_f2.hex_6a.Thm_P2M_PositivityTheory_KReal_genG_stable__4f7854dba109
import Theorems.hex_4e.hex_20.Thm_PositivityTheory_KReal_local_of
import Theorems.hex_29.hex_44.Thm_PositivityTheory_KReal_ne_zero_of_gen
import Theorems.hex_0d.hex_8d.Thm_PI_FockOneDegW_Core_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
namespace PositivityTheory.KReal
theorem _root_.solution {r s : ℕ} (La : Ix r s → ℚ) (T T' : Type) [AddCommGroup T] [Module ℂ T]
    [AddCommGroup T'] [Module ℂ T'] (act : Mat r s →ₗ[ℂ] Module.End ℂ T) (act' : Mat r s →ₗ[ℂ] Module.End ℂ T')
    (h : Side La T act) (h' : Side La T' act') :
    ∃ (Pi : Type) (_ : AddCommGroup Pi) (_ : Module ℂ Pi) (actP : Mat r s → Module.End ℂ Pi)
      (π : T →ₗ[ℂ] Pi) (π' : T' →ₗ[ℂ] Pi), Function.Surjective π ∧ Function.Surjective π' ∧
      (∀ W x, π (act W x) = actP W (π x)) ∧ (∀ W x, π' (act' W x) = actP W (π' x)) ∧ Nontrivial Pi ∧
      ∀ N : Submodule ℂ Pi, (∀ W, ∀ x ∈ N, actP W x ∈ N) → N = ⊥ ∨ N = ⊤ := by
  classical
  obtain ⟨hL, hT, A, iA1, iA2, iA3, ρ, ι, f, hadj, hgl, hw, hι, hgen, hs⟩ := h
  obtain ⟨hL', hT', A', iB1, iB2, iB3, ρ', ι', f', hadj', hgl', hw', hι', hgen', hs'⟩ := h'
  set P := mainProdAct act act' with hP
  let eA := WithLp.linearEquiv 2 ℂ (A × A')
  let ρ₂ : Ix r s → Ix r s → Module.End ℂ (WithLp 2 (A × A')) := fun a b =>
    eA.symm.toLinearMap ∘ₗ ((ρ a b).prodMap (ρ' a b)) ∘ₗ eA.toLinearMap
  let ι₂ : WithLp 2 (A × A') →ₗ[ℂ] T × T' := (ι.prodMap ι') ∘ₗ eA.toLinearMap
  let f₂ : WithLp 2 (A × A') := WithLp.toLp 2 (f, f')
  have hρ₂ : ∀ a b u, (ρ₂ a b u).ofLp = (ρ a b u.ofLp.1, ρ' a b u.ofLp.2) := fun a b u => rfl
  have hι₂ : ∀ u, ι₂ u = (ι u.ofLp.1, ι' u.ofLp.2) := fun u => rfl
  have hPapp : ∀ W x, P W x = (act W x.1, act' W x.2) := fun W x => rfl
  have hLP : IsLie P := by
    intro X Y
    refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · simpa [hPapp] using LinearMap.congr_fun (hL X Y) x.1
    · simpa [hPapp] using LinearMap.congr_fun (hL' X Y) x.2
  have key : ∀ X Y : Module.End ℂ (WithLp 2 (A × A')), (∀ u, (X u).ofLp = (Y u).ofLp) → X = Y := by
    intro X Y hXY
    refine LinearMap.ext fun u => ?_
    have := hXY u
    cases hx : X u
    cases hy : Y u
    rw [hx, hy] at this
    simp_all
  have hadj₂ : AdjK ρ₂ := by
    intro a b hab u v
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, hρ₂, hρ₂]
    simp only
    rw [hadj a b hab, hadj' a b hab]
  have hgl₂ : GlK ρ₂ := by
    intro a b c d h1 h2
    refine key _ _ fun u => Prod.ext ?_ ?_
    · have := LinearMap.congr_fun (hgl a b c d h1 h2) u.ofLp.1
      split_ifs at this ⊢ <;> simpa [hρ₂] using this
    · have := LinearMap.congr_fun (hgl' a b c d h1 h2) u.ofLp.2
      split_ifs at this ⊢ <;> simpa [hρ₂] using this
  have hv : ∀ x y : WithLp 2 (A × A'), x.ofLp = y.ofLp → x = y := by
    intro x y hxy
    cases x
    cases y
    simp_all
  have hw₂ : HwK ρ₂ La f₂ := by
    constructor
    · intro a
      apply hv
      rw [hρ₂]
      simp [f₂, hw.1 a, hw'.1 a]
    · intro a b hab
      apply hv
      rw [hρ₂]
      simp [f₂, hw.2 a b hab, hw'.2 a b hab]
  have hιP : ∀ a b, sameBlock a b → ∀ u, ι₂ (ρ₂ a b u) = P (Eab a b) (ι₂ u) := by
    intro a b hab u
    rw [hι₂, hι₂, hPapp, hρ₂, hι a b hab, hι' a b hab]
  have hcas : ∀ x : T × T', casK (units P) x = (casK (units act) x.1, casK (units act') x.2) := by
    intro x
    simp only [casK, units, LinearMap.sum_apply]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum] <;>
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_ <;> split_ifs <;> rfl
  have hs₂ : StarK P (LinearMap.range ι₂) ((casW La : ℚ) : ℝ) := by
    intro t ht x hx hC
    have m1 : Submodule.map (LinearMap.fst ℂ T T') (Submodule.span ℂ {y : T × T' | ∃ a b, ¬ sameBlock a b ∧ ∃ v ∈ LinearMap.range ι₂, y = P (Eab a b) v}) ≤ Submodule.span ℂ {y : T | ∃ a b, ¬ sameBlock a b ∧ ∃ v ∈ LinearMap.range ι, y = act (Eab a b) v} := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨y, ⟨a, b, hab, v, ⟨u, rfl⟩, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨a, b, hab, ι u.ofLp.1, ⟨_, rfl⟩, rfl⟩
    have m2 : Submodule.map (LinearMap.snd ℂ T T') (Submodule.span ℂ {y : T × T' | ∃ a b, ¬ sameBlock a b ∧ ∃ v ∈ LinearMap.range ι₂, y = P (Eab a b) v}) ≤ Submodule.span ℂ {y : T' | ∃ a b, ¬ sameBlock a b ∧ ∃ v ∈ LinearMap.range ι', y = act' (Eab a b) v} := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨y, ⟨a, b, hab, v, ⟨u, rfl⟩, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨a, b, hab, ι' u.ofLp.2, ⟨_, rfl⟩, rfl⟩
    rw [hcas] at hC
    refine Prod.ext ?_ ?_
    · exact hs t ht x.1 (m1 (Submodule.mem_map_of_mem hx)) (by simpa using congrArg Prod.fst hC)
    · exact hs' t ht x.2 (m2 (Submodule.mem_map_of_mem hx)) (by simpa using congrArg Prod.snd hC)
  have h0 : ι₂ f₂ ≠ 0 := by
    intro h0
    exact ne_zero_of_gen act (ι f) hgen (by simpa [hι₂, f₂] using congrArg Prod.fst h0)
  obtain ⟨R, hfR, hR⟩ := local_of P hLP La ρ₂ ι₂ f₂ hadj₂ hgl₂ hw₂ hιP hs₂ h0
  haveI := hT
  haveI := hT'
  set G := genG P (Submodule.span ℂ {ι₂ f₂}) with hG
  have hfG : ι₂ f₂ ∈ G := le_genG' P _ (Submodule.mem_span_singleton_self _)
  have hGst := genG_stable' P (Submodule.span ℂ {ι₂ f₂})
  let actM : Mat r s → Module.End ℂ G := fun W => (P W).restrict (fun x hx => hGst W x hx)
  let φ : G →ₗ[ℂ] T := LinearMap.fst ℂ T T' ∘ₗ G.subtype
  let φ' : G →ₗ[ℂ] T' := LinearMap.snd ℂ T T' ∘ₗ G.subtype
  have hφ : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hgen]
    refine genG_le' ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨⟨_, hfG⟩, by simp [φ, hι₂, f₂]⟩
    · rintro W _ ⟨g, rfl⟩
      exact ⟨actM W g, rfl⟩
  have hφ' : Function.Surjective φ' := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hgen']
    refine genG_le' ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨⟨_, hfG⟩, by simp [φ', hι₂, f₂]⟩
    · rintro W _ ⟨g, rfl⟩
      exact ⟨actM W g, rfl⟩
  refine quot_of_local actM (fun W => act W) (fun W => act' W) (R.comap G.subtype) ?_ ?_ φ φ' hφ hφ'
    (fun W x => rfl) (fun W x => rfl)
  · intro htop
    exact hfR (show (⟨_, hfG⟩ : G) ∈ R.comap G.subtype from htop ▸ Submodule.mem_top)
  · intro N hNst hNtop
    have hle : N.map G.subtype ≤ G := by
      rintro _ ⟨y, _, rfl⟩
      exact y.2
    have hst : ∀ W, ∀ x ∈ N.map G.subtype, P W x ∈ N.map G.subtype := by
      rintro W _ ⟨y, hy, rfl⟩
      exact ⟨actM W y, hNst W y hy, rfl⟩
    have hne : N.map G.subtype ≠ G := by
      intro hEq
      apply hNtop
      rw [eq_top_iff]
      intro y _
      have : (y : T × T') ∈ N.map G.subtype := by
        rw [hEq]
        exact y.2
      obtain ⟨z, hz, hzy⟩ := this
      rw [Subtype.ext hzy] at hz
      exact hz
    intro y hy
    exact hR _ hle hst hne ⟨y, hy, rfl⟩
end PositivityTheory.KReal
