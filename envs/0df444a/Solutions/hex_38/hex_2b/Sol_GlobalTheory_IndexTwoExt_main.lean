-- Prove2me | solution 1 for GlobalTheory.IndexTwoExt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:01:25.627034+00:00
-- url     : https://prove2.me/submissions/666c27a3-37fb-4863-89f1-d271c5056961

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_22.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColRepSemisimple
import Definitions.hex_66.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsExtensionRepIndexTwoOfTraceInvariant
import Theorems.hex_84.hex_00.Thm_GlobalTheory_IndexTwoExt_isSSRep_of_ker
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_74.hex_8e.Thm_GlobalTheory_TraceConj_conj_of_trace_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
open Formalism.MainNotions.N Polynomial
noncomputable section
namespace GlobalTheory.IndexTwoExt
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}
private theorem isSSRep_comp_of_surjective {Γ Γ' k : Type} [Group Γ] [Group Γ'] [Field k] {n : ℕ}
    (ρ : Γ →* GL (Fin n) k) (φ : Γ' →* Γ) (hφ : Function.Surjective φ) (hρ : _root_.Formalism.MainNotions.N.IsSSRep ρ) :
    _root_.Formalism.MainNotions.N.IsSSRep (ρ.comp φ) := by
  intro W hW
  obtain ⟨W', hW', hc⟩ := hρ W (fun g v hv => by
    obtain ⟨g', rfl⟩ := hφ g
    exact hW g' v hv)
  exact ⟨W', fun g v hv => hW' (φ g) v hv, hc⟩
open Polynomial in
private theorem exists_dvd_sq_sub_X_of_eval_zero_ne_zero {k : Type} [Field k] [IsAlgClosed k] [CharZero k] :
    ∀ (d : ℕ) (f : k[X]), f.natDegree = d → f.eval 0 ≠ 0 → ∃ q : k[X], f ∣ q ^ 2 - X := by
  intro d
  induction d with
  | zero =>
    intro f hd h0
    refine ⟨0, ?_⟩
    have hc : f.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
    exact (Polynomial.isUnit_C.2 (IsUnit.mk0 _ hc)).dvd
  | succ d ih =>
    intro f hd h0
    have hf : f ≠ 0 := by rintro rfl; simp at h0
    have hdeg : f.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hf, hd]; exact_mod_cast Nat.succ_ne_zero d
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root f hdeg
    have hfg : (X - C μ) * (f /ₘ (X - C μ)) = f := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hμ
    set g := f /ₘ (X - C μ) with hg
    have hgd : g.natDegree = d := by
      rw [hg, Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C μ), hd,
        Polynomial.natDegree_X_sub_C]; rfl
    rw [← hfg, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
    obtain ⟨hμ0, hg0⟩ := mul_ne_zero_iff.1 h0
    have hμ' : μ ≠ 0 := fun h => hμ0 (by rw [h, sub_zero])
    obtain ⟨q, e, he⟩ := ih g hgd hg0
    have hq : q.eval μ ^ 2 = μ + g.eval μ * e.eval μ := by
      have h1 := congrArg (Polynomial.eval μ) he
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul] at h1
      linear_combination h1
    obtain ⟨a, ha⟩ : ∃ a : k, g.eval μ * (a * a) + 2 * q.eval μ * a + e.eval μ = 0 := by
      by_cases hgμ : g.eval μ = 0
      · have hqμ : q.eval μ ≠ 0 := by
          intro h
          apply hμ'
          rw [h, hgμ] at hq
          linear_combination -hq
        refine ⟨-e.eval μ / (2 * q.eval μ), ?_⟩
        rw [hgμ]
        field_simp
        ring
      · obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self
          (discrim (g.eval μ) (2 * q.eval μ) (e.eval μ))
        obtain ⟨x, hx⟩ := exists_quadratic_eq_zero hgμ ⟨s, hs⟩
        exact ⟨x, by linear_combination hx⟩
    have hroot : (e + 2 * C a * q + C a * C a * g).IsRoot μ := by
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_ofNat]
      linear_combination ha
    obtain ⟨w, hw⟩ := Polynomial.dvd_iff_isRoot.2 hroot
    refine ⟨q + g * C a, w, ?_⟩
    rw [show (q + g * C a) ^ 2 - X = g * (e + 2 * C a * q + C a * C a * g) by
      linear_combination he, hw, ← hfg]
    ring
open Polynomial in
private theorem exists_sqrt_commute_of_isUnit_det {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) k) (hM : IsUnit M.det) :
    ∃ D : Matrix (Fin n) (Fin n) k, D * D = M ∧ ∀ Y, Commute M Y → Commute D Y := by
  have h0 : M.charpoly.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    intro h
    apply hM.ne_zero
    rw [Matrix.det_eq_sign_charpoly_coeff, h, mul_zero]
  obtain ⟨q, e, he⟩ := exists_dvd_sq_sub_X_of_eval_zero_ne_zero _ M.charpoly rfl h0
  refine ⟨Polynomial.aeval M q, ?_, fun Y hY => ?_⟩
  · have h1 := congrArg (Polynomial.aeval M) he
    rw [map_sub, map_pow, Polynomial.aeval_X, map_mul, Matrix.aeval_self_charpoly, zero_mul,
      sub_eq_zero, sq] at h1
    exact h1
  · refine Polynomial.induction_on q (fun a => ?_) (fun p r hp hr => ?_) (fun m a _ => ?_)
    · rw [Polynomial.aeval_C]; exact Algebra.commute_algebraMap_left a Y
    · rw [map_add]; exact hp.add_left hr
    · rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact (Algebra.commute_algebraMap_left a Y).mul_left (hY.pow_left _)
end GlobalTheory.IndexTwoExt
end
end

set_option autoImplicit false
open Formalism.MainNotions.N Polynomial
noncomputable section
open GlobalTheory GlobalTheory.IndexTwoExt
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}
namespace GlobalTheory.IndexTwoExt
namespace _root_.GlobalTheory.IndexTwoExt
theorem _root_.solution : ∀ (Γ k : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Field k] [CharZero k] [IsAlgClosed k] [TopologicalSpace k] [IsTopologicalRing k] (n : ℕ) (η : Γ →* ℤˣ), IsOpen (η.ker : Set Γ) → ∀ r : η.ker →* GL (Fin n) k, Continuous r → _root_.Formalism.MainNotions.N.IsSSRep r → (∀ (g : Γ) (h h' : η.ker), (h' : Γ) = g * h * g⁻¹ → ((r h' : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace = ((r h : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace) → ∃ ρ : Γ →* GL (Fin n) k, Continuous ρ ∧ _root_.Formalism.MainNotions.N.IsSSRep ρ ∧ ∀ h : η.ker, ρ h = r h := by
  intro Γ k _ _ _ _ _ _ _ _ n η hH r hr hrss htr
  have hη : ∀ g, η g = 1 ∨ η g = -1 := fun g => Int.units_eq_one_or (η g)
  by_cases hall : ∀ g, η g = 1
  · let φ : Γ →* η.ker :=
      { toFun := fun g => ⟨g, MonoidHom.mem_ker.2 (hall g)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    refine ⟨r.comp φ, ?_, isSSRep_comp_of_surjective r φ (fun h => ⟨h, rfl⟩) hrss, fun h => rfl⟩
    change Continuous (fun g => r (φ g))
    exact hr.comp (continuous_id.subtype_mk fun g => MonoidHom.mem_ker.2 (hall g))
  push_neg at hall
  obtain ⟨t, ht1⟩ := hall
  have ht : η t = -1 := (hη t).resolve_left ht1
  have hmem : ∀ x, η x = 1 → η (t * x * t⁻¹) = 1 := fun x hx => by
    rw [map_mul, map_mul, map_inv, hx, mul_one, mul_inv_cancel]
  have hmem' : ∀ x, η x = 1 → η (t⁻¹ * x * t) = 1 := fun x hx => by
    rw [map_mul, map_mul, map_inv, hx, mul_one, inv_mul_cancel]
  have hneg : ∀ g, η g = -1 → η (g * t⁻¹) = 1 := fun g hg => by
    rw [map_mul, map_inv, hg, ht, Int.units_inv_eq_self, neg_mul_neg, one_mul]
  have htt : η (t * t) = 1 := by rw [map_mul, ht, neg_mul_neg, one_mul]
  let c : η.ker →* η.ker :=
    { toFun := fun h => ⟨t * h * t⁻¹, MonoidHom.mem_ker.2 (hmem h (MonoidHom.mem_ker.1 h.2))⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by
        show t * ((a : Γ) * b) * t⁻¹ = (t * a * t⁻¹) * (t * b * t⁻¹)
        group) }
  have hc : ∀ h : η.ker, (c h : Γ) = t * h * t⁻¹ := fun h => rfl
  have hcs : Function.Surjective c := fun h =>
    ⟨⟨t⁻¹ * h * t, MonoidHom.mem_ker.2 (hmem' h (MonoidHom.mem_ker.1 h.2))⟩,
      Subtype.ext (by rw [hc]; show t * (t⁻¹ * (h : Γ) * t) * t⁻¹ = h; group)⟩
  obtain ⟨P, hP⟩ := _root_.GlobalTheory.TraceConj.conj_of_trace_eq η.ker k n r (r.comp c) hrss
    (isSSRep_comp_of_surjective r c hcs hrss) (fun h => (htr t h (c h) (hc h)).symm)
  have hP' : ∀ h, r (c h) = P * r h * P⁻¹ := hP
  let s : η.ker := ⟨t * t, MonoidHom.mem_ker.2 htt⟩
  have hcs' : c s = s := Subtype.ext (by rw [hc]; show t * (t * t) * t⁻¹ = t * t; group)
  have hcc : ∀ h, c (c h) = s * h * s⁻¹ := fun h => Subtype.ext (by
    rw [hc, hc]; show t * (t * (h : Γ) * t⁻¹) * t⁻¹ = (t * t) * h * (t * t)⁻¹; group)
  have hPs : Commute P (r s) := by
    have h1 := hP' s
    rw [hcs'] at h1
    show P * r s = r s * P
    calc P * r s = P * r s * P⁻¹ * P := by group
      _ = r s * P := by rw [← h1]
  have E : ∀ h, r s * r h = P * (P * r h * P⁻¹) * P⁻¹ * r s := by
    intro h
    have h1 := hP' (c h)
    rw [hcc, hP' h, map_mul, map_mul, map_inv] at h1
    rw [← h1]
    group
  have hCP : Commute (P⁻¹ * P⁻¹ * r s) P := by
    show P⁻¹ * P⁻¹ * r s * P = P * (P⁻¹ * P⁻¹ * r s)
    rw [mul_assoc, ← hPs.eq]
    group
  have hCr : ∀ h, Commute (P⁻¹ * P⁻¹ * r s) (r h) := by
    intro h
    show P⁻¹ * P⁻¹ * r s * r h = r h * (P⁻¹ * P⁻¹ * r s)
    rw [mul_assoc, E h]
    group
  have hval : ∀ x y : GL (Fin n) k, Commute x y →
      Commute (x : Matrix (Fin n) (Fin n) k) (y : Matrix (Fin n) (Fin n) k) := fun x y hxy => by
    show (x : Matrix (Fin n) (Fin n) k) * y = y * x
    rw [← Units.val_mul, ← Units.val_mul, hxy.eq]
  have hunit : ∀ x y : GL (Fin n) k,
      Commute (x : Matrix (Fin n) (Fin n) k) (y : Matrix (Fin n) (Fin n) k) → Commute x y :=
    fun x y hxy => show x * y = y * x from Units.ext (by rw [Units.val_mul, Units.val_mul]; exact hxy.eq)
  obtain ⟨D, hDD, hDc⟩ := exists_sqrt_commute_of_isUnit_det
    ((P⁻¹ * P⁻¹ * r s : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) (Matrix.isUnits_det_units _)
  have hDinv : Commute D (((P⁻¹ * P⁻¹ * r s)⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) := by
    refine hDc _ ?_
    show _ * _ = _ * _
    rw [Units.mul_inv, Units.inv_mul]
  let Dg : GL (Fin n) k :=
    ⟨D, D * (((P⁻¹ * P⁻¹ * r s)⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k),
      by rw [← mul_assoc, hDD, Units.mul_inv],
      by rw [mul_assoc, ← hDinv.eq, ← mul_assoc, hDD, Units.mul_inv]⟩
  have hDgP : Commute Dg P := hunit _ _ (hDc _ (hval _ _ hCP))
  have hDgr : ∀ h, Commute Dg (r h) := fun h => hunit _ _ (hDc _ (hval _ _ (hCr h)))
  have hDgD : Dg * Dg = P⁻¹ * P⁻¹ * r s := Units.ext (by rw [Units.val_mul]; exact hDD)
  set B : GL (Fin n) k := P * Dg with hB
  have hBB : B * B = r s := by
    calc P * Dg * (P * Dg) = P * (Dg * P) * Dg := by group
      _ = P * (P * Dg) * Dg := by rw [hDgP.eq]
      _ = P * P * (Dg * Dg) := by group
      _ = r s := by rw [hDgD]; group
  have hBr : ∀ h, B * r h = r (c h) * B := fun h => by
    rw [hP' h]
    calc P * Dg * r h = P * (Dg * r h) := by group
      _ = P * (r h * Dg) := by rw [(hDgr h).eq]
      _ = P * r h * P⁻¹ * (P * Dg) := by group
  let f : Γ → GL (Fin n) k := fun x => if hx : x ∈ η.ker then r ⟨x, hx⟩ else 1
  have hf : ∀ x (hx : η x = 1), f x = r ⟨x, MonoidHom.mem_ker.2 hx⟩ := fun x hx => dif_pos _
  have hfm : ∀ x y, η x = 1 → η y = 1 → f (x * y) = f x * f y := by
    intro x y hx hy
    have hxy : η (x * y) = 1 := by rw [map_mul, hx, hy, one_mul]
    rw [hf x hx, hf y hy, hf (x * y) hxy]
    exact map_mul r ⟨x, MonoidHom.mem_ker.2 hx⟩ ⟨y, MonoidHom.mem_ker.2 hy⟩
  have hfB : ∀ x, η x = 1 → B * f x = f (t * x * t⁻¹) * B := by
    intro x hx
    rw [hf x hx, hf _ (hmem x hx)]
    exact hBr _
  have hfs : B * B = f (t * t) := by rw [hBB, hf (t * t) htt]
  let F : Γ → GL (Fin n) k := fun g => if η g = 1 then f g else f (g * t⁻¹) * B
  have hF1 : ∀ g, η g = 1 → F g = f g := fun g hg => if_pos hg
  have hF2 : ∀ g, η g = -1 → F g = f (g * t⁻¹) * B := fun g hg => if_neg (by rw [hg]; decide)
  let ρ : Γ →* GL (Fin n) k :=
    { toFun := F
      map_one' := by
        rw [hF1 1 (map_one η), hf 1 (map_one η)]
        exact map_one r
      map_mul' := by
        intro g₁ g₂
        rcases hη g₁ with h₁ | h₁ <;> rcases hη g₂ with h₂ | h₂
        · rw [hF1 _ (by rw [map_mul, h₁, h₂, one_mul]), hF1 _ h₁, hF1 _ h₂, hfm _ _ h₁ h₂]
        · rw [hF2 _ (by rw [map_mul, h₁, h₂, one_mul]), hF1 _ h₁, hF2 _ h₂,
            show g₁ * g₂ * t⁻¹ = g₁ * (g₂ * t⁻¹) by group, hfm _ _ h₁ (hneg _ h₂), mul_assoc]
        · rw [hF2 _ (by rw [map_mul, h₁, h₂, mul_one]), hF2 _ h₁, hF1 _ h₂,
            mul_assoc (f (g₁ * t⁻¹)), hfB _ h₂, ← mul_assoc (f (g₁ * t⁻¹)), ← hfm _ _ (hneg _ h₁) (hmem _ h₂),
            show g₁ * t⁻¹ * (t * g₂ * t⁻¹) = g₁ * g₂ * t⁻¹ by group]
        · rw [hF1 _ (by rw [map_mul, h₁, h₂, neg_mul_neg, one_mul]), hF2 _ h₁, hF2 _ h₂,
            show f (g₁ * t⁻¹) * B * (f (g₂ * t⁻¹) * B) = f (g₁ * t⁻¹) * (B * f (g₂ * t⁻¹)) * B by
              simp only [mul_assoc],
            hfB _ (hneg _ h₂),
            show f (g₁ * t⁻¹) * (f (t * (g₂ * t⁻¹) * t⁻¹) * B) * B =
              f (g₁ * t⁻¹) * f (t * (g₂ * t⁻¹) * t⁻¹) * (B * B) by simp only [mul_assoc],
            hfs, ← hfm _ _ (hneg _ h₁) (hmem _ (hneg _ h₂)),
            ← hfm _ _ (by rw [map_mul, hneg _ h₁, hmem _ (hneg _ h₂), one_mul]) htt,
            show g₁ * t⁻¹ * (t * (g₂ * t⁻¹) * t⁻¹) * (t * t) = g₁ * g₂ by group] }
  have hρr : ∀ h : η.ker, ρ h = r h := fun h => by
    show F h = r h
    rw [hF1 _ (MonoidHom.mem_ker.1 h.2), hf _ (MonoidHom.mem_ker.1 h.2)]
  have hfc : ContinuousOn f (η.ker : Set Γ) := by
    rw [continuousOn_iff_continuous_restrict]
    exact hr.congr fun x => (dif_pos x.2 : f (x : Γ) = r ⟨x, x.2⟩).symm
  have hcont : Continuous ρ := by
    refine continuous_of_continuousAt_one ρ ?_
    have hnhds : (η.ker : Set Γ) ∈ nhds (1 : Γ) := hH.mem_nhds (one_mem η.ker)
    refine (hfc.continuousAt hnhds).congr ?_
    filter_upwards [hnhds] with x hx
    exact (hF1 x (MonoidHom.mem_ker.1 hx)).symm
  have hcomp : ρ.comp η.ker.subtype = r := MonoidHom.ext hρr
  refine ⟨ρ, hcont, _root_.GlobalTheory.IndexTwoExt.isSSRep_of_ker η t ht ρ ?_, hρr⟩
  rw [hcomp]
  exact hrss
end _root_.GlobalTheory.IndexTwoExt
end GlobalTheory.IndexTwoExt
