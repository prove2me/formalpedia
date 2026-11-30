-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.modelMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:22:58.198336+00:00
-- url     : https://prove2.me/submissions/834aec28-7db5-493f-9b77-2dbcd96c13ec

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_46.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_ModelMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob
open Loc Matrix QuadraticAlgebra
section Generic
variable {K : Type} [Field K] {Δ τ : K}
private lemma sigL_add (x y : EL Δ τ) : sigL (x + y) = sigL x + sigL y := by
  ext <;> simp [sigL]
private lemma sigL_smul (a : Lsq K Δ) (x : EL Δ τ) : sigL (a • x) = star a • sigL x := by
  ext <;> simp [sigL]
private lemma star_smulE (a : Lsq K Δ) (x : EL Δ τ) : star (a • x) = a • star x := by
  ext <;> simp <;> ring
private lemma herm_add_left (c : K) (m : EL Δ τ) (x x' y : Sp Δ τ) :
    herm c m (x + x') y = herm c m x y + herm c m x' y := by
  simp only [herm, Prod.fst_add, Prod.snd_add, mul_add, add_mul, map_add]
  ring
private lemma herm_smul_left (c : K) (m : EL Δ τ) (a : Lsq K Δ) (x y : Sp Δ τ) :
    herm c m (a • x) y = a * herm c m x y := by
  have e : m * a • x.2 * star (sigL y.2) = a • (m * x.2 * star (sigL y.2)) := by
    simp only [mul_smul_comm, smul_mul_assoc]
  simp only [herm, Prod.smul_fst, Prod.smul_snd, e, map_smul, smul_eq_mul]
  ring
private lemma herm_add_right (c : K) (m : EL Δ τ) (x y y' : Sp Δ τ) :
    herm c m x (y + y') = herm c m x y + herm c m x y' := by
  simp only [herm, Prod.fst_add, Prod.snd_add, sigL_add, star_add, mul_add, add_mul, map_add]
  ring
private lemma herm_smul_right (c : K) (m : EL Δ τ) (a : Lsq K Δ) (x y : Sp Δ τ) :
    herm c m x (a • y) = star a * herm c m x y := by
  have e : m * x.2 * star (sigL (a • y.2)) = star a • (m * x.2 * star (sigL y.2)) := by
    rw [sigL_smul, star_smulE, mul_smul_comm]
  simp only [herm, Prod.smul_fst, Prod.smul_snd, e, map_smul, smul_eq_mul, star_smul, star_mul']
  ring
private lemma semi_add (d : EL Δ τ) (x y : Sp Δ τ) : semi d (x + y) = semi d x + semi d y := by
  simp [semi, sigL_add, mul_add]
private lemma semi_smul (d : EL Δ τ) (a : Lsq K Δ) (x : Sp Δ τ) : semi d (a • x) = star a • semi d x := by
  simp [semi, sigL_smul, mul_smul_comm]
end Generic
section Torus
variable {K : Type} [Field K] {Δ τ : K}
end Torus
section Nat
variable {K K' : Type} [Field K] [Field K'] (f : K →+* K') {Δ τ : K}
private lemma lmap_alg (r : K) : lmap f Δ (algebraMap K (Lsq K Δ) r) = algebraMap K' (Lsq K' (f Δ)) (f r) := by
  ext <;> simp [lmap]
private lemma lmap_star (x : Lsq K Δ) : lmap f Δ (star x) = star (lmap f Δ x) := by
  ext <;> simp [lmap]
private lemma elmap_mul (x y : EL Δ τ) : elmap f (x * y) = elmap f x * elmap f y := by
  ext <;> simp [elmap, lmap_alg]
private lemma elmap_sigL (x : EL Δ τ) : elmap f (sigL x) = sigL (elmap f x) := by
  ext <;> simp [elmap, sigL, lmap_star]
private lemma elmap_star (x : EL Δ τ) : elmap f (star x) = star (elmap f x) := by
  ext <;> simp [elmap, lmap_alg]
private lemma elmap_ofE (x : Etau K τ) : elmap f (ofE Δ x) = ofE (f Δ) (emap f τ x) := by
  ext <;> simp [elmap, ofE, emap, lmap_alg]
private lemma elmap_one : elmap f (1 : EL Δ τ) = 1 := by
  ext <;> simp [elmap, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
private lemma lmap_trace (x : EL Δ τ) : lmap f Δ (trace x) = trace (elmap f x) := by
  have e : lmap f Δ 2 = 2 := map_ofNat _ 2
  simp [trace_def, elmap, lmap_alg, e]
private lemma emap_star (x : Etau K τ) : emap f τ (star x) = star (emap f τ x) := by
  ext <;> simp [emap]
private lemma emap_omega : emap f τ (ω : Etau K τ) = ω := by
  ext <;> simp [emap]
private lemma herm_spm (c : K) (m : EL Δ τ) (x y : Sp Δ τ) :
    herm (f c) (elmap f m) (spm f x) (spm f y) = lmap f Δ (herm c m x y) := by
  simp only [herm, spm, map_add, map_mul, lmap_alg, lmap_star, lmap_trace, elmap_mul, elmap_star, elmap_sigL]
private lemma semi_spm (d : EL Δ τ) (x : Sp Δ τ) : semi (elmap f d) (spm f x) = spm f (semi d x) := by
  simp only [semi, spm, lmap_star, elmap_mul, elmap_sigL]
private lemma quo_emap (z : (Etau K τ)ˣ) (z' : (Etau K' (f τ))ˣ) (h : (z' : Etau K' (f τ)) = emap f τ z) :
    quo z' = emap f τ (quo z) := by
  have e : ((z'⁻¹ : (Etau K' (f τ))ˣ) : Etau K' (f τ)) = emap f τ ((z⁻¹ : (Etau K τ)ˣ) : Etau K τ) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [h, ← map_mul]
    simp
  simp only [quo, e, h, map_mul, emap_star]
private lemma tor_spm (z : (Etau K τ)ˣ) (z' : (Etau K' (f τ))ˣ) (h : (z' : Etau K' (f τ)) = emap f τ z) (x : Sp Δ τ) :
    tor (f Δ) z' (spm f x) = spm f (tor Δ z x) := by
  simp only [tor, spm, elmap_mul, elmap_ofE, quo_emap f z z' h]
private lemma sp_ind {p : Sp (f Δ) (f τ) → Prop} (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (a : Lsq K' (f Δ)) x, p x → p (a • x)) (h : ∀ x : Sp Δ τ, p (spm f x)) (x : Sp (f Δ) (f τ)) : p x := by
  have e : x = x.1 • spm f ((1, 0) : Sp Δ τ) + (x.2.re • spm f ((0, 1) : Sp Δ τ) + x.2.im • spm f ((0, ω) : Sp Δ τ)) := by
    refine Prod.ext ?_ (QuadraticAlgebra.ext ?_ ?_) <;>
      simp [spm, elmap, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  rw [e]
  exact hadd _ _ (hsmul _ _ (h _)) (hadd _ _ (hsmul _ _ (h _)) (hsmul _ _ (h _)))
private lemma isDat_map {c : K} {d m : EL Δ τ} (h : IsDat c d m) : IsDat (f c) (elmap f d) (elmap f m) where
  reg := by
    rw [show f τ ^ 2 - 4 = f (τ ^ 2 - 4) by rw [map_sub, map_pow, map_ofNat]]
    exact (map_ne_zero f).2 h.reg
  c_ne := (map_ne_zero f).2 h.c_ne
  d_norm := by
    rw [← elmap_sigL, ← elmap_mul, h.d_norm, elmap_ofE, emap_omega]
  m_unit := by
    obtain ⟨u, hu⟩ := h.m_unit
    have e1 : (u : EL Δ τ) * ((u⁻¹ : (EL Δ τ)ˣ) : EL Δ τ) = 1 := by simp
    have e2 := congrArg (elmap f) e1
    rw [elmap_mul, elmap_one, hu] at e2
    exact IsUnit.of_mul_eq_one _ e2
  m_star := by
    rw [← elmap_sigL, ← elmap_star, h.m_star]
  m_sig := by
    rw [← elmap_sigL, h.m_sig, ← elmap_sigL, ← elmap_star, elmap_mul, elmap_mul]
end Nat
section Main
variable {K K' : Type} [Field K] [Field K'] (f : K →+* K') {Δ τ : K}
private lemma cdE_spm (x : Sp Δ τ) : cdE (f Δ) (f τ) (spm f x) = lmap f Δ ∘ cdE Δ τ x := by
  funext i; fin_cases i <;> simp [cdE, spm, elmap]
private lemma mA_mulVec (P : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ)) (x : Sp Δ τ) : mA P *ᵥ cdE Δ τ x = P x := by
  simp [mA, LinearMap.toMatrix'_mulVec]
private lemma mapP_spm (P : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ)) (x : Sp Δ τ) :
    mapP f P (spm f x) = lmap f Δ ∘ P x := by
  have e : mapP f P (spm f x) = (mA P).map (lmap f Δ) *ᵥ cdE (f Δ) (f τ) (spm f x) := rfl
  rw [e, cdE_spm, ← mA_mulVec P x]
  funext i
  exact (RingHom.map_mulVec (lmap f Δ) (mA P) _ i).symm
private lemma map_mulVec' (M : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) (u : Fin 3 → Lsq K Δ) :
    lmap f Δ ∘ (M *ᵥ u) = M.map (lmap f Δ) *ᵥ (lmap f Δ ∘ u) := by
  funext i
  exact RingHom.map_mulVec (lmap f Δ) M u i
private lemma form_map {c : K} {m : EL Δ τ} (P : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ))
    (hP : ∀ x y, herm c m x y = ∑ i, P x i * star (P y i)) (x y : Sp (f Δ) (f τ)) :
    herm (f c) (elmap f m) x y = ∑ i, mapP f P x i * star (mapP f P y i) := by
  revert y
  refine sp_ind f (p := fun x => ∀ y, herm (f c) (elmap f m) x y = ∑ i, mapP f P x i * star (mapP f P y i)) ?_ ?_ ?_ x
  · intro x x' hx hx' y
    simp only [herm_add_left, hx, hx', map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · intro a x hx y
    simp only [herm_smul_left, hx, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  · intro x y
    refine sp_ind f (p := fun y => herm (f c) (elmap f m) (spm f x) y = ∑ i, mapP f P (spm f x) i * star (mapP f P y i)) ?_ ?_ ?_ y
    · intro y y' hy hy'
      simp only [herm_add_right, hy, hy', map_add, Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]
    · intro a y hy
      rw [herm_smul_right, hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, star_mul']
      ring
    · intro y
      rw [herm_spm, hP, map_sum]
      simp only [map_mul, lmap_star, mapP_spm, Function.comp_apply]
private lemma semi_map {d : EL Δ τ} {δ : Matrix (Fin 3) (Fin 3) (Lsq K Δ)} (P : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ))
    (hP : ∀ x, P (semi d x) = δ *ᵥ star (P x)) (x : Sp (f Δ) (f τ)) :
    mapP f P (semi (elmap f d) x) = δ.map (lmap f Δ) *ᵥ star (mapP f P x) := by
  refine sp_ind f (p := fun x => mapP f P (semi (elmap f d) x) = δ.map (lmap f Δ) *ᵥ star (mapP f P x)) ?_ ?_ ?_ x
  · intro x y hx hy
    rw [semi_add, map_add, hx, hy, map_add, star_add, Matrix.mulVec_add]
  · intro a x hx
    rw [semi_smul, map_smul, hx, map_smul, star_smul, Matrix.mulVec_smul]
  · intro x
    rw [semi_spm, mapP_spm, hP, map_mulVec', mapP_spm]
    congr 1
    funext i
    simp [lmap_star]
end Main
private theorem model_map_exists : ModelMap := by
  intro K K' _ _ f Δ τ c d m hD
  refine ⟨isDat_map f hD, fun δ ι P hM δ' hδ => ?_⟩
  have hf := form_map f P hM.form
  refine ⟨torHom _ hf, mapP f P, ⟨hf, fun x => ?_, fun z x => ?_⟩, fun z z' h => ?_⟩
  · rw [hδ]
    exact semi_map f P hM.semi x
  · change _ = mtor (mapP f P) z *ᵥ _
    rw [mtor_mulVec, LinearEquiv.symm_apply_apply]
  · change mtor (mapP f P) z' = _
    apply Matrix.ext_of_mulVec_single
    intro j
    have hs : mapP f P (spm f (P.symm (Pi.single j 1))) = Pi.single j 1 := by
      rw [mapP_spm, LinearEquiv.apply_symm_apply]
      funext k
      simp [Pi.single_apply, apply_ite (lmap f Δ)]
    rw [← hs, mtor_mulVec, LinearEquiv.symm_apply_apply, tor_spm f z z' h, mapP_spm, hM.tor, map_mulVec', ← mapP_spm]
end UpperTheory.V.Z.Sym.Glob
end
end

set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution :
    UpperTheory.V.Z.Sym.Glob.ModelMap := UpperTheory.V.Z.Sym.Glob.model_map_exists
end UpperTheory.V.Z.Sym.Glob
