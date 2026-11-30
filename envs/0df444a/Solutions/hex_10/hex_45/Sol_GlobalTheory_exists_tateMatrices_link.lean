-- Prove2me | solution 1 for GlobalTheory.exists_tateMatrices_link
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:06:06.298102+00:00
-- url     : https://prove2.me/submissions/7888f07e-bbfd-4751-8c2d-ff3eb0e02921

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_75.hex_83.Def_ReciprocityTheory_DualLattices_CharR
import Definitions.hex_8c.hex_72.Def_ReciprocityTheory_DualLattices_SubMemSpan
import Definitions.hex_ac.hex_67.Def_ReciprocityTheory_DualLattices_ThmAAll
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_db.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsTateMatricesLink
import Theorems.hex_e0.hex_d8.Thm_GlobalTheory_TateMatrices_pairing_sum_left
import Theorems.hex_a4.hex_38.Thm_GlobalTheory_TateMatrices_pairing_sum_right
import Theorems.hex_ea.hex_9e.Thm_GlobalTheory_TateMatrices_ev_expand
import Theorems.hex_eb.hex_c7.Thm_GlobalTheory_TateMatrices_map_eq_val
import Theorems.hex_18.hex_89.Thm_GlobalTheory_TateMatrices_toZMod_val_smul
import Theorems.hex_b9.hex_56.Thm_GlobalTheory_TateMatrices_val_add_smul
import Theorems.hex_45.hex_e2.Thm_GlobalTheory_TateMatrices_val_mul_smul
import Theorems.hex_58.hex_88.Thm_GlobalTheory_TateMatrices_eq_of_zeta_pow
import Theorems.hex_04.hex_2a.Thm_GlobalTheory_TateMatrices_height_eq
import Theorems.hex_71.hex_28.Thm_GlobalTheory_TateMatrices_padicExtension_tmul
import Theorems.hex_af.hex_e4.Thm_ReciprocityTheory_PGsh_ATower_char_R
import Theorems.hex_06.hex_b3.Thm_ReciprocityTheory_PGsh_BX_pairing_unique
import Theorems.hex_9a.hex_b9.Thm_ReciprocityTheory_PGsh_FP_ext
import Theorems.hex_3b.hex_7a.Thm_ReciprocityTheory_PGsh_OAdj_pairing_of
import Theorems.hex_6a.hex_fe.Thm_ReciprocityTheory_PGsh_bx_towerPairing
import Theorems.hex_ff.hex_59.Thm_ReciprocityTheory_PGsh_lim
import Theorems.hex_05.hex_d0.Thm_ReciprocityTheory_PGsh_pairingProperties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Matrix ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Be2
noncomputable section
open GlobalTheory
open TensorProduct IsLocalRing Matrix CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2 ReciprocityTheory.ChartRestriction.G.Chart
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open TateMatrices
namespace GlobalTheory
theorem _root_.solution :
  (∀ (p : ℕ) [Fact p.Prime] (κ Γ : Type) [Fintype κ] [DecidableEq κ] [AddCommGroup Γ] (τ : κ → ℕ → Γ),
    (∀ i n, (p ^ (n + 1)) • τ i n = 0) → (∀ i n, τ i n = p • τ i (n + 1)) →
    (∀ x : Γ, p • x = 0 → ∃! t : κ → ZMod p, x = ∑ j, (t j).val • τ j 0) →
    (∀ n (x : Γ), (p ^ (n + 1)) • x = 0 → ∃! t : κ → ZMod (p ^ (n + 1)), x = ∑ j, (t j).val • τ j n) ∧
    ∃ ρ : AddMonoid.End Γ →+* Matrix κ κ ℤ_[p], ∀ (f : AddMonoid.End Γ) j n,
      f (τ j n) = ∑ k, (PadicInt.toZModPow (n + 1) (ρ f k j)).val • τ k n) →
  (∀ {R₀ : Type} [CommRing R₀] {p : ℕ} [Fact p.Prime] {g : ℕ} (B : BX R₀) (Tw : ATowerL R₀ p) [IsDomain (Tw.O : Type)] [Algebra ℤ_[p] (Tw.O : Type)],
    (∀ n, RingHom.ker (Tw.q n).1 = Ideal.span {((p : ℕ) : (Tw.O : Type)) ^ (n + 1)}) →
    (∀ n, IsPrimitiveRoot (Tw.ζ n) (p ^ (n + 1))) → (∀ n, Tw.ζ (n + 1) ^ p = Tw.ζ n) →
    ∀ τ : Ix g → ℕ → B.G Tw.O, (∀ i n, (p ^ (n + 1)) • τ i n = 0) → (∀ i n, τ i n = p • τ i (n + 1)) →
    (∀ x : B.G Tw.O, p • x = 0 → ∃! t : Ix g → ZMod p, x = ptOf B τ t) →
    (∀ x : B.G Tw.O, p • x = 0 → (∀ y : B.G Tw.O, p • y = 0 → B.IsPairing p x y 1) → x = 0) →
    ∃ E : Matrix (Ix g) (Ix g) ℤ_[p], (Eᵀ = -E ∧ ∀ i, E i i = 0) ∧ IsUnit E.det ∧
      ∀ i j n, B.IsPairing (p ^ (n + 1)) (τ i n) (τ j n) (Tw.ζ n ^ (PadicInt.toZModPow (n + 1) (E i j)).val)) →
  (∀ {R₀ : Type} [CommRing R₀] {g : ℕ} (B : BX R₀) (O : LAlg R₀) (gb : Module.Basis (Fin g) R₀ B.gg) (O₀ : Type) [CommRing O₀] (f : O₀ → OEnd B O) (p : ℕ) [Fact p.Prime] [Algebra ℤ_[p] (O : Type)] (dL : O₀ →+* Matrix (Fin g) (Fin g) (O : Type)),
    Function.Surjective (algebraMap R₀ (O : Type)) → (∀ {R : LAlg R₀} (s : LHom O R) (x : B.G R), (f 1).f s x = x ∧ ∀ a b, (f (a + b)).f s x = (f a).f s x + (f b).f s x ∧
      (f (a * b)).f s x = (f a).f s ((f b).f s x)) →
    (∀ a {R S : LAlg R₀} (s : LHom O R) (π : LHom R S) (hπ : π.SqZero) (l : Fin g) (i : π.ker) (m : Fin g → π.ker),
      (∀ k, (m k : (R : Type)) = s.1 (dL a k l) * i) →
      (f a).f s (B.tg π hπ (gb l ⊗ₜ[R₀] i)) = B.tg π hπ (∑ k, gb k ⊗ₜ[R₀] m k)) →
    ∃ (A : OAct B O p (ℤ_[p] ⊗[ℤ] O₀)) (ρL : ℤ_[p] ⊗[ℤ] O₀ →+* Matrix (Fin g) (Fin g) (O : Type)),
      (∀ c a, ρL (c ⊗ₜ[ℤ] a) = algebraMap ℤ_[p] (O : Type) c • dL a) ∧
      (∀ a k l, ρL a k l = algebraMap R₀ (O : Type) (gb.repr (A.actL a (gb l)) k)) ∧
      ∀ c a (S : LAlg R₀) (s : LHom O S) (x : torP B p S), (A.act (c ⊗ₜ[ℤ] a) S s x : B.G S) = (PadicInt.toZMod c).val • (f a).f s x) →
  (∀ {R₀ : Type} [CommRing R₀] {p : ℕ} [Fact p.Prime] {g : ℕ} (B : BX R₀) (Tw : ATowerL R₀ p) [IsDomain (Tw.O : Type)] [Algebra ℤ_[p] (Tw.O : Type)] (Dt : DualTower Tw) (gb : Module.Basis (Fin g) R₀ B.gg)
    (O₀ : Type) [CommRing O₀] (cj : O₀ ≃ₐ[ℤ] O₀) (Ad : O₀ → OAdj B Tw.O) (dL : O₀ →+* Matrix (Fin g) (Fin g) (Tw.O : Type)),
    Function.Surjective (algebraMap R₀ (Tw.O : Type)) →
    (∀ a, (Ad a).ab = (Ad (cj a)).a) → (∀ a, cj (cj a) = a) →
    (∀ {R : LAlg R₀} (s : LHom Tw.O R) (x : B.G R), (Ad 1).a.f s x = x ∧ ∀ a b, (Ad (a + b)).a.f s x = (Ad a).a.f s x + (Ad b).a.f s x ∧
      (Ad (a * b)).a.f s x = (Ad a).a.f s ((Ad b).a.f s x)) →
    (∀ a {R S : LAlg R₀} (s : LHom Tw.O R) (π : LHom R S) (hπ : π.SqZero) (l : Fin g) (i : π.ker) (m : Fin g → π.ker),
      (∀ k, (m k : (R : Type)) = s.1 (dL a k l) * i) →
      (Ad a).a.f s (B.tg π hπ (gb l ⊗ₜ[R₀] i)) = B.tg π hπ (∑ k, gb k ⊗ₜ[R₀] m k)) →
    (∀ n, RingHom.ker (Tw.q n).1 = Ideal.span {((p : ℕ) : (Tw.O : Type)) ^ (n + 1)}) →
    (∀ n, IsPrimitiveRoot (Tw.ζ n) (p ^ (n + 1))) → (∀ n, Tw.ζ (n + 1) ^ p = Tw.ζ n) →
    ∀ τ : Ix g → ℕ → B.G Tw.O, (∀ i n, (p ^ (n + 1)) • τ i n = 0) → (∀ i n, τ i n = p • τ i (n + 1)) →
    (∀ x : B.G Tw.O, p • x = 0 → ∃! t : Ix g → ZMod p, x = ptOf B τ t) →
    (∀ x : B.G Tw.O, p • x = 0 → (∀ y : B.G Tw.O, p • y = 0 → B.IsPairing p x y 1) → x = 0) →
    ∃ (A : OAct B Tw.O p (ℤ_[p] ⊗[ℤ] O₀))
      (H : HodgeTateData p g (Tw.O : Type) (ℤ_[p] ⊗[ℤ] O₀) (Algebra.TensorProduct.congr (AlgEquiv.refl : ℤ_[p] ≃ₐ[ℤ_[p]] ℤ_[p]) cj) Tw.c)
      (L : Link B Tw Dt H gb A), H.P = 0 ∧ H.PL = 0 ∧ L.τ = τ ∧ (∀ a, H.ρL (1 ⊗ₜ[ℤ] a) = dL a) ∧
      ∀ a j n, (Ad a).a.f (LHom.id Tw.O) (τ j n) = ∑ k, (PadicInt.toZModPow (n + 1) (H.ρ (1 ⊗ₜ[ℤ] a) k j)).val • τ k n) := by
  intro hTate hGram hAct R₀ _ p _ g B Tw _ _ Dt gb O₀ _ cj Ad dL hsurj hab hcj hAd hdL hker hprim
    hζ τ hτ hτp hbas hperf
  classical
  obtain ⟨E, hEalt, hEdet, hE⟩ := hGram B Tw hker hprim hζ τ hτ hτp hbas hperf
  obtain ⟨A, ρL, hρL, hρLs, hAa⟩ := hAct B Tw.O gb O₀ (fun a => (Ad a).a) p dL hsurj hAd hdL
  obtain ⟨-, ρE, hρE⟩ := hTate p (Ix g) (B.G Tw.O) τ hτ hτp hbas
  obtain ⟨ht, bt, hht, hbt⟩ := lim B (pairingProperties B) Tw Dt (Ix g) τ hτ hτp
  let ρ₀ : O₀ →+* Matrix (Ix g) (Ix g) ℤ_[p] := ρE.comp (pointAction (fun a => (Ad a).a) hAd)
  have hρ₀ : ∀ a j n, (Ad a).a.f (LHom.id Tw.O) (τ j n) =
      ∑ k, (PadicInt.toZModPow (n + 1) (ρ₀ a k j)).val • τ k n := fun a j n =>
    hρE (pointAction (fun a => (Ad a).a) hAd a) j n
  have hτ0 : ∀ j, p • τ j 0 = 0 := fun j => by
    have h := hτ j 0
    rwa [zero_add, pow_one] at h
  have hEspec : ∀ i j n, ∃ k : ℕ, (Tw.q n).1 (algebraMap ℤ_[p] (Tw.O : Type) (E i j)) = k ∧
      B.IsPairing (p ^ (n + 1)) (τ i n) (τ j n) (Tw.ζ n ^ k) := fun i j n =>
    ⟨_, map_eq_val (((Tw.q n).1 : (Tw.O : Type) →+* (Tw.R n : Type)).comp
        (algebraMap ℤ_[p] (Tw.O : Type))) (n + 1) (by exact_mod_cast Tw.toATower.char_R n) (E i j),
      hE i j n⟩
  have hinv₀ : ∀ a, (ρ₀ a)ᵀ * E = E * ρ₀ (cj a) := by
    intro a
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine eq_of_zeta_pow Tw.ζ hprim _ _ _ _ fun n => ?_
    have h1 := pairing_sum_left B Finset.univ (p ^ (n + 1)) (fun k => τ k n) (τ j n) (Tw.ζ n)
      (fun k => (PadicInt.toZModPow (n + 1) (ρ₀ a k i)).val) _ (hτ j n) (fun k => hE k j n)
    have h2 := pairing_sum_right B Finset.univ (p ^ (n + 1)) (fun k => τ k n) (τ i n) (Tw.ζ n)
      (fun k => (PadicInt.toZModPow (n + 1) (ρ₀ (cj a) k j)).val) _ (hτ i n) (fun k => hE i k n)
    rw [← hρ₀] at h1 h2
    have h3 := (Ad a).pairing_of _ _ _ _ _ (hτ i n) h1
    rw [hab a] at h3
    exact B.pairing_unique _ _ _ _ _ h3 h2
  let Ht : Matrix (Fin g) (Ix g) (Tw.O : Type) := Matrix.of fun k i => ht i (gb k)
  let Bt : Matrix (Fin g) (Ix g) (Tw.O : Type) := Matrix.of fun k i =>
    (Module.Basis.baseChange (Tw.O : Type) gb).repr
      (TensorProduct.comm R₀ B.gg (Tw.O : Type) (bt i)) k
  have hHt₀ : ∀ a, Ht * (ρ₀ a).map (algebraMap ℤ_[p] (Tw.O : Type)) = (dL (cj a))ᵀ * Ht := by
    intro a
    ext l j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Ht, Matrix.of_apply]
    refine height_eq B Tw.toATower Dt.Dp gb (Ad a) (dL (cj a)) ?_ τ hτ ht hht j _ (hρ₀ a j) l
    intro R S s π hπ l i m h
    rw [hab a]
    exact hdL (cj a) s π hπ l i m h
  let H : HodgeTateData p g (Tw.O : Type) (ℤ_[p] ⊗[ℤ] O₀)
      (Algebra.TensorProduct.congr (AlgEquiv.refl : ℤ_[p] ≃ₐ[ℤ_[p]] ℤ_[p]) cj) Tw.c :=
    { ρ := padicExtension ρ₀
      ρL := ρL
      P := 0
      PL := 0
      E := E
      E_alternating := hEalt
      isUnit_det_E := hEdet
      E_equivariant := fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul c a =>
          rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
            padicExtension_tmul, padicExtension_tmul, Matrix.transpose_smul, Matrix.smul_mul,
            Matrix.mul_smul, hinv₀]
          rfl
        | add a b ha hb =>
          rw [map_add, map_add, map_add, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, ha, hb]
      projectors := by simp
      Ht := Ht
      Bt := Bt
      Ht_equivariant := ⟨fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul c a =>
          rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
            padicExtension_tmul, hρL, Matrix.transpose_smul, Matrix.smul_mul]
          have e : (c • ρ₀ a).map (algebraMap ℤ_[p] (Tw.O : Type)) =
              algebraMap ℤ_[p] (Tw.O : Type) c • (ρ₀ a).map (algebraMap ℤ_[p] (Tw.O : Type)) := by
            ext i j; simp
          rw [e, Matrix.mul_smul, hHt₀]
          rfl
        | add a b ha hb =>
          rw [map_add, map_add, map_add, Matrix.transpose_add, Matrix.add_mul,
            Matrix.map_add _ (map_add _), Matrix.mul_add, ha, hb], by simp⟩
      form_eq_alt := by
        ext i j
        have h4 := bx_towerPairing B Tw.toATower Dt.Dp (Ix g) τ
          (fun i j => algebraMap ℤ_[p] (Tw.O : Type) (E i j)) ht bt hEspec hht hbt i j
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
          Matrix.map_apply, smul_eq_mul, Ht, Bt, Matrix.of_apply]
        rw [h4, ev_expand B gb, ev_expand B gb]
        simp only [mul_comm] }
  let L : Link B Tw Dt H gb A :=
    { τ := τ
      τ_tors := hτ
      τ_compat := hτp
      τ_basis := by
        rw [Function.bijective_iff_existsUnique]
        intro x
        simpa only [Subtype.ext_iff, eq_comm] using hbas x.1 x.2
      ht := ht
      bt := bt
      ht_spec := hht
      bt_spec := hbt
      Ht_eq := fun _ _ => rfl
      Bt_eq := fun _ _ => rfl
      E_spec := hEspec
      ρ_spec := fun a j => by
        change _ = ∑ k, (PadicInt.toZMod (padicExtension ρ₀ a k j)).val • τ k 0
        induction a using TensorProduct.induction_on with
        | zero =>
          have h := hAa 0 0 Tw.O (LHom.id Tw.O) ⟨τ j 0, (mem_torP B p _).2 (hτ0 j)⟩
          rw [TensorProduct.zero_tmul] at h
          rw [h]
          simp
        | tmul c a =>
          rw [hAa, padicExtension_tmul, hρ₀, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.smul_apply, smul_eq_mul, map_mul, val_mul_smul _ _ _ (hτ0 k),
            toZMod_val_smul (ρ₀ a k j) _ (hτ0 k)]
        | add a b ha hb =>
          rw [A.act_add, AddSubgroup.coe_add, ha, hb, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_add, Matrix.add_apply, map_add, val_add_smul _ _ _ (hτ0 k)]
      ρL_spec := hρLs }
  refine ⟨A, H, L, rfl, rfl, rfl, fun a => ?_, fun a j n => ?_⟩
  · change ρL _ = _
    rw [hρL, map_one, one_smul]
  · change _ = ∑ k, (PadicInt.toZModPow (n + 1) (padicExtension ρ₀ (1 ⊗ₜ[ℤ] a) k j)).val • τ k n
    rw [padicExtension_tmul, one_smul, hρ₀]
end GlobalTheory
