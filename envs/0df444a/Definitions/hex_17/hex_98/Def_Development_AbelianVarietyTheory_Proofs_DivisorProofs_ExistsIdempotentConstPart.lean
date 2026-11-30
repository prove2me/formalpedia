-- Prove2me | Definitions.hex_17.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentConstPart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentConstPart
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:30:10.465052+00:00
-- url     : https://prove2.me/theorems/1798bd2c-be6e-5a4f-bc83-bb42bbf164a4
-- title:
--   Exists Idempotent Const Part
-- statement:
--   Definitions and structural lemmas for Exists Idempotent Const Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentConstPart.lean

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraResiduePointIdempotentsOverOCStatement
import Definitions.hex_03.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupResidueFieldTateLevelSectionStatement
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_17.hex_c6.Thm_GlobalTheory_PDivGroup_TateOver_conv_succ_pow
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_1e.hex_55.Thm_GlobalTheory_PDiv_pow_digit_natCast
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply


set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
namespace GlobalTheory.ConstPart
open Classical
variable {O : Type} [CommRing O] [IsLocalRing O]
def IdemData (A : Type) [CommRing A] [Algebra O A]
    (e : (A →ₐ[O] IsLocalRing.ResidueField O) → A) : Prop :=
  (∀ c, IsIdempotentElem (e c)) ∧ (∀ c c', c ≠ c' → e c * e c' = 0) ∧ (∑ᶠ c, e c) = 1 ∧
    ∀ c c' : A →ₐ[O] IsLocalRing.ResidueField O, c' (e c) = 1 ↔ c = c'
def HasIdem (O : Type) [CommRing O] [IsLocalRing O] : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra O A] [Module.Finite O A],
    Finite (A →ₐ[O] IsLocalRing.ResidueField O) ∧
      ∃ e : (A →ₐ[O] IsLocalRing.ResidueField O) → A, IdemData A e
section Idem
variable {A : Type} [CommRing A] [Algebra O A] {e : (A →ₐ[O] IsLocalRing.ResidueField O) → A}
theorem IdemData.pt (he : IdemData A e) (c c' : A →ₐ[O] IsLocalRing.ResidueField O) :
    c' (e c) = if c = c' then 1 else 0 := by
  split_ifs with h
  · exact (he.2.2.2 c c').2 h
  · rcases IsIdempotentElem.iff_eq_zero_or_one.1 ((he.1 c).map c') with h0 | h1
    · exact h0
    · exact absurd ((he.2.2.2 c c').1 h1) h
theorem IdemData.ptO [IsDomain O] (he : IdemData A e) (c : A →ₐ[O] IsLocalRing.ResidueField O)
    (x : A →ₐ[O] O) :
    x (e c) = if c = (Algebra.ofId O (IsLocalRing.ResidueField O)).comp x then 1 else 0 := by
  have h := he.pt c ((Algebra.ofId O (IsLocalRing.ResidueField O)).comp x)
  rw [AlgHom.comp_apply] at h
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 ((he.1 c).map x) with h0 | h1
  · rw [h0, map_zero] at h
    rw [h0]
    split_ifs at h ⊢ with hc
    · exact absurd h.symm one_ne_zero
    · rfl
  · rw [h1, map_one] at h
    rw [h1]
    split_ifs at h ⊢ with hc
    · rfl
    · exact absurd h one_ne_zero
theorem IdemData.mul_eq (he : IdemData A e) (c c' : A →ₐ[O] IsLocalRing.ResidueField O) :
    e c * e c' = if c = c' then e c else 0 := by
  split_ifs with h
  · subst h; exact (he.1 c).eq
  · exact he.2.1 c c' h
theorem IdemData.sum_eq [Fintype (A →ₐ[O] IsLocalRing.ResidueField O)] (he : IdemData A e) :
    ∑ c, e c = 1 := by
  rw [← finsum_eq_sum_of_fintype]; exact he.2.2.1
end Idem
theorem isIdempotentElem_sum_ite {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (f : ι → R) (hf : ∀ i j, f i * f j = if i = j then f i else 0) (q : ι → Prop)
    [DecidablePred q] : IsIdempotentElem (∑ i, if q i then f i else 0) := by
  unfold IsIdempotentElem
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [ite_mul, mul_ite, mul_zero, zero_mul, hf]
  split_ifs with hi
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp [hi]
  · simp
theorem idem_eq_zero (H : HasIdem O) {A : Type} [CommRing A] [Algebra O A] [Module.Finite O A]
    {g : A} (hg : IsIdempotentElem g)
    (h : ∀ c : A →ₐ[O] IsLocalRing.ResidueField O, c g = 0) : g = 0 := by
  set I : Ideal A := Ideal.span {1 - g}
  haveI : Module.Finite O (A ⧸ I) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ O I).toLinearMap (Ideal.Quotient.mkₐ_surjective O I)
  obtain ⟨-, e, -, -, hsum, -⟩ := H (A ⧸ I)
  have hE : IsEmpty ((A ⧸ I) →ₐ[O] IsLocalRing.ResidueField O) := ⟨fun d => by
    have h1 : d (Ideal.Quotient.mk I (1 - g)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
    have h2 := h (d.comp (Ideal.Quotient.mkₐ O I))
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h2
    rw [map_sub, map_one, map_sub, map_one, h2, sub_zero] at h1
    exact one_ne_zero h1⟩
  rw [finsum_of_isEmpty] at hsum
  have h1 : (1 : A) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact hsum.symm
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h1
  calc g = b * (1 - g) * g := by rw [hb, one_mul]
    _ = b * (g - g * g) := by ring
    _ = 0 := by rw [hg.eq, sub_self, mul_zero]
theorem idem_eq (H : HasIdem O) {A : Type} [CommRing A] [Algebra O A] [Module.Finite O A]
    {f g : A} (hf : IsIdempotentElem f) (hg : IsIdempotentElem g)
    (h : ∀ c : A →ₐ[O] IsLocalRing.ResidueField O, c f = c g) : f = g := by
  have key : ∀ a b : A, IsIdempotentElem a → IsIdempotentElem b →
      (∀ c : A →ₐ[O] IsLocalRing.ResidueField O, c a = c b) → a * (1 - b) = 0 := by
    intro a b ha hb hab
    refine idem_eq_zero H (ha.mul hb.one_sub) fun c => ?_
    rw [map_mul, map_sub, map_one, hab c, mul_sub, mul_one, (hb.map c).eq, sub_self]
  have h1 := key f g hf hg h
  have h2 := key g f hg hf fun c => (h c).symm
  calc f = f * g := by rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1
    _ = g * f := mul_comm _ _
    _ = g := by rw [mul_sub, mul_one, sub_eq_zero] at h2; exact h2.symm
section Sum
variable {A : Type} [CommRing A] [Algebra O A] {e : (A →ₐ[O] IsLocalRing.ResidueField O) → A}
  [Fintype (A →ₐ[O] IsLocalRing.ResidueField O)]
def sumE (he : IdemData A e) : ((A →ₐ[O] IsLocalRing.ResidueField O) → O) →ₐ[O] A where
  toFun f := ∑ c, f c • e c
  map_one' := by simp only [Pi.one_apply, one_smul]; exact he.sum_eq
  map_mul' f g := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [smul_mul_smul_comm, he.mul_eq, smul_ite, smul_zero]
    rw [Finset.sum_ite_eq]
    simp [Pi.mul_apply]
  map_zero' := by simp
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  commutes' r := by
    simp only [Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← Finset.smul_sum, he.sum_eq, Algebra.algebraMap_eq_smul_one]
end Sum
theorem push_e (H : HasIdem O) {A A' : Type} [CommRing A] [Algebra O A] [CommRing A']
    [Algebra O A'] [Module.Finite O A'] [Fintype (A' →ₐ[O] IsLocalRing.ResidueField O)]
    {e : (A →ₐ[O] IsLocalRing.ResidueField O) → A} {e' : (A' →ₐ[O] IsLocalRing.ResidueField O) → A'}
    (he : IdemData A e) (he' : IdemData A' e') (φ : A →ₐ[O] A')
    (c : A →ₐ[O] IsLocalRing.ResidueField O) :
    φ (e c) = ∑ c', if c'.comp φ = c then e' c' else 0 := by
  refine idem_eq H ((he.1 c).map φ) (isIdempotentElem_sum_ite e' he'.mul_eq _) fun d => ?_
  rw [← AlgHom.comp_apply, he.pt, map_sum]
  simp_rw [apply_ite d, map_zero, he'.pt]
  rw [Finset.sum_eq_single d (fun b _ hb => by simp [hb]) (by simp)]
  simp [eq_comm]
theorem comul_e (H : HasIdem O) {A : Type} [CommRing A] [Bialgebra O A] [Module.Finite O A]
    [Fintype (A →ₐ[O] IsLocalRing.ResidueField O)]
    {e : (A →ₐ[O] IsLocalRing.ResidueField O) → A} (he : IdemData A e)
    (c : A →ₐ[O] IsLocalRing.ResidueField O) :
    comul (R := O) (e c) = ∑ x : (A →ₐ[O] IsLocalRing.ResidueField O) ×
      (A →ₐ[O] IsLocalRing.ResidueField O),
      if ofConv (toConv x.1 * toConv x.2) = c then e x.1 ⊗ₜ[O] e x.2 else 0 := by
  have horth : ∀ x y : (A →ₐ[O] IsLocalRing.ResidueField O) × (A →ₐ[O] IsLocalRing.ResidueField O),
      (e x.1 ⊗ₜ[O] e x.2) * (e y.1 ⊗ₜ[O] e y.2) = if x = y then e x.1 ⊗ₜ[O] e x.2 else 0 := by
    intro x y
    rw [Algebra.TensorProduct.tmul_mul_tmul, he.mul_eq, he.mul_eq]
    by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2, Prod.ext_iff]
  have hc : comul (R := O) (e c) = comulAlgHom O A (e c) := rfl
  rw [hc]
  refine idem_eq H ((he.1 c).map _) (isIdempotentElem_sum_ite _ horth _) fun d => ?_
  set d₁ : A →ₐ[O] IsLocalRing.ResidueField O := d.comp Algebra.TensorProduct.includeLeft
  set d₂ : A →ₐ[O] IsLocalRing.ResidueField O := d.comp Algebra.TensorProduct.includeRight
  have hd : Algebra.TensorProduct.lift d₁ d₂ (fun _ _ => .all _ _) = d :=
    Algebra.TensorProduct.ext' fun a b => by
      rw [Algebra.TensorProduct.lift_tmul]
      simp only [d₁, d₂, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
  have hdt : ∀ a b : A, d (a ⊗ₜ[O] b) = d₁ a * d₂ b := fun a b => by
    rw [← hd, Algebra.TensorProduct.lift_tmul]
  have hl : d (comulAlgHom O A (e c)) = ofConv (toConv d₁ * toConv d₂) (e c) := by
    rw [AlgHom.convMul_apply, hd]; rfl
  rw [hl, he.pt, map_sum]
  simp_rw [apply_ite d, map_zero, hdt, he.pt]
  rw [Finset.sum_eq_single (d₁, d₂) (fun b _ hb => by
    by_cases h1 : b.1 = d₁ <;> by_cases h2 : b.2 = d₂ <;> simp_all [Prod.ext_iff]) (by simp)]
  simp [eq_comm]
section Group
variable {p : ℕ} [Fact p.Prime] [IsDomain O] (G : PDivGroup p O)
  (s : G.TateOver (IsLocalRing.ResidueField O) →ₗ[ℤ_[p]] G.Tate)
  (hpt : ∀ (n : ℕ) (c : G.A n →ₐ[O] IsLocalRing.ResidueField O),
    ∃ t : G.TateOver (IsLocalRing.ResidueField O), t.pt n = c)
def sig (n : ℕ) (c : G.A n →ₐ[O] IsLocalRing.ResidueField O) : G.A n →ₐ[O] O :=
  (s (Classical.choose (hpt n c))).pt n
variable {G s hpt}
variable (hs : ∀ t, G.tatePush (Algebra.ofId O (IsLocalRing.ResidueField O)) (s t) = t)
  (hw : ∀ (n : ℕ) (t t' : G.TateOver (IsLocalRing.ResidueField O)),
    t.pt n = t'.pt n → (s t).pt n = (s t').pt n)
include hw in
theorem sig_eq (n : ℕ) (t : G.TateOver (IsLocalRing.ResidueField O)) :
    sig G s hpt n (t.pt n) = (s t).pt n :=
  hw n _ _ (Classical.choose_spec (hpt n (t.pt n)))
include hw in
theorem sig_mul (n : ℕ) (c₁ c₂ : G.A n →ₐ[O] IsLocalRing.ResidueField O) :
    sig G s hpt n (ofConv (toConv c₁ * toConv c₂)) =
      ofConv (toConv (sig G s hpt n c₁) * toConv (sig G s hpt n c₂)) := by
  obtain ⟨t₁, rfl⟩ := hpt n c₁
  obtain ⟨t₂, rfl⟩ := hpt n c₂
  have h : ofConv (toConv (t₁.pt n) * toConv (t₂.pt n)) = (t₁ + t₂).pt n := rfl
  rw [h, sig_eq hw, sig_eq hw, sig_eq hw, map_add]
  rfl
include hw in
theorem sig_one (n : ℕ) :
    sig G s hpt n (ofConv (1 : WithConv (G.A n →ₐ[O] IsLocalRing.ResidueField O))) =
      ofConv (1 : WithConv (G.A n →ₐ[O] O)) := by
  have h : ofConv (1 : WithConv (G.A n →ₐ[O] IsLocalRing.ResidueField O)) =
    (0 : G.TateOver (IsLocalRing.ResidueField O)).pt n := rfl
  rw [h, sig_eq hw, map_zero]
  rfl
omit [IsLocalRing O] [IsDomain O] in

theorem smul_p_pt {B : Type} [CommRing B] [Algebra O B] (x : G.TateOver B) (n : ℕ) :
    ((p : ℤ_[p]) • x).pt (n + 1) = (x.pt n).comp (G.res n : G.A (n + 1) →ₐ[O] G.A n) := by
  have h1 : ((p : ℤ_[p]) • x).conv (n + 1) = x.conv (n + 1) ^ p := by
    rw [TateOver.smul_conv]
    exact GlobalTheory.PDiv.pow_digit_natCast (G.pts_pow_self (n + 1) _) p
  exact congrArg ofConv (h1.trans (x.conv_succ_pow n))
include hw in
theorem sig_res (n : ℕ) (c : G.A n →ₐ[O] IsLocalRing.ResidueField O) :
    sig G s hpt (n + 1) (c.comp (G.res n : G.A (n + 1) →ₐ[O] G.A n)) =
      (sig G s hpt n c).comp (G.res n : G.A (n + 1) →ₐ[O] G.A n) := by
  obtain ⟨t, rfl⟩ := hpt n c
  rw [← smul_p_pt, sig_eq hw, map_smul, smul_p_pt, sig_eq hw]
end Group
section Endo
variable {p : ℕ} [Fact p.Prime] [IsDomain O] {G : PDivGroup p O}
  {s : G.TateOver (IsLocalRing.ResidueField O) →ₗ[ℤ_[p]] G.Tate}
  {hpt : ∀ (n : ℕ) (c : G.A n →ₐ[O] IsLocalRing.ResidueField O),
    ∃ t : G.TateOver (IsLocalRing.ResidueField O), t.pt n = c}
  (hs : ∀ t, G.tatePush (Algebra.ofId O (IsLocalRing.ResidueField O)) (s t) = t)
  (hw : ∀ (n : ℕ) (t t' : G.TateOver (IsLocalRing.ResidueField O)),
    t.pt n = t'.pt n → (s t).pt n = (s t').pt n)
  [∀ n, Fintype (G.A n →ₐ[O] IsLocalRing.ResidueField O)]
  {e : ∀ n, (G.A n →ₐ[O] IsLocalRing.ResidueField O) → G.A n} (he : ∀ n, IdemData (G.A n) (e n))
variable (s hpt) in

def endo (n : ℕ) : G.A n →ₐ[O] G.A n :=
  (sumE (he n)).comp (AlgHom.pi (sig G s hpt n))
theorem endo_apply (n : ℕ) (a : G.A n) :
    endo s hpt he n a = ∑ c, sig G s hpt n c a • e n c := rfl
include hs hw in
theorem counit_endo (n : ℕ) :
    (counitAlgHom O (G.A n)).comp (endo s hpt he n) = counitAlgHom O (G.A n) := by
  ext a
  rw [AlgHom.comp_apply, endo_apply, map_sum]
  simp_rw [map_smul, (he n).ptO]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  have h := congrArg (fun x : G.A n →ₐ[O] O => x a) (sig_one (hpt := hpt) hw n)
  exact h
end Endo
section Endo2
variable {p : ℕ} [Fact p.Prime] [IsDomain O] {G : PDivGroup p O}
  {s : G.TateOver (IsLocalRing.ResidueField O) →ₗ[ℤ_[p]] G.Tate}
  {hpt : ∀ (n : ℕ) (c : G.A n →ₐ[O] IsLocalRing.ResidueField O),
    ∃ t : G.TateOver (IsLocalRing.ResidueField O), t.pt n = c}
  (hs : ∀ t, G.tatePush (Algebra.ofId O (IsLocalRing.ResidueField O)) (s t) = t)
  (hw : ∀ (n : ℕ) (t t' : G.TateOver (IsLocalRing.ResidueField O)),
    t.pt n = t'.pt n → (s t).pt n = (s t').pt n)
  [∀ n, Fintype (G.A n →ₐ[O] IsLocalRing.ResidueField O)]
  {e : ∀ n, (G.A n →ₐ[O] IsLocalRing.ResidueField O) → G.A n} (he : ∀ n, IdemData (G.A n) (e n))
theorem map_endo_endo (n : ℕ) (z : G.A n ⊗[O] G.A n) :
    Algebra.TensorProduct.map (endo s hpt he n) (endo s hpt he n) z =
      ∑ x : (G.A n →ₐ[O] IsLocalRing.ResidueField O) × (G.A n →ₐ[O] IsLocalRing.ResidueField O),
        Algebra.TensorProduct.lift (sig G s hpt n x.1) (sig G s hpt n x.2) (fun _ _ => .all _ _) z •
          (e n x.1 ⊗ₜ[O] e n x.2) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, endo_apply, endo_apply, TensorProduct.sum_tmul,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [Algebra.TensorProduct.lift_tmul, TensorProduct.smul_tmul_smul]
  | add x y hx hy =>
    simp only [map_add, hx, hy, add_smul, Finset.sum_add_distrib]
include hw in
theorem comul_endo (H : HasIdem O) (n : ℕ) :
    (Algebra.TensorProduct.map (endo s hpt he n) (endo s hpt he n)).comp
      (comulAlgHom O (G.A n)) = (comulAlgHom O (G.A n)).comp (endo s hpt he n) := by
  refine AlgHom.ext fun a => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, map_endo_endo, endo_apply, map_sum]
  simp_rw [map_smul, Bialgebra.comulAlgHom_apply, comul_e H (he n), Finset.smul_sum, smul_ite,
    smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  rw [sig_mul hw]
  congr 1
  exact (AlgHom.convMul_apply _ _ a).symm
include hw in
theorem res_endo (H : HasIdem O) (n : ℕ) (a : G.A (n + 1)) :
    G.res n (endo s hpt he (n + 1) a) = endo s hpt he n (G.res n a) := by
  have hp : ∀ c, G.res n (e (n + 1) c) = ∑ c', if c'.comp (G.res n : G.A (n + 1) →ₐ[O] G.A n) = c
      then e n c' else 0 := fun c => by
    exact push_e H (he (n + 1)) (he n) (G.res n : G.A (n + 1) →ₐ[O] G.A n) c
  rw [endo_apply, endo_apply, map_sum]
  simp_rw [map_smul, hp, Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  rw [sig_res hw]
  rfl
variable (s hpt) in
include hpt he in

def uEnd (H : HasIdem O) : G ⟶ G where
  app n := BialgHom.ofAlgHom (endo s hpt he n) (counit_endo hs hw he n) (comul_endo hw he H n)
  comm n := BialgHom.ext fun a => res_endo hw he H n a
end Endo2
end GlobalTheory.ConstPart


