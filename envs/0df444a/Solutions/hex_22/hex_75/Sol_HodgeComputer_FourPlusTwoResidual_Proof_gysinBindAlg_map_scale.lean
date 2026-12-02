-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_map_scale
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:19:51.682235+00:00
-- url     : https://prove2.me/submissions/7d1b15cf-50d3-4ef6-9f7d-f95bfe5b8f28

import Definitions.hex_23.hex_42.Def_HodgeComputerFPT_GysinBindAlg_Core
import Theorems.hex_0d.hex_e8.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindAlg_alt4

set_option autoImplicit false

noncomputable section

namespace FptGysinBindAlg

open HodgeComputer.CechDeRham FptCech

universe u v

private lemma alt4_of_lt {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) {i j k l : Fin n}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    alt4 F i j k l = F i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_of_lt F hij hjk hkl

private lemma alt4_swap01 {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F j i k l = -alt4 F i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_swap01 F i j k l

private lemma alt4_swap12 {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F i k j l = -alt4 F i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_swap12 F i j k l

private lemma alt4_swap23 {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F i j l k = -alt4 F i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_swap23 F i j k l

private lemma alt4_eq_zero_of_eq {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) {i j k l : Fin n}
    (h : i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) :
    alt4 F i j k l = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_eq_zero_of_eq F h

private lemma alt4_map {n : ℕ} {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N]
    (φ : M →+ N) (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    φ (alt4 F i j k l) = alt4 (fun a b c d => φ (F a b c d)) i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, v}.alt4_map φ F i j k l

private lemma alt3_cech_eq_alt4 {M : Type u} [AddCommGroup M]
    (α : Fin 5 → Fin 5 → Fin 5 → M) (β : Fin 5 → Fin 5 → Fin 5 → Fin 5 → M)
    (hα01 : ∀ i j k, α i j k = -α j i k)
    (hα12 : ∀ i j k, α i j k = -α i k j)
    (hαd01 : ∀ i k, α i i k = 0)
    (hβ01 : ∀ i j k l, β j i k l = -β i j k l)
    (hβ12 : ∀ i j k l, β i k j l = -β i j k l)
    (hβ23 : ∀ i j k l, β i j l k = -β i j k l)
    (hβeq : ∀ i j k l, (i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) → β i j k l = 0)
    (P : Fin 5 → Prop)
    (h0123 : P 0 → P 1 → P 2 → P 3 → α 1 2 3 - α 0 2 3 + α 0 1 3 - α 0 1 2 = β 0 1 2 3)
    (h0124 : P 0 → P 1 → P 2 → P 4 → α 1 2 4 - α 0 2 4 + α 0 1 4 - α 0 1 2 = β 0 1 2 4)
    (h0134 : P 0 → P 1 → P 3 → P 4 → α 1 3 4 - α 0 3 4 + α 0 1 4 - α 0 1 3 = β 0 1 3 4)
    (h1234 : P 1 → P 2 → P 3 → P 4 → α 2 3 4 - α 1 3 4 + α 1 2 4 - α 1 2 3 = β 1 2 3 4)
    (h0234 : P 0 → P 2 → P 3 → P 4 → α 2 3 4 - α 0 3 4 + α 0 2 4 - α 0 2 3 = β 0 2 3 4)
    {i j k l : Fin 5} (hi : P i) (hj : P j) (hk : P k) (hl : P l) :
    α j k l - α i k l + α i j l - α i j k = β i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt3_cech_eq_alt4
    α β hα01 hα12 hαd01 hβ01 hβ12 hβ23 hβeq P h0123 h0124 h0134 h1234 h0234 hi hj hk hl

private lemma alt4_cech_eq_zero_fin6 {M : Type u} [AddCommGroup M]
    (C : Fin 6 → Fin 6 → Fin 6 → Fin 6 → M)
    (h01 : ∀ i j k l, C j i k l = -C i j k l)
    (h12 : ∀ i j k l, C i k j l = -C i j k l)
    (h23 : ∀ i j k l, C i j l k = -C i j k l)
    (heq : ∀ i j k l, (i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) → C i j k l = 0)
    (P : Fin 6 → Prop)
    (hord : ∀ a b c d e : Fin 6, a < b → b < c → c < d → d < e →
      P a → P b → P c → P d → P e →
      C b c d e - C a c d e + C a b d e - C a b c e + C a b c d = 0)
    {a b c d e : Fin 6} (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) :
    C b c d e - C a c d e + C a b d e - C a b c e + C a b c d = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_cech_eq_zero_fin6
    C h01 h12 h23 heq P hord ha hb hc hd he

section MapScaleProof

open scoped Classical

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type v} [CommRing A] [Algebra K A]

section MapAndScale

variable {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)

omit [CharZero K] in
private lemma wedgeTS_map (f4 : A) (u4 : IsUnit f4) (da : ℤ) (x xt : A) (xz : Fin 5 → A)
    (db : ℤ) (y yt : A) (yz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A) (s : Fin 5) :
    φ (wedgeTS (K := K) f4 u4 da x xt xz db y yt yz f4t f4z s) =
      wedgeTS (K := K) (φ f4) (u4.map φ.toRingHom) da (φ x) (φ xt) (φ ∘ xz)
        db (φ y) (φ yt) (φ ∘ yz) (φ f4t) (φ ∘ f4z) s := by
  simp only [wedgeTS, covT, covS, map_sub, map_mul, map_smul, isUnit_algMap_inv φ, Function.comp_apply]

omit [CharZero K] in
lemma cGysinA_map (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (i j k : Fin 5) (hi : IsUnit (f i.castSucc)) (hj : IsUnit (f j.castSucc))
    (hk : IsUnit (f k.castSucc)) (s : Fin 5) :
    φ (cGysinA (K := K) f ft fz i j k s) =
      cGysinA (K := K) (φ ∘ f) (φ ∘ ft) (fun m r => φ (fz m r)) i j k s := by
  have hraw013 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A) (u0 u1 u3),
      φ (rawCA013 (K := K) f' ft' fz' u0 u1 u3 s) =
        rawCA013 (K := K) (φ ∘ f') (φ ∘ ft') (fun m r => φ (fz' m r))
          (u0.map φ.toRingHom) (u1.map φ.toRingHom) (u3.map φ.toRingHom) s := fun _ _ _ _ _ _ => by
    simp only [rawCA013, map_mul, isUnit_algMap_inv φ, wedgeTS_map, Function.comp_apply]; rfl
  have hraw023 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A) (u0 u2 u3),
      φ (rawCA023 (K := K) f' ft' fz' u0 u2 u3 s) =
        rawCA023 (K := K) (φ ∘ f') (φ ∘ ft') (fun m r => φ (fz' m r))
          (u0.map φ.toRingHom) (u2.map φ.toRingHom) (u3.map φ.toRingHom) s := fun _ _ _ _ _ _ => by
    simp only [rawCA023, map_mul, map_neg, isUnit_algMap_inv φ, wedgeTS_map, Function.comp_apply]; rfl
  have hraw123 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A) (u1 u2 u3),
      φ (rawCA123 (K := K) f' ft' fz' u1 u2 u3 s) =
        rawCA123 (K := K) (φ ∘ f') (φ ∘ ft') (fun m r => φ (fz' m r))
          (u1.map φ.toRingHom) (u2.map φ.toRingHom) (u3.map φ.toRingHom) s := fun _ _ _ _ _ _ => by
    simp only [rawCA123, map_mul, isUnit_algMap_inv φ, wedgeTS_map, Function.comp_apply]; rfl
  have hraw034 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A) (u0 u3 u4),
      φ (rawCA034 (K := K) f' ft' fz' u0 u3 u4 s) =
        rawCA034 (K := K) (φ ∘ f') (φ ∘ ft') (fun m r => φ (fz' m r))
          (u0.map φ.toRingHom) (u3.map φ.toRingHom) (u4.map φ.toRingHom) s := fun _ _ _ _ _ _ => by
    simp only [rawCA034, map_sub, map_add, map_smul, map_mul, isUnit_algMap_inv φ, wedgeTS_map,
      Function.comp_apply]; rfl
  have hord : ∀ (a b c : Fin 5), IsUnit (f a.castSucc) → IsUnit (f b.castSucc) →
      IsUnit (f c.castSucc) →
      φ (cGysinAOrd (K := K) f ft fz a b c s) =
        cGysinAOrd (K := K) (φ ∘ f) (φ ∘ ft) (fun m r => φ (fz m r)) a b c s := by
    intro a b c ua ub uc
    unfold cGysinAOrd
    split
    · next ha hb hc =>
      have u0 : IsUnit (f 0) := by rwa [show (0 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u1 : IsUnit (f 1) := by rwa [show (1 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      simp only [Function.comp_apply, u0, u1, u3, u0', u1', u3', and_self, ↓reduceDIte]
      exact hraw013 f ft fz u0 u1 u3
    · next ha hb hc =>
      have u0 : IsUnit (f 0) := by rwa [show (0 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u2 : IsUnit (f 2) := by rwa [show (2 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      simp only [Function.comp_apply, u0, u2, u3, u0', u2', u3', and_self, ↓reduceDIte]
      exact hraw023 f ft fz u0 u2 u3
    · next ha hb hc =>
      have u1 : IsUnit (f 1) := by rwa [show (1 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u2 : IsUnit (f 2) := by rwa [show (2 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      simp only [Function.comp_apply, u1, u2, u3, u1', u2', u3', and_self, ↓reduceDIte]
      exact hraw123 f ft fz u1 u2 u3
    · next ha hb hc =>
      have u1 : IsUnit (f 1) := by rwa [show (1 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u2 : IsUnit (f 2) := by rwa [show (2 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u1, u2, u4, u1', u2', u4', and_self, ↓reduceDIte]
      unfold rawCA124 rawCA013
      simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_neg, map_mul, isUnit_algMap_inv φ, wedgeTS_map, Function.comp_apply]; rfl
    · next ha hb hc =>
      have u0 : IsUnit (f 0) := by rwa [show (0 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u1 : IsUnit (f 1) := by rwa [show (1 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u0, u1, u4, u0', u1', u4', and_self, ↓reduceDIte]
      unfold rawCA014 rawCA123
      simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_neg, map_mul, isUnit_algMap_inv φ, wedgeTS_map, Function.comp_apply]; rfl
    · next ha hb hc =>
      have u0 : IsUnit (f 0) := by rwa [show (0 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u2 : IsUnit (f 2) := by rwa [show (2 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u0, u2, u4, u0', u2', u4', and_self, ↓reduceDIte]
      unfold rawCA024 rawCA023
      simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_neg, map_mul, isUnit_algMap_inv φ, wedgeTS_map, Function.comp_apply]; rfl
    · next ha hb hc =>
      have u1 : IsUnit (f 1) := by rwa [show (1 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u1, u3, u4, u1', u3', u4', and_self, ↓reduceDIte,
        rawCA134, map_smul, map_mul, isUnit_algMap_inv φ, wedgeTS_map]; rfl
    · next ha hb hc =>
      have u0 : IsUnit (f 0) := by rwa [show (0 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u0, u3, u4, u0', u3', u4', and_self, ↓reduceDIte]
      exact hraw034 f ft fz u0 u3 u4
    · next ha hb hc =>
      have u2 : IsUnit (f 2) := by rwa [show (2 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u2, u3, u4, u2', u3', u4', and_self, ↓reduceDIte]
      unfold rawCA234 rawCA034
      simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_neg, map_sub, map_add, map_smul, map_mul, isUnit_algMap_inv φ, wedgeTS_map,
        Function.comp_apply]; rfl
    · exact map_zero φ
  unfold cGysinA
  split_ifs
  · exact hord i j k hi hj hk
  · rw [map_neg, hord i k j hi hk hj]
  · rw [map_neg, hord j i k hj hi hk]
  · exact hord j k i hj hk hi
  · exact hord k i j hk hi hj
  · rw [map_neg, hord k j i hk hj hi]
  · exact map_zero φ

omit [CharZero K] in
lemma lambda3_map (f ft : Fin 6 → A)
    {i j k l : Fin 5} (ui : IsUnit (f i.castSucc)) (uj : IsUnit (f j.castSucc))
    (uk : IsUnit (f k.castSucc)) (ul : IsUnit (f l.castSucc)) :
    φ (lambda3 (K := K) f ft i j k l) = lambda3 (K := K) (φ ∘ f) (φ ∘ ft) i j k l := by
  have hord : ∀ a b c d : Fin 5, IsUnit (f a.castSucc) → IsUnit (f b.castSucc) →
      IsUnit (f c.castSucc) → IsUnit (f d.castSucc) →
      φ (lambda3Ord (K := K) f ft a b c d) = lambda3Ord (K := K) (φ ∘ f) (φ ∘ ft) a b c d := by
    intro a b c d ua ub uc ud
    unfold lambda3Ord
    split
    · next ha hb _ hd =>
      have u0 : IsUnit (f 0) := by rwa [show (0 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u1 : IsUnit (f 1) := by rwa [show (1 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = d.castSucc from Fin.ext hd.symm]
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u0, u1, u4, u0', u1', u4', and_self, ↓reduceDIte,
        map_sub, map_mul, map_smul, map_pow, isUnit_algMap_inv φ]
    · next ha hb hc _ =>
      have u1 : IsUnit (f 1) := by rwa [show (1 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u2 : IsUnit (f 2) := by rwa [show (2 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      simp only [Function.comp_apply, u1, u2, u3, u1', u2', u3', and_self, ↓reduceDIte,
        map_sub, map_mul, map_smul, map_pow, isUnit_algMap_inv φ]
    · next ha hb hc hd =>
      have u0 : IsUnit (f 0) := by rwa [show (0 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u2 : IsUnit (f 2) := by rwa [show (2 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = d.castSucc from Fin.ext hd.symm]
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u0, u2, u3, u4, u0', u2', u3', u4', and_self, ↓reduceDIte,
        map_sub, map_mul, map_neg, map_smul, map_pow, isUnit_algMap_inv φ]
    · exact map_zero φ
  unfold lambda3
  change φ.toRingHom.toAddMonoidHom (alt4 _ i j k l) = _
  rw [alt4_map]
  unfold alt4
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  split_ifs
  · congr 1
    have hu : ∀ m : Fin 4, IsUnit (f ((![i, j, k, l] ∘ σ) m).castSucc) := fun m => by
      change IsUnit (f (![i, j, k, l] (σ m)).castSucc)
      generalize σ m = x; fin_cases x <;> assumption
    exact hord _ _ _ _ (hu 0) (hu 1) (hu 2) (hu 3)
  · rfl

omit [CharZero K] in
lemma mu2_map (f ft : Fin 6 → A)
    {i j k : Fin 5} (ui : IsUnit (f i.castSucc)) (uj : IsUnit (f j.castSucc))
    (uk : IsUnit (f k.castSucc)) :
    φ (mu2 (K := K) f ft i j k) = mu2 (K := K) (φ ∘ f) (φ ∘ ft) i j k := by
  have hord : ∀ a b c : Fin 5, IsUnit (f a.castSucc) → IsUnit (f b.castSucc) →
      IsUnit (f c.castSucc) →
      φ (mu2Ord (K := K) f ft a b c) = mu2Ord (K := K) (φ ∘ f) (φ ∘ ft) a b c := by
    intro a b c ua ub uc
    unfold mu2Ord
    split
    · next ha _ hc =>
      have u0 : IsUnit (f 0) := by rwa [show (0 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u4 : IsUnit (f 4) := by rwa [show (4 : Fin 6) = c.castSucc from Fin.ext hc.symm]
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u0, u4, u0', u4', and_self, ↓reduceDIte,
        map_smul, map_mul, map_pow, isUnit_algMap_inv φ]
    · next ha hb _ =>
      have u2 : IsUnit (f 2) := by rwa [show (2 : Fin 6) = a.castSucc from Fin.ext ha.symm]
      have u3 : IsUnit (f 3) := by rwa [show (3 : Fin 6) = b.castSucc from Fin.ext hb.symm]
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      simp only [Function.comp_apply, u2, u3, u2', u3', and_self, ↓reduceDIte,
        map_smul, map_mul, map_pow, isUnit_algMap_inv φ]
    · exact map_zero φ
  unfold mu2
  split_ifs
  · exact hord i j k ui uj uk
  · rw [map_neg, hord i k j ui uk uj]
  · rw [map_neg, hord j i k uj ui uk]
  · exact hord j k i uj uk ui
  · exact hord k i j uk ui uj
  · rw [map_neg, hord k j i uk uj ui]
  · exact map_zero φ

omit [CharZero K] in
lemma bridge6_map (f : Fin 6 → A) (q5 w_u : A)
    {i j k l : Fin 6}
    (ui : IsUnit (cov6Gen f q5 i)) (uj : IsUnit (cov6Gen f q5 j))
    (uk : IsUnit (cov6Gen f q5 k)) (ul : IsUnit (cov6Gen f q5 l)) :
    φ (bridge6 f q5 w_u i j k l) = bridge6 (φ ∘ f) (φ q5) (φ w_u) i j k l := by
  have hord : ∀ a b c d : Fin 6,
      IsUnit (cov6Gen f q5 a) → IsUnit (cov6Gen f q5 b) →
      IsUnit (cov6Gen f q5 c) → IsUnit (cov6Gen f q5 d) →
      φ (bridge6Ord f q5 w_u a b c d) = bridge6Ord (φ ∘ f) (φ q5) (φ w_u) a b c d := by
    intro a b c d ua ub uc ud
    unfold bridge6Ord
    split
    · next ha hb _ hd =>
      have u0 : IsUnit (f 0) := by have h : a = 0 := Fin.ext ha; subst h; simpa [cov6Gen] using ua
      have u1 : IsUnit (f 1) := by have h : b = 1 := Fin.ext hb; subst h; simpa [cov6Gen] using ub
      have u4 : IsUnit (f 4) := by have h : d = 4 := Fin.ext hd; subst h; simpa [cov6Gen] using ud
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u0, u1, u4, u0', u1', u4', and_self, ↓reduceDIte,
        map_mul, isUnit_algMap_inv φ]
    · next ha hb hc _ =>
      have u1 : IsUnit (f 1) := by have h : a = 1 := Fin.ext ha; subst h; simpa [cov6Gen] using ua
      have u2 : IsUnit (f 2) := by have h : b = 2 := Fin.ext hb; subst h; simpa [cov6Gen] using ub
      have u3 : IsUnit (f 3) := by have h : c = 3 := Fin.ext hc; subst h; simpa [cov6Gen] using uc
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      simp only [Function.comp_apply, u1, u2, u3, u1', u2', u3', and_self, ↓reduceDIte,
        map_mul, isUnit_algMap_inv φ]
    · next ha hb hc hd =>
      have u0 : IsUnit (f 0) := by have h : a = 0 := Fin.ext ha; subst h; simpa [cov6Gen] using ua
      have u2 : IsUnit (f 2) := by have h : b = 2 := Fin.ext hb; subst h; simpa [cov6Gen] using ub
      have u3 : IsUnit (f 3) := by have h : c = 3 := Fin.ext hc; subst h; simpa [cov6Gen] using uc
      have u4 : IsUnit (f 4) := by have h : d = 4 := Fin.ext hd; subst h; simpa [cov6Gen] using ud
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      simp only [Function.comp_apply, u0, u2, u3, u4, u0', u2', u3', u4', and_self, ↓reduceDIte,
        map_mul, map_neg, isUnit_algMap_inv φ]
    · next ha hb _ hd =>
      have u1 : IsUnit (f 1) := by have h : a = 1 := Fin.ext ha; subst h; simpa [cov6Gen] using ua
      have u2 : IsUnit (f 2) := by have h : b = 2 := Fin.ext hb; subst h; simpa [cov6Gen] using ub
      have u5 : IsUnit q5 := by have h : d = 5 := Fin.ext hd; subst h; simpa [cov6Gen] using ud
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u5' : IsUnit (φ q5) := u5.map φ.toRingHom
      simp only [Function.comp_apply, u1, u2, u5, u1', u2', u5', and_self, ↓reduceDIte,
        map_mul, map_neg, isUnit_algMap_inv φ]
    · next ha hb _ hd =>
      have u1 : IsUnit (f 1) := by have h : a = 1 := Fin.ext ha; subst h; simpa [cov6Gen] using ua
      have u3 : IsUnit (f 3) := by have h : b = 3 := Fin.ext hb; subst h; simpa [cov6Gen] using ub
      have u5 : IsUnit q5 := by have h : d = 5 := Fin.ext hd; subst h; simpa [cov6Gen] using ud
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      have u5' : IsUnit (φ q5) := u5.map φ.toRingHom
      simp only [Function.comp_apply, u1, u3, u5, u1', u3', u5', and_self, ↓reduceDIte,
        map_mul, map_neg, isUnit_algMap_inv φ]
    · next ha hb hc hd =>
      have u0 : IsUnit (f 0) := by have h : a = 0 := Fin.ext ha; subst h; simpa [cov6Gen] using ua
      have u2 : IsUnit (f 2) := by have h : b = 2 := Fin.ext hb; subst h; simpa [cov6Gen] using ub
      have u4 : IsUnit (f 4) := by have h : c = 4 := Fin.ext hc; subst h; simpa [cov6Gen] using uc
      have u5 : IsUnit q5 := by have h : d = 5 := Fin.ext hd; subst h; simpa [cov6Gen] using ud
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u2' : IsUnit (φ (f 2)) := u2.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      have u5' : IsUnit (φ q5) := u5.map φ.toRingHom
      simp only [Function.comp_apply, u0, u2, u4, u5, u0', u2', u4', u5', and_self, ↓reduceDIte,
        map_mul, isUnit_algMap_inv φ]
    · next ha hb hc hd =>
      have u0 : IsUnit (f 0) := by have h : a = 0 := Fin.ext ha; subst h; simpa [cov6Gen] using ua
      have u3 : IsUnit (f 3) := by have h : b = 3 := Fin.ext hb; subst h; simpa [cov6Gen] using ub
      have u4 : IsUnit (f 4) := by have h : c = 4 := Fin.ext hc; subst h; simpa [cov6Gen] using uc
      have u5 : IsUnit q5 := by have h : d = 5 := Fin.ext hd; subst h; simpa [cov6Gen] using ud
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u3' : IsUnit (φ (f 3)) := u3.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      have u5' : IsUnit (φ q5) := u5.map φ.toRingHom
      simp only [Function.comp_apply, u0, u3, u4, u5, u0', u3', u4', u5', and_self, ↓reduceDIte,
        map_mul, isUnit_algMap_inv φ]
    · next ha hb hc hd =>
      have u0 : IsUnit (f 0) := by have h : a = 0 := Fin.ext ha; subst h; simpa [cov6Gen] using ua
      have u1 : IsUnit (f 1) := by have h : b = 1 := Fin.ext hb; subst h; simpa [cov6Gen] using ub
      have u4 : IsUnit (f 4) := by have h : c = 4 := Fin.ext hc; subst h; simpa [cov6Gen] using uc
      have u5 : IsUnit q5 := by have h : d = 5 := Fin.ext hd; subst h; simpa [cov6Gen] using ud
      have u0' : IsUnit (φ (f 0)) := u0.map φ.toRingHom
      have u1' : IsUnit (φ (f 1)) := u1.map φ.toRingHom
      have u4' : IsUnit (φ (f 4)) := u4.map φ.toRingHom
      have u5' : IsUnit (φ q5) := u5.map φ.toRingHom
      simp only [Function.comp_apply, u0, u1, u4, u5, u0', u1', u4', u5', and_self, ↓reduceDIte,
        map_mul, map_neg, isUnit_algMap_inv φ]
    · exact map_zero φ
  unfold bridge6
  change φ.toRingHom.toAddMonoidHom (alt4 _ i j k l) = _
  rw [alt4_map]
  unfold alt4
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  split_ifs
  · congr 1
    have hu : ∀ m : Fin 4, IsUnit (cov6Gen f q5 ((![i, j, k, l] ∘ σ) m)) := fun m => by
      change IsUnit (cov6Gen f q5 (![i, j, k, l] (σ m)))
      generalize σ m = x; fin_cases x <;> assumption
    exact hord _ _ _ _ (hu 0) (hu 1) (hu 2) (hu 3)
  · rfl

omit [CharZero K] in
/-- Homogeneous scaling of `lambda3` (`weight -6`): scaling `f_k ↦ L^{w_k} f_k`, `ft_k ↦ L^{w_k} ft_k`
multiplies `lambda3` by `(L⁻¹)^6`! -/
lemma lambda3_scale (L : Aˣ) (f ft : Fin 6 → A) (i j k l : Fin 5) :
    lambda3 (K := K) (fun m => L.1 ^ gysinWt m * f m) (fun m => L.1 ^ gysinWt m * ft m) i j k l =
      (L⁻¹.1) ^ 6 * lambda3 (K := K) f ft i j k l := by
  have hunit : ∀ (m : Fin 6), IsUnit (L.1 ^ gysinWt m * f m) ↔ IsUnit (f m) := fun m =>
    ⟨fun h => (IsUnit.mul_iff.mp h).2, fun h => (L.isUnit.pow (gysinWt m)).mul h⟩
  have hinv : ∀ {a : A} (m : ℕ) (ua : IsUnit a) (u' : IsUnit (L.1 ^ m * a)),
      u'.unit⁻¹.1 = (L⁻¹.1) ^ m * ua.unit⁻¹.1 := fun m ua _ => isUnit_scale_inv ua L m
  have hord : ∀ a b c d : Fin 5,
      lambda3Ord (K := K) (fun m => L.1 ^ gysinWt m * f m) (fun m => L.1 ^ gysinWt m * ft m) a b c d =
        (L⁻¹.1) ^ 6 * lambda3Ord (K := K) f ft a b c d := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
    have hL : L.1 * L⁻¹.1 = 1 := L.mul_inv
    unfold lambda3Ord; dsimp only
    split
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4)
      · have h' : IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4) := ⟨(hunit 0).mpr h.1, (hunit 1).mpr h.2.1, (hunit 4).mpr h.2.2⟩
        simp only [dif_pos h', dif_pos h, Algebra.smul_def]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2]
        simp only [gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination
          (ft 1 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 * (L⁻¹.1) ^ 6 *
            ((L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL -
          (algebraMap K A (3 / 4 : K) * ft 4 * h.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 ^ 2 * (L⁻¹.1) ^ 6 *
            ((L.1 * L⁻¹.1) ^ 3 + (L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 1).mp hh.2.1, (hunit 4).mp hh.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3)
      · have h' : IsUnit (L.1 ^ gysinWt 1 * f 1) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 3 * f 3) := ⟨(hunit 1).mpr h.1, (hunit 2).mpr h.2.1, (hunit 3).mpr h.2.2⟩
        simp only [dif_pos h', dif_pos h, Algebra.smul_def]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2]
        simp only [gysinWt, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination
          (ft 1 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 * (L⁻¹.1) ^ 6 *
            ((L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL -
          (algebraMap K A (3 / 4 : K) * ft 3 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 ^ 2 * (L⁻¹.1) ^ 6 *
            ((L.1 * L⁻¹.1) ^ 3 + (L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 1 * f 1) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 3 * f 3)) := fun hh =>
          h ⟨(hunit 1).mp hh.1, (hunit 2).mp hh.2.1, (hunit 3).mp hh.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · have h' : IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 3 * f 3) ∧ IsUnit (L.1 ^ gysinWt 4 * f 4) :=
          ⟨(hunit 0).mpr h.1, (hunit 2).mpr h.2.1, (hunit 3).mpr h.2.2.1, (hunit 4).mpr h.2.2.2⟩
        simp only [dif_pos h', dif_pos h, Algebra.smul_def]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2.1, hinv _ h.2.2.2]
        simp only [gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination
          -(ft 1 * f 5 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1 *
            (L⁻¹.1) ^ 6 * ((L.1 * L⁻¹.1) ^ 5 + (L.1 * L⁻¹.1) ^ 4 + (L.1 * L⁻¹.1) ^ 3 +
              (L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL -
          (algebraMap K A (3 / 4 : K) * ft 4 * h.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1 ^ 2 * (L⁻¹.1) ^ 6 *
            ((L.1 * L⁻¹.1) ^ 3 + (L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL -
          (algebraMap K A (3 / 4 : K) * ft 3 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 ^ 2 * (L⁻¹.1) ^ 6 *
            ((L.1 * L⁻¹.1) ^ 3 + (L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 3 * f 3) ∧ IsUnit (L.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 2).mp hh.2.1, (hunit 3).mp hh.2.2.1, (hunit 4).mp hh.2.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · rw [mul_zero]
  unfold lambda3 alt4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  split_ifs
  · rw [hord, zsmul_eq_mul, zsmul_eq_mul]; ring
  · rw [mul_zero]

omit [CharZero K] in
/-- Homogeneous scaling of `mu2` (`weight -6`). -/
lemma mu2_scale (L : Aˣ) (f ft : Fin 6 → A) (i j k : Fin 5) :
    mu2 (K := K) (fun m => L.1 ^ gysinWt m * f m) (fun m => L.1 ^ gysinWt m * ft m) i j k =
      (L⁻¹.1) ^ 6 * mu2 (K := K) f ft i j k := by
  have hunit : ∀ (m : Fin 6), IsUnit (L.1 ^ gysinWt m * f m) ↔ IsUnit (f m) := fun m =>
    ⟨fun h => (IsUnit.mul_iff.mp h).2, fun h => (L.isUnit.pow (gysinWt m)).mul h⟩
  have hinv : ∀ {a : A} (m : ℕ) (ua : IsUnit a) (u' : IsUnit (L.1 ^ m * a)),
      u'.unit⁻¹.1 = (L⁻¹.1) ^ m * ua.unit⁻¹.1 := fun m ua _ => isUnit_scale_inv ua L m
  have hord : ∀ a b c : Fin 5,
      mu2Ord (K := K) (fun m => L.1 ^ gysinWt m * f m) (fun m => L.1 ^ gysinWt m * ft m) a b c =
        (L⁻¹.1) ^ 6 * mu2Ord (K := K) f ft a b c := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    have hL : L.1 * L⁻¹.1 = 1 := L.mul_inv
    unfold mu2Ord; dsimp only
    split
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 4)
      · have h' : IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 4 * f 4) :=
          ⟨(hunit 0).mpr h.1, (hunit 4).mpr h.2⟩
        simp only [dif_pos h', dif_pos h, Algebra.smul_def]
        rw [hinv _ h.1, hinv _ h.2]
        simp only [gysinWt, Matrix.cons_val_zero, Matrix.cons_val]
        linear_combination
          (algebraMap K A (-(3 / 4 : K)) * ft 4 * h.1.unit⁻¹.1 * h.2.unit⁻¹.1 ^ 2 * (L⁻¹.1) ^ 6 *
            ((L.1 * L⁻¹.1) ^ 3 + (L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 4).mp hh.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 2) ∧ IsUnit (f 3)
      · have h' : IsUnit (L.1 ^ gysinWt 2 * f 2) ∧ IsUnit (L.1 ^ gysinWt 3 * f 3) :=
          ⟨(hunit 2).mpr h.1, (hunit 3).mpr h.2⟩
        simp only [dif_pos h', dif_pos h, Algebra.smul_def]
        rw [hinv _ h.1, hinv _ h.2]
        simp only [gysinWt, Matrix.cons_val]
        linear_combination
          (algebraMap K A (3 / 4 : K) * ft 3 * h.1.unit⁻¹.1 * h.2.unit⁻¹.1 ^ 2 * (L⁻¹.1) ^ 6 *
            ((L.1 * L⁻¹.1) ^ 3 + (L.1 * L⁻¹.1) ^ 2 + (L.1 * L⁻¹.1) + 1)) * hL
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 2 * f 2) ∧ IsUnit (L.1 ^ gysinWt 3 * f 3)) := fun hh =>
          h ⟨(hunit 2).mp hh.1, (hunit 3).mp hh.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · rw [mul_zero]
  unfold mu2
  split_ifs <;> simp [hord]

/-- Homogeneous scaling of `bridge6` (`weight -9`): scaling `f_m ↦ L^{w_m} f_m`,
`q5 ↦ L^4 q5`, `w_u ↦ L^2 w_u` multiplies `bridge6` by `(L⁻¹)^9`! -/
lemma bridge6_scale (L : Aˣ) (f : Fin 6 → A) (q5 w_u : A) (i j k l : Fin 6) :
    bridge6 (fun m => L.1 ^ gysinWt m * f m) (L.1 ^ 4 * q5) (L.1 ^ 2 * w_u) i j k l =
      (L⁻¹.1) ^ 9 * bridge6 f q5 w_u i j k l := by
  have hunit : ∀ (m : Fin 6), IsUnit (L.1 ^ gysinWt m * f m) ↔ IsUnit (f m) := fun m =>
    ⟨fun h => (IsUnit.mul_iff.mp h).2, fun h => (L.isUnit.pow (gysinWt m)).mul h⟩
  have hunitq : IsUnit (L.1 ^ 4 * q5) ↔ IsUnit q5 :=
    ⟨fun h => (IsUnit.mul_iff.mp h).2, fun h => (L.isUnit.pow 4).mul h⟩
  have hinv : ∀ {a : A} (m : ℕ) (ua : IsUnit a) (u' : IsUnit (L.1 ^ m * a)),
      u'.unit⁻¹.1 = (L⁻¹.1) ^ m * ua.unit⁻¹.1 := fun m ua _ => isUnit_scale_inv ua L m
  have hL : L.1 * L⁻¹.1 = 1 := L.mul_inv
  have hpow3 : L.1 ^ 3 * (L⁻¹.1) ^ 3 = 1 := by rw [← mul_pow, hL, one_pow]
  have hpow2 : L.1 ^ 2 * (L⁻¹.1) ^ 2 = 1 := by rw [← mul_pow, hL, one_pow]
  have hpow4 : L.1 ^ 4 * (L⁻¹.1) ^ 4 = 1 := by rw [← mul_pow, hL, one_pow]
  have hord : ∀ a b c d : Fin 6,
      bridge6Ord (fun m => L.1 ^ gysinWt m * f m) (L.1 ^ 4 * q5) (L.1 ^ 2 * w_u) a b c d =
        (L⁻¹.1) ^ 9 * bridge6Ord f q5 w_u a b c d := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
    unfold bridge6Ord; dsimp only
    split
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4)
      · have h' : IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4) := ⟨(hunit 0).mpr h.1, (hunit 1).mpr h.2.1, (hunit 4).mpr h.2.2⟩
        simp only [dif_pos h', dif_pos h]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2]
        simp only [gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 1).mp hh.2.1, (hunit 4).mp hh.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3)
      · have h' : IsUnit (L.1 ^ gysinWt 1 * f 1) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 3 * f 3) := ⟨(hunit 1).mpr h.1, (hunit 2).mpr h.2.1, (hunit 3).mpr h.2.2⟩
        simp only [dif_pos h', dif_pos h]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2]
        simp only [gysinWt, Matrix.cons_val_one, Matrix.cons_val]; ring
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 1 * f 1) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 3 * f 3)) := fun hh =>
          h ⟨(hunit 1).mp hh.1, (hunit 2).mp hh.2.1, (hunit 3).mp hh.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · have h' : IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 3 * f 3) ∧ IsUnit (L.1 ^ gysinWt 4 * f 4) :=
          ⟨(hunit 0).mpr h.1, (hunit 2).mpr h.2.1, (hunit 3).mpr h.2.2.1, (hunit 4).mpr h.2.2.2⟩
        simp only [dif_pos h', dif_pos h]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2.1, hinv _ h.2.2.2]
        simp only [gysinWt, Matrix.cons_val_zero, Matrix.cons_val]
        linear_combination
          -(f 5 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1 *
            (L⁻¹.1) ^ 9) * hpow3
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 3 * f 3) ∧ IsUnit (L.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 2).mp hh.2.1, (hunit 3).mp hh.2.2.1, (hunit 4).mp hh.2.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit q5
      · have h' : IsUnit (L.1 ^ gysinWt 1 * f 1) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ 4 * q5) := ⟨(hunit 1).mpr h.1, (hunit 2).mpr h.2.1, hunitq.mpr h.2.2⟩
        simp only [dif_pos h', dif_pos h]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2]
        simp only [gysinWt, Matrix.cons_val_one, Matrix.cons_val]; ring
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 1 * f 1) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ 4 * q5)) := fun hh =>
          h ⟨(hunit 1).mp hh.1, (hunit 2).mp hh.2.1, hunitq.mp hh.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 3) ∧ IsUnit q5
      · have h' : IsUnit (L.1 ^ gysinWt 1 * f 1) ∧ IsUnit (L.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (L.1 ^ 4 * q5) := ⟨(hunit 1).mpr h.1, (hunit 3).mpr h.2.1, hunitq.mpr h.2.2⟩
        simp only [dif_pos h', dif_pos h]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2]
        simp only [gysinWt, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -(w_u * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.unit⁻¹.1 * (L⁻¹.1) ^ 9) * hpow2
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 1 * f 1) ∧ IsUnit (L.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (L.1 ^ 4 * q5)) := fun hh =>
          h ⟨(hunit 1).mp hh.1, (hunit 3).mp hh.2.1, hunitq.mp hh.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 4) ∧ IsUnit q5
      · have h' : IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4) ∧ IsUnit (L.1 ^ 4 * q5) :=
          ⟨(hunit 0).mpr h.1, (hunit 2).mpr h.2.1, (hunit 4).mpr h.2.2.1, hunitq.mpr h.2.2.2⟩
        simp only [dif_pos h', dif_pos h]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2.1, hinv _ h.2.2.2]
        simp only [gysinWt, Matrix.cons_val_zero, Matrix.cons_val]
        linear_combination
          (f 5 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1 * (L⁻¹.1) ^ 9) *
            hpow3
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4) ∧ IsUnit (L.1 ^ 4 * q5)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 2).mp hh.2.1, (hunit 4).mp hh.2.2.1, hunitq.mp hh.2.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 3) ∧ IsUnit (f 4) ∧ IsUnit q5
      · have h' : IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4) ∧ IsUnit (L.1 ^ 4 * q5) :=
          ⟨(hunit 0).mpr h.1, (hunit 3).mpr h.2.1, (hunit 4).mpr h.2.2.1, hunitq.mpr h.2.2.2⟩
        simp only [dif_pos h', dif_pos h]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2.1, hinv _ h.2.2.2]
        simp only [gysinWt, Matrix.cons_val_zero, Matrix.cons_val]
        have hpow5 : L.1 ^ 5 * (L⁻¹.1) ^ 5 = 1 := by rw [← mul_pow, hL, one_pow]
        linear_combination
          (w_u * f 5 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1 *
            (L⁻¹.1) ^ 9) * hpow5
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4) ∧ IsUnit (L.1 ^ 4 * q5)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 3).mp hh.2.1, (hunit 4).mp hh.2.2.1, hunitq.mp hh.2.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4) ∧ IsUnit q5
      · have h' : IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4) ∧ IsUnit (L.1 ^ 4 * q5) :=
          ⟨(hunit 0).mpr h.1, (hunit 1).mpr h.2.1, (hunit 4).mpr h.2.2.1, hunitq.mpr h.2.2.2⟩
        simp only [dif_pos h', dif_pos h]
        rw [hinv _ h.1, hinv _ h.2.1, hinv _ h.2.2.1, hinv _ h.2.2.2]
        simp only [gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination
          -(f 3 * h.1.unit⁻¹.1 * h.2.1.unit⁻¹.1 * h.2.2.1.unit⁻¹.1 * h.2.2.2.unit⁻¹.1 *
            (L⁻¹.1) ^ 9) * hpow4
      · have h' : ¬ (IsUnit (L.1 ^ gysinWt 0 * f 0) ∧ IsUnit (L.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (L.1 ^ gysinWt 4 * f 4) ∧ IsUnit (L.1 ^ 4 * q5)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 1).mp hh.2.1, (hunit 4).mp hh.2.2.1, hunitq.mp hh.2.2.2⟩
        simp only [dif_neg h', dif_neg h, mul_zero]
    · rw [mul_zero]
  unfold bridge6 alt4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  split_ifs
  · rw [hord, zsmul_eq_mul, zsmul_eq_mul]; ring
  · rw [mul_zero]

end MapAndScale

end MapScaleProof

end FptGysinBindAlg

end

universe u v

theorem solution : FptGysinBindAlg.GysinBindAlgMapScaleBundle.{u, v} where
  cGysinA_map := FptGysinBindAlg.cGysinA_map
  lambda3_map := FptGysinBindAlg.lambda3_map
  mu2_map := FptGysinBindAlg.mu2_map
  bridge6_map := FptGysinBindAlg.bridge6_map
  lambda3_scale := FptGysinBindAlg.lambda3_scale
  mu2_scale := FptGysinBindAlg.mu2_scale
  bridge6_scale := FptGysinBindAlg.bridge6_scale
