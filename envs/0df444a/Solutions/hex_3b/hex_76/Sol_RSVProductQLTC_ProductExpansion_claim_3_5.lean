-- Prove2me | solution 1 for RSVProductQLTC.ProductExpansion.claim_3_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T00:03:36.578894+00:00
-- url     : https://prove2.me/submissions/30ba7612-0d44-4479-9d05-8945a3025276

import Mathlib
import Definitions.hex_77.hex_cf.Def_RSVProductQLTC_ProductExpansion_projectiveRS
import Definitions.hex_04.hex_88.Def_RSVProductQLTC_ProductExpansion_mobius

open RSVProductQLTC.ProductExpansion

open Classical

namespace C35Aux

lemma rep_ne_zero {K : Type} [Field K] (a : ProjectiveLine K) : projectiveRep a ≠ 0 := by
  intro h
  cases a with
  | none => simpa [projectiveRep] using congrFun h 0
  | some x => simpa [projectiveRep] using congrFun h 1

lemma decomp {K : Type} [Field K] (v : Fin 2 → K) :
    v = (if v 1 = 0 then v 0 else v 1) • projectiveRep (vectorLabel v) := by
  funext i
  fin_cases i <;> by_cases h : v 1 = 0 <;> simp [vectorLabel, projectiveRep, h]
  field_simp

lemma mulVec_eq {K : Type} [Field K] (B : Matrix (Fin 2) (Fin 2) K) (a : ProjectiveLine K) :
    B.mulVec (projectiveRep a) = mobiusScale B a • projectiveRep (mobiusLabel B a) := by
  simp only [mobiusScale, mobiusLabel]
  exact decomp _

lemma label_smul {K : Type} [Field K] (c : K) (hc : c ≠ 0) (a : ProjectiveLine K) :
    vectorLabel (c • projectiveRep a) = a := by
  cases a <;> simp [vectorLabel, projectiveRep, hc]

lemma scale_smul {K : Type} [Field K] (c : K) (hc : c ≠ 0) (a : ProjectiveLine K) :
    (if (c • projectiveRep a) 1 = 0 then (c • projectiveRep a) 0 else (c • projectiveRep a) 1)
      = c := by
  cases a <;> simp [projectiveRep, hc]

def mon {K E : Type} [Field K] [Field E] (ι : K →+* E) (d j : ℕ) : ProjectiveLine K → E :=
  fun a => ι (projectiveRep a 0) ^ j * ι (projectiveRep a 1) ^ (d - j)

lemma mon_mem {K E : Type} [Field K] [Field E] (ι : K →+* E) (d j : ℕ) (hj : j ≤ d) :
    mon ι d j ∈ projectiveRS ι d :=
  Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩

lemma mul_mem {K E : Type} [Field K] [Field E] (ι : K →+* E) (m n : ℕ)
    {f g : ProjectiveLine K → E} (hf : f ∈ projectiveRS ι m) (hg : g ∈ projectiveRS ι n) :
    f * g ∈ projectiveRS ι (m + n) := by
  have h : projectiveRS ι m * projectiveRS ι n ≤ projectiveRS ι (m + n) := by
    unfold projectiveRS
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    have := mon_mem ι (m + n) (i.val + k.val) (by omega)
    rw [SetLike.mem_coe]
    show _ ∈ projectiveRS ι (m + n)
    convert this using 1
    funext a
    have hi := i.isLt; have hk := k.isLt
    simp only [Pi.mul_apply, mon]
    rw [show m + n - (i.val + k.val) = (m - i.val) + (n - k.val) by omega, pow_add, pow_add]
    ring
  exact h (Submodule.mul_mem_mul hf hg)

lemma pow_mem {K E : Type} [Field K] [Field E] (ι : K →+* E)
    {f : ProjectiveLine K → E} (hf : f ∈ projectiveRS ι 1) (n : ℕ) :
    f ^ n ∈ projectiveRS ι n := by
  induction n with
  | zero =>
    have := mon_mem ι 0 0 le_rfl
    convert this using 1
    funext a; simp [mon]
  | succ n ih => rw [pow_succ]; exact mul_mem ι n 1 ih hf

lemma lin_mem {K E : Type} [Field K] [Field E] (ι : K →+* E) (c c' : K) :
    (fun a : ProjectiveLine K => ι (c * projectiveRep a 0 + c' * projectiveRep a 1))
      ∈ projectiveRS ι 1 := by
  have h := Submodule.add_mem _ (Submodule.smul_mem _ (ι c) (mon_mem ι 1 1 le_rfl))
    (Submodule.smul_mem _ (ι c') (mon_mem ι 1 0 (by omega)))
  convert h using 1
  funext a; simp [mon]

lemma image_sub {K E : Type} [Field K] [Field E] (ι : K →+* E) (d : ℕ)
    (B : Matrix (Fin 2) (Fin 2) K) (u : ProjectiveLine K → E) (hu : u ∈ projectiveRS ι d) :
    (fun a => ι (mobiusScale B a) ^ d * u (mobiusLabel B a)) ∈ projectiveRS ι d := by
  let L : (ProjectiveLine K → E) →ₗ[E] (ProjectiveLine K → E) :=
    { toFun := fun u a => ι (mobiusScale B a) ^ d * u (mobiusLabel B a)
      map_add' := by intro x y; funext a; simp [mul_add]
      map_smul' := by intro c x; funext a; simp; ring }
  show L u ∈ projectiveRS ι d
  have h : (projectiveRS ι d).map L ≤ projectiveRS ι d := by
    unfold projectiveRS
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have hj := j.isLt
    have hm := mul_mem ι j.val (d - j.val)
      (pow_mem ι (lin_mem ι (B 0 0) (B 0 1)) j.val)
      (pow_mem ι (lin_mem ι (B 1 0) (B 1 1)) (d - j.val))
    rw [show j.val + (d - j.val) = d by omega] at hm
    rw [SetLike.mem_coe]
    show _ ∈ projectiveRS ι d
    convert hm using 1
    funext a
    have hv := mulVec_eq B a
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Pi.pow_apply]
    rw [h0, h1, map_mul, map_mul, mul_pow, mul_pow]
    have hp : ι (mobiusScale B a) ^ d =
        ι (mobiusScale B a) ^ j.val * ι (mobiusScale B a) ^ (d - j.val) := by
      rw [← pow_add]; congr 1; omega
    rw [hp]
    ring
  exact h (Submodule.mem_map_of_mem hu)

end C35Aux

open C35Aux in
theorem solution {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
    (ι : K →+* E) (d : ℕ) (hd : d ≤ Fintype.card K - 1)
    (B : Matrix (Fin 2) (Fin 2) K) (hB : IsUnit B.det) :
    (fun u : ProjectiveLine K → E => fun a =>
      ι (RSVProductQLTC.ProductExpansion.mobiusScale B a) ^ d *
        u (RSVProductQLTC.ProductExpansion.mobiusLabel B a)) ''
        (RSVProductQLTC.ProductExpansion.projectiveRS ι d : Set (ProjectiveLine K → E)) =
          (RSVProductQLTC.ProductExpansion.projectiveRS ι d : Set (ProjectiveLine K → E)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    exact image_sub ι d B u hu
  · intro w hw
    refine ⟨fun b => ι (mobiusScale B⁻¹ b) ^ d * w (mobiusLabel B⁻¹ b),
      image_sub ι d B⁻¹ w hw, ?_⟩
    funext a
    have hCB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB
    have hv := mulVec_eq B a
    set l := mobiusScale B a
    set β := mobiusLabel B a
    have hl : l ≠ 0 := by
      intro h0
      apply rep_ne_zero a
      have : B⁻¹.mulVec (B.mulVec (projectiveRep a)) = projectiveRep a := by
        rw [Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec]
      rw [← this, hv, h0, zero_smul, Matrix.mulVec_zero]
    have hC : B⁻¹.mulVec (projectiveRep β) = l⁻¹ • projectiveRep a := by
      have : B⁻¹.mulVec (B.mulVec (projectiveRep a)) = projectiveRep a := by
        rw [Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec]
      rw [hv, Matrix.mulVec_smul] at this
      rw [← this, smul_smul, inv_mul_cancel₀ hl, one_smul]
    have hlab : mobiusLabel B⁻¹ β = a := by
      simp only [mobiusLabel]; rw [hC]; exact label_smul _ (inv_ne_zero hl) a
    have hsc : mobiusScale B⁻¹ β = l⁻¹ := by
      simp only [mobiusScale]; rw [hC]; exact scale_smul _ (inv_ne_zero hl) a
    show ι l ^ d * (ι (mobiusScale B⁻¹ β) ^ d * w (mobiusLabel B⁻¹ β)) = w a
    rw [hlab, hsc, map_inv₀, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ((map_ne_zero ι).2 hl),
      one_pow, one_mul]
