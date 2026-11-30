-- Prove2me | solution 1 for ForestRoundingNSW.Rounding.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T21:06:29.924893+00:00
-- url     : https://prove2.me/submissions/cf607bc4-99f6-420d-9e34-b4c379e899a0

import Mathlib
import Definitions.hex_cc.hex_e6.Def_NonmonotoneSubmod_Shared_F
import Definitions.hex_dc.hex_e9.Def_ForestRoundingNSW_Rounding_SetFunctions

open ForestRoundingNSW.Rounding NonmonotoneSubmod.Shared

noncomputable def QQ {X : Type} [Fintype X] [DecidableEq X] (y : X → ℝ) (j : X) (S : Finset X) : ℝ :=
  ∏ h ∈ Finset.univ.erase j, (if h ∈ S then y h else 1 - y h)

lemma Fsplit {X : Type} [Fintype X] [DecidableEq X] (f : Finset X → ℝ) (y : X → ℝ) (j : X) :
    F f y = ∑ S ∈ (Finset.univ.erase j).powerset,
      ((1 - y j) * f S + y j * f (insert j S)) * QQ y j S := by
  unfold F
  have hU : (Finset.univ : Finset (Finset X)) = (insert j (Finset.univ.erase j)).powerset := by
    rw [Finset.insert_erase (Finset.mem_univ j), Finset.powerset_univ]
  rw [hU, Finset.sum_powerset_insert (Finset.notMem_erase j _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hjS : j ∉ S := fun h => Finset.notMem_erase j _ (Finset.mem_powerset.mp hS h)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hp : ∏ i ∈ Finset.univ.erase j, (if i ∈ insert j S then y i else 1 - y i) = QQ y j S := by
    unfold QQ
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp [Finset.mem_insert, hij]
  rw [hp, if_neg hjS, if_pos (Finset.mem_insert_self j S)]
  unfold QQ; ring

lemma QQ_congr {X : Type} [Fintype X] [DecidableEq X] (y y' : X → ℝ) (j : X)
    (h : ∀ i, i ≠ j → y i = y' i) (S : Finset X) : QQ y j S = QQ y' j S := by
  unfold QQ
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [h i (Finset.ne_of_mem_erase hi)]

lemma pd1 {X : Type} [Fintype X] [DecidableEq X] (f : Finset X → ℝ) (z : X → ℝ) (j : X) :
    partialDeriv (F f) j z =
      ∑ S ∈ (Finset.univ.erase j).powerset, (f (insert j S) - f S) * QQ z j S := by
    set A := ∑ S ∈ (Finset.univ.erase j).powerset, ((1 - z j) * f S + z j * f (insert j S)) * QQ z j S
    set Cc := ∑ S ∈ (Finset.univ.erase j).powerset, (f (insert j S) - f S) * QQ z j S
    have hfun : (fun t : ℝ => F f (z + t • Pi.single j (1 : ℝ))) = fun t => A + Cc * t := by
      funext t
      rw [Fsplit f _ j]
      simp only [A, Cc]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      have hq : QQ (z + t • Pi.single j 1) j S = QQ z j S :=
        QQ_congr _ _ j (fun i hi => by simp [Pi.single_apply, hi]) S
      rw [hq]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      ring
    unfold partialDeriv
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ => A + Cc * t) Cc 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul Cc).const_add A
    rw [hd.deriv]

noncomputable def Q2 {X : Type} [Fintype X] [DecidableEq X] (y : X → ℝ) (j k : X) (S : Finset X) : ℝ :=
  ∏ h ∈ (Finset.univ.erase j).erase k, (if h ∈ S then y h else 1 - y h)

lemma F2 {X : Type} [Fintype X] [DecidableEq X] (f : Finset X → ℝ) (y : X → ℝ) (j k : X) (hjk : j ≠ k) :
    F f y = ∑ S ∈ ((Finset.univ.erase j).erase k).powerset,
      ((1 - y j) * (1 - y k) * f S + y j * (1 - y k) * f (insert j S)
        + (1 - y j) * y k * f (insert k S) + y j * y k * f (insert j (insert k S))) * Q2 y j k S := by
  unfold F
  set U := (Finset.univ.erase j).erase k with hUdef
  have hkU : k ∉ U := Finset.notMem_erase k _
  have hjU : j ∉ U := fun h => Finset.notMem_erase j _ (Finset.mem_of_mem_erase h)
  have hjkU : j ∉ insert k U := by
    simp only [Finset.mem_insert, not_or]; exact ⟨hjk, hjU⟩
  have huniv : (Finset.univ : Finset X) = insert j (insert k U) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, true_iff, hUdef, Finset.mem_erase]
    by_cases h1 : x = j
    · exact Or.inl h1
    · by_cases h2 : x = k
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h2, h1, trivial⟩)
  have hU : (Finset.univ : Finset (Finset X)) = (insert j (insert k U)).powerset := by
    rw [← huniv, Finset.powerset_univ]
  rw [hU, Finset.sum_powerset_insert hjkU, Finset.sum_powerset_insert hkU,
    Finset.sum_powerset_insert hkU, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hSU := Finset.mem_powerset.mp hS
  have hjS : j ∉ S := fun h => hjU (hSU h)
  have hkS : k ∉ S := fun h => hkU (hSU h)
  have hP : ∀ T : Finset X, (∀ i ∈ U, (i ∈ T ↔ i ∈ S)) →
      ∏ i, (if i ∈ T then y i else 1 - y i) =
        (if j ∈ T then y j else 1 - y j) * ((if k ∈ T then y k else 1 - y k) * Q2 y j k S) := by
    intro T hT
    rw [huniv, Finset.prod_insert hjkU, Finset.prod_insert hkU]
    congr 2
    unfold Q2
    rw [← hUdef]
    exact Finset.prod_congr rfl (fun i hi => by rw [if_congr (hT i hi) rfl rfl])
  have m1 : ∀ i ∈ U, (i ∈ insert k S ↔ i ∈ S) := fun i hi => by
    simp only [Finset.mem_insert]; constructor
    · rintro (h | h); · exact absurd (h ▸ hi) hkU
      · exact h
    · exact Or.inr
  have m2 : ∀ i ∈ U, (i ∈ insert j S ↔ i ∈ S) := fun i hi => by
    simp only [Finset.mem_insert]; constructor
    · rintro (h | h); · exact absurd (h ▸ hi) hjU
      · exact h
    · exact Or.inr
  have m3 : ∀ i ∈ U, (i ∈ insert j (insert k S) ↔ i ∈ S) := fun i hi => by
    simp only [Finset.mem_insert]; constructor
    · rintro (h | h | h); · exact absurd (h ▸ hi) hjU
      · exact absurd (h ▸ hi) hkU
      · exact h
    · exact fun h => Or.inr (Or.inr h)
  rw [hP S (fun _ _ => Iff.rfl), hP _ m1, hP _ m2, hP _ m3]
  simp [hjS, hkS, hjk, hjk.symm]
  ring

lemma Q2_congr {X : Type} [Fintype X] [DecidableEq X] (y y' : X → ℝ) (j k : X)
    (h : ∀ i, i ≠ j → i ≠ k → y i = y' i) (S : Finset X) : Q2 y j k S = Q2 y' j k S := by
  unfold Q2
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have h1 := Finset.ne_of_mem_erase hi
  have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
  rw [h i h2 h1]

lemma Q2_nonneg {X : Type} [Fintype X] [DecidableEq X] (z : X → ℝ) (hz : InUnitCube z) (j k : X)
    (S : Finset X) : 0 ≤ Q2 z j k S := by
  unfold Q2
  refine Finset.prod_nonneg (fun i _ => ?_)
  split_ifs
  · exact (hz i).1
  · linarith [(hz i).2]

lemma QQ_nonneg {X : Type} [Fintype X] [DecidableEq X] (z : X → ℝ) (hz : InUnitCube z) (j : X)
    (S : Finset X) : 0 ≤ QQ z j S := by
  unfold QQ
  refine Finset.prod_nonneg (fun i _ => ?_)
  split_ifs
  · exact (hz i).1
  · linarith [(hz i).2]


noncomputable def cA {X : Type} [Fintype X] [DecidableEq X] (f : Finset X → ℝ) (z : X → ℝ) (j k : X) : ℝ :=
  ∑ S ∈ ((Finset.univ.erase j).erase k).powerset, f S * Q2 z j k S
noncomputable def cB {X : Type} [Fintype X] [DecidableEq X] (f : Finset X → ℝ) (z : X → ℝ) (j k : X) : ℝ :=
  ∑ S ∈ ((Finset.univ.erase j).erase k).powerset, (f (insert j S) - f S) * Q2 z j k S
noncomputable def cC {X : Type} [Fintype X] [DecidableEq X] (f : Finset X → ℝ) (z : X → ℝ) (j k : X) : ℝ :=
  ∑ S ∈ ((Finset.univ.erase j).erase k).powerset, (f (insert k S) - f S) * Q2 z j k S
noncomputable def cD {X : Type} [Fintype X] [DecidableEq X] (f : Finset X → ℝ) (z : X → ℝ) (j k : X) : ℝ :=
  ∑ S ∈ ((Finset.univ.erase j).erase k).powerset, (f (insert j (insert k S)) - f (insert j S) - f (insert k S) + f S) * Q2 z j k S

lemma lin_deriv (P Q w : ℝ) : deriv (fun s : ℝ => P + Q * (w + s)) 0 = Q := by
  have h1 : HasDerivAt (fun s : ℝ => w + s) 1 0 := (hasDerivAt_id (0:ℝ)).const_add _
  exact (((h1.const_mul Q).const_add P).congr_deriv (by ring)).deriv

lemma poly {X : Type} [Fintype X] [DecidableEq X] (f : Finset X → ℝ) (z : X → ℝ) (j k : X) (hjk : j ≠ k)
    (y : X → ℝ) (hy : ∀ i, i ≠ j → i ≠ k → y i = z i) :
    F f y = cA f z j k + cB f z j k * y j + cC f z j k * y k + cD f z j k * y j * y k := by
  rw [F2 f y j k hjk]
  unfold cA cB cC cD
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Q2_congr y z j k hy S]
  ring

theorem solution {X : Type} [Fintype X] [DecidableEq X] (f : Finset X → ℝ) (hf : IsNMS f)
    (z : X → ℝ) (hz : InUnitCube z) :
    ((∀ j : X, 0 ≤ partialDeriv (F f) j z ∧ partialDeriv (partialDeriv (F f) j) j z = 0) ∧
      ∀ j k : X, j ≠ k → partialDeriv (partialDeriv (F f) k) j z ≤ 0) ∧
    ∀ j k : X, j ≠ k → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ConvexOn ℝ {t : ℝ | InUnitCube (z + t • (a • Pi.single j (1 : ℝ) - b • Pi.single k (1 : ℝ)))}
          (fun t => F f (z + t • (a • Pi.single j (1 : ℝ) - b • Pi.single k (1 : ℝ)))) ∧
      (gradDot (F f) z (a • Pi.single j (1 : ℝ) - b • Pi.single k (1 : ℝ)) = 0 →
        ∀ t : ℝ, InUnitCube (z + t • (a • Pi.single j (1 : ℝ) - b • Pi.single k (1 : ℝ))) →
          F f z ≤ F f (z + t • (a • Pi.single j (1 : ℝ) - b • Pi.single k (1 : ℝ)))) := by
  obtain ⟨_, hmono, hsub⟩ := hf
  have hD : ∀ j k : X, j ≠ k → cD f z j k ≤ 0 := by
    intro j k hjk
    refine Finset.sum_nonpos (fun S hS => ?_)
    have hSU := Finset.mem_powerset.mp hS
    have hjS : j ∉ S := fun h => Finset.notMem_erase j _ (Finset.mem_of_mem_erase (hSU h))
    have hkS : k ∉ S := fun h => Finset.notMem_erase k _ (hSU h)
    have h := hsub (insert j S) (insert k S)
    have e1 : insert j S ∪ insert k S = insert j (insert k S) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have e2 : insert j S ∩ insert k S = S := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exact absurd (h1.symm.trans h2) hjk
        · exact h2
        · exact h1
        · exact h1
      · intro hx; exact ⟨Or.inr hx, Or.inr hx⟩
    rw [e1, e2] at h
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Q2_nonneg z hz j k S)
  refine ⟨⟨fun j => ⟨?_, ?_⟩, fun j k hjk => ?_⟩, fun j k hjk a b ha hb => ?_⟩
  · rw [pd1]
    refine Finset.sum_nonneg (fun S _ => mul_nonneg ?_ (QQ_nonneg z hz j S))
    linarith [hmono S (insert j S) (Finset.subset_insert j S)]
  · have : (fun t : ℝ => partialDeriv (F f) j (z + t • Pi.single j (1:ℝ)))
        = fun _ => ∑ S ∈ (Finset.univ.erase j).powerset, (f (insert j S) - f S) * QQ z j S := by
      funext t
      rw [pd1]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      rw [QQ_congr _ z j (fun i hi => by simp [hi]) S]
    unfold partialDeriv at this ⊢
    rw [this]; simp
  · have inner : ∀ t : ℝ, partialDeriv (F f) k (z + t • Pi.single j (1:ℝ)) =
        cC f z j k + cD f z j k * (z j + t) := by
      intro t
      unfold partialDeriv
      have hfun : (fun s : ℝ => F f (z + t • Pi.single j (1:ℝ) + s • Pi.single k (1 : ℝ))) =
          fun s => (cA f z j k + cB f z j k * (z j + t)) + (cC f z j k + cD f z j k * (z j + t)) * (z k + s) := by
        funext s
        rw [poly f z j k hjk _ (fun i h1 h2 => by simp [h1, h2])]
        simp [hjk, hjk.symm]
        ring
      rw [hfun, lin_deriv]
    have e : (fun t : ℝ => partialDeriv (F f) k (z + t • Pi.single j (1:ℝ))) =
        fun t => cC f z j k + cD f z j k * (z j + t) := funext inner
    unfold partialDeriv at e ⊢
    rw [e, lin_deriv]; exact hD j k hjk
  · set d : X → ℝ := a • Pi.single j (1 : ℝ) - b • Pi.single k (1 : ℝ) with hd
    have hDn : cD f z j k ≤ 0 := hD j k hjk
    have hg : ∀ t : ℝ, F f (z + t • d) = cA f z j k + cB f z j k * (z j + t * a) + cC f z j k * (z k - t * b)
        + cD f z j k * (z j + t * a) * (z k - t * b) := by
      intro t
      rw [poly f z j k hjk _ (fun i h1 h2 => by simp [hd, h1, h2])]
      simp [hd, hjk, hjk.symm]
      ring
    have hpj : partialDeriv (F f) j z = cB f z j k + cD f z j k * z k := by
      unfold partialDeriv
      have hfun : (fun s : ℝ => F f (z + s • Pi.single j (1 : ℝ))) =
          fun s => (cA f z j k + cC f z j k * z k) + (cB f z j k + cD f z j k * z k) * (z j + s) := by
        funext s
        rw [poly f z j k hjk _ (fun i h1 h2 => by simp [h1])]
        simp [hjk, hjk.symm]
        ring
      rw [hfun, lin_deriv]
    have hpk : partialDeriv (F f) k z = cC f z j k + cD f z j k * z j := by
      unfold partialDeriv
      have hfun : (fun s : ℝ => F f (z + s • Pi.single k (1 : ℝ))) =
          fun s => (cA f z j k + cB f z j k * z j) + (cC f z j k + cD f z j k * z j) * (z k + s) := by
        funext s
        rw [poly f z j k hjk _ (fun i h1 h2 => by simp [h2])]
        simp [hjk, hjk.symm]
        ring
      rw [hfun, lin_deriv]
    have hgd : gradDot (F f) z d = a * partialDeriv (F f) j z - b * partialDeriv (F f) k z := by
      unfold gradDot
      simp only [hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy p q hp hq hpq i
      have hx' := hx i; have hy' := hy i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx' hy' ⊢
      have e : z i + (p * x + q * y) * d i = p * (z i + x * d i) + q * (z i + y * d i) := by
        have : q = 1 - p := by linarith
        subst this; ring
      rw [e]
      constructor
      · nlinarith [mul_nonneg hp hx'.1, mul_nonneg hq hy'.1]
      · nlinarith [mul_le_mul_of_nonneg_left hx'.2 hp, mul_le_mul_of_nonneg_left hy'.2 hq]
    · intro x _ y _ p q hp hq hpq
      simp only [smul_eq_mul]
      rw [hg, hg, hg]
      have : q = 1 - p := by linarith
      subst this
      have : 0 ≤ (-cD f z j k) * a * b * (p * (1 - p) * (x - y) ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) ha) hb)
          (mul_nonneg (mul_nonneg hp hq) (sq_nonneg _))
      linear_combination this
    · intro h0 t _
      rw [hgd, hpj, hpk] at h0
      have h00 := hg 0
      simp only [zero_smul, add_zero, zero_mul, sub_zero] at h00
      rw [h00, hg t]
      have : 0 ≤ (-cD f z j k) * a * b * t ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) ha) hb) (sq_nonneg _)
      linear_combination this - t * h0
