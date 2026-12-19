-- Prove2me | solution 1 for ProperEqExtensive.Sec1.hypercube_properBR
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:32:58.210022+00:00
-- url     : https://prove2.me/submissions/e12be27a-3cbc-4d4a-aa0e-5d36f823a20a

import Mathlib
import Definitions.hex_49.hex_30.Def_ProperEqExtensive_Mass
import Theorems.hex_2e.hex_43.Thm_ProperEqExtensive_theorem_4_2

namespace ProperEqExtensive.Sec1

open ProperEqExtensive

noncomputable section

/-- Hypercube vertices `{0,1}^d ⊂ ℝ^d`. -/
abbrev cubeV (d : ℕ) : Finset (Fin d → ℝ) :=
  Finset.univ.image (fun b : Fin d → Bool => fun i => if b i then (1 : ℝ) else 0)

def oneI {d : ℕ} (i : Fin d) : Fin (d + d + 1) := (Fin.castAdd d i).succ
def zeroI {d : ℕ} (i : Fin d) : Fin (d + d + 1) := (Fin.natAdd d i).succ

def decH (d : ℕ) : Fin (d + d + 1) → Option (Fin d) :=
  Fin.cons none (Fin.append (fun i => some i) (fun i => some i))

@[simp] lemma decH_zero (d : ℕ) : decH d 0 = none := rfl
@[simp] lemma decH_one {d : ℕ} (i : Fin d) : decH d (oneI i) = some i := by
  simp [decH, oneI]
@[simp] lemma decH_zeroI {d : ℕ} (i : Fin d) : decH d (zeroI i) = some i := by
  simp only [decH, zeroI, Fin.cons_succ, Fin.append_right]

lemma cases3 {d : ℕ} {P : Fin (d + d + 1) → Prop} (h0 : P 0) (h1 : ∀ i, P (oneI i))
    (h2 : ∀ i, P (zeroI i)) : ∀ σ, P σ := by
  intro σ
  refine Fin.cases h0 (fun τ => ?_) σ
  refine Fin.addCases (fun i => h1 i) (fun i => h2 i) τ

def depthH (d : ℕ) : Fin (d + d + 1) → ℕ := Fin.cons 0 (fun _ => 1)

abbrev cube (d : ℕ) : TFDP where
  m := d + d + 1
  k := d
  root := 0
  parent := fun _ => 0
  dec := decH d
  dec_eq_none_iff := by
    refine cases3 (by simp) (fun i => ?_) (fun i => ?_)
    · simp only [decH_one, reduceCtorEq, false_iff]; exact Fin.succ_ne_zero _
    · simp only [decH_zeroI, reduceCtorEq, false_iff]; exact Fin.succ_ne_zero _
  actions_nonempty := fun j => ⟨oneI j, decH_one j⟩
  depth := depthH d
  depth_lt := by
    refine cases3 (fun j h => by simp at h) (fun i j _ => ?_) (fun i j _ => ?_)
    · simp [depthH, oneI]
    · simp [depthH, zeroI]

lemma oneI_ne_zeroI {d : ℕ} (j : Fin d) : oneI j ≠ zeroI j := by
  intro h
  have := congrArg Fin.val h
  simp [oneI, zeroI] at this
  exact absurd j.isLt (by omega)

lemma decH_iff {d : ℕ} (j : Fin d) :
    ∀ σ, decH d σ = some j ↔ σ = oneI j ∨ σ = zeroI j := by
  refine cases3 ?_ (fun i => ?_) (fun i => ?_)
  · simp only [decH_zero, reduceCtorEq, false_iff]
    rintro (h | h) <;> exact Fin.succ_ne_zero _ h.symm
  · rw [decH_one, Option.some.injEq]
    constructor
    · rintro rfl; left; rfl
    · rintro (h | h)
      · have := congrArg Fin.val h; simp [oneI] at this; exact Fin.ext this
      · have := congrArg Fin.val h; simp [oneI, zeroI] at this; omega
  · rw [decH_zeroI, Option.some.injEq]
    constructor
    · rintro rfl; right; rfl
    · rintro (h | h)
      · have := congrArg Fin.val h; simp [oneI, zeroI] at this; omega
      · have := congrArg Fin.val h; simp [zeroI] at this; exact Fin.ext (by omega)

lemma acts_eq {d : ℕ} (j : Fin d) : (cube d).acts j = {oneI j, zeroI j} := by
  ext σ
  simp only [TFDP.acts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact decH_iff j σ

lemma seq_mem {d : ℕ} (y : Fin (d + d + 1) → ℝ) :
    y ∈ (cube d).seqPoly ↔ y 0 = 1 ∧ (∀ j, y 0 = y (oneI j) + y (zeroI j)) ∧ ∀ σ, 0 ≤ y σ := by
  unfold TFDP.seqPoly
  simp only [Set.mem_setOf_eq, acts_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun j => by rw [h2 j, Finset.sum_pair (oneI_ne_zeroI j)], h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun j => by rw [h2 j, Finset.sum_pair (oneI_ne_zeroI j)], h3⟩

/-- The lift of `v ∈ ℝ^d` to the sequence form: root `1`, `(i:1) ↦ v i`, `(i:0) ↦ 1 - v i`. -/
def lift {d : ℕ} (v : Fin d → ℝ) : Fin (d + d + 1) → ℝ := Fin.cons 1 (Fin.append v (1 - v))

@[simp] lemma lift_zero {d : ℕ} (v : Fin d → ℝ) : lift v 0 = 1 := rfl
@[simp] lemma lift_one {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : lift v (oneI i) = v i := by
  simp [lift, oneI]
@[simp] lemma lift_zeroI {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : lift v (zeroI i) = 1 - v i := by
  simp only [lift, zeroI, Fin.cons_succ, Fin.append_right, Pi.sub_apply, Pi.one_apply]

lemma sum3 {d : ℕ} (f : Fin (d + d + 1) → ℝ) :
    ∑ σ, f σ = f 0 + ∑ i, f (oneI i) + ∑ i, f (zeroI i) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_add]
  simp only [oneI, zeroI]
  ring

lemma lift_mem {d : ℕ} (v : Fin d → ℝ) (h0 : ∀ i, 0 ≤ v i) (h1 : ∀ i, v i ≤ 1) :
    lift v ∈ (cube d).seqPoly := by
  rw [seq_mem]
  refine ⟨rfl, fun j => by simp, ?_⟩
  refine cases3 (by simp) (fun i => by simp [h0]) (fun i => by simp [h1])

/-- The utility vector on sequences. -/
def uL {d : ℕ} (u : Fin d → ℝ) : Fin (d + d + 1) → ℝ := Fin.cons 0 (Fin.append u 0)

@[simp] lemma uL_zero {d : ℕ} (u : Fin d → ℝ) : uL u 0 = 0 := rfl
@[simp] lemma uL_one {d : ℕ} (u : Fin d → ℝ) (i : Fin d) : uL u (oneI i) = u i := by
  simp [uL, oneI]
@[simp] lemma uL_zeroI {d : ℕ} (u : Fin d → ℝ) (i : Fin d) : uL u (zeroI i) = 0 := by
  simp only [uL, zeroI, Fin.cons_succ, Fin.append_right, Pi.zero_apply]

lemma ip_uL {d : ℕ} (u : Fin d → ℝ) (y : Fin (d + d + 1) → ℝ) :
    ip (uL u) y = ∑ i, u i * y (oneI i) := by
  unfold ip; rw [sum3]; simp

lemma ip_lift {d : ℕ} (u v : Fin d → ℝ) : ip (uL u) (lift v) = ip u v := by
  rw [ip_uL]; simp [ip]

lemma pure_eq {d : ℕ} : (cube d).pure = (cubeV d).image lift := by
  ext s
  simp only [TFDP.pure, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hb' := (seq_mem _).1 hb
    refine ⟨fun i => if b (oneI i) then 1 else 0, ⟨fun i => b (oneI i), rfl⟩, ?_⟩
    funext σ
    revert σ
    refine cases3 ?_ (fun i => ?_) (fun i => ?_)
    · rw [lift_zero]; exact hb'.1.symm
    · rw [lift_one]; rfl
    · rw [lift_zeroI]
      have := hb'.2.1 i
      rw [hb'.1] at this
      have e : (cube d).toReal b (oneI i) = if b (oneI i) then 1 else 0 := rfl
      rw [e] at this
      linarith
  · rintro ⟨v, ⟨b', rfl⟩, rfl⟩
    refine ⟨Fin.cons true (Fin.append b' (fun i => !b' i)), ?_, ?_⟩
    · have : (cube d).toReal (Fin.cons true (Fin.append b' (fun i => !b' i))) =
          lift (fun i => if b' i then (1 : ℝ) else 0) := by
        funext σ
        revert σ
        refine cases3 ?_ (fun i => ?_) (fun i => ?_)
        · simp [TFDP.toReal]
        · rw [lift_one]; simp [TFDP.toReal, oneI]
        · rw [lift_zeroI]; simp only [TFDP.toReal, zeroI, Fin.cons_succ, Fin.append_right]; cases b' i <;> simp
      rw [this]
      apply lift_mem <;> intro i <;> split_ifs <;> norm_num
    · funext σ
      revert σ
      refine cases3 ?_ (fun i => ?_) (fun i => ?_)
      · simp [TFDP.toReal]
      · rw [lift_one]; simp [TFDP.toReal, oneI]
      · rw [lift_zeroI]; simp only [TFDP.toReal, zeroI, Fin.cons_succ, Fin.append_right]; cases b' i <;> simp

lemma lift_inj {d : ℕ} : Function.Injective (lift : (Fin d → ℝ) → _) := by
  intro v w h
  funext i
  have := congrFun h (oneI i)
  simpa using this

lemma nPure_eq {d : ℕ} : (cube d).nPure = 2 ^ d := by
  unfold TFDP.nPure
  rw [pure_eq, Finset.card_image_of_injective _ lift_inj, Finset.card_image_of_injective]
  · simp
  · intro b c h
    funext i
    have := congrFun h i
    by_cases hb : b i <;> by_cases hc : c i <;> simp_all

lemma ustar_le {d : ℕ} (u : Fin d → ℝ) (hu0 : ∀ i, u i ≤ 0) (y : Fin (d + d + 1) → ℝ)
    (hy : y ∈ (cube d).seqPoly) : ip (uL u) y ≤ 0 := by
  rw [ip_uL]
  apply Finset.sum_nonpos
  intro i _
  exact mul_nonpos_of_nonpos_of_nonneg (hu0 i) (((seq_mem y).1 hy).2.2 _)

lemma ustar_zero_of {d : ℕ} (u : Fin d → ℝ) (hu0 : ∀ i, u i ≤ 0) (σ : Fin (d + d + 1))
    (hσ : lift (0 : Fin d → ℝ) σ = 1) : (cube d).ustar (uL u) σ = 0 := by
  unfold TFDP.ustar
  apply IsGreatest.csSup_eq
  refine ⟨⟨lift 0, ⟨lift_mem _ (fun _ => le_rfl) (fun _ => zero_le_one), hσ⟩, ?_⟩, ?_⟩
  · beta_reduce; rw [ip_lift]; simp [ip]
  · rintro _ ⟨y, ⟨hy, _⟩, rfl⟩
    exact ustar_le u hu0 y hy

lemma ustar_one {d : ℕ} (u : Fin d → ℝ) (hu0 : ∀ i, u i ≤ 0) (i : Fin d) :
    (cube d).ustar (uL u) (oneI i) = u i := by
  classical
  unfold TFDP.ustar
  apply IsGreatest.csSup_eq
  refine ⟨⟨lift (Pi.single i 1), ⟨lift_mem _ ?_ ?_, by simp⟩, ?_⟩, ?_⟩
  · intro j; by_cases h : j = i <;> simp [Pi.single_apply, h]
  · intro j; by_cases h : j = i <;> simp [Pi.single_apply, h]
  · beta_reduce; rw [ip_lift]; simp [ip, Pi.single_apply]
  · rintro _ ⟨y, ⟨hy, hyi⟩, rfl⟩
    beta_reduce; rw [ip_uL]
    have hnn := ((seq_mem y).1 hy).2.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hyi, mul_one]
    have : ∑ j ∈ Finset.univ.erase i, u j * y (oneI j) ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hu0 j) (hnn _)
    linarith

theorem hypercube_properBR' {d : ℕ} (u : Fin d → ℝ) (hu0 : ∀ i, u i ≤ 0)
    (hsort : ∀ i j : Fin d, i ≤ j → u j ≤ u i) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (e : ℝ) (he0 : 0 < e) (he : e ≤ ε ^ (2 ^ d + 1) / (16 * ((2 : ℝ) ^ d) ^ 2 * (2 * d + 1))) :
    IsEpsProperBRVert (cubeV d) u ε (fun i => e ^ (i.val + 1)) := by
  set T := cube d with hT
  set η := T.epsHat ε with hη
  have hηval : η = ε ^ (2 ^ d + 1) / (8 * ((2 : ℝ) ^ d) ^ 2 * (2 * d + 1)) := by
    rw [hη, TFDP.epsHat, nPure_eq]
    push_cast
    congr 2
    show ((d + d + 1 : ℕ) : ℝ) = 2 * d + 1
    push_cast; ring
  have hden : 0 < 8 * ((2 : ℝ) ^ d) ^ 2 * (2 * d + 1) := by positivity
  have hpow : ε ^ (2 ^ d + 1) ≤ 1 := pow_le_one₀ hε0.le hε1
  have hpow0 : 0 < ε ^ (2 ^ d + 1) := pow_pos hε0 _
  have heη : e ≤ η / 2 := by
    rw [hηval, div_div]
    convert he using 2
    ring
  have hη0 : 0 < η := by rw [hηval]; positivity
  have hη1 : η ≤ 1 := by
    rw [hηval, div_le_one hden]
    have : (1 : ℝ) ≤ 8 * ((2 : ℝ) ^ d) ^ 2 * (2 * d + 1) := by
      have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ d) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      have h2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
    linarith
  have he1 : e ≤ 1 / 2 := by linarith
  have hx0 : ∀ i : Fin d, 0 < e ^ (i.val + 1) := fun i => pow_pos he0 _
  have hxe : ∀ i : Fin d, e ^ (i.val + 1) ≤ e := fun i =>
    pow_le_of_le_one he0.le (by linarith) (by omega)
  set x : Fin d → ℝ := fun i => e ^ (i.val + 1) with hx
  have hseq : T.IsSeqProperBR (uL u) η (lift x) := by
    refine ⟨lift_mem x (fun i => (hx0 i).le) (fun i => by linarith [hxe i]), ?_, ?_⟩
    · refine cases3 (by simp) (fun i => by simpa using hx0 i) (fun i => ?_)
      simp only [lift_zeroI]; linarith [hxe i]
    · have hzero : ∀ σ, (lift (0 : Fin d → ℝ) σ = 1) → T.ustar (uL u) σ = 0 :=
        fun σ h => ustar_zero_of u hu0 σ h
      have hle0 : ∀ σ, T.ustar (uL u) σ ≤ 0 := by
        refine cases3 (hzero 0 rfl).le (fun i => by rw [ustar_one u hu0]; exact hu0 i)
          (fun i => (hzero _ (by simp)).le)
      intro σ σ'
      revert σ
      refine cases3 (fun h => ?_) (fun i h => ?_) (fun i h => ?_)
      · rw [hzero 0 rfl] at h; linarith [hle0 σ']
      · rw [ustar_one u hu0] at h
        simp only [lift_one, hx]
        revert h
        revert σ'
        refine cases3 (fun _ => ?_) (fun j h => ?_) (fun j _ => ?_)
        · simp only [lift_zero, mul_one]; linarith [hxe i]
        · rw [ustar_one u hu0] at h
          simp only [lift_one]
          have hji : j.val + 2 ≤ i.val + 1 := by
            by_contra hc
            have : i ≤ j := by rw [Fin.le_iff_val_le_val]; omega
            linarith [hsort i j this]
          calc e ^ (i.val + 1) ≤ e ^ (j.val + 2) :=
                pow_le_pow_of_le_one he0.le (by linarith) hji
            _ = e * e ^ (j.val + 1) := by ring
            _ ≤ η * e ^ (j.val + 1) := by
                apply mul_le_mul_of_nonneg_right (by linarith) (hx0 j).le
        · simp only [lift_zeroI]
          have := hxe j
          have := hxe i
          nlinarith
      · rw [hzero _ (by simp)] at h; linarith [hle0 σ']
  obtain ⟨w, hwpos, hwsum, hxw, hword⟩ :=
    ((theorem_4_2.1 T (uL u) ε hε0).2 hε1 (lift x) hseq)
  have hmem : ∀ v ∈ cubeV d, lift v ∈ T.pure := fun v hv => by
    rw [pure_eq]; exact Finset.mem_image_of_mem _ hv
  refine ⟨fun v => w (lift v), fun v hv => hwpos _ (hmem v hv), ?_, ?_, ?_⟩
  · rw [← hwsum, pure_eq, Finset.sum_image (fun a _ b _ h => lift_inj h)]
  · funext i
    have := congrFun hxw (oneI i)
    rw [lift_one] at this
    rw [this, pure_eq, Finset.sum_image (fun a _ b _ h => lift_inj h)]
    simp [Finset.sum_apply]
  · intro v hv v' hv' hlt
    apply hword _ (hmem v hv) _ (hmem v' hv')
    rw [ip_lift, ip_lift]; exact hlt

end

end ProperEqExtensive.Sec1

open ProperEqExtensive in
theorem solution {d : ℕ} (u : Fin d → ℝ) (hu0 : ∀ i, u i ≤ 0)
    (hsort : ∀ i j : Fin d, i ≤ j → u j ≤ u i) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (e : ℝ) (he0 : 0 < e) (he : e ≤ ε ^ (2 ^ d + 1) / (16 * ((2 : ℝ) ^ d) ^ 2 * (2 * d + 1))) :
    IsEpsProperBRVert (Finset.univ.image (fun b : Fin d → Bool => fun i => if b i then (1 : ℝ) else 0))
      u ε (fun i => e ^ (i.val + 1)) :=
  ProperEqExtensive.Sec1.hypercube_properBR' u hu0 hsort ε hε0 hε1 e he0 he
