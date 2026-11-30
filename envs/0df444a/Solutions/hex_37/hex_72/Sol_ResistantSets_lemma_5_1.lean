-- Prove2me | solution 1 for ResistantSets.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T17:08:54.677848+00:00
-- url     : https://prove2.me/submissions/dafe820a-a51e-4317-8c80-132950ca09f0

import Mathlib
import Definitions.hex_18.hex_c0.Def_ResistantSets_twist
import Definitions.hex_a8.hex_15.Def_ResistantSets_IsMinimalPoint
import Definitions.hex_95.hex_c9.Def_ResistantSets_IsResistant
import Definitions.hex_ad.hex_bb.Def_ResistantSets_IsValidPair
import Definitions.hex_26.hex_91.Def_ResistantSets_IsStraightInfeasiblePath
import Definitions.hex_c6.hex_7d.Def_ResistantSets_IsPolar
import Definitions.hex_74.hex_bb.Def_ResistantSets_circuitVerts

/-!
Lemma 5.1 (Straight Circuit), Abdi–Cornuéjols–Lee.
Informal proof. Write `K_s` (`circVert`) for vertex `s` of the circuit, periodic with period `2L`,
`K_{s+1} = K_s △ e_{ι(s mod L)}`. Every coordinate other than the last is some `ι p`.
Claim: if `w = K_s △ e_{ι p} ∉ S` then `w △ e_n ∈ S`. The arc `K_{s0}, …, K_{s0+L-1}`
(`s0 = p+1+eL`) avoids coordinate `ι p`, contains `K_s` at position `t`, and its ends flipped at
`ι p` are `K_{s0-1}` and `K_{s0+L}`. Path propagation in direction `ι p` on a subarc shows the
feasible `ι p`-lifts cannot sit on both sides of `t`. If all lifts before `t` are infeasible,
the path `K_{s0-1}, lifts…, w, K_s` is straight infeasible with feasible `e_n`-lifted ends;
otherwise use `K_s, w, lifts…, K_{s0+L}`. Path propagation in direction `e_n` gives `w △ e_n ∈ S`.
Finish: `cmpl (K_s △ e_n) = K_{s+L}`, so `cmpl (u △ e_n)` is also adjacent to `K`; apply the claim
to `u` and to `cmpl (u △ e_n)` and use that `S` has no antipodal points.
-/
namespace ResistantSets.Common
open ResistantSets

theorem rs_mem_twist {n : ℕ} (S : Finset (Fin n → Bool)) (x y : Fin n → Bool) :
    y ∈ twist S x ↔ vxor y x ∈ S := by
  unfold twist
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
    have : vxor (vxor z x) x = z := by funext j; simp [vxor]
    rwa [this]
  · intro h
    exact Finset.mem_image.2 ⟨vxor y x, h, by funext j; simp [vxor]⟩

@[simp] theorem rs_vxor_apply {n : ℕ} (x y : Fin n → Bool) (j : Fin n) :
    vxor x y j = xor (x j) (y j) := rfl

@[simp] theorem rs_unitVec_apply {n : ℕ} (i j : Fin n) : unitVec i j = decide (j = i) := rfl

@[simp] theorem rs_cmpl_apply {n : ℕ} (x : Fin n → Bool) (j : Fin n) : cmpl x j = !x j := rfl

@[simp] theorem rs_chi_apply {n : ℕ} (C : Finset (Fin n)) (j : Fin n) :
    chi C j = decide (j ∈ C) := rfl

theorem rs_vxor_comm {n : ℕ} (x y : Fin n → Bool) : vxor x y = vxor y x := by
  funext j; simp [Bool.xor_comm]

theorem rs_vxor_assoc {n : ℕ} (x y z : Fin n → Bool) :
    vxor (vxor x y) z = vxor x (vxor y z) := by
  funext j; simp

@[simp] theorem rs_vxor_vxor_cancel {n : ℕ} (x y : Fin n → Bool) : vxor (vxor x y) y = x := by
  funext j; simp

@[simp] theorem rs_vxor_self {n : ℕ} (x : Fin n → Bool) : vxor x x = fun _ => false := by
  funext j; simp

@[simp] theorem rs_vxor_zero {n : ℕ} (x : Fin n → Bool) : vxor x (fun _ => false) = x := by
  funext j; simp

theorem rs_cmpl_eq_vxor {n : ℕ} (x : Fin n → Bool) : cmpl x = vxor x (fun _ => true) := by
  funext j; simp

/-- The support order on `{0,1}ⁿ` is the pointwise order of `Fin n → Bool`. -/
theorem rs_le_iff {n : ℕ} (c a : Fin n → Bool) : c ≤ a ↔ ∀ i, c i = true → a i = true := by
  simp only [Pi.le_def, Bool.le_iff_imp]

theorem rs_isMinimalPoint_iff {n : ℕ} (T : Finset (Fin n → Bool)) (a : Fin n → Bool) :
    IsMinimalPoint T a ↔ Minimal (· ∈ T) a := by
  unfold IsMinimalPoint
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun c hc hca => (h c hc ((rs_le_iff c a).1 hca)).ge⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun c hc hca => le_antisymm ((rs_le_iff c a).2 hca) (h hc ((rs_le_iff c a).2 hca))⟩

/-- Every point of a set of `{0,1}ⁿ` lies above a minimal point of that set. -/
theorem rs_exists_minimalPoint_le {n : ℕ} (T : Finset (Fin n → Bool)) (a : Fin n → Bool)
    (ha : a ∈ T) : ∃ b, IsMinimalPoint T b ∧ ∀ i, b i = true → a i = true := by
  obtain ⟨b, hba, hb⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ T) a ha
  exact ⟨b, (rs_isMinimalPoint_iff T b).2 hb, (rs_le_iff b a).1 hba⟩

/-- Minimal points of `S △ x`, stated without the image. -/
theorem rs_isMinimalPoint_twist {n : ℕ} (S : Finset (Fin n → Bool)) (x a : Fin n → Bool) :
    IsMinimalPoint (twist S x) a ↔
      vxor a x ∈ S ∧ ∀ c, vxor c x ∈ S → (∀ i, c i = true → a i = true) → c = a := by
  unfold IsMinimalPoint
  simp only [rs_mem_twist]

/-- Lemma 4.8 (Sight Propagation); first proved as lemma_4_8. -/
theorem rs_sight_propagation {n : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (x y : Fin n → Bool) (hxy : IsValidPair S x y) (i : Fin n)
    (hi : vxor x (unitVec i) ∉ S) :
    Xor (vxor y (unitVec i) ∈ S ∧
        IsValidPair S (vxor x (unitVec i)) (vxor y (unitVec i)))
      (vxor y (unitVec i) ∉ S ∧ IsValidPair S (vxor x (unitVec i)) y) := by
  obtain ⟨hx, hy, hmin⟩ := hxy
  set p := vxor y x with hp
  have hmin' := (rs_isMinimalPoint_twist S x p).1 hmin
  obtain ⟨hpT, hpmin⟩ := hmin'
  set e := unitVec i
  -- pair facts in terms of p
  have key1 : vxor (vxor y e) (vxor x e) = p := by
    funext j; simp [p]; cases y j <;> cases x j <;> cases e j <;> rfl
  have key2 : vxor y (vxor x e) = vxor p e := by
    funext j; simp [p]
  have twx : ∀ c, vxor c (vxor x e) = vxor (vxor c e) x := by
    intro c; funext j; simp; cases c j <;> cases x j <;> cases e j <;> rfl
  have hyeS : vxor y e ∈ S ↔ vxor (vxor p e) x ∈ S := by
    have : vxor (vxor p e) x = vxor y e := by
      funext j; simp [p]; cases y j <;> cases x j <;> cases e j <;> rfl
    rw [this]
  -- exclusivity is immediate; reduce to one implication each way
  suffices H : (vxor y e ∈ S → IsMinimalPoint (twist S (vxor x e)) p) ∧
      (vxor y e ∉ S → IsMinimalPoint (twist S (vxor x e)) (vxor p e)) by
    by_cases hA : vxor y e ∈ S
    · exact Or.inl ⟨⟨hA, hi, hA, by rw [key1]; exact H.1 hA⟩, fun h => h.1 hA⟩
    · exact Or.inr ⟨⟨hA, hi, hy, by rw [key2]; exact H.2 hA⟩, fun h => hA h.1⟩
  have he_apply : ∀ j, e j = decide (j = i) := fun j => rfl
  by_cases hpi : p i = true
  · -- p_i = 1: y △ eᵢ ∉ S
    have hnot : vxor y e ∉ S := by
      intro hA
      have := hpmin (vxor p e) (hyeS.1 hA) (by
        intro j hj; by_cases hji : j = i
        · subst hji; exact hpi
        · simpa [he_apply, hji] using hj)
      have h2 := congrFun this i
      simp [he_apply] at h2
    refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
    rw [rs_isMinimalPoint_twist]
    refine ⟨by rw [twx]; simpa using hpT, fun c hc hcle => ?_⟩
    rw [twx] at hc
    have := hpmin (vxor c e) hc (by
      intro j hj; by_cases hji : j = i
      · subst hji; exact hpi
      · have := hcle j; simp [he_apply, hji] at hj this ⊢; exact this hj)
    rw [← this]; simp
  · -- p_i = 0
    have hpi0 : p i = false := by simpa using hpi
    have he_notT : vxor e x ∉ S := by
      rw [rs_vxor_comm]; exact hi
    -- Remark 4.7
    have claim : ∀ z, vxor z x ∈ S → (∀ j, z j = true → (vxor p e) j = true) → z i = true →
        z = vxor p e := by
      intro z hz hzle hzi
      obtain ⟨z', hz'min, hz'le⟩ := rs_exists_minimalPoint_le (twist S x) z
        ((rs_mem_twist S x z).2 hz)
      by_cases hz'i : z' i = true
      · exfalso
        have hne : z' ≠ p := by intro h; rw [h] at hz'i; simp [hpi0] at hz'i
        have hdis := hS x z' p hz'min hmin hne
        have hz'e : z' = e := by
          funext j; by_cases hji : j = i
          · subst hji; simp [he_apply, hz'i]
          · have h1 := hdis j
            have h2 := hzle j; have h3 := hz'le j
            simp [he_apply, hji] at h2 ⊢
            cases hz' : z' j
            · rfl
            · exact absurd ⟨hz', h2 (h3 hz')⟩ h1
        have := ((rs_isMinimalPoint_twist S x z').1 hz'min).1
        rw [hz'e] at this; exact he_notT this
      · have hz'p : z' = p := by
          have hz'm := ((rs_isMinimalPoint_twist S x z').1 hz'min).1
          exact hpmin z' hz'm (by
            intro j hj; by_cases hji : j = i
            · subst hji; exact absurd hj hz'i
            · have := hzle j (hz'le j hj); simpa [he_apply, hji] using this)
        funext j; by_cases hji : j = i
        · subst hji; simp [he_apply, hzi, hpi0]
        · have h1 := hzle j; have h2 := hz'le j
          rw [hz'p] at h2
          simp [he_apply, hji] at h1 ⊢
          cases hzj : z j
          · cases hpj : p j
            · rfl
            · rw [h2 hpj] at hzj; exact absurd hzj (by simp)
          · exact (h1 hzj).symm
    constructor
    · intro hA
      rw [rs_isMinimalPoint_twist]
      refine ⟨by rw [twx]; exact hyeS.1 hA, fun c hc hcle => ?_⟩
      rw [twx] at hc
      have hci : c i = false := by
        cases h : c i
        · rfl
        · rw [hcle i h] at hpi0; exact absurd hpi0 (by simp)
      have := claim (vxor c e) hc (by
        intro j hj; by_cases hji : j = i
        · subst hji; simp [he_apply, hpi0]
        · simp [he_apply, hji] at hj ⊢; exact hcle j hj) (by simp [he_apply, hci])
      have := congrArg (fun w => vxor w e) this
      simpa using this
    · intro hA
      rw [rs_isMinimalPoint_twist]
      refine ⟨by rw [twx]; simpa using hpT, fun c hc hcle => ?_⟩
      rw [twx] at hc
      by_cases hci : c i = true
      · have := hpmin (vxor c e) hc (by
          intro j hj; by_cases hji : j = i
          · subst hji; simp [he_apply, hci] at hj
          · have := hcle j; simp [he_apply, hji] at hj this ⊢; exact this hj)
        rw [← this]; simp
      · exfalso
        have hci0 : c i = false := by simpa using hci
        have := claim (vxor c e) hc (by
          intro j hj; by_cases hji : j = i
          · subst hji; simp [he_apply, hpi0]
          · simp [he_apply, hji] at hj ⊢; have := hcle j hj; simpa [he_apply, hji] using this)
          (by simp [he_apply, hci0])
        have hcp : c = p := by
          have := congrArg (fun w => vxor w e) this
          simpa using this
        rw [hcp] at hc
        exact hA (hyeS.2 hc)


theorem rs_mem_seqPrefix {n ℓ : ℕ} (ι : Fin ℓ → Fin n) (j : ℕ) (k : Fin n) :
    k ∈ seqPrefix ι j ↔ ∃ q : Fin ℓ, q.val < j ∧ ι q = k := by
  unfold seqPrefix; simp

theorem rs_pathVertex_zero {n ℓ : ℕ} (a : Fin n → Bool) (ι : Fin ℓ → Fin n) :
    pathVertex a ι 0 = a := by
  funext k; simp [pathVertex, rs_mem_seqPrefix]

/-- `ι q ∉ seqPrefix ι q` for injective `ι`. -/
theorem rs_not_mem_seqPrefix_self {n ℓ : ℕ} {ι : Fin ℓ → Fin n} (hι : Function.Injective ι)
    (q : Fin ℓ) : ι q ∉ seqPrefix ι q.val := by
  rw [rs_mem_seqPrefix]
  rintro ⟨q', hq', h⟩
  have := hι h; subst this; omega

theorem rs_mem_seqPrefix_succ {n ℓ : ℕ} (ι : Fin ℓ → Fin n) (q : Fin ℓ) (k : Fin n) :
    k ∈ seqPrefix ι (q.val + 1) ↔ k ∈ seqPrefix ι q.val ∨ k = ι q := by
  simp only [rs_mem_seqPrefix]
  constructor
  · rintro ⟨q', hq', rfl⟩
    by_cases h : q'.val < q.val
    · exact Or.inl ⟨q', h, rfl⟩
    · right; congr 1; ext; omega
  · rintro (⟨q', hq', rfl⟩ | rfl)
    · exact ⟨q', by omega, rfl⟩
    · exact ⟨q, by omega, rfl⟩

theorem rs_pathVertex_succ {n ℓ : ℕ} (a : Fin n → Bool) {ι : Fin ℓ → Fin n}
    (hι : Function.Injective ι) (q : Fin ℓ) :
    pathVertex a ι (q.val + 1) = vxor (pathVertex a ι q.val) (unitVec (ι q)) := by
  funext k
  have h1 := rs_mem_seqPrefix_succ ι q k
  have h2 := rs_not_mem_seqPrefix_self hι q
  simp only [pathVertex, rs_vxor_apply, rs_chi_apply, rs_unitVec_apply]
  by_cases hk : k = ι q
  · subst hk; simp [h2, h1]
  · by_cases hm : k ∈ seqPrefix ι q.val <;> simp [hk, hm, h1]

/-- If `a ∉ S` and `a △ e_c ∈ S`, then `a` sees `a △ e_c`. -/
theorem rs_validPair_unitVec {n : ℕ} (S : Finset (Fin n → Bool)) (a : Fin n → Bool) (c : Fin n)
    (ha : a ∉ S) (hac : vxor a (unitVec c) ∈ S) : IsValidPair S a (vxor a (unitVec c)) := by
  refine ⟨ha, hac, ?_⟩
  rw [rs_isMinimalPoint_twist]
  have he : vxor (vxor a (unitVec c)) a = unitVec c := by
    funext k; simp; cases a k <;> simp
  rw [he]
  refine ⟨by rw [rs_vxor_comm]; exact hac, fun z hz hzle => ?_⟩
  by_cases hzc : z c = true
  · funext k; by_cases hk : k = c
    · subst hk; simp [hzc]
    · have := hzle k; simp [hk] at this ⊢; exact this
  · exfalso
    have hz0 : z = fun _ => false := by
      funext k; by_cases hk : k = c
      · subst hk; simpa using hzc
      · have := hzle k; simp [hk] at this; simpa using this
    rw [hz0, rs_vxor_comm, rs_vxor_zero] at hz; exact ha hz

/-- Invariant along the path: vertex `j` sees `p △ v_j`, with `c ∈ supp p ⊆ {c} ∪ prefix_j`. -/
def PathInv {n ℓ : ℕ} (S : Finset (Fin n → Bool)) (a : Fin n → Bool) (ι : Fin ℓ → Fin n)
    (c : Fin n) (j : ℕ) (p : Fin n → Bool) : Prop :=
  IsValidPair S (pathVertex a ι j) (vxor p (pathVertex a ι j)) ∧ p c = true ∧
    ∀ k, p k = true → k = c ∨ k ∈ seqPrefix ι j

theorem rs_pathInv_step {n ℓ : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (a : Fin n → Bool) {ι : Fin ℓ → Fin n} (hι : Function.Injective ι) (c : Fin n)
    (hc : ∀ q, ι q ≠ c) (q : Fin ℓ) (hnext : pathVertex a ι (q.val + 1) ∉ S)
    (p : Fin n → Bool) (hp : PathInv S a ι c q.val p) :
    ∃ p', PathInv S a ι c (q.val + 1) p' ∧ ∀ k, p k = true → p' k = true := by
  obtain ⟨hv, hpc, hsupp⟩ := hp
  set v := pathVertex a ι q.val
  set i := ι q
  have hsucc : pathVertex a ι (q.val + 1) = vxor v (unitVec i) := rs_pathVertex_succ a hι q
  have hpi : p i = false := by
    cases h : p i
    · rfl
    · rcases hsupp i h with h' | h'
      · exact absurd h' (hc q)
      · exact absurd h' (rs_not_mem_seqPrefix_self hι q)
  have hsub : ∀ k, k ∈ seqPrefix ι q.val → k ∈ seqPrefix ι (q.val + 1) := fun k hk =>
    (rs_mem_seqPrefix_succ ι q k).2 (Or.inl hk)
  have hnext' : vxor v (unitVec i) ∉ S := hsucc ▸ hnext
  rcases rs_sight_propagation S hS v (vxor p v) hv i hnext' with ⟨⟨_, h1⟩, _⟩ | ⟨⟨_, h2⟩, _⟩
  · refine ⟨p, ⟨?_, hpc, fun k hk => (hsupp k hk).imp id (hsub k)⟩, fun k hk => hk⟩
    rw [hsucc]
    have : vxor (vxor p v) (unitVec i) = vxor p (vxor v (unitVec i)) := rs_vxor_assoc _ _ _
    rwa [this] at h1
  · refine ⟨vxor p (unitVec i), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hsucc]
      have : vxor p v = vxor (vxor p (unitVec i)) (vxor v (unitVec i)) := by
        funext k; simp; cases p k <;> cases v k <;> simp
      rwa [this] at h2
    · simp [Ne.symm (hc q), hpc, i]
    · intro k hk
      by_cases hki : k = i
      · exact Or.inr ((rs_mem_seqPrefix_succ ι q k).2 (Or.inr hki))
      · have : p k = true := by simpa [hki] using hk
        exact (hsupp k this).imp id (hsub k)
    · intro k hk
      by_cases hki : k = i
      · rw [hki] at hk; rw [hpi] at hk; exact absurd hk (by simp)
      · simp [hki, hk]

theorem rs_pathInv_reach {n ℓ : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (a : Fin n → Bool) {ι : Fin ℓ → Fin n} (hP : IsStraightInfeasiblePath S a ι) (c : Fin n)
    (hc : ∀ q, ι q ≠ c) :
    ∀ m j p, j + m ≤ ℓ → PathInv S a ι c j p →
      ∃ p', PathInv S a ι c (j + m) p' ∧ ∀ k, p k = true → p' k = true := by
  intro m
  induction m with
  | zero => intro j p _ hp; exact ⟨p, hp, fun k hk => hk⟩
  | succ m ih =>
    intro j p hjm hp
    obtain ⟨p', hp', hle⟩ := ih j p (by omega) hp
    obtain ⟨p'', hp'', hle'⟩ := rs_pathInv_step S hS a hP.1 c hc ⟨j + m, by omega⟩
      (hP.2 _ (by simp; omega)) p' hp'
    exact ⟨p'', by simpa [Nat.add_assoc] using hp'', fun k hk => hle' k (hle k hk)⟩

/-- Path propagation (Lemma 4.10) for a general coordinate `c` avoided by the path. -/
theorem rs_path_propagation {n ℓ : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (a : Fin n → Bool) (ι : Fin ℓ → Fin n) (hP : IsStraightInfeasiblePath S a ι) (c : Fin n)
    (hc : ∀ q, ι q ≠ c) (ha : vxor a (unitVec c) ∈ S)
    (hb : vxor (pathVertex a ι ℓ) (unitVec c) ∈ S) :
    ∀ j ≤ ℓ, vxor (pathVertex a ι j) (unitVec c) ∈ S := by
  intro j hj
  have h0 : PathInv S a ι c 0 (unitVec c) := by
    refine ⟨?_, by simp, fun k hk => Or.inl (by simpa using hk)⟩
    rw [rs_pathVertex_zero, rs_vxor_comm]
    exact rs_validPair_unitVec S a c (by simpa [rs_pathVertex_zero] using hP.2 0 (by omega)) ha
  obtain ⟨pj, hpj, hle1⟩ := rs_pathInv_reach S hS a hP c hc j 0 _ (by omega) h0
  rw [Nat.zero_add] at hpj
  obtain ⟨pl, hpl, hle2⟩ := rs_pathInv_reach S hS a hP c hc (ℓ - j) j pj (by omega) hpj
  rw [Nat.add_sub_cancel' hj] at hpl
  -- at `b`, both `pl` and `e_c` are minimal points of `S △ b` containing `c`
  have hbv := rs_validPair_unitVec S _ c (hP.2 ℓ le_rfl) hb
  have hm1 := hpl.1.2.2
  rw [rs_vxor_vxor_cancel] at hm1
  have hm2 := hbv.2.2
  have he : vxor (vxor (pathVertex a ι ℓ) (unitVec c)) (pathVertex a ι ℓ) = unitVec c := by
    funext k; simp; cases pathVertex a ι ℓ k <;> simp
  rw [he] at hm2
  have hpl_eq : pl = unitVec c := by
    by_contra hne
    exact hS _ pl (unitVec c) hm1 hm2 hne c ⟨hpl.2.1, by simp⟩
  have hpj_eq : pj = unitVec c := by
    funext k
    by_cases hk : k = c
    · subst hk; simp [hpj.2.1]
    · have := hle2 k; rw [hpl_eq] at this
      simp [hk] at this ⊢; simpa using this
  have := hpj.1.2.1
  rw [hpj_eq, rs_vxor_comm] at this
  exact this

/-- If `0 ∈ S △ x`, a minimal point of `S △ x` is `0`. -/
theorem rs_pathVertex_vxor {n ℓ : ℕ} (c d : Fin n → Bool) (ι : Fin ℓ → Fin n) (k : ℕ) :
    pathVertex (vxor c d) ι k = vxor (pathVertex c ι k) d := by
  funext i; simp only [pathVertex, rs_vxor_apply]
  cases c i <;> cases d i <;> cases chi (seqPrefix ι k) i <;> rfl

theorem rs_mem_seqPrefix_cons {n ℓ : ℕ} (j : Fin n) (ι : Fin ℓ → Fin n) (k : ℕ) (i : Fin n) :
    i ∈ seqPrefix (Fin.cons j ι : Fin (ℓ + 1) → Fin n) (k + 1) ↔ i = j ∨ i ∈ seqPrefix ι k := by
  simp only [rs_mem_seqPrefix]
  constructor
  · rintro ⟨q, hq, rfl⟩
    cases q using Fin.cases with
    | zero => left; simp
    | succ q => right; exact ⟨q, by simp at hq; omega, by simp⟩
  · rintro (rfl | ⟨q, hq, rfl⟩)
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨q.succ, by simp; omega, by simp⟩

/-- Prepending direction `j` to a path from `c`: vertex `k + 1` is vertex `k` of `ι` flipped at `j`. -/
theorem rs_pathVertex_cons {n ℓ : ℕ} (c : Fin n → Bool) (j : Fin n) (ι : Fin ℓ → Fin n)
    (hj : ∀ q, ι q ≠ j) (k : ℕ) :
    pathVertex c (Fin.cons j ι : Fin (ℓ + 1) → Fin n) (k + 1) =
      vxor (pathVertex c ι k) (unitVec j) := by
  have hjn : j ∉ seqPrefix ι k := by
    rw [rs_mem_seqPrefix]; rintro ⟨q, -, hq⟩; exact hj q hq
  funext i
  simp only [pathVertex, rs_vxor_apply, rs_chi_apply, rs_unitVec_apply, rs_mem_seqPrefix_cons]
  by_cases hi : i = j
  · subst hi; simp [hjn]
  · simp [hi]

theorem rs_mem_seqPrefix_snoc {n ℓ : ℕ} (ι : Fin ℓ → Fin n) (j : Fin n) (k : ℕ) (i : Fin n) :
    i ∈ seqPrefix (Fin.snoc ι j : Fin (ℓ + 1) → Fin n) k ↔
      i ∈ seqPrefix ι k ∨ (ℓ < k ∧ i = j) := by
  simp only [rs_mem_seqPrefix]
  constructor
  · rintro ⟨q, hq, rfl⟩
    cases q using Fin.lastCases with
    | last => right; simp at hq ⊢; omega
    | cast q => left; exact ⟨q, by simpa using hq, by simp⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨hk, rfl⟩)
    · exact ⟨q.castSucc, by simpa using hq, by simp⟩
    · exact ⟨Fin.last ℓ, by simpa using hk, by simp⟩

theorem rs_pathVertex_snoc_le {n ℓ : ℕ} (a : Fin n → Bool) (ι : Fin ℓ → Fin n) (j : Fin n)
    (k : ℕ) (hk : k ≤ ℓ) :
    pathVertex a (Fin.snoc ι j : Fin (ℓ + 1) → Fin n) k = pathVertex a ι k := by
  funext i
  simp only [pathVertex, rs_vxor_apply, rs_chi_apply, rs_mem_seqPrefix_snoc]
  have : ¬ ℓ < k := by omega
  simp [this]

theorem rs_pathVertex_snoc_last {n ℓ : ℕ} (a : Fin n → Bool) (ι : Fin ℓ → Fin n) (j : Fin n)
    (hj : ∀ q, ι q ≠ j) :
    pathVertex a (Fin.snoc ι j : Fin (ℓ + 1) → Fin n) (ℓ + 1) =
      vxor (pathVertex a ι ℓ) (unitVec j) := by
  have hjn : j ∉ seqPrefix ι (ℓ + 1) := by
    rw [rs_mem_seqPrefix]; rintro ⟨q, -, hq⟩; exact hj q hq
  have hpre : seqPrefix ι (ℓ + 1) = seqPrefix ι ℓ := by
    ext i; simp only [rs_mem_seqPrefix]
    exact ⟨fun ⟨q, _, h⟩ => ⟨q, q.isLt, h⟩, fun ⟨q, _, h⟩ => ⟨q, by omega, h⟩⟩
  funext i
  simp only [pathVertex, rs_vxor_apply, rs_chi_apply, rs_unitVec_apply, rs_mem_seqPrefix_snoc]
  rw [← hpre]
  by_cases hi : i = j
  · subst hi; simp [hjn]
  · simp [hi]

/-- Extend a straight infeasible path at the front by an unused direction `j`. -/
theorem rs_isip_cons {n ℓ : ℕ} (S : Finset (Fin n → Bool)) (a : Fin n → Bool)
    (ι : Fin ℓ → Fin n) (hP : IsStraightInfeasiblePath S a ι) (j : Fin n) (hj : ∀ q, ι q ≠ j)
    (h : vxor a (unitVec j) ∉ S) :
    IsStraightInfeasiblePath S (vxor a (unitVec j)) (Fin.cons j ι : Fin (ℓ + 1) → Fin n) := by
  refine ⟨Fin.cons_injective_iff.2 ⟨by rintro ⟨q, hq⟩; exact hj q hq, hP.1⟩, ?_⟩
  intro k hk
  cases k with
  | zero => rw [rs_pathVertex_zero]; exact h
  | succ k =>
    rw [rs_pathVertex_cons _ _ _ hj, rs_pathVertex_vxor, rs_vxor_vxor_cancel]
    exact hP.2 k (by omega)

/-- Extend a straight infeasible path at the back by an unused direction `j`. -/
theorem rs_isip_snoc {n ℓ : ℕ} (S : Finset (Fin n → Bool)) (a : Fin n → Bool)
    (ι : Fin ℓ → Fin n) (hP : IsStraightInfeasiblePath S a ι) (j : Fin n) (hj : ∀ q, ι q ≠ j)
    (h : vxor (pathVertex a ι ℓ) (unitVec j) ∉ S) :
    IsStraightInfeasiblePath S a (Fin.snoc ι j : Fin (ℓ + 1) → Fin n) := by
  refine ⟨?_, ?_⟩
  · intro p q hpq
    cases p using Fin.lastCases with
    | last =>
      cases q using Fin.lastCases with
      | last => rfl
      | cast q => simp at hpq; exact absurd hpq.symm (hj q)
    | cast p =>
      cases q using Fin.lastCases with
      | last => simp at hpq; exact absurd hpq (hj p)
      | cast q => simp at hpq; rw [hP.1 hpq]
  · intro k hk
    by_cases hkl : k ≤ ℓ
    · rw [rs_pathVertex_snoc_le _ _ _ _ hkl]; exact hP.2 k hkl
    · obtain rfl : k = ℓ + 1 := by omega
      rw [rs_pathVertex_snoc_last _ _ _ hj]; exact h


/-! ### Straight circuits (first proved in lemma_5_1) -/

theorem rs_mem_seqSuffix {n ℓ : ℕ} (ι : Fin ℓ → Fin n) (j : ℕ) (k : Fin n) :
    k ∈ seqSuffix ι j ↔ ∃ q : Fin ℓ, j ≤ q.val ∧ ι q = k := by
  unfold seqSuffix; simp

theorem rs_decide_xor (A B : Prop) [Decidable A] [Decidable B] :
    (decide A ^^ decide B) = decide (¬(A ↔ B)) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

theorem rs_mod_cases {t M : ℕ} (h : t < 2 * M) :
    (t % M = t ∧ t < M) ∨ (t % M = t - M ∧ M ≤ t) := by
  by_cases ht : t < M
  · exact Or.inl ⟨Nat.mod_eq_of_lt ht, ht⟩
  · right
    refine ⟨?_, by omega⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Vertex `s` of the straight circuit `(v₀ : ι)`, `ι` of length `L`; periodic with period `2L`. -/
def circVert {n L : ℕ} (v₀ : Fin n → Bool) (ι : Fin L → Fin n) (s : ℕ) : Fin n → Bool :=
  fun c => xor (v₀ c)
    (decide (∃ p : Fin L, ι p = c ∧ p.val < s % (2 * L) ∧ s % (2 * L) ≤ p.val + L))

theorem rs_circVert_apply {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (s : ℕ) (p : Fin L) :
    circVert v₀ ι s (ι p) =
      xor (v₀ (ι p)) (decide (p.val < s % (2 * L) ∧ s % (2 * L) ≤ p.val + L)) := by
  unfold circVert
  congr 1
  apply decide_eq_decide.2
  constructor
  · rintro ⟨q, hq, h⟩; rw [hι hq] at h; exact h
  · intro h; exact ⟨p, rfl, h⟩

theorem rs_circVert_apply_of_not {n L : ℕ} (v₀ : Fin n → Bool) (ι : Fin L → Fin n) (s : ℕ)
    (c : Fin n) (hc : ∀ p, ι p ≠ c) : circVert v₀ ι s c = v₀ c := by
  unfold circVert; simp [hc]

theorem rs_circVert_mod {n L : ℕ} (v₀ : Fin n → Bool) (ι : Fin L → Fin n) (s : ℕ) :
    circVert v₀ ι (s % (2 * L)) = circVert v₀ ι s := by
  unfold circVert; simp

theorem rs_circVert_add_period {n L : ℕ} (v₀ : Fin n → Bool) (ι : Fin L → Fin n) (s : ℕ) :
    circVert v₀ ι (s + 2 * L) = circVert v₀ ι s := by
  unfold circVert; simp [Nat.add_mod_right]

theorem rs_circVert_zero {n L : ℕ} (v₀ : Fin n → Bool) (ι : Fin L → Fin n) :
    circVert v₀ ι 0 = v₀ := by
  funext c; unfold circVert; simp

/-- One step along the circuit: `K_{s+1} = K_s △ e_{ι (s mod L)}`. -/
theorem rs_circVert_step {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (hL : 0 < L) (s : ℕ) :
    circVert v₀ ι (s + 1) = vxor (circVert v₀ ι s) (unitVec (ι ⟨s % L, Nat.mod_lt _ hL⟩)) := by
  funext c
  by_cases hc : ∃ p, ι p = c
  · obtain ⟨p, rfl⟩ := hc
    rw [rs_vxor_apply, rs_circVert_apply _ hι, rs_circVert_apply _ hι, rs_unitVec_apply]
    have hpq : (ι p = ι ⟨s % L, Nat.mod_lt _ hL⟩) ↔ p.val = s % L :=
      hι.eq_iff.trans Fin.ext_iff
    simp only [hpq]
    clear hpq
    rw [← Nat.mod_add_mod s (2 * L) 1]
    have hm : s % L = s % (2 * L) % L := (Nat.mod_mod_of_dvd s (dvd_mul_left L 2)).symm
    have ht : s % (2 * L) < 2 * L := Nat.mod_lt _ (by omega)
    have hp := p.isLt
    generalize s % L = r at *
    generalize s % (2 * L) = t at *
    subst hm
    rw [Bool.xor_assoc]
    congr 1
    rcases rs_mod_cases (M := 2 * L) (t := t + 1) (by omega) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases rs_mod_cases (M := L) (t := t) (by omega) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rw [h1, h2, rs_decide_xor, decide_eq_decide] <;> omega
  · push_neg at hc
    rw [rs_vxor_apply, rs_circVert_apply_of_not _ _ _ _ hc, rs_circVert_apply_of_not _ _ _ _ hc,
      rs_unitVec_apply]
    have hne : c ≠ ι ⟨s % L, Nat.mod_lt _ hL⟩ := fun h => hc _ h.symm
    simp [hne]

/-- The arc of length `m` from `K_s`: coordinates `ι (s mod L), ι (s+1 mod L), …`. -/
def arcSeq {n L : ℕ} (ι : Fin L → Fin n) (hL : 0 < L) (s m : ℕ) : Fin m → Fin n :=
  fun q => ι ⟨(s + q.val) % L, Nat.mod_lt _ hL⟩

theorem rs_arcSeq_injective {n L : ℕ} {ι : Fin L → Fin n} (hι : Function.Injective ι)
    (hL : 0 < L) (s m : ℕ) (hm : m ≤ L) : Function.Injective (arcSeq ι hL s m) := by
  intro q q' h
  have h1 := congrArg Fin.val (hι h)
  simp only at h1
  have h2 : q.val ≡ q'.val [MOD L] := Nat.ModEq.add_left_cancel' s h1
  unfold Nat.ModEq at h2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact Fin.ext h2

/-- Vertex `j` of the arc from `K_s` is `K_{s+j}`. -/
theorem rs_arc_vertex {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (hL : 0 < L) (s m : ℕ) (hm : m ≤ L) :
    ∀ j ≤ m, pathVertex (circVert v₀ ι s) (arcSeq ι hL s m) j = circVert v₀ ι (s + j) := by
  intro j
  induction j with
  | zero => intro _; rw [rs_pathVertex_zero]; rfl
  | succ j ih =>
    intro hj
    rw [rs_pathVertex_succ _ (rs_arcSeq_injective hι hL s m hm) ⟨j, by omega⟩, ih (by omega),
      ← Nat.add_assoc, rs_circVert_step _ hι hL]
    rfl

theorem rs_circVert_prefix {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (j : ℕ) (hj : j ≤ L) (hL : 0 < L) :
    circVert v₀ ι j = vxor v₀ (chi (seqPrefix ι j)) := by
  funext c
  by_cases hc : ∃ p, ι p = c
  · obtain ⟨p, rfl⟩ := hc
    rw [rs_circVert_apply _ hι, rs_vxor_apply, rs_chi_apply, Nat.mod_eq_of_lt (by omega)]
    congr 1; apply decide_eq_decide.2
    rw [rs_mem_seqPrefix]
    constructor
    · intro h; exact ⟨p, h.1, rfl⟩
    · rintro ⟨q, hq, h⟩; rw [hι h] at hq; exact ⟨hq, by omega⟩
  · push_neg at hc
    rw [rs_circVert_apply_of_not _ _ _ _ hc, rs_vxor_apply, rs_chi_apply]
    simp [rs_mem_seqPrefix, hc]

theorem rs_circVert_suffix {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (j : ℕ) (hj : j ≤ L) :
    circVert v₀ ι (L + j) = vxor v₀ (chi (seqSuffix ι j)) := by
  funext c
  by_cases hc : ∃ p, ι p = c
  · obtain ⟨p, rfl⟩ := hc
    have hp := p.isLt
    rw [rs_circVert_apply _ hι, rs_vxor_apply, rs_chi_apply]
    congr 1; apply decide_eq_decide.2
    rw [rs_mem_seqSuffix]
    have e : (∃ q : Fin L, j ≤ q.val ∧ ι q = ι p) ↔ j ≤ p.val :=
      ⟨fun ⟨q, hq, h⟩ => hι h ▸ hq, fun h => ⟨p, h, rfl⟩⟩
    rw [e]
    rcases rs_mod_cases (M := 2 * L) (t := L + j) (by omega) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rw [h1] <;> omega
  · push_neg at hc
    rw [rs_circVert_apply_of_not _ _ _ _ hc, rs_vxor_apply, rs_chi_apply]
    simp [rs_mem_seqSuffix, hc]

theorem rs_circVert_mem {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (hL : 0 < L) (s : ℕ) :
    circVert v₀ ι s ∈ circuitVerts v₀ ι := by
  rw [← rs_circVert_mod]
  have ht : s % (2 * L) < 2 * L := Nat.mod_lt _ (by omega)
  generalize s % (2 * L) = t at *
  unfold circuitVerts
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  by_cases h : t ≤ L
  · exact Or.inl ⟨t, Finset.mem_range.2 (by omega), (rs_circVert_prefix _ hι t h hL).symm⟩
  · refine Or.inr ⟨t - L, Finset.mem_range.2 (by omega), ?_⟩
    rw [← rs_circVert_suffix _ hι _ (by omega)]; congr 1; omega

theorem rs_exists_circVert {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (hL : 0 < L) (w : Fin n → Bool) (hw : w ∈ circuitVerts v₀ ι) :
    ∃ s, w = circVert v₀ ι s := by
  unfold circuitVerts at hw
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hw
  rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> rw [Finset.mem_range] at hj
  · exact ⟨j, (rs_circVert_prefix _ hι j (by omega) hL).symm⟩
  · exact ⟨L + j, (rs_circVert_suffix _ hι j (by omega)).symm⟩

/-- `ι` of length `n − 1`, injective and avoiding `ℓ`, hits every other coordinate. -/
theorem rs_seq_surj {n L : ℕ} {ι : Fin L → Fin n} (hι : Function.Injective ι) (ℓ : Fin n)
    (hlast : ∀ p, ι p ≠ ℓ) (hLn : L + 1 = n) : ∀ c, c ≠ ℓ → ∃ p, ι p = c := by
  have hsub : Finset.univ.image ι ⊆ Finset.univ.erase ℓ := by
    intro x hx; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨p, rfl⟩ := hx; simp [hlast p]
  have hcard : (Finset.univ.erase ℓ).card ≤ (Finset.univ.image ι).card := by
    rw [Finset.card_image_of_injective _ hι, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp; omega
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro c hc
  have : c ∈ Finset.univ.image ι := heq ▸ (by simp [hc])
  simpa using this

/-- The antipode of `K_s △ e_ℓ` is `K_{s+L}` for a circuit in the plane `x_ℓ = 0` using
every other coordinate. -/
theorem rs_circVert_antipode {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (ℓ : Fin n) (hlast : ∀ p, ι p ≠ ℓ)
    (hsurj : ∀ c, c ≠ ℓ → ∃ p, ι p = c) (hv : v₀ ℓ = false) (s : ℕ) :
    cmpl (vxor (circVert v₀ ι s) (unitVec ℓ)) = circVert v₀ ι (s + L) := by
  funext c
  by_cases hc : c = ℓ
  · subst hc
    have hn : ∀ p, ι p ≠ c := hlast
    rw [rs_cmpl_apply, rs_vxor_apply, rs_circVert_apply_of_not _ _ _ _ hn,
      rs_circVert_apply_of_not _ _ _ _ hn, hv]
    simp
  · obtain ⟨p, rfl⟩ := hsurj c hc
    have hp := p.isLt
    rw [rs_cmpl_apply, rs_vxor_apply, rs_circVert_apply _ hι, rs_circVert_apply _ hι,
      rs_unitVec_apply, ← Nat.mod_add_mod s (2 * L) L]
    simp only [hlast p, decide_false, Bool.xor_false]
    have ht : s % (2 * L) < 2 * L := Nat.mod_lt _ (by omega)
    generalize s % (2 * L) = t at *
    rcases rs_mod_cases (M := 2 * L) (t := t + L) (by omega) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rw [h1] <;> cases v₀ (ι p) <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_not] <;>
      rw [Bool.eq_iff_iff] <;> simp <;> omega

/-- The arc `K_{s0}, …, K_{s0+L-1}` with `s0 = p + 1 + eL` avoids coordinate `ι p`. -/
theorem rs_arcSeq_avoid {n L : ℕ} {ι : Fin L → Fin n} (hι : Function.Injective ι)
    (hL : 0 < L) (p : Fin L) (e a m : ℕ) (ha : p.val + 1 + e * L ≤ a)
    (ham : a + m ≤ p.val + 1 + e * L + (L - 1)) : ∀ q, arcSeq ι hL a m q ≠ ι p := by
  intro q h
  have h1 := congrArg Fin.val (hι h)
  simp only at h1
  have hq := q.isLt
  have hp := p.isLt
  rw [show a + q.val = (p.val + 1 + (a - (p.val + 1 + e * L) + q.val)) + e * L by omega,
    Nat.add_mul_mod_self_right] at h1
  rcases rs_mod_cases (M := L) (t := p.val + 1 + (a - (p.val + 1 + e * L) + q.val)) (by omega)
    with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega

/-- Step at `p + eL`: flipping `K_{p+1+eL}` at `ι p` gives `K_{p+eL}`. -/
theorem rs_circVert_flip {n L : ℕ} (v₀ : Fin n → Bool) {ι : Fin L → Fin n}
    (hι : Function.Injective ι) (hL : 0 < L) (p : Fin L) (e : ℕ) :
    vxor (circVert v₀ ι (p.val + e * L + 1)) (unitVec (ι p)) = circVert v₀ ι (p.val + e * L) := by
  rw [rs_circVert_step _ hι hL]
  have : (⟨(p.val + e * L) % L, Nat.mod_lt _ hL⟩ : Fin L) = p := by
    ext; simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.isLt]
  rw [this, rs_vxor_vxor_cancel]

/-- Claim of Lemma 5.1 on one arc: `K_{s0+t} △ e_{ι p} ∉ S` forces its `e_ℓ`-lift into `S`. -/
theorem rs_claim_arc {n L : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (v₀ : Fin n → Bool) {ι : Fin L → Fin n} (hι : Function.Injective ι) (hL : 0 < L)
    (ℓ : Fin n) (hlast : ∀ p, ι p ≠ ℓ) (hinf : ∀ s, circVert v₀ ι s ∉ S)
    (hlift : ∀ s, vxor (circVert v₀ ι s) (unitVec ℓ) ∈ S) (p : Fin L) (e t : ℕ)
    (ht : t ≤ L - 1)
    (hw : vxor (circVert v₀ ι (p.val + 1 + e * L + t)) (unitVec (ι p)) ∉ S) :
    vxor (vxor (circVert v₀ ι (p.val + 1 + e * L + t)) (unitVec (ι p))) (unitVec ℓ) ∈ S := by
  set K := circVert v₀ ι with hK
  set s0 := p.val + 1 + e * L with hs0
  set i := ι p with hi
  have hil : i ≠ ℓ := hlast p
  have hav := rs_arcSeq_avoid hι hL p e
  have hstart : vxor (K s0) (unitVec i) = K (p.val + e * L) := by
    rw [show s0 = p.val + e * L + 1 by omega]; exact rs_circVert_flip v₀ hι hL p e
  have hend : vxor (K (s0 + (L - 1))) (unitVec i) = K (s0 + L) := by
    have := rs_circVert_flip v₀ hι hL p (e + 1)
    rw [show p.val + (e + 1) * L + 1 = s0 + L by rw [hs0, Nat.add_mul]; omega,
      show p.val + (e + 1) * L = s0 + (L - 1) by rw [hs0, Nat.add_mul]; omega] at this
    show vxor (circVert v₀ ι (s0 + (L - 1))) (unitVec (ι p)) = circVert v₀ ι (s0 + L)
    rw [← this, rs_vxor_vxor_cancel]
  -- the feasible `e_i`-lifts of the arc cannot lie on both sides of position `t`
  have hdich : (∀ j < t, vxor (K (s0 + j)) (unitVec i) ∉ S) ∨
      (∀ j, t < j → j ≤ L - 1 → vxor (K (s0 + j)) (unitVec i) ∉ S) := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨j1, hj1, h1⟩, ⟨j2, hj2, hj2', h2⟩⟩ := hcon
    have hv := rs_arc_vertex v₀ hι hL (s0 + j1) (j2 - j1) (by omega)
    have hP : IsStraightInfeasiblePath S (K (s0 + j1)) (arcSeq ι hL (s0 + j1) (j2 - j1)) :=
      ⟨rs_arcSeq_injective hι hL _ _ (by omega), fun k hk => by rw [hv k hk]; exact hinf _⟩
    have := rs_path_propagation S hS _ _ hP i (hav _ _ (by omega) (by omega)) h1
      (by rw [hv _ le_rfl, show s0 + j1 + (j2 - j1) = s0 + j2 by omega]; exact h2)
      (t - j1) (by omega)
    rw [hv _ (by omega), show s0 + j1 + (t - j1) = s0 + t by omega] at this
    exact hw this
  have hc : ∀ q : Fin L, ι q ≠ ℓ := hlast
  rcases hdich with hA | hB
  · -- path `K_{s0-1}, lifts of K_{s0}, …, K_{s0+t}` then `K_{s0+t}`
    set σ := arcSeq ι hL s0 t
    have hv := rs_arc_vertex v₀ hι hL s0 t (by omega)
    have hpv : ∀ j ≤ t, pathVertex (vxor (K s0) (unitVec i)) σ j = vxor (K (s0 + j)) (unitVec i) := by
      intro j hj; rw [rs_pathVertex_vxor, hv j hj]
    have hP0 : IsStraightInfeasiblePath S (vxor (K s0) (unitVec i)) σ := by
      refine ⟨rs_arcSeq_injective hι hL _ _ (by omega), fun j hj => ?_⟩
      rw [hpv j hj]
      rcases Nat.lt_or_ge j t with h | h
      · exact hA j h
      · rw [show j = t by omega]; exact hw
    have hσi : ∀ q, σ q ≠ i := hav s0 t le_rfl (by omega)
    have hlastv : vxor (pathVertex (vxor (K s0) (unitVec i)) σ t) (unitVec i) = K (s0 + t) := by
      rw [hpv t le_rfl, rs_vxor_vxor_cancel]
    have hP1 := rs_isip_snoc S _ σ hP0 i hσi (by rw [hlastv]; exact hinf _)
    have hcl : ∀ q, (Fin.snoc σ i : Fin (t + 1) → Fin n) q ≠ ℓ := by
      intro q
      cases q using Fin.lastCases with
      | last => simpa using hil
      | cast q => simpa [σ, arcSeq] using hc _
    have := rs_path_propagation S hS _ _ hP1 ℓ hcl
      (by rw [hstart]; exact hlift _)
      (by rw [rs_pathVertex_snoc_last _ _ _ hσi, hlastv]; exact hlift _) t (by omega)
    rw [rs_pathVertex_snoc_le _ _ _ _ le_rfl, hpv t le_rfl] at this
    exact this
  · -- path `K_{s0+t}, w, lifts of K_{s0+t+1}, …, K_{s0+L-1}`
    set m := L - 1 - t
    set σ := arcSeq ι hL (s0 + t) m
    set x := K (s0 + t)
    set w := vxor x (unitVec i)
    have hv := rs_arc_vertex v₀ hι hL (s0 + t) m (by omega)
    have hpv : ∀ k ≤ m, pathVertex w σ k = vxor (K (s0 + t + k)) (unitVec i) := by
      intro k hk; rw [rs_pathVertex_vxor, hv k hk]
    have hσi : ∀ q, σ q ≠ i := hav (s0 + t) m (by omega) (by omega)
    have hP0 : IsStraightInfeasiblePath S w σ := by
      refine ⟨rs_arcSeq_injective hι hL _ _ (by omega), fun k hk => ?_⟩
      rw [hpv k hk]
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; exact hw
      · rw [Nat.add_assoc]; exact hB (t + k) (by omega) (by omega)
    have hwx : vxor w (unitVec i) = x := rs_vxor_vxor_cancel _ _
    have hP1 := rs_isip_cons S w σ hP0 i hσi (by rw [hwx]; exact hinf _)
    have hcl : ∀ q, (Fin.cons i σ : Fin (m + 1) → Fin n) q ≠ ℓ := by
      intro q
      cases q using Fin.cases with
      | zero => simpa using hil
      | succ q => simpa [σ, arcSeq] using hc _
    have := rs_path_propagation S hS _ _ hP1 ℓ hcl
      (by rw [hwx]; exact hlift _)
      (by
        rw [rs_pathVertex_cons _ _ _ hσi, rs_pathVertex_vxor, hpv m le_rfl, rs_vxor_vxor_cancel,
          show s0 + t + m = s0 + (L - 1) by omega, hend]
        exact hlift _) 1 (by omega)
    have h0 := rs_pathVertex_cons (vxor w (unitVec i)) i σ hσi 0
    rw [Nat.zero_add] at h0
    rw [h0, rs_pathVertex_zero, rs_vxor_vxor_cancel] at this
    exact this

/-- Claim of Lemma 5.1: for `w = K_s △ e_{ι p}`, `w ∉ S` implies `w △ e_ℓ ∈ S`. -/
theorem rs_claim {n L : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (v₀ : Fin n → Bool) {ι : Fin L → Fin n} (hι : Function.Injective ι) (hL : 0 < L)
    (ℓ : Fin n) (hlast : ∀ p, ι p ≠ ℓ) (hinf : ∀ s, circVert v₀ ι s ∉ S)
    (hlift : ∀ s, vxor (circVert v₀ ι s) (unitVec ℓ) ∈ S) (s : ℕ) (p : Fin L)
    (hw : vxor (circVert v₀ ι s) (unitVec (ι p)) ∉ S) :
    vxor (vxor (circVert v₀ ι s) (unitVec (ι p))) (unitVec ℓ) ∈ S := by
  have key : ∃ e t, t ≤ L - 1 ∧ circVert v₀ ι (p.val + 1 + e * L + t) = circVert v₀ ι s := by
    rw [← rs_circVert_mod]
    have hs : s % (2 * L) < 2 * L := Nat.mod_lt _ (by omega)
    have hp := p.isLt
    generalize s % (2 * L) = s' at *
    by_cases h1 : p.val + 1 ≤ s' ∧ s' ≤ p.val + L
    · exact ⟨0, s' - p.val - 1, by omega, by congr 1; omega⟩
    · by_cases h2 : s' ≤ p.val
      · refine ⟨1, s' + L - p.val - 1, by omega, ?_⟩
        rw [← rs_circVert_add_period v₀ ι s']; congr 1; omega
      · exact ⟨1, s' - p.val - L - 1, by omega, by congr 1; omega⟩
  obtain ⟨e, t, ht, heq⟩ := key
  rw [← heq] at hw ⊢
  exact rs_claim_arc S hS v₀ hι hL ℓ hlast hinf hlift p e t ht hw

/-- Lemma 5.1 for a circuit `(v₀ : ι)` with `ι` of length `L = n − 1` in the plane `x_ℓ = 0`. -/
theorem rs_straight_circuit {n L : ℕ} (hLn : L + 1 = n) (S : Finset (Fin n → Bool))
    (hS : IsResistant S) (hanti : ¬ HasAntipodal S) (v₀ : Fin n → Bool) (ι : Fin L → Fin n)
    (hK : IsStraightCircuit ι) (ℓ : Fin n)
    (hKinf : ∀ w ∈ circuitVerts v₀ ι, w ∉ S)
    (hKplane : ∀ w ∈ circuitVerts v₀ ι, w ℓ = false)
    (hKlift : ∀ w ∈ circuitVerts v₀ ι, vxor w (unitVec ℓ) ∈ S)
    (u : Fin n → Bool) (hu : u ℓ = false)
    (hadj : ∃ w ∈ circuitVerts v₀ ι, ∃ i : Fin n, u = vxor w (unitVec i)) :
    (u ∉ S ∧ cmpl (vxor u (unitVec ℓ)) ∉ S ∧ vxor u (unitVec ℓ) ∈ S ∧ cmpl u ∈ S) ∨
      (u ∈ S ∧ cmpl (vxor u (unitVec ℓ)) ∈ S ∧ vxor u (unitVec ℓ) ∉ S ∧ cmpl u ∉ S) := by
  obtain ⟨hL2, hι⟩ := hK
  have hL : 0 < L := by omega
  have hmem := rs_circVert_mem v₀ hι hL
  have hinf : ∀ s, circVert v₀ ι s ∉ S := fun s => hKinf _ (hmem s)
  have hlift : ∀ s, vxor (circVert v₀ ι s) (unitVec ℓ) ∈ S := fun s => hKlift _ (hmem s)
  have hplane : ∀ s, circVert v₀ ι s ℓ = false := fun s => hKplane _ (hmem s)
  have hlast : ∀ p, ι p ≠ ℓ := by
    intro p hp
    have h2 := hplane (p.val + 1)
    rw [rs_circVert_step _ hι hL, rs_vxor_apply, hplane, rs_unitVec_apply] at h2
    have : (⟨p.val % L, Nat.mod_lt _ hL⟩ : Fin L) = p := by
      ext; simp [Nat.mod_eq_of_lt p.isLt]
    rw [this, hp] at h2
    simp at h2
  have hsurj := rs_seq_surj hι ℓ hlast hLn
  have hv : v₀ ℓ = false := by have := hplane 0; rwa [rs_circVert_zero] at this
  have hno : ∀ y, y ∈ S → cmpl y ∉ S := fun y hy hc =>
    hanti ⟨y, hy, cmpl y, hc, fun i => by rw [rs_cmpl_apply]; cases y i <;> decide⟩
  obtain ⟨w, hw, i, rfl⟩ := hadj
  obtain ⟨s, rfl⟩ := rs_exists_circVert v₀ hι hL w hw
  have hil : i ≠ ℓ := by
    rintro rfl; rw [rs_vxor_apply, hplane] at hu; simp at hu
  obtain ⟨p, rfl⟩ := hsurj i hil
  have hclaim := rs_claim S hS v₀ hι hL ℓ hlast hinf hlift
  set u := vxor (circVert v₀ ι s) (unitVec (ι p))
  have hu' : cmpl (vxor u (unitVec ℓ)) = vxor (circVert v₀ ι (s + L)) (unitVec (ι p)) := by
    rw [← rs_circVert_antipode v₀ hι ℓ hlast hsurj hv s]
    funext c; simp only [u, rs_cmpl_apply, rs_vxor_apply]
    cases circVert v₀ ι s c <;> cases unitVec (ι p) c <;> cases unitVec ℓ c <;> rfl
  have hu'' : vxor (cmpl (vxor u (unitVec ℓ))) (unitVec ℓ) = cmpl u := by
    funext c; simp only [rs_cmpl_apply, rs_vxor_apply]
    cases u c <;> cases unitVec ℓ c <;> rfl
  have hc2 : cmpl (vxor u (unitVec ℓ)) ∉ S → cmpl u ∈ S := by
    intro h; rw [← hu'']; rw [hu'] at h ⊢; exact hclaim _ p h
  by_cases huS : u ∈ S
  · right
    have h1 : cmpl u ∉ S := hno u huS
    have h2 : cmpl (vxor u (unitVec ℓ)) ∈ S := by
      by_contra h; exact h1 (hc2 h)
    refine ⟨huS, h2, fun h => hno _ h h2, h1⟩
  · left
    have h1 : vxor u (unitVec ℓ) ∈ S := hclaim s p huS
    have h2 : cmpl (vxor u (unitVec ℓ)) ∉ S := hno _ h1
    exact ⟨huS, h2, h1, hc2 h2⟩

end ResistantSets.Common

open ResistantSets in
theorem solution {n : ℕ} (hn : 4 ≤ n) (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (hanti : ¬ HasAntipodal S) (v₀ : Fin n → Bool) (ι : Fin (n - 1) → Fin n)
    (hK : IsStraightCircuit ι)
    (hKinf : ∀ w ∈ circuitVerts v₀ ι, w ∉ S)
    (hKplane : ∀ w ∈ circuitVerts v₀ ι, w (lastCoord n (by omega)) = false)
    (hKlift : ∀ w ∈ circuitVerts v₀ ι, vxor w (unitVec (lastCoord n (by omega))) ∈ S)
    (u : Fin n → Bool) (hu : u (lastCoord n (by omega)) = false) (huK : u ∉ circuitVerts v₀ ι)
    (hadj : ∃ w ∈ circuitVerts v₀ ι, ∃ i : Fin n, u = vxor w (unitVec i)) :
    (u ∉ S ∧ cmpl (vxor u (unitVec (lastCoord n (by omega)))) ∉ S ∧
        vxor u (unitVec (lastCoord n (by omega))) ∈ S ∧ cmpl u ∈ S) ∨
      (u ∈ S ∧ cmpl (vxor u (unitVec (lastCoord n (by omega)))) ∈ S ∧
        vxor u (unitVec (lastCoord n (by omega))) ∉ S ∧ cmpl u ∉ S) :=
  ResistantSets.Common.rs_straight_circuit (by omega) S hS hanti v₀ ι hK _ hKinf hKplane hKlift
    u hu hadj
