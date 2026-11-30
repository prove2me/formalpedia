-- Prove2me | solution 1 for ResistantSets.proposition_5_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T18:30:31.308211+00:00
-- url     : https://prove2.me/submissions/b21c1354-4c93-4816-a7a3-8ca81fd532fa

import Mathlib
import Definitions.hex_18.hex_c0.Def_ResistantSets_twist
import Definitions.hex_a8.hex_15.Def_ResistantSets_IsMinimalPoint
import Definitions.hex_5e.hex_af.Def_ResistantSets_minor
import Definitions.hex_95.hex_c9.Def_ResistantSets_IsResistant
import Definitions.hex_ad.hex_bb.Def_ResistantSets_IsValidPair
import Definitions.hex_26.hex_91.Def_ResistantSets_IsStraightInfeasiblePath
import Definitions.hex_82.hex_c2.Def_ResistantSets_reflProd
import Definitions.hex_c6.hex_7d.Def_ResistantSets_IsPolar
import Definitions.hex_87.hex_03.Def_ResistantSets_HasRestriction
import Definitions.hex_3c.hex_81.Def_ResistantSets_Rk1
import Definitions.hex_0f.hex_42.Def_ResistantSets_R5
import Definitions.hex_74.hex_bb.Def_ResistantSets_circuitVerts
import Definitions.hex_a2.hex_1e.Def_ResistantSets_D3


/-!
Proposition 5.3, Abdi–Cornuéjols–Lee. Informal proof, in general position (no relabeling).
Write the circuit as `K_s` (`circVert`, period `2L`, `K_{s+1} = K_s △ e_{ι (s mod L)}`).
Let `A` be the infeasible face point with code `101` after the twist; `A △ e_{κ0}`,
`△ e_{κ1}`, `△ e_{κ2}` are the other three infeasible points, all on `K`. A point of `K`
adjacent to `K_s` is `K_{s+1}` or `K_{s-1}` (`rs_nbr`), so the four points are consecutive
circuit vertices, in one direction or the other (`rs_path3`). Rotating the circuit to start
there (`rs_circVert_rot`) gives the hypothesis of (⋆) of Lemma 5.2 (`star`, from the lemma_5_2
solution) with window `ι 0, …, ι 3`. Iterating (⋆) `L − 3` times (`d3_window`) shows that
`v △ χ{ι 2, …, ι (L−1)}`, a vertex of `K`, is feasible: a contradiction. This covers `n = 5`
(one step) as well as `n ≥ 6`.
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

/-- Membership in `S₁ ∗ {0}`. -/
theorem rs_mem_reflProd_zero {m : ℕ} (S₁ : Finset (Fin m → Bool)) (z : Fin (m + 1) → Bool) :
    z ∈ reflProd (n₂ := 1) S₁ {fun _ => false} ↔ (Fin.init z ∈ S₁ ↔ z (Fin.last m) = false) := by
  unfold reflProd
  have hl : (fun j : Fin 1 => z (Fin.natAdd m j)) ∈ ({fun _ => false} : Finset (Fin 1 → Bool)) ↔
      z (Fin.last m) = false := by
    rw [Finset.mem_singleton]
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext j; rw [Subsingleton.elim j 0]; exact h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl]
  change ((Fin.init z ∈ S₁ ∧ _) ∨ (Fin.init z ∉ S₁ ∧ ¬ _)) ↔ _
  tauto

theorem rs_forall_fin4 {P : (Fin 4 → Bool) → Prop} :
    (∀ x, P x) ↔ ∀ b0 b1 b2 b3 : Bool, P ![b0, b1, b2, b3] := by
  constructor
  · intro h b0 b1 b2 b3; exact h _
  · intro h x
    have : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    rw [this]; exact h _ _ _ _

/-! ### Helpers first proved in proposition_6_1 -/

/-- Local fragile lemma (F): at `x ∉ S`, if `x△e_p, x△e_q, x△e_r ∉ S`, then `x△e_p△e_q` and
`x△e_q△e_r` cannot both be feasible (two minimal points of `S △ x` sharing `q`). -/
theorem rs_local_fragile {n : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (x : Fin n → Bool) (p q r : Fin n) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (h0 : x ∉ S) (hp : vxor x (unitVec p) ∉ S) (hq : vxor x (unitVec q) ∉ S)
    (hr : vxor x (unitVec r) ∉ S)
    (hpq' : vxor x (vxor (unitVec p) (unitVec q)) ∈ S)
    (hqr' : vxor x (vxor (unitVec q) (unitVec r)) ∈ S) : False := by
  -- a two-point support {u, v} with x, x△e_u, x△e_v ∉ S gives a minimal point of S △ x
  have key : ∀ u v : Fin n, u ≠ v → vxor x (unitVec u) ∉ S → vxor x (unitVec v) ∉ S →
      vxor x (vxor (unitVec u) (unitVec v)) ∈ S →
      IsMinimalPoint (twist S x) (vxor (unitVec u) (unitVec v)) := by
    intro u v huv hu hv huv'
    rw [rs_isMinimalPoint_twist]
    refine ⟨by rw [rs_vxor_comm]; exact huv', fun c hc hle => ?_⟩
    have hsupp : ∀ i, i ≠ u → i ≠ v → c i = false := by
      intro i hiu hiv
      by_contra h
      have := hle i (by simpa using h)
      simp [hiu, hiv] at this
    have hcu : c = fun i => (decide (i = u) && c u) || (decide (i = v) && c v) := by
      funext i
      by_cases hiu : i = u
      · subst hiu; simp [huv]
      · by_cases hiv : i = v
        · subst hiv; simp [hiu]
        · simp [hiu, hiv, hsupp i hiu hiv]
    rw [rs_vxor_comm] at hc
    cases h1 : c u <;> cases h2 : c v <;> rw [h1, h2] at hcu <;> subst hcu
    · exact absurd (by simpa using hc) h0
    · apply absurd _ hv; convert hc using 1; funext i; simp
    · apply absurd _ hu; convert hc using 1; funext i; simp
    · funext i
      by_cases hiu : i = u
      · subst hiu; simp [huv]
      · simp [hiu]
  have m1 := key p q hpq hp hq hpq'
  have m2 := key q r hqr hq hr hqr'
  refine hS x _ _ m1 m2 ?_ q ⟨by simp [hpq.symm], by simp [hqr]⟩
  intro h
  have := congrFun h p
  simp [hpq, hpr] at this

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


def rs_rfourB (y : Fin 4 → Bool) : Bool :=
  let c0 := y 0 != y 1; let c1 := y 1 != y 2; let c2 := y 2 != y 3
  !(c0 && c1) && !(c0 && c2) && !(c1 && c2)

theorem rs_mem_rfour (y : Fin 4 → Bool) : y ∈ Rfour ↔ rs_rfourB y = true := by
  simp only [Rfour, Finset.mem_filter, Finset.mem_univ, true_and]
  revert y
  rw [rs_forall_fin4]
  decide +kernel

/-- Bool-quintuple bridge for `decide +kernel` checks over `{0,1}⁵` (first proved in
Rk1_R5_halfDense_strictlyNonPolar). -/
theorem rs_forall_fin5 {P : (Fin 5 → Bool) → Prop} :
    (∀ x, P x) ↔ ∀ b0 b1 b2 b3 b4 : Bool, P ![b0, b1, b2, b3, b4] := by
  constructor
  · intro h b0 b1 b2 b3 b4; exact h _
  · intro h x
    have : x = ![x 0, x 1, x 2, x 3, x 4] := by funext i; fin_cases i <;> rfl
    rw [this]; exact h _ _ _ _ _

/-- The 16 points of `R₅`. -/
def rs_r5pts : List (Fin 5 → Bool) :=
  [![true, false, false, false, false],
    ![false, true, true, true, false],
    ![true, true, false, false, false],
    ![false, false, true, true, false],
    ![true, true, true, false, false],
    ![false, false, false, true, false],
    ![true, true, true, true, false],
    ![false, false, false, false, false],
    ![false, false, true, false, true],
    ![false, true, false, false, true],
    ![false, true, false, true, true],
    ![false, true, true, false, true],
    ![true, false, false, true, true],
    ![true, false, true, false, true],
    ![true, false, true, true, true],
    ![true, true, false, true, true]]

theorem rs_mem_R5 (z : Fin 5 → Bool) : z ∈ R5 ↔ z ∈ rs_r5pts := by
  unfold R5
  rw [rs_mem_reflProd_zero (m := 4), rs_mem_rfour]
  revert z
  rw [rs_forall_fin5]
  decide +kernel


/-! ### A unit-propagation checker over 64 Boolean variables (first proved in lemma_5_2) -/

abbrev Lit := ℕ × Bool
abbrev Clause := List Lit

def lsat (f : ℕ → Bool) (c : Clause) : Prop := ∃ l ∈ c, f l.1 = l.2

def isT (s : ℕ × ℕ) (l : Lit) : Bool := (if l.2 then s.1 else s.2).testBit l.1
def isF (s : ℕ × ℕ) (l : Lit) : Bool := (if l.2 then s.2 else s.1).testBit l.1

def setL (l : Lit) (s : ℕ × ℕ) : ℕ × ℕ :=
  if l.2 then (s.1 ||| 2 ^ l.1, s.2) else (s.1, s.2 ||| 2 ^ l.1)

def step (c : Clause) (s : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if c.any (isT s) then some s else
  match c.filter (fun l => !isF s l) with
  | [] => none
  | [l] => some (setL l s)
  | _ => some s

def pass : List Clause → ℕ × ℕ → Option (ℕ × ℕ)
  | [], s => some s
  | c :: cs, s => match step c s with
    | none => none
    | some s' => pass cs s'

def up (cls : List Clause) : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, s => some s
  | k + 1, s => match pass cls s with
    | none => none
    | some s' => up cls k s'

def check (cls : List Clause) (goals : List Lit) : List Lit → ℕ × ℕ → Bool
  | [], s => match up cls 40 s with
    | none => true
    | some s' => goals.all (isT s')
  | l :: ls, s => (up cls 40 (setL (l.1, !l.2) s)).isNone && check cls goals ls (setL l s)

def Cons (f : ℕ → Bool) (s : ℕ × ℕ) : Prop :=
  ∀ v, (s.1.testBit v = true → f v = true) ∧ (s.2.testBit v = true → f v = false)

theorem isT_sound {f : ℕ → Bool} {s : ℕ × ℕ} (hs : Cons f s) {l : Lit} (h : isT s l = true) :
    f l.1 = l.2 := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [isT] at h
  · exact (hs v).2 h
  · exact (hs v).1 h

theorem isF_sound {f : ℕ → Bool} {s : ℕ × ℕ} (hs : Cons f s) {l : Lit} (h : isF s l = true) :
    f l.1 ≠ l.2 := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [isF] at h
  · simp [(hs v).1 h]
  · simp [(hs v).2 h]

theorem setL_cons {f : ℕ → Bool} {s : ℕ × ℕ} (hs : Cons f s) {l : Lit} (h : f l.1 = l.2) :
    Cons f (setL l s) := by
  obtain ⟨v, b⟩ := l
  intro w
  cases b <;> simp only [setL] <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_or,
    Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  · refine ⟨(hs w).1, ?_⟩
    rintro (h' | rfl)
    · exact (hs w).2 h'
    · exact h
  · refine ⟨?_, (hs w).2⟩
    rintro (h' | rfl)
    · exact (hs w).1 h'
    · exact h

theorem step_sound {f : ℕ → Bool} {s : ℕ × ℕ} (hs : Cons f s) {c : Clause} (hc : lsat f c) :
    ∃ s', step c s = some s' ∧ Cons f s' := by
  unfold step
  split_ifs with h
  · exact ⟨s, rfl, hs⟩
  obtain ⟨l0, hl0, hf⟩ := hc
  have hm : l0 ∈ c.filter (fun l => !isF s l) := by
    rw [List.mem_filter]
    refine ⟨hl0, ?_⟩
    cases h' : isF s l0
    · rfl
    · exact absurd hf (isF_sound hs h')
  generalize c.filter (fun l => !isF s l) = r at hm
  match r, hm with
  | [l], hm =>
    rw [List.mem_singleton] at hm; subst hm
    exact ⟨_, rfl, setL_cons hs hf⟩
  | _ :: _ :: _, _ => exact ⟨s, rfl, hs⟩

theorem pass_sound {f : ℕ → Bool} (cls : List Clause) (hcls : ∀ c ∈ cls, lsat f c) :
    ∀ s, Cons f s → ∃ s', pass cls s = some s' ∧ Cons f s' := by
  induction cls with
  | nil => intro s hs; exact ⟨s, rfl, hs⟩
  | cons c cs ih =>
    intro s hs
    obtain ⟨s1, h1, hs1⟩ := step_sound hs (hcls c (by simp))
    obtain ⟨s2, h2, hs2⟩ := ih (fun c hc => hcls c (by simp [hc])) s1 hs1
    exact ⟨s2, by simp [pass, h1, h2], hs2⟩

theorem up_sound {f : ℕ → Bool} (cls : List Clause) (hcls : ∀ c ∈ cls, lsat f c) :
    ∀ k s, Cons f s → ∃ s', up cls k s = some s' ∧ Cons f s' := by
  intro k
  induction k with
  | zero => intro s hs; exact ⟨s, rfl, hs⟩
  | succ k ih =>
    intro s hs
    obtain ⟨s1, h1, hs1⟩ := pass_sound cls hcls s hs
    obtain ⟨s2, h2, hs2⟩ := ih s1 hs1
    exact ⟨s2, by simp [up, h1, h2], hs2⟩

theorem check_sound {f : ℕ → Bool} (cls : List Clause) (hcls : ∀ c ∈ cls, lsat f c)
    (goals : List Lit) : ∀ ps s, Cons f s → check cls goals ps s = true →
      ∀ g ∈ goals, f g.1 = g.2 := by
  intro ps
  induction ps with
  | nil =>
    intro s hs h
    obtain ⟨s', h1, hs'⟩ := up_sound cls hcls 40 s hs
    simp only [check, h1, List.all_eq_true] at h
    exact fun g hg => isT_sound hs' (h g hg)
  | cons l ls ih =>
    intro s hs h
    simp only [check, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    have hl : f l.1 = l.2 := by
      by_contra hne
      have : f l.1 = !l.2 := by cases hb : l.2 <;> simp_all
      obtain ⟨s', h1, _⟩ := up_sound cls hcls 40 _ (setL_cons (l := (l.1, !l.2)) hs this)
      rw [h.1] at h1; cases h1
    exact ih _ (setL_cons hs hl) h.2

theorem cons_zero (f : ℕ → Bool) : Cons f (0, 0) := by
  intro v; simp

/-! ### The compressed 6-cube of (⋆) (first proved in lemma_5_2)
Code `k < 64`: bits 0–3 flip `c 0, …, c 3`, bit 5 flips `ℓ`, bit 4 flips every other coordinate. -/

def cpt {n : ℕ} (w : Fin n → Bool) (c : Fin 4 → Fin n) (ℓ : Fin n) (k : ℕ) : Fin n → Bool :=
  fun j => xor (w j) (if j = c 0 then k.testBit 0 else if j = c 1 then k.testBit 1 else
    if j = c 2 then k.testBit 2 else if j = c 3 then k.testBit 3 else
    if j = ℓ then k.testBit 5 else k.testBit 4)

def rc {n : ℕ} (c : Fin 4 → Fin n) (ℓ : Fin n) (m : ℕ) : Fin n :=
  if m = 0 then c 0 else if m = 1 then c 1 else if m = 2 then c 2 else if m = 3 then c 3 else ℓ

def realB (m : ℕ) : Bool := m == 0 || m == 1 || m == 2 || m == 3 || m == 5

section
variable {n : ℕ} {c : Fin 4 → Fin n} {ℓ : Fin n}

theorem rc_ne (hc : Function.Injective c) (hcl : ∀ m, c m ≠ ℓ) {p q : ℕ}
    (hp : realB p = true) (hq : realB q = true) (hpq : p ≠ q) : rc c ℓ p ≠ rc c ℓ q := by
  simp only [realB, Bool.or_eq_true, beq_iff_eq] at hp hq
  have h := fun a b : Fin 4 => fun hab : a ≠ b => hc.ne hab
  rcases hp with ((((rfl | rfl) | rfl) | rfl) | rfl) <;>
  rcases hq with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> simp [rc] at hpq ⊢ <;>
  first | exact h _ _ (by decide) | exact hcl _ | exact (hcl _).symm

theorem cpt_flip (hc : Function.Injective c) (hcl : ∀ m, c m ≠ ℓ) (w : Fin n → Bool) (k : ℕ)
    {m : ℕ} (hm : realB m = true) :
    vxor (cpt w c ℓ k) (unitVec (rc c ℓ m)) = cpt w c ℓ (k ^^^ 2 ^ m) := by
  have h := fun a b : Fin 4 => fun hab : a ≠ b => hc.ne hab
  have h01 := h 0 1 (by decide); have h02 := h 0 2 (by decide); have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide); have h13 := h 1 3 (by decide); have h23 := h 2 3 (by decide)
  have l0 := hcl 0; have l1 := hcl 1; have l2 := hcl 2; have l3 := hcl 3
  simp only [realB, Bool.or_eq_true, beq_iff_eq] at hm
  funext j
  by_cases e0 : j = c 0
  · subst e0
    rcases hm with ((((rfl | rfl) | rfl) | rfl) | rfl) <;>
      simp only [cpt, rc, rs_vxor_apply, rs_unitVec_apply, Nat.testBit_xor, Nat.testBit_two_pow] <;>
      simp [ h01, h02, h03, l0, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases e1 : j = c 1
  · subst e1
    rcases hm with ((((rfl | rfl) | rfl) | rfl) | rfl) <;>
      simp only [cpt, rc, rs_vxor_apply, rs_unitVec_apply, Nat.testBit_xor, Nat.testBit_two_pow] <;>
      simp [ h01.symm, h12, h13, l1, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases e2 : j = c 2
  · subst e2
    rcases hm with ((((rfl | rfl) | rfl) | rfl) | rfl) <;>
      simp only [cpt, rc, rs_vxor_apply, rs_unitVec_apply, Nat.testBit_xor, Nat.testBit_two_pow] <;>
      simp [ h02.symm, h12.symm, h23, l2, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases e3 : j = c 3
  · subst e3
    rcases hm with ((((rfl | rfl) | rfl) | rfl) | rfl) <;>
      simp only [cpt, rc, rs_vxor_apply, rs_unitVec_apply, Nat.testBit_xor, Nat.testBit_two_pow] <;>
      simp [ h03.symm, h13.symm, h23.symm, l3, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases el : j = ℓ
  · subst el
    rcases hm with ((((rfl | rfl) | rfl) | rfl) | rfl) <;>
      simp only [cpt, rc, rs_vxor_apply, rs_unitVec_apply, Nat.testBit_xor, Nat.testBit_two_pow] <;>
      simp [ l0.symm, l1.symm, l2.symm, l3.symm, Nat.testBit_xor, Nat.testBit_two_pow]
  rcases hm with ((((rfl | rfl) | rfl) | rfl) | rfl) <;>
    simp only [cpt, rc, rs_vxor_apply, rs_unitVec_apply, Nat.testBit_xor, Nat.testBit_two_pow] <;>
    simp [e0, e1, e2, e3, el, Nat.testBit_xor, Nat.testBit_two_pow]

theorem cpt_cmpl (w : Fin n → Bool) (k : ℕ) : cmpl (cpt w c ℓ k) = cpt w c ℓ (k ^^^ 63) := by
  funext j
  have t0 : Nat.testBit 63 0 = true := rfl
  have t1 : Nat.testBit 63 1 = true := rfl
  have t2 : Nat.testBit 63 2 = true := rfl
  have t3 : Nat.testBit 63 3 = true := rfl
  have t4 : Nat.testBit 63 4 = true := rfl
  have t5 : Nat.testBit 63 5 = true := rfl
  simp only [cpt, rs_cmpl_apply, Nat.testBit_xor]
  split_ifs <;> simp [t0, t1, t2, t3, t4, t5]

theorem cpt_last (hcl : ∀ m, c m ≠ ℓ) (w : Fin n → Bool) (k : ℕ) :
    cpt w c ℓ k ℓ = xor (w ℓ) (k.testBit 5) := by
  simp [cpt, fun m => (hcl m).symm]

end

def K0 : List ℕ := [0, 1, 3, 7, 15, 31, 30, 28, 24, 16]
def GIV : List ℕ := [2, 6, 4, 5]

def l51cls (k : ℕ) : List Clause :=
  [[(k, true), (k ^^^ 32, true)], [(k, false), (k ^^^ 32, false)],
   [(k, true), (k ^^^ 63, true)], [(k, false), (k ^^^ 63, false)],
   [(k, false), (k ^^^ 31, true)], [(k, true), (k ^^^ 31, false)]]

/-- `R₅` membership of the 5-bit code `z` (bit `i` = coordinate `i`). -/
def r5n (z : ℕ) : Bool := rs_r5pts.any fun p => (List.finRange 5).all fun i => p i == z.testBit i

def r5code (y : ℕ) : ℕ := 16 + y % 16 + 32 * (y / 16)

def r5cl : Clause := (List.range 32).map fun y => (r5code y, !r5n (y ^^^ 5))

inductive Ax
  | kinf (k : ℕ) | klift (k : ℕ) | given (k : ℕ) | anti (k : ℕ) | l51 (k j : ℕ)
  | frag (x p q r : ℕ) | r5

def Ax.cl : Ax → Clause
  | .kinf k => [(k, false)]
  | .klift k => [(k ^^^ 32, true)]
  | .given k => [(k, true)]
  | .anti k => [(k, false), (k ^^^ 63, false)]
  | .l51 k j => (l51cls k).getD j []
  | .frag x p q r => [(x, true), (x ^^^ 2 ^ p, true), (x ^^^ 2 ^ q, true), (x ^^^ 2 ^ r, true),
      (x ^^^ 2 ^ p ^^^ 2 ^ q, false), (x ^^^ 2 ^ q ^^^ 2 ^ r, false)]
  | .r5 => r5cl

def Ax.ok : Ax → Bool
  | .kinf k => K0.contains k
  | .klift k => K0.contains k
  | .given k => GIV.contains k
  | .anti _ => true
  | .l51 k j => decide (j < 6) && K0.any fun k' => (List.range 4).any fun m => k == k' ^^^ 2 ^ m
  | .frag _ p q r => realB p && realB q && realB r && p != q && q != r && p != r
  | .r5 => true

def coreAx : List Ax :=
  [.kinf 31, .klift 31, .kinf 30, .klift 30, .kinf 28, .klift 28, .kinf 24, .klift 24, .kinf 16,
   .klift 16, .given 2, .given 6, .given 4, .given 5, .anti 0, .anti 1, .anti 2, .anti 3, .anti 4,
   .anti 5, .anti 6, .anti 10, .anti 11, .anti 12, .anti 15, .anti 19, .l51 2 4, .l51 7 4,
   .l51 8 0, .l51 8 2, .l51 8 3, .l51 8 5, .l51 9 0, .l51 9 2, .l51 9 3, .l51 9 4, .l51 9 5,
   .l51 11 0, .l51 11 4, .l51 11 5, .l51 13 2, .l51 13 3, .l51 13 4, .l51 14 0, .l51 14 2,
   .l51 14 3, .l51 14 5, .frag 1 1 0 3, .frag 3 2 1 3, .frag 8 0 2 3, .frag 8 1 3 2,
   .frag 11 2 0 3, .frag 12 2 1 5, .frag 15 0 3 1, .frag 15 2 0 3, .frag 53 0 3 1,
   .frag 53 2 0 3, .frag 53 3 0 5, .frag 54 0 1 2, .frag 57 1 2 3, .frag 57 1 2 5,
   .frag 57 2 1 3, .frag 58 3 0 5, .frag 59 0 1 3, .frag 59 0 1 5, .frag 59 1 0 3, .r5]

def probes : List Lit := [(8, false), (10, true), (11, false)]

def goalsL : List Lit :=
  [(8, false), (9, false), (11, false), (23, false), (22, false), (20, false),
   (40, true), (41, true), (43, true), (55, true), (54, true), (52, true),
   (10, true), (14, true), (12, true), (13, true)]

theorem core_check : check (coreAx.map Ax.cl) goalsL probes (0, 0) = true := by decide +kernel

theorem core_ok : coreAx.all Ax.ok = true := by decide +kernel

/-- The conclusion of Lemma 5.1 at `u`. -/
def L51P {n : ℕ} (S : Finset (Fin n → Bool)) (ℓ : Fin n) (u : Fin n → Bool) : Prop :=
  (u ∉ S ∧ cmpl (vxor u (unitVec ℓ)) ∉ S ∧ vxor u (unitVec ℓ) ∈ S ∧ cmpl u ∈ S) ∨
    (u ∈ S ∧ cmpl (vxor u (unitVec ℓ)) ∈ S ∧ vxor u (unitVec ℓ) ∉ S ∧ cmpl u ∉ S)

def ynum (z : Fin 5 → Bool) : ℕ :=
  (z 0).toNat + 2 * (z 1).toNat + 4 * (z 2).toNat + 8 * (z 3).toNat + 16 * (z 4).toNat

def t5 : Fin 5 → Bool := fun i => (5 : ℕ).testBit i.val

theorem ynum_bits : ∀ z : Fin 5 → Bool, ynum z < 32 ∧
    (r5code (ynum z)).testBit 0 = z 0 ∧ (r5code (ynum z)).testBit 1 = z 1 ∧
    (r5code (ynum z)).testBit 2 = z 2 ∧ (r5code (ynum z)).testBit 3 = z 3 ∧
    (r5code (ynum z)).testBit 4 = true ∧ (r5code (ynum z)).testBit 5 = z 4 := by
  rw [rs_forall_fin5]; decide +kernel

theorem r5n_iff : ∀ z : Fin 5 → Bool, r5n (ynum (vxor z t5) ^^^ 5) = true ↔ z ∈ R5 := by
  intro z; rw [rs_mem_R5]; revert z; rw [rs_forall_fin5]; decide +kernel

theorem r5_build {n : ℕ} (S : Finset (Fin n → Bool)) (w : Fin n → Bool) {c : Fin 4 → Fin n}
    {ℓ : Fin n} (hc : Function.Injective c) (hcl : ∀ m, c m ≠ ℓ)
    (H : ∀ y < 32, (cpt w c ℓ (r5code y) ∈ S ↔ r5n (y ^^^ 5) = true)) :
    HasRestriction S R5 := by
  let e5 : Fin 5 → Fin n := ![c 0, c 1, c 2, c 3, ℓ]
  have he5 : Function.Injective e5 := by
    have h := fun a b : Fin 4 => fun hab : a ≠ b => hc.ne hab
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [e5] at hab ⊢ <;>
      first | exact h _ _ (by decide) hab | exact hcl _ hab | exact hcl _ hab.symm
  let ι5 : Fin 5 ↪ Fin n := ⟨e5, he5⟩
  let d : Fin 5 → Bool := fun i => w (e5 i)
  have hmem : ∀ y, y ∈ restrict S ι5 (cpt w c ℓ 16) ↔
      cpt w c ℓ (r5code (ynum (vxor y d))) ∈ S := by
    intro y
    obtain ⟨_, b0, b1, b2, b3, b4, b5⟩ := ynum_bits (vxor y d)
    have hX : ∀ X : Fin n → Bool, ((∀ k, X (ι5 k) = y k) ∧
        ∀ j, (∀ k, ι5 k ≠ j) → X j = cpt w c ℓ 16 j) ↔ X = cpt w c ℓ (r5code (ynum (vxor y d))) := by
      intro X
      have h := fun a b : Fin 4 => fun hab : a ≠ b => hc.ne hab
      have h01 := h 0 1 (by decide); have h02 := h 0 2 (by decide); have h03 := h 0 3 (by decide)
      have h12 := h 1 2 (by decide); have h13 := h 1 3 (by decide)
      have h23 := h 2 3 (by decide)
      have l0 := hcl 0; have l1 := hcl 1; have l2 := hcl 2; have l3 := hcl 3
      have v0 : cpt w c ℓ (r5code (ynum (vxor y d))) (c 0) = y 0 := by
        simp [cpt, b0, d, e5]; cases y 0 <;> cases w (c 0) <;> rfl
      have v1 : cpt w c ℓ (r5code (ynum (vxor y d))) (c 1) = y 1 := by
        simp [cpt, b1, d, e5, h01.symm]; cases y 1 <;> cases w (c 1) <;> rfl
      have v2 : cpt w c ℓ (r5code (ynum (vxor y d))) (c 2) = y 2 := by
        simp [cpt, b2, d, e5, h02.symm, h12.symm]; cases y 2 <;> cases w (c 2) <;> rfl
      have v3 : cpt w c ℓ (r5code (ynum (vxor y d))) (c 3) = y 3 := by
        simp [cpt, b3, d, e5, h03.symm, h13.symm, h23.symm]; cases y 3 <;> cases w (c 3) <;> rfl
      have v4 : cpt w c ℓ (r5code (ynum (vxor y d))) ℓ = y 4 := by
        simp [cpt, b5, d, e5, l0.symm, l1.symm, l2.symm, l3.symm]; cases y 4 <;> cases w ℓ <;> rfl
      have vo : ∀ j, (∀ k, e5 k ≠ j) →
          cpt w c ℓ (r5code (ynum (vxor y d))) j = cpt w c ℓ 16 j := by
        intro j hj
        have e0 : j ≠ c 0 := fun h => hj 0 (by simp [e5, h])
        have e1 : j ≠ c 1 := fun h => hj 1 (by simp [e5, h])
        have e2 : j ≠ c 2 := fun h => hj 2 (by simp [e5, h])
        have e3 : j ≠ c 3 := fun h => hj 3 (by simp [e5, h])
        have el : j ≠ ℓ := fun h => hj 4 (by simp [e5, h])
        simp only [cpt, e0, e1, e2, e3, el, if_false, b4]; rfl
      constructor
      · rintro ⟨hag, hout⟩
        funext j
        by_cases hj : ∃ k, e5 k = j
        · obtain ⟨k, rfl⟩ := hj
          rw [show X (e5 k) = y k from hag k]
          fin_cases k
          · exact v0.symm
          · exact v1.symm
          · exact v2.symm
          · exact v3.symm
          · exact v4.symm
        · push_neg at hj
          rw [hout j hj, vo j hj]
      · rintro rfl
        refine ⟨fun k => ?_, fun j hj => vo j hj⟩
        fin_cases k
        · exact v0
        · exact v1
        · exact v2
        · exact v3
        · exact v4
    unfold restrict
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨X, hXS, hX'⟩; rwa [(hX X).1 hX'] at hXS
    · intro h; exact ⟨_, h, (hX _).2 rfl⟩
  refine ⟨by omega, ι5, cpt w c ℓ 16, Equiv.refl _, vxor d t5, ?_⟩
  ext z
  simp only [Equiv.refl_symm, Equiv.refl_apply, Finset.mem_image]
  have key : vxor (vxor z (vxor d t5)) d = vxor z t5 := by
    funext i; simp only [rs_vxor_apply]; cases z i <;> cases d i <;> cases t5 i <;> rfl
  rw [← r5n_iff, ← H _ (ynum_bits _).1]
  constructor
  · intro hz
    refine ⟨vxor z (vxor d t5), ?_, by funext i; simp⟩
    rw [hmem, key]; exact hz
  · rintro ⟨x, hx, rfl⟩
    rw [hmem] at hx
    have : vxor (vxor (fun j => x j) (vxor d t5)) t5 = vxor x d := by
      funext i; simp only [rs_vxor_apply]; cases x i <;> cases d i <;> cases t5 i <;> rfl
    convert hx using 4


theorem ax_sound {n : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (hanti : ¬ HasAntipodal S) (hR5 : ¬ HasRestriction S R5) (w : Fin n → Bool)
    {c : Fin 4 → Fin n} {ℓ : Fin n} (hc : Function.Injective c) (hcl : ∀ m, c m ≠ ℓ)
    (hK : ∀ k ∈ K0, cpt w c ℓ k ∉ S ∧ cpt w c ℓ (k ^^^ 32) ∈ S)
    (hL : ∀ k ∈ K0, ∀ m < 4, L51P S ℓ (cpt w c ℓ (k ^^^ 2 ^ m)))
    (hG : ∀ k ∈ GIV, cpt w c ℓ k ∈ S) (a : Ax) (ha : a.ok = true) :
    lsat (fun k => decide (cpt w c ℓ k ∈ S)) a.cl := by
  have h5 : rc c ℓ 5 = ℓ := by simp [rc]
  have hfl : ∀ k, vxor (cpt w c ℓ k) (unitVec ℓ) = cpt w c ℓ (k ^^^ 32) := by
    intro k; have := cpt_flip hc hcl w k (m := 5) (by decide); rw [h5] at this; exact this
  cases a with
  | kinf k =>
    simp only [Ax.ok, List.contains_iff_mem] at ha
    simpa [lsat, Ax.cl] using (hK k ha).1
  | klift k =>
    simp only [Ax.ok, List.contains_iff_mem] at ha
    simpa [lsat, Ax.cl] using (hK k ha).2
  | given k =>
    simp only [Ax.ok, List.contains_iff_mem] at ha
    simpa [lsat, Ax.cl] using hG k ha
  | anti k =>
    simp only [lsat, Ax.cl, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, decide_eq_false_iff_not]
    by_contra h
    push_neg at h
    refine hanti ⟨_, h.1, _, h.2, fun i => ?_⟩
    rw [← cpt_cmpl, rs_cmpl_apply]; cases cpt w c ℓ k i <;> decide
  | l51 k j =>
    simp only [Ax.ok, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
      beq_iff_eq] at ha
    obtain ⟨hj, k', hk', m, hm, rfl⟩ := ha
    have hP := hL k' hk' m hm
    unfold L51P at hP
    rw [hfl, cpt_cmpl, cpt_cmpl, Nat.xor_assoc,
      show (32 : ℕ) ^^^ 63 = 31 from rfl] at hP
    generalize k' ^^^ 2 ^ m = k at hP ⊢
    interval_cases j <;>
      simp only [lsat, Ax.cl, l51cls, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, decide_eq_true_eq,
        decide_eq_false_iff_not] <;> tauto
  | frag x p q r =>
    simp only [Ax.ok, Bool.and_eq_true, bne_iff_ne, ne_eq] at ha
    obtain ⟨⟨⟨⟨⟨hp, hq⟩, hr⟩, hpq⟩, hqr⟩, hpr⟩ := ha
    simp only [lsat, Ax.cl, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, decide_eq_true_eq, decide_eq_false_iff_not]
    by_contra h
    simp only [not_or, not_not] at h
    obtain ⟨h0, h1, h2, h3, h4, h5'⟩ := h
    refine rs_local_fragile S hS (cpt w c ℓ x) (rc c ℓ p) (rc c ℓ q) (rc c ℓ r)
      (rc_ne hc hcl hp hq hpq) (rc_ne hc hcl hq hr hqr) (rc_ne hc hcl hp hr hpr) h0
      (by rwa [cpt_flip hc hcl w x hp]) (by rwa [cpt_flip hc hcl w x hq])
      (by rwa [cpt_flip hc hcl w x hr]) ?_ ?_
    · rwa [← rs_vxor_assoc, cpt_flip hc hcl w x hp, cpt_flip hc hcl w _ hq]
    · rwa [← rs_vxor_assoc, cpt_flip hc hcl w x hq, cpt_flip hc hcl w _ hr]
  | r5 =>
    by_contra h
    apply hR5
    apply r5_build S w hc hcl
    intro y hy
    have := fun hh => h ⟨_, List.mem_map.2 ⟨y, List.mem_range.2 hy, rfl⟩, hh⟩
    simp only at this
    cases hb : r5n (y ^^^ 5) <;> rw [hb] at this <;> simp at this <;> simpa using this

theorem star_core {n : ℕ} (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (hanti : ¬ HasAntipodal S) (hR5 : ¬ HasRestriction S R5) (w : Fin n → Bool)
    {c : Fin 4 → Fin n} {ℓ : Fin n} (hc : Function.Injective c) (hcl : ∀ m, c m ≠ ℓ)
    (hK : ∀ k ∈ K0, cpt w c ℓ k ∉ S ∧ cpt w c ℓ (k ^^^ 32) ∈ S)
    (hL : ∀ k ∈ K0, ∀ m < 4, L51P S ℓ (cpt w c ℓ (k ^^^ 2 ^ m)))
    (hG : ∀ k ∈ GIV, cpt w c ℓ k ∈ S) :
    (∀ k ∈ [8, 9, 11, 23, 22, 20], cpt w c ℓ k ∉ S ∧ cpt w c ℓ (k ^^^ 32) ∈ S) ∧
      ∀ k ∈ [10, 14, 12, 13], cpt w c ℓ k ∈ S := by
  have hall : ∀ cl ∈ coreAx.map Ax.cl, lsat (fun k => decide (cpt w c ℓ k ∈ S)) cl := by
    intro cl hcl'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcl'
    exact ax_sound S hS hanti hR5 w hc hcl hK hL hG a (List.all_eq_true.1 core_ok a ha)
  have h := check_sound _ hall goalsL probes (0, 0) (cons_zero _) core_check
  simp only [goalsL, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨⟨g1, g7⟩, ⟨g2, g8⟩, ⟨g3, g9⟩, ⟨g4, g10⟩, ⟨g5, g11⟩, ⟨g6, g12⟩⟩, g13, g14, g15, g16⟩


/-! ### (⋆) for a general circuit `(v : ι)` with the window `ι p, …, ι (p+3)` (lemma_5_2) -/

section circ
variable {n L : ℕ}

def cwin (ι : Fin L → Fin n) (p : ℕ) (hp : p + 3 < L) : Fin 4 → Fin n :=
  fun m => ι ⟨p + m.val, by omega⟩

def tau (p r : ℕ) : ℕ := if r = p then p + 3 else if p < r ∧ r ≤ p + 3 then r - 1 else r
def sig (p q : ℕ) : ℕ := if q = p + 3 then p else if p ≤ q ∧ q < p + 3 then q + 1 else q

/-- The circuit sequence with `ι (p+3)` moved in front of `ι p, ι (p+1), ι (p+2)`. -/
def rot (ι : Fin L → Fin n) (p : ℕ) (hp : p + 3 < L) : Fin L → Fin n :=
  fun r => ι ⟨tau p r.val, by unfold tau; split_ifs <;> omega⟩

theorem cwin_inj {ι : Fin L → Fin n} (hι : Function.Injective ι) (p : ℕ) (hp : p + 3 < L) :
    Function.Injective (cwin ι p hp) := by
  intro a b h
  have := Fin.ext_iff.1 (hι h); simp at this; exact Fin.ext (by omega)

theorem rot_inj {ι : Fin L → Fin n} (hι : Function.Injective ι) (p : ℕ) (hp : p + 3 < L) :
    Function.Injective (rot ι p hp) := by
  intro a b h
  have := Fin.ext_iff.1 (hι h); simp only [tau] at this
  exact Fin.ext (by split_ifs at this <;> omega)

theorem ext_iota {ι : Fin L → Fin n} {ℓ : Fin n}
    (hsurj : ∀ c, c ≠ ℓ → ∃ q, ι q = c) {X Y : Fin n → Bool}
    (h1 : X ℓ = Y ℓ) (h2 : ∀ q, X (ι q) = Y (ι q)) : X = Y := by
  funext j
  by_cases hj : j = ℓ
  · subst hj; exact h1
  · obtain ⟨q, rfl⟩ := hsurj j hj; exact h2 q

theorem pre_iota {ι : Fin L → Fin n} (hι : Function.Injective ι) (v : Fin n → Bool) (j : ℕ)
    (q : Fin L) : vxor v (chi (seqPrefix ι j)) (ι q) = xor (v (ι q)) (decide (q.val < j)) := by
  simp only [rs_vxor_apply, rs_chi_apply, rs_mem_seqPrefix, hι.eq_iff]
  congr 1; simp

theorem suf_iota {ι : Fin L → Fin n} (hι : Function.Injective ι) (v : Fin n → Bool) (j : ℕ)
    (q : Fin L) : vxor v (chi (seqSuffix ι j)) (ι q) = xor (v (ι q)) (decide (j ≤ q.val)) := by
  simp only [rs_vxor_apply, rs_chi_apply, rs_mem_seqSuffix, hι.eq_iff]
  congr 1; simp

theorem pre_last {ι : Fin L → Fin n} {ℓ : Fin n} (hlast : ∀ q, ι q ≠ ℓ) (v : Fin n → Bool)
    (j : ℕ) : vxor v (chi (seqPrefix ι j)) ℓ = v ℓ := by
  simp [rs_mem_seqPrefix, hlast]

theorem suf_last {ι : Fin L → Fin n} {ℓ : Fin n} (hlast : ∀ q, ι q ≠ ℓ) (v : Fin n → Bool)
    (j : ℕ) : vxor v (chi (seqSuffix ι j)) ℓ = v ℓ := by
  simp [rs_mem_seqSuffix, hlast]

theorem rot_pre_iota {ι : Fin L → Fin n} (hι : Function.Injective ι) (p : ℕ) (hp : p + 3 < L)
    (v : Fin n → Bool) (j : ℕ) (q : Fin L) :
    vxor v (chi (seqPrefix (rot ι p hp) j)) (ι q) = xor (v (ι q)) (decide (sig p q.val < j)) := by
  simp only [rs_vxor_apply, rs_chi_apply, rs_mem_seqPrefix, rot, hι.eq_iff, Fin.ext_iff]
  congr 1
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, he⟩; unfold tau at he; unfold sig; split_ifs at he ⊢ <;> omega
  · intro h
    refine ⟨⟨sig p q.val, by unfold sig; split_ifs <;> omega⟩, h, ?_⟩
    simp only [tau, sig]; split_ifs <;> omega

theorem rot_suf_iota {ι : Fin L → Fin n} (hι : Function.Injective ι) (p : ℕ) (hp : p + 3 < L)
    (v : Fin n → Bool) (j : ℕ) (q : Fin L) :
    vxor v (chi (seqSuffix (rot ι p hp) j)) (ι q) = xor (v (ι q)) (decide (j ≤ sig p q.val)) := by
  simp only [rs_vxor_apply, rs_chi_apply, rs_mem_seqSuffix, rot, hι.eq_iff, Fin.ext_iff]
  congr 1
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, he⟩; unfold tau at he; unfold sig; split_ifs at he ⊢ <;> omega
  · intro h
    refine ⟨⟨sig p q.val, by unfold sig; split_ifs <;> omega⟩, h, ?_⟩
    simp only [tau, sig]; split_ifs <;> omega

theorem rot_last {ι : Fin L → Fin n} {ℓ : Fin n} (hlast : ∀ q, ι q ≠ ℓ) (p : ℕ)
    (hp : p + 3 < L) : ∀ q, rot ι p hp q ≠ ℓ := fun q => hlast _

/-- `cpt` read along the circuit: block positions are `q < p` (flipped in the base point) and
`q ≥ p + 4`. -/
theorem cpt_iota {ι : Fin L → Fin n} (hι : Function.Injective ι) {ℓ : Fin n}
    (hlast : ∀ q, ι q ≠ ℓ) (p : ℕ) (hp : p + 3 < L) (v : Fin n → Bool) (k : ℕ) (q : Fin L) :
    cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k (ι q) =
      xor (v (ι q)) (xor (decide (q.val < p))
        (if p ≤ q.val ∧ q.val < p + 4 then k.testBit (q.val - p) else k.testBit 4)) := by
  have e : ∀ m : Fin 4, (ι q = cwin ι p hp m ↔ q.val = p + m.val) := by
    intro m; rw [cwin, hι.eq_iff, Fin.ext_iff]
  simp only [cpt, e, hlast q, pre_iota hι, Bool.xor_assoc]
  congr 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  split_ifs <;> first | rfl | contradiction | omega | (congr 1; omega)

theorem cpt_last' {ι : Fin L → Fin n} (hι : Function.Injective ι) {ℓ : Fin n}
    (hlast : ∀ q, ι q ≠ ℓ) (p : ℕ) (hp : p + 3 < L) (v : Fin n → Bool) (k : ℕ) :
    cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k ℓ = xor (v ℓ) (k.testBit 5) := by
  rw [cpt_last (c := cwin ι p hp) (fun m => hlast _), pre_last hlast]


theorem win_of (k p : ℕ) (g : ℕ → Bool) (hlo : ∀ q < p, (!k.testBit 4) = g q)
    (hwin : ∀ d < 4, k.testBit d = g (p + d)) (hhi : ∀ q, p + 4 ≤ q → k.testBit 4 = g q) :
    ∀ q, xor (decide (q < p)) (if p ≤ q ∧ q < p + 4 then k.testBit (q - p) else k.testBit 4) =
      g q := by
  intro q
  by_cases h1 : q < p
  · rw [if_neg (by omega)]; simpa [h1] using hlo q h1
  · by_cases h2 : q < p + 4
    · rw [if_pos (by omega), decide_eq_false h1, Bool.false_xor, hwin _ (by omega)]
      congr 1; omega
    · rw [if_neg (by omega), decide_eq_false h1, Bool.false_xor]; exact hhi q (by omega)

theorem cpt_eq {ι : Fin L → Fin n} (hι : Function.Injective ι) {ℓ : Fin n}
    (hlast : ∀ q, ι q ≠ ℓ) (hsurj : ∀ c, c ≠ ℓ → ∃ q, ι q = c) (p : ℕ) (hp : p + 3 < L)
    (v : Fin n → Bool) (k : ℕ) (hk5 : k.testBit 5 = false) (X : Fin n → Bool) (g : ℕ → Bool)
    (hXl : X ℓ = v ℓ) (hX : ∀ q : Fin L, X (ι q) = xor (v (ι q)) (g q.val))
    (hlo : ∀ q < p, (!k.testBit 4) = g q)
    (hwin : ∀ d < 4, k.testBit d = g (p + d)) (hhi : ∀ q, p + 4 ≤ q → k.testBit 4 = g q) :
    cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k = X := by
  refine ext_iota hsurj ?_ fun q => ?_
  · rw [cpt_last' hι hlast, hk5, hXl, Bool.xor_false]
  · rw [cpt_iota hι hlast, hX, win_of k p g hlo hwin hhi]

def sd (d : ℕ) : ℕ := if d = 3 then 0 else d + 1

theorem sig_win (p d : ℕ) (hd : d < 4) : sig p (p + d) = p + sd d := by
  unfold sig sd; split_ifs <;> omega

theorem sig_out (p q : ℕ) (h : q < p ∨ p + 4 ≤ q) : sig p q = q := by
  unfold sig; split_ifs <;> omega

section verts
variable {ι : Fin L → Fin n} (hι : Function.Injective ι) {ℓ : Fin n}
  (hlast : ∀ q, ι q ≠ ℓ) (hsurj : ∀ c, c ≠ ℓ → ∃ q, ι q = c) (p : ℕ) (hp : p + 3 < L)
  (v : Fin n → Bool)
include hι hlast hsurj

theorem cpt_pre (k t : ℕ) (ht : t ≤ 4) (hk : ∀ d < 4, k.testBit d = decide (d < t))
    (h4 : k.testBit 4 = false) (h5 : k.testBit 5 = false) :
    cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k = vxor v (chi (seqPrefix ι (p + t))) :=
  cpt_eq hι hlast hsurj p hp v k h5 _ (fun q => decide (q < p + t)) (pre_last hlast v _)
    (pre_iota hι v _) (fun q hq => by simp [h4]; omega)
    (fun d hd => by rw [hk d hd]; simp) (fun q hq => by simp [h4]; omega)

theorem cpt_suf (k t : ℕ) (ht : t ≤ 4) (hk : ∀ d < 4, k.testBit d = decide (t ≤ d))
    (h4 : k.testBit 4 = true) (h5 : k.testBit 5 = false) :
    cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k = vxor v (chi (seqSuffix ι (p + t))) :=
  cpt_eq hι hlast hsurj p hp v k h5 _ (fun q => decide (p + t ≤ q)) (suf_last hlast v _)
    (suf_iota hι v _) (fun q hq => by simp [h4]; omega)
    (fun d hd => by rw [hk d hd]; simp) (fun q hq => by simp [h4]; omega)

theorem cpt_rpre (k t : ℕ) (ht : t ≤ 4) (hk : ∀ d < 4, k.testBit d = decide (sd d < t))
    (h4 : k.testBit 4 = false) (h5 : k.testBit 5 = false) :
    cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k =
      vxor v (chi (seqPrefix (rot ι p hp) (p + t))) :=
  cpt_eq hι hlast hsurj p hp v k h5 _ (fun q => decide (sig p q < p + t))
    (pre_last (rot_last hlast p hp) v _) (rot_pre_iota hι p hp v _)
    (fun q hq => by simp [h4, sig_out p q (Or.inl hq)]; omega)
    (fun d hd => by rw [hk d hd, sig_win p d hd]; simp)
    (fun q hq => by simp [h4, sig_out p q (Or.inr hq)]; omega)

theorem cpt_rsuf (k t : ℕ) (ht : t ≤ 4) (hk : ∀ d < 4, k.testBit d = decide (t ≤ sd d))
    (h4 : k.testBit 4 = true) (h5 : k.testBit 5 = false) :
    cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k =
      vxor v (chi (seqSuffix (rot ι p hp) (p + t))) :=
  cpt_eq hι hlast hsurj p hp v k h5 _ (fun q => decide (p + t ≤ sig p q))
    (suf_last (rot_last hlast p hp) v _) (rot_suf_iota hι p hp v _)
    (fun q hq => by simp [h4, sig_out p q (Or.inl hq)]; omega)
    (fun d hd => by rw [hk d hd, sig_win p d hd]; simp)
    (fun q hq => by simp [h4, sig_out p q (Or.inr hq)]; omega)

theorem rot_pre_out (j : ℕ) (hj : j ≤ p ∨ p + 4 ≤ j) :
    vxor v (chi (seqPrefix (rot ι p hp) j)) = vxor v (chi (seqPrefix ι j)) := by
  refine ext_iota hsurj ?_ fun q => ?_
  · rw [pre_last (rot_last hlast p hp), pre_last hlast]
  · have : (sig p q.val < j ↔ q.val < j) := by unfold sig; split_ifs <;> omega
    rw [rot_pre_iota hι, pre_iota hι]; simp [this]

theorem rot_suf_out (j : ℕ) (hj : j ≤ p ∨ p + 4 ≤ j) :
    vxor v (chi (seqSuffix (rot ι p hp) j)) = vxor v (chi (seqSuffix ι j)) := by
  refine ext_iota hsurj ?_ fun q => ?_
  · rw [suf_last (rot_last hlast p hp), suf_last hlast]
  · have : (j ≤ sig p q.val ↔ j ≤ q.val) := by unfold sig; split_ifs <;> omega
    rw [rot_suf_iota hι, suf_iota hι]; simp [this]

end verts

end circ

theorem cpt_flip_last {n : ℕ} {c : Fin 4 → Fin n} {ℓ : Fin n} (hc : Function.Injective c)
    (hcl : ∀ m, c m ≠ ℓ) (w : Fin n → Bool) (k : ℕ) :
    vxor (cpt w c ℓ k) (unitVec ℓ) = cpt w c ℓ (k ^^^ 32) := by
  have h5 : rc c ℓ 5 = ℓ := by simp [rc]
  have := cpt_flip hc hcl w k (m := 5) (by decide); rw [h5] at this; exact this

theorem K0_bit5 : ∀ k ∈ K0, ∀ m < 4, (k ^^^ 2 ^ m).testBit 5 = false := by decide

/-- (⋆) of Lemma 5.2 for the circuit `(v : ι)` with window `ι p, …, ι (p+3)` (base point
`v △ χ{ι 0, …, ι (p−1)}`): the circuit with `ι (p+3)` moved to the front of the window is
again infeasible with feasible lift, and the four points move by `e_{ι (p+3)}`. -/
theorem star {n L : ℕ} (hLn : L + 1 = n) (hL2 : 2 ≤ L) (S : Finset (Fin n → Bool))
    (hS : IsResistant S) (hanti : ¬ HasAntipodal S) (hR5 : ¬ HasRestriction S R5)
    (v : Fin n → Bool) (ι : Fin L → Fin n) (hι : Function.Injective ι) (ℓ : Fin n)
    (hlast : ∀ q, ι q ≠ ℓ) (hv : v ℓ = false)
    (hKinf : ∀ x ∈ circuitVerts v ι, x ∉ S)
    (hKlift : ∀ x ∈ circuitVerts v ι, vxor x (unitVec ℓ) ∈ S) (p : ℕ) (hp : p + 3 < L)
    (hG : ∀ k ∈ GIV, cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k ∈ S) :
    (∀ x ∈ circuitVerts v (rot ι p hp), x ∉ S ∧ vxor x (unitVec ℓ) ∈ S) ∧
      ∀ k ∈ [10, 14, 12, 13], cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k ∈ S := by
  have hsurj := rs_seq_surj hι ℓ hlast hLn
  have hc := cwin_inj hι p hp
  have hcl : ∀ m, cwin ι p hp m ≠ ℓ := fun m => hlast _
  have pre_mem : ∀ j ≤ L, vxor v (chi (seqPrefix ι j)) ∈ circuitVerts v ι := fun j hj =>
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩)
  have suf_mem : ∀ j ≤ L, vxor v (chi (seqSuffix ι j)) ∈ circuitVerts v ι := fun j hj =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩)
  have hmemK : ∀ k ∈ K0, cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k ∈
      circuitVerts v ι := by
    intro k hk
    simp only [K0, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [cpt_pre hι hlast hsurj p hp v 0 0 (by omega) (by decide) (by decide) (by decide)]
      exact pre_mem _ (by omega)
    · rw [cpt_pre hι hlast hsurj p hp v 1 1 (by omega) (by decide) (by decide) (by decide)]
      exact pre_mem _ (by omega)
    · rw [cpt_pre hι hlast hsurj p hp v 3 2 (by omega) (by decide) (by decide) (by decide)]
      exact pre_mem _ (by omega)
    · rw [cpt_pre hι hlast hsurj p hp v 7 3 (by omega) (by decide) (by decide) (by decide)]
      exact pre_mem _ (by omega)
    · rw [cpt_pre hι hlast hsurj p hp v 15 4 (by omega) (by decide) (by decide) (by decide)]
      exact pre_mem _ (by omega)
    · rw [cpt_suf hι hlast hsurj p hp v 31 0 (by omega) (by decide) (by decide) (by decide)]
      exact suf_mem _ (by omega)
    · rw [cpt_suf hι hlast hsurj p hp v 30 1 (by omega) (by decide) (by decide) (by decide)]
      exact suf_mem _ (by omega)
    · rw [cpt_suf hι hlast hsurj p hp v 28 2 (by omega) (by decide) (by decide) (by decide)]
      exact suf_mem _ (by omega)
    · rw [cpt_suf hι hlast hsurj p hp v 24 3 (by omega) (by decide) (by decide) (by decide)]
      exact suf_mem _ (by omega)
    · rw [cpt_suf hι hlast hsurj p hp v 16 4 (by omega) (by decide) (by decide) (by decide)]
      exact suf_mem _ (by omega)
  have hK : ∀ k ∈ K0, cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k ∉ S ∧
      cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ (k ^^^ 32) ∈ S := fun k hk =>
    ⟨hKinf _ (hmemK k hk), by rw [← cpt_flip_last hc hcl]; exact hKlift _ (hmemK k hk)⟩
  have hplane : ∀ x ∈ circuitVerts v ι, x ℓ = false := by
    intro x hx
    unfold circuitVerts at hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · rw [pre_last hlast, hv]
    · rw [suf_last hlast, hv]
  have hL : ∀ k ∈ K0, ∀ m < 4,
      L51P S ℓ (cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ (k ^^^ 2 ^ m)) := by
    intro k hk m hm
    have hrm : rc (cwin ι p hp) ℓ m = cwin ι p hp ⟨m, hm⟩ := by interval_cases m <;> rfl
    have hreal : realB m = true := by interval_cases m <;> rfl
    exact rs_straight_circuit hLn S hS hanti v ι ⟨hL2, hι⟩ ℓ hKinf hplane hKlift _
      (by rw [cpt_last' hι hlast, hv, K0_bit5 k hk m hm]; rfl)
      ⟨_, hmemK k hk, cwin ι p hp ⟨m, hm⟩, by rw [← hrm, cpt_flip hc hcl _ k hreal]⟩
  obtain ⟨h1, h2⟩ := star_core S hS hanti hR5 _ hc hcl hK hL hG
  refine ⟨?_, h2⟩
  have hnew : ∀ k ∈ [8, 9, 11, 23, 22, 20], ∀ x,
      cpt (vxor v (chi (seqPrefix ι p))) (cwin ι p hp) ℓ k = x → x ∉ S ∧ vxor x (unitVec ℓ) ∈ S := by
    rintro k hk x rfl
    exact ⟨(h1 k hk).1, by rw [cpt_flip_last hc hcl]; exact (h1 k hk).2⟩
  intro x hx
  unfold circuitVerts at hx
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
  rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · by_cases hout : j ≤ p ∨ p + 4 ≤ j
    · rw [rot_pre_out hι hlast hsurj p hp v j hout]
      exact ⟨hKinf _ (pre_mem j (by omega)), hKlift _ (pre_mem j (by omega))⟩
    · have : j = p + 1 ∨ j = p + 2 ∨ j = p + 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact hnew 8 (by simp) _
          (cpt_rpre hι hlast hsurj p hp v 8 1 (by omega) (by decide) (by decide) (by decide))
      · exact hnew 9 (by simp) _
          (cpt_rpre hι hlast hsurj p hp v 9 2 (by omega) (by decide) (by decide) (by decide))
      · exact hnew 11 (by simp) _
          (cpt_rpre hι hlast hsurj p hp v 11 3 (by omega) (by decide) (by decide) (by decide))
  · by_cases hout : j ≤ p ∨ p + 4 ≤ j
    · rw [rot_suf_out hι hlast hsurj p hp v j hout]
      exact ⟨hKinf _ (suf_mem j (by omega)), hKlift _ (suf_mem j (by omega))⟩
    · have : j = p + 1 ∨ j = p + 2 ∨ j = p + 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact hnew 23 (by simp) _
          (cpt_rsuf hι hlast hsurj p hp v 23 1 (by omega) (by decide) (by decide) (by decide))
      · exact hnew 22 (by simp) _
          (cpt_rsuf hι hlast hsurj p hp v 22 2 (by omega) (by decide) (by decide) (by decide))
      · exact hnew 20 (by simp) _
          (cpt_rsuf hι hlast hsurj p hp v 20 3 (by omega) (by decide) (by decide) (by decide))



/-! ### Proposition 5.3 (first proved in proposition_5_3) -/

section p53
variable {n L : ℕ}

theorem mod_eq_of (x y L k : ℕ) (h : x = y + k * L) : x % L = y % L := by
  subst h; exact Nat.add_mul_mod_self_right y k L

theorem rs_mod3 {t M : ℕ} (h : t < 3 * M) :
    (t % M = t ∧ t < M) ∨ (t % M = t - M ∧ M ≤ t ∧ t < 2 * M) ∨
      (t % M = t - 2 * M ∧ 2 * M ≤ t) := by
  by_cases h1 : t < M
  · exact Or.inl ⟨Nat.mod_eq_of_lt h1, h1⟩
  · by_cases h2 : t < 2 * M
    · right; left
      refine ⟨?_, by omega, h2⟩
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    · right; right
      refine ⟨?_, by omega⟩
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega

theorem nb_arith (L t u p : ℕ) (hL : 0 < L) (ht : t < 2 * L) (hu : u < 2 * L) (hp : p < L)
    (hne : ¬((p < t ∧ t ≤ p + L) ↔ (p < u ∧ u ≤ p + L)))
    (h1 : t % L ≠ p → ((t % L < t ∧ t ≤ t % L + L) ↔ (t % L < u ∧ u ≤ t % L + L)))
    (h2 : (t + L - 1) % L ≠ p →
      (((t + L - 1) % L < t ∧ t ≤ (t + L - 1) % L + L) ↔
        ((t + L - 1) % L < u ∧ u ≤ (t + L - 1) % L + L))) :
    p = t % L ∨ p = (t + L - 1) % L := by
  rcases rs_mod_cases (M := L) ht with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
  rcases rs_mod3 (M := L) (t := t + L - 1) (by omega) with ⟨e2, _⟩ | ⟨e2, _, _⟩ | ⟨e2, _⟩ <;>
  rw [e1] at h1 ⊢ <;> rw [e2] at h2 ⊢ <;> omega

/-- A neighbour of `K_s` on the circuit is `K_{s+1}` or `K_{s-1}`. -/
theorem rs_nbr (v : Fin n → Bool) {ι : Fin L → Fin n} (hι : Function.Injective ι) (hL : 0 < L)
    {ℓ : Fin n} (hlast : ∀ q, ι q ≠ ℓ) (hsurj : ∀ c, c ≠ ℓ → ∃ q, ι q = c) (s : ℕ) (i : Fin n)
    (h : vxor (circVert v ι s) (unitVec i) ∈ circuitVerts v ι) :
    i = ι ⟨s % L, Nat.mod_lt _ hL⟩ ∨ i = ι ⟨(s + L - 1) % L, Nat.mod_lt _ hL⟩ := by
  obtain ⟨u, hu⟩ := rs_exists_circVert v hι hL _ h
  have hil : i ≠ ℓ := by
    rintro rfl
    have := congrFun hu i
    rw [rs_vxor_apply, rs_circVert_apply_of_not _ _ _ _ hlast,
      rs_circVert_apply_of_not _ _ _ _ hlast] at this
    simp at this
  obtain ⟨p, rfl⟩ := hsurj i hil
  have key : ∀ q : Fin L, (q = p ↔ ¬((q.val < s % (2 * L) ∧ s % (2 * L) ≤ q.val + L) ↔
      (q.val < u % (2 * L) ∧ u % (2 * L) ≤ q.val + L))) := by
    intro q
    have := congrFun hu (ι q)
    rw [rs_vxor_apply, rs_circVert_apply _ hι, rs_circVert_apply _ hι, rs_unitVec_apply] at this
    simp only [hι.eq_iff] at this
    revert this
    by_cases hqp : q = p
    · subst hqp
      by_cases hA : (q.val < s % (2 * L) ∧ s % (2 * L) ≤ q.val + L) <;>
        by_cases hB : (q.val < u % (2 * L) ∧ u % (2 * L) ≤ q.val + L) <;>
        cases v (ι q) <;> simp [hA, hB]
    · by_cases hA : (q.val < s % (2 * L) ∧ s % (2 * L) ≤ q.val + L) <;>
        by_cases hB : (q.val < u % (2 * L) ∧ u % (2 * L) ≤ q.val + L) <;>
        cases v (ι q) <;> simp [hA, hB, hqp]
  have e1 : s % L = s % (2 * L) % L := (Nat.mod_mod_of_dvd s (dvd_mul_left L 2)).symm
  have e2 : (s + L - 1) % L = (s % (2 * L) + L - 1) % L := by
    rw [show s + L - 1 = s + (L - 1) by omega,
      show s % (2 * L) + L - 1 = s % (2 * L) + (L - 1) by omega, Nat.add_mod,
      Nat.add_mod (s % (2 * L)), ← e1]
  have ht : s % (2 * L) < 2 * L := Nat.mod_lt _ (by omega)
  have hu' : u % (2 * L) < 2 * L := Nat.mod_lt _ (by omega)
  have hr := nb_arith L (s % (2 * L)) (u % (2 * L)) p.val hL ht hu' p.isLt ((key p).1 rfl)
    (fun hne => by
      have := (key ⟨s % (2 * L) % L, Nat.mod_lt _ hL⟩).not.1 (fun h => hne (congrArg Fin.val h))
      exact not_not.1 this)
    (fun hne => by
      have := (key ⟨(s % (2 * L) + L - 1) % L, Nat.mod_lt _ hL⟩).not.1
        (fun h => hne (congrArg Fin.val h))
      exact not_not.1 this)
  rcases hr with hr | hr
  · left; congr 1; ext; simp only; omega
  · right; congr 1; ext; simp only; omega

theorem circ_succ (v : Fin n → Bool) {ι : Fin L → Fin n} (hι : Function.Injective ι) (hL : 0 < L)
    (s : ℕ) : vxor (circVert v ι s) (unitVec (ι ⟨s % L, Nat.mod_lt _ hL⟩)) = circVert v ι (s + 1) :=
  (rs_circVert_step v hι hL s).symm

theorem circ_pred (v : Fin n → Bool) {ι : Fin L → Fin n} (hι : Function.Injective ι) (hL : 0 < L)
    (s : ℕ) : vxor (circVert v ι s) (unitVec (ι ⟨(s + L - 1) % L, Nat.mod_lt _ hL⟩)) =
      circVert v ι (s + 2 * L - 1) := by
  have h := rs_circVert_step v hι hL (s + 2 * L - 1)
  rw [show s + 2 * L - 1 + 1 = s + 2 * L by omega, rs_circVert_add_period] at h
  have e : (⟨(s + 2 * L - 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨(s + L - 1) % L, Nat.mod_lt _ hL⟩ :=
    Fin.ext (mod_eq_of _ _ L 1 (by omega))
  rw [h, e, rs_vxor_vxor_cancel]

/-- Three consecutive flips `c0, c1, c2` from `K_s` that stay on the circuit follow it,
forwards from `K_s` or backwards (then forwards from the end point `K_{s'}`). -/
theorem rs_path3 (v : Fin n → Bool) {ι : Fin L → Fin n} (hι : Function.Injective ι) (hL : 0 < L)
    {ℓ : Fin n} (hlast : ∀ q, ι q ≠ ℓ) (hsurj : ∀ c, c ≠ ℓ → ∃ q, ι q = c) (s : ℕ)
    (c0 c1 c2 : Fin n) (h01 : c0 ≠ c1) (h12 : c1 ≠ c2)
    (h1 : vxor (circVert v ι s) (unitVec c0) ∈ circuitVerts v ι)
    (h2 : vxor (vxor (circVert v ι s) (unitVec c0)) (unitVec c1) ∈ circuitVerts v ι)
    (h3 : vxor (vxor (vxor (circVert v ι s) (unitVec c0)) (unitVec c1)) (unitVec c2) ∈
      circuitVerts v ι) :
    (c0 = ι ⟨s % L, Nat.mod_lt _ hL⟩ ∧ c1 = ι ⟨(s + 1) % L, Nat.mod_lt _ hL⟩ ∧
        c2 = ι ⟨(s + 2) % L, Nat.mod_lt _ hL⟩) ∨
      ∃ s', circVert v ι s' =
          vxor (vxor (vxor (circVert v ι s) (unitVec c0)) (unitVec c1)) (unitVec c2) ∧
        c2 = ι ⟨s' % L, Nat.mod_lt _ hL⟩ ∧ c1 = ι ⟨(s' + 1) % L, Nat.mod_lt _ hL⟩ ∧
        c0 = ι ⟨(s' + 2) % L, Nat.mod_lt _ hL⟩ := by
  have fe : ∀ x y k : ℕ, x = y + k * L → ∀ hx hy,
      ι ⟨x % L, hx⟩ = ι ⟨y % L, hy⟩ := fun x y k h _ _ =>
    congrArg ι (Fin.ext (mod_eq_of x y L k h))
  rcases rs_nbr v hι hL hlast hsurj s c0 h1 with e0 | e0
  · have m1 : vxor (circVert v ι s) (unitVec c0) = circVert v ι (s + 1) := by
      rw [e0, circ_succ v hι hL]
    rw [m1] at h2 h3
    rcases rs_nbr v hι hL hlast hsurj (s + 1) c1 h2 with e1 | e1
    · have m2 : vxor (circVert v ι (s + 1)) (unitVec c1) = circVert v ι (s + 2) := by
        rw [e1, circ_succ v hι hL]
      rw [m2] at h3
      rcases rs_nbr v hι hL hlast hsurj (s + 2) c2 h3 with e2 | e2
      · exact Or.inl ⟨e0, e1, e2⟩
      · exact absurd (e1.trans ((fe _ _ 1 (by omega) _ _).symm.trans e2.symm)) h12
    · exact absurd (e0.trans ((fe _ _ 1 (by omega) _ _).symm.trans e1.symm)) h01
  · have m1 : vxor (circVert v ι s) (unitVec c0) = circVert v ι (s + 2 * L - 1) := by
      rw [e0, circ_pred v hι hL]
    rw [m1] at h2 h3
    rcases rs_nbr v hι hL hlast hsurj (s + 2 * L - 1) c1 h2 with e1 | e1
    · exact absurd (e0.trans ((fe _ _ 1 (by omega) _ _).symm.trans e1.symm)) h01
    · have m2 : vxor (circVert v ι (s + 2 * L - 1)) (unitVec c1) =
          circVert v ι (s + 2 * L - 1 + 2 * L - 1) := by
        rw [e1, circ_pred v hι hL]
      rw [m2] at h3
      rcases rs_nbr v hι hL hlast hsurj (s + 2 * L - 1 + 2 * L - 1) c2 h3 with e2 | e2
      · exact absurd (e1.trans ((fe _ _ 1 (by omega) _ _).symm.trans e2.symm)) h12
      · right
        refine ⟨s + 2 * L - 1 + 2 * L - 1 + 2 * L - 1, ?_, ?_, ?_, ?_⟩
        · rw [m1, m2, e2, circ_pred v hι hL]
        · exact e2.trans (fe _ _ 1 (by omega) _ _).symm
        · exact e1.trans (fe _ _ 3 (by omega) _ _).symm
        · exact e0.trans (fe _ _ 5 (by omega) _ _).symm

/-- Rotating the circuit to start at `K_{s₀}`. -/
theorem rs_circVert_rot (v : Fin n → Bool) {ι : Fin L → Fin n} (hι : Function.Injective ι)
    (hL : 0 < L) (s₀ s : ℕ) :
    circVert (circVert v ι s₀) (arcSeq ι hL s₀ L) s = circVert v ι (s₀ + s) := by
  induction s with
  | zero => rw [rs_circVert_zero]; rfl
  | succ s ih =>
    rw [rs_circVert_step _ (rs_arcSeq_injective hι hL s₀ L le_rfl) hL, ih, ← Nat.add_assoc,
      rs_circVert_step _ hι hL]
    simp only [arcSeq]
    congr 3
    simp [Nat.add_mod_mod]

def kq (i p : ℕ) : ℕ := if p < i then p + 3 else if p < i + 3 then p - i else p

def kseqG (ι : Fin L → Fin n) (i : ℕ) (hi : i + 3 ≤ L) : Fin L → Fin n :=
  fun p => ι ⟨kq i p.val, by have := p.isLt; unfold kq; split_ifs <;> omega⟩

theorem kseqG_inj {ι : Fin L → Fin n} (hι : Function.Injective ι) (i : ℕ) (hi : i + 3 ≤ L) :
    Function.Injective (kseqG ι i hi) := by
  intro a b h
  have := Fin.ext_iff.1 (hι h); simp only [kq] at this
  exact Fin.ext (by split_ifs at this <;> omega)

theorem kseqG_zero (ι : Fin L → Fin n) (hi : 3 ≤ L) : kseqG ι 0 (by omega) = ι := by
  funext p; simp only [kseqG]; congr 1; ext; simp only [kq]; split_ifs <;> omega

theorem kseqG_rot (ι : Fin L → Fin n) (i : ℕ) (hi : i + 4 ≤ L) :
    rot (kseqG ι i (by omega)) i (by omega) = kseqG ι (i + 1) (by omega) := by
  funext q; simp only [rot, kseqG]; congr 1; ext; simp only [kq, tau]; split_ifs <;> omega

def gF (i : ℕ) (b0 b1 b2 b3 : Bool) (r : ℕ) : Bool :=
  decide (3 ≤ r ∧ r ≤ 2 + i) || (decide (r = 0) && b0) || (decide (r = 1) && b1) ||
    (decide (r = 2) && b2) || (decide (r = i + 3) && b3)

/-- `v` flipped at `ι 3, …, ι (2+i)` and at those of `ι 0, ι 1, ι 2, ι (i+3)` selected by `b`. -/
def ptF (ι : Fin L → Fin n) (v : Fin n → Bool) (i : ℕ) (b0 b1 b2 b3 : Bool) : Fin n → Bool :=
  fun j => xor (v j) (decide (∃ q : Fin L, ι q = j ∧ gF i b0 b1 b2 b3 q.val = true))

theorem ptF_iota {ι : Fin L → Fin n} (hι : Function.Injective ι) (v : Fin n → Bool)
    (i : ℕ) (b0 b1 b2 b3 : Bool) (q : Fin L) :
    ptF ι v i b0 b1 b2 b3 (ι q) = xor (v (ι q)) (gF i b0 b1 b2 b3 q.val) := by
  simp only [ptF, hι.eq_iff]; congr 1; simp

theorem ptF_last {ι : Fin L → Fin n} {ℓ : Fin n} (hlast : ∀ q, ι q ≠ ℓ) (v : Fin n → Bool)
    (i : ℕ) (b0 b1 b2 b3 : Bool) : ptF ι v i b0 b1 b2 b3 ℓ = v ℓ := by
  simp [ptF, hlast]

theorem ptF_succ (ι : Fin L → Fin n) (v : Fin n → Bool) (i : ℕ) (b0 b1 b2 : Bool) :
    ptF ι v i b0 b1 b2 true = ptF ι v (i + 1) b0 b1 b2 false := by
  have : ∀ r, gF i b0 b1 b2 true r = gF (i + 1) b0 b1 b2 false r := by
    intro r; simp only [gF]
    by_cases h1 : r = i + 3 <;> by_cases h2 : 3 ≤ r ∧ r ≤ 2 + i <;>
      by_cases h3 : 3 ≤ r ∧ r ≤ 2 + (i + 1) <;> simp only [h1, h2, h3, decide_true, decide_false,
        Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false] <;> first | rfl | omega | skip
    all_goals (cases b0 <;> cases b1 <;> cases b2 <;> simp <;> omega)
  funext j; simp only [ptF, this]

theorem kcpt (hLn : L + 1 = n) {ι : Fin L → Fin n} (hι : Function.Injective ι) {ℓ : Fin n}
    (hlast : ∀ q, ι q ≠ ℓ) (v : Fin n → Bool) (i : ℕ) (hp : i + 3 < L) (k : ℕ)
    (h4 : k.testBit 4 = false) (h5 : k.testBit 5 = false) :
    cpt (vxor v (chi (seqPrefix (kseqG ι i (by omega)) i))) (cwin (kseqG ι i (by omega)) i hp) ℓ k =
      ptF ι v i (k.testBit 0) (k.testBit 1) (k.testBit 2) (k.testBit 3) := by
  have hι' := kseqG_inj hι i (by omega)
  have hl' : ∀ q, kseqG ι i (by omega) q ≠ ℓ := fun q => hlast _
  refine cpt_eq hι' hl' (rs_seq_surj hι' ℓ hl' hLn) i hp v k h5 _
    (fun r => gF i (k.testBit 0) (k.testBit 1) (k.testBit 2) (k.testBit 3) (kq i r))
    (ptF_last hlast v _ _ _ _ _) (fun q => ptF_iota hι v _ _ _ _ _ _) ?_ ?_ ?_
  · intro q hq
    have : 3 ≤ q + 3 ∧ q + 3 ≤ 2 + i := by omega
    simp [gF, kq, hq, this, h4]
  · intro d hd
    interval_cases d <;> simp only [gF, kq] <;> split_ifs <;> simp_all <;> omega
  · intro q hq
    have a1 : ¬ q < i := by omega
    have a2 : ¬ q < i + 3 := by omega
    have a3 : ¬ (3 ≤ q ∧ q ≤ 2 + i) := by omega
    have a4 : q ≠ i + 3 := by omega
    simp [gF, kq, a1, a2, a3, a4, h4, show q ≠ 0 by omega, show q ≠ 1 by omega,
      show q ≠ 2 by omega]

theorem d3_window (hLn : L + 1 = n) (hL : 4 ≤ L) (S : Finset (Fin n → Bool))
    (hS : IsResistant S) (hanti : ¬ HasAntipodal S) (hR5 : ¬ HasRestriction S R5)
    (v : Fin n → Bool) (ι : Fin L → Fin n) (hι : Function.Injective ι) (ℓ : Fin n)
    (hlast : ∀ q, ι q ≠ ℓ) (hv : v ℓ = false)
    (hKinf : ∀ x ∈ circuitVerts v ι, x ∉ S)
    (hKlift : ∀ x ∈ circuitVerts v ι, vxor x (unitVec ℓ) ∈ S)
    (g1 : vxor v (unitVec (ι ⟨1, by omega⟩)) ∈ S)
    (g2 : vxor (vxor v (unitVec (ι ⟨1, by omega⟩))) (unitVec (ι ⟨2, by omega⟩)) ∈ S)
    (g3 : vxor v (unitVec (ι ⟨2, by omega⟩)) ∈ S)
    (g4 : vxor (vxor v (unitVec (ι ⟨0, by omega⟩))) (unitVec (ι ⟨2, by omega⟩)) ∈ S) :
    False := by
  have hsurj := rs_seq_surj hι ℓ hlast hLn
  have base : ∀ b0 b1 b2 : Bool, ptF ι v 0 b0 b1 b2 false =
      vxor (vxor (vxor v (fun j => decide (j = ι ⟨0, by omega⟩) && b0))
        (fun j => decide (j = ι ⟨1, by omega⟩) && b1))
        (fun j => decide (j = ι ⟨2, by omega⟩) && b2) := by
    intro b0 b1 b2
    refine ext_iota hsurj ?_ fun q => ?_
    · have hne : ∀ m (hm : m < L), (ℓ = ι ⟨m, hm⟩) ↔ False :=
        fun m hm => ⟨fun h => hlast _ h.symm, False.elim⟩
      rw [ptF_last hlast]; simp [hne]
    · have hd : ∀ m (hm : m < L), decide (ι q = ι ⟨m, hm⟩) = decide (q.val = m) :=
        fun m hm => decide_eq_decide.2 (hι.eq_iff.trans Fin.ext_iff)
      rw [ptF_iota hι]
      simp only [rs_vxor_apply, hd, gF, Bool.xor_assoc]
      congr 1
      have := q.isLt
      by_cases a0 : q.val = 0 <;> by_cases a1 : q.val = 1 <;> by_cases a2 : q.val = 2 <;>
        simp [a0, a1, a2] <;> first | omega | (cases b0 <;> cases b1 <;> cases b2 <;> simp_all <;> omega)
  have u : ∀ c : Fin n, (fun j => decide (j = c) && true) = unitVec c := by
    intro c; funext j; simp
  have z : (fun j : Fin n => decide (j = ι ⟨0, by omega⟩) && false) = fun _ => false := by
    funext j; simp
  have z1 : (fun j : Fin n => decide (j = ι ⟨1, by omega⟩) && false) = fun _ => false := by
    funext j; simp
  have z2 : (fun j : Fin n => decide (j = ι ⟨2, by omega⟩) && false) = fun _ => false := by
    funext j; simp
  have inv : ∀ i (hi : i + 3 ≤ L),
      (∀ x ∈ circuitVerts v (kseqG ι i hi), x ∉ S ∧ vxor x (unitVec ℓ) ∈ S) ∧
      ptF ι v i false true false false ∈ S ∧ ptF ι v i false true true false ∈ S ∧
      ptF ι v i false false true false ∈ S ∧ ptF ι v i true false true false ∈ S := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [kseqG_zero ι (by omega), base, base, base, base]
      simp only [u, z, z1, z2, rs_vxor_zero]
      exact ⟨fun x hx => ⟨hKinf x hx, hKlift x hx⟩, g1, g2, g3, g4⟩
    | succ i ih =>
      intro hi
      obtain ⟨hK, p1, p2, p3, p4⟩ := ih (by omega)
      have hp : i + 3 < L := by omega
      have hc := kcpt hLn hι hlast v i hp
      obtain ⟨hK', hout⟩ := star hLn (by omega) S hS hanti hR5 v (kseqG ι i (by omega))
        (kseqG_inj hι i _) ℓ (fun q => hlast _) hv (fun x hx => (hK x hx).1)
        (fun x hx => (hK x hx).2) i hp (by
          intro k hk
          simp only [GIV, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl <;> rw [hc _ (by decide) (by decide)]
          · exact p1
          · exact p2
          · exact p3
          · exact p4)
      rw [kseqG_rot ι i hi] at hK'
      refine ⟨hK', ?_, ?_, ?_, ?_⟩ <;> rw [← ptF_succ]
      · have := hout 10 (by simp); rwa [hc 10 (by decide) (by decide)] at this
      · have := hout 14 (by simp); rwa [hc 14 (by decide) (by decide)] at this
      · have := hout 12 (by simp); rwa [hc 12 (by decide) (by decide)] at this
      · have := hout 13 (by simp); rwa [hc 13 (by decide) (by decide)] at this
  obtain ⟨-, -, -, p3, -⟩ := inv (L - 3) (by omega)
  have hfin : ptF ι v (L - 3) false false true false = vxor v (chi (seqSuffix ι 2)) := by
    refine ext_iota hsurj ?_ fun q => ?_
    · rw [ptF_last hlast, suf_last hlast]
    · rw [ptF_iota hι, suf_iota hι]
      congr 1
      have := q.isLt
      by_cases a : 2 ≤ q.val <;> simp only [gF, a, decide_true, decide_false] <;>
        by_cases a0 : q.val = 0 <;> by_cases a1 : q.val = 1 <;> by_cases a2 : q.val = 2 <;>
        by_cases a3 : 3 ≤ q.val ∧ q.val ≤ 2 + (L - 3) <;> simp [a0, a1, a2, a3] <;> omega
  rw [hfin] at p3
  exact hKinf _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨2, Finset.mem_range.2 (by omega),
    rfl⟩)) p3

/-- The D3 configuration at `K_{s₀}`: the face spanned by the next three circuit coordinates
has its four other points feasible. Impossible (general-position Proposition 5.3 core). -/
theorem d3_at (hLn : L + 1 = n) (hL : 4 ≤ L) (S : Finset (Fin n → Bool))
    (hS : IsResistant S) (hanti : ¬ HasAntipodal S) (hR5 : ¬ HasRestriction S R5)
    (v : Fin n → Bool) (ι : Fin L → Fin n) (hι : Function.Injective ι) (ℓ : Fin n)
    (hlast : ∀ q, ι q ≠ ℓ) (hv : v ℓ = false)
    (hKinf : ∀ x ∈ circuitVerts v ι, x ∉ S)
    (hKlift : ∀ x ∈ circuitVerts v ι, vxor x (unitVec ℓ) ∈ S) (s₀ : ℕ)
    (g1 : vxor (circVert v ι s₀) (unitVec (ι ⟨(s₀ + 1) % L, Nat.mod_lt _ (by omega)⟩)) ∈ S)
    (g2 : vxor (vxor (circVert v ι s₀) (unitVec (ι ⟨(s₀ + 1) % L, Nat.mod_lt _ (by omega)⟩)))
      (unitVec (ι ⟨(s₀ + 2) % L, Nat.mod_lt _ (by omega)⟩)) ∈ S)
    (g3 : vxor (circVert v ι s₀) (unitVec (ι ⟨(s₀ + 2) % L, Nat.mod_lt _ (by omega)⟩)) ∈ S)
    (g4 : vxor (vxor (circVert v ι s₀) (unitVec (ι ⟨s₀ % L, Nat.mod_lt _ (by omega)⟩)))
      (unitVec (ι ⟨(s₀ + 2) % L, Nat.mod_lt _ (by omega)⟩)) ∈ S) : False := by
  have hL0 : 0 < L := by omega
  have hι' := rs_arcSeq_injective hι hL0 s₀ L le_rfl
  have hsub : ∀ x ∈ circuitVerts (circVert v ι s₀) (arcSeq ι hL0 s₀ L), x ∈ circuitVerts v ι := by
    intro x hx
    obtain ⟨s, rfl⟩ := rs_exists_circVert _ hι' hL0 x hx
    rw [rs_circVert_rot v hι hL0]; exact rs_circVert_mem v hι hL0 _
  have hv' : circVert v ι s₀ ℓ = false := by
    rw [rs_circVert_apply_of_not _ _ _ _ hlast, hv]
  exact d3_window hLn hL S hS hanti hR5 (circVert v ι s₀) (arcSeq ι hL0 s₀ L) hι' ℓ
    (fun q => hlast _) hv' (fun x hx => hKinf x (hsub x hx)) (fun x hx => hKlift x (hsub x hx))
    g1 g2 g3 g4

/-- Proposition 5.3 for a circuit `(v₀ : ι)` of length `2L`, `L + 1 = n`, in the plane `x_ℓ = 0`. -/
theorem rs_prop53 (hLn : L + 1 = n) (hL4 : 4 ≤ L) (S : Finset (Fin n → Bool))
    (hS : IsResistant S) (hanti : ¬ HasAntipodal S) (hR5 : ¬ HasRestriction S R5)
    (v₀ : Fin n → Bool) (ι : Fin L → Fin n) (hK : IsStraightCircuit ι) (ℓ : Fin n)
    (hKinf : ∀ w ∈ circuitVerts v₀ ι, w ∉ S)
    (hKplane : ∀ w ∈ circuitVerts v₀ ι, w ℓ = false)
    (hKlift : ∀ w ∈ circuitVerts v₀ ι, vxor w (unitVec ℓ) ∈ S) :
    ¬ ∃ (κ : Fin 3 ↪ Fin n) (a : Fin n → Bool) (t : Fin 3 → Bool),
      ∀ x : Fin n → Bool, (∀ j, (∀ k, κ k ≠ j) → x j = a j) →
        (x ∈ S ↔ vxor (fun k => x (κ k)) t ∈ D3) ∧
        (vxor (fun k => x (κ k)) t ∉ D3 → x ∈ circuitVerts v₀ ι) := by
  rintro ⟨κ, a, t, hF⟩
  obtain ⟨hL2, hι⟩ := hK
  have hL : 0 < L := by omega
  have hmem := rs_circVert_mem v₀ hι hL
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
  have hk01 : κ 0 ≠ κ 1 := κ.injective.ne (by decide)
  have hk12 : κ 1 ≠ κ 2 := κ.injective.ne (by decide)
  have hk02 : κ 0 ≠ κ 2 := κ.injective.ne (by decide)
  let P : (Fin 3 → Bool) → Fin n → Bool := fun b j =>
    if j = κ 0 then xor (b 0) (t 0) else if j = κ 1 then xor (b 1) (t 1) else
      if j = κ 2 then xor (b 2) (t 2) else a j
  have hPκ : ∀ b, vxor (fun k => P b (κ k)) t = b := by
    intro b; funext k
    fin_cases k <;> simp [P, rs_vxor_apply]
  have hP : ∀ b, (P b ∈ S ↔ b ∈ D3) ∧ (b ∉ D3 → P b ∈ circuitVerts v₀ ι) := by
    intro b
    have h := hF (P b) (fun j hj => by
      simp only [P]
      rw [if_neg (fun h => hj 0 h.symm), if_neg (fun h => hj 1 h.symm),
        if_neg (fun h => hj 2 h.symm)])
    rwa [hPκ] at h
  have hflip : ∀ b (k : Fin 3), vxor (P b) (unitVec (κ k)) = P (vxor b (unitVec k)) := by
    intro b k; funext j
    simp only [P, rs_vxor_apply, rs_unitVec_apply]
    have e : ∀ m : Fin 3, decide (κ m = κ k) = decide (m = k) :=
      fun m => decide_eq_decide.2 κ.injective.eq_iff
    have bx : ∀ x y z : Bool, xor (xor x y) z = xor (xor x z) y := by decide
    split_ifs with h0 h1 h2
    · subst h0; rw [e]; exact bx _ _ _
    · subst h1; rw [e]; exact bx _ _ _
    · subst h2; rw [e]; exact bx _ _ _
    · have : decide (j = κ k) = false := decide_eq_false (fun h => by
        rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) k with rfl | rfl | rfl
        · exact h0 h
        · exact h1 h
        · exact h2 h)
      rw [this, Bool.xor_false]
  have fl : ∀ b (k : Fin 3) b', vxor b (unitVec k) = b' → vxor (P b) (unitVec (κ k)) = P b' :=
    fun b k b' h => by rw [hflip, h]
  obtain ⟨s, hs⟩ := rs_exists_circVert v₀ hι hL _ ((hP ![true, false, true]).2 (by decide))
  have e1 := fl ![true, false, true] 0 ![false, false, true] (by decide)
  have e2 := fl ![false, false, true] 1 ![false, true, true] (by decide)
  have e3 := fl ![false, true, true] 2 ![false, true, false] (by decide)
  rw [hs] at e1
  rcases rs_path3 v₀ hι hL hlast hsurj s (κ 0) (κ 1) (κ 2) hk01 hk12
      (by rw [e1]; exact (hP _).2 (by decide)) (by rw [e1, e2]; exact (hP _).2 (by decide))
      (by rw [e1, e2, e3]; exact (hP _).2 (by decide)) with ⟨c0, c1, c2⟩ | ⟨s', hs', c2, c1, c0⟩
  · refine d3_at hLn hL4 S hS hanti hR5 v₀ ι hι ℓ hlast hv hKinf hKlift s ?_ ?_ ?_ ?_ <;>
      rw [← hs] <;> simp only [← c0, ← c1, ← c2, hflip] <;> exact (hP _).1.2 (by decide)
  · rw [e1, e2, e3] at hs'
    refine d3_at hLn hL4 S hS hanti hR5 v₀ ι hι ℓ hlast hv hKinf hKlift s' ?_ ?_ ?_ ?_ <;>
      rw [hs'] <;> simp only [← c0, ← c1, ← c2, hflip] <;> exact (hP _).1.2 (by decide)

end p53

end ResistantSets.Common

open ResistantSets in
theorem solution {n : ℕ} (hn : 5 ≤ n) (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (hanti : ¬ HasAntipodal S) (hR11 : ¬ HasRestriction S (Rk1 1))
    (hR5 : ¬ HasRestriction S R5) (v₀ : Fin n → Bool) (ι : Fin (n - 1) → Fin n)
    (hK : IsStraightCircuit ι)
    (hKinf : ∀ w ∈ circuitVerts v₀ ι, w ∉ S)
    (hKplane : ∀ w ∈ circuitVerts v₀ ι, w (lastCoord n (by omega)) = false)
    (hKlift : ∀ w ∈ circuitVerts v₀ ι, vxor w (unitVec (lastCoord n (by omega))) ∈ S) :
    ¬ ∃ (κ : Fin 3 ↪ Fin n) (a : Fin n → Bool) (t : Fin 3 → Bool),
      ∀ x : Fin n → Bool, (∀ j, (∀ k, κ k ≠ j) → x j = a j) →
        (x ∈ S ↔ vxor (fun k => x (κ k)) t ∈ D3) ∧
        (vxor (fun k => x (κ k)) t ∉ D3 → x ∈ circuitVerts v₀ ι) :=
  ResistantSets.Common.rs_prop53 (by omega) (by omega) S hS hanti hR5 v₀ ι hK _ hKinf hKplane
    hKlift
