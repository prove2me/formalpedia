-- Prove2me | Definitions.hex_a3.hex_a0.Def_BQP_C
-- name    : BQP_C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:07.777052+00:00
-- url     : https://prove2.me/theorems/a3a00a5f-93ea-536e-a179-7f09c0d3ad81
-- title:
--   Lemma 2.4 and Lemmas 4.2-4.3 (value form)
-- statement:
--   Lemma 2.4 and Lemmas 4.2/4.3 in value form.
--
--   1. (Lemma 2.4) The class-ordered value $V_{\mathrm{ord}}(r,U)$, where only the first remaining job of each size class (order: increasing $q_j$, ties by label) may be started, satisfies $V_{\mathrm{ord}}(r,U)\le V(r,U)$. The proof is the exchange argument of the paper carried out on Bellman values, mixing two continuations with weight $\vartheta=(q_x-q_a)/((1-q_a)q_x)$.
--   2. (Lemmas 4.2/4.3) For the grid dynamic program $V_Q$ with $\gamma=1+1/K$, if the rational release vector $A$ is dominated by $\gamma r$, then
--   $$V_Q(A,\nu)\le P(U)+\gamma\bigl(V_{\mathrm{ord}}(r,U)-P(U)\bigr),$$
--   where $U$ is the set of remaining jobs encoded by the counts $\nu$ and $P(U)=\sum_{j\in U}q_jp_j$.
-- source:
--   Junho Hwang, A QPTAS for Stochastic Scheduling of Bernoulli Jobs, STOC 2027 submission #427, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/427.pdf, Sections 2-4 and proof of Theorem 1.1 (pp. 6-14)

import Definitions.hex_74.hex_f8.Def_BQP_A
section

open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

namespace BernoulliQPTAS.Scheduling
namespace QP

variable {N m : ℕ}

namespace C

theorem pr_nonneg (I : Instance N m) (j : Fin N) : 0 ≤ pr I j := by
  simp only [pr]; exact_mod_cast (I.probability_pos j).le

theorem pr_le_one (I : Instance N m) (j : Fin N) : pr I j ≤ 1 := by
  simp only [pr]; exact_mod_cast I.probability_le_one j

theorem sz_pos (I : Instance N m) (j : Fin N) : 0 < sz I j := by
  simp only [sz]; exact_mod_cast I.size_pos j

theorem rmin_rsucc_ge [NeZero m] (r : Fin m → ℝ) (x : ℝ) (hx : 0 ≤ x) :
    rmin r ≤ rmin (rsucc r x) := by
  have : ∀ k, rmin r ≤ rsucc r x k := by
    intro k
    simp only [rsucc, Function.update_apply]
    split_ifs
    · linarith
    · exact rmin_le r k
  exact this _

noncomputable def F [NeZero m] (I : Instance N m) (r : Fin m → ℝ) (U : Finset (Fin N))
    (j : Fin N) : ℝ :=
  rmin r + mu I j + (1 - pr I j) * V I r (U.erase j) +
    pr I j * V I (rsucc r (sz I j)) (U.erase j)

theorem V_le_F [NeZero m] (I : Instance N m) (r : Fin m → ℝ) (U : Finset (Fin N))
    (j : Fin N) (hj : j ∈ U) : V I r U ≤ F I r U j := by
  rw [V_eq, dif_pos ⟨j, hj⟩]
  exact Finset.inf'_le _ hj

theorem V_eq_F [NeZero m] (I : Instance N m) (r : Fin m → ℝ) (U : Finset (Fin N))
    (hU : U.Nonempty) : ∃ j ∈ U, V I r U = F I r U j := by
  rw [V_eq, dif_pos hU]
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf' hU (fun j =>
      rmin r + mu I j + (1 - pr I j) * V I r (U.erase j) +
        pr I j * V I (rsucc r (sz I j)) (U.erase j))
  exact ⟨j, hj, h⟩

theorem decomp [NeZero m] (I : Instance N m) :
    ∀ (n : ℕ) (W : Finset (Fin N)), W.card = n → ∀ (r : Fin m → ℝ) (a : Fin N), a ∉ W →
      ∃ S Rz Rp : ℝ, rmin r ≤ S ∧ V I r W ≤ Rz ∧
        V I r (insert a W) = (1 - pr I a) * (Rz + S) + pr I a * (Rp + S + sz I a) ∧
        ∀ x, x ∉ W → I.size x = I.size a →
          V I r (insert x W) ≤ (1 - pr I x) * (Rz + S) + pr I x * (Rp + S + sz I a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hW r a ha
  obtain ⟨j, hj, hV⟩ := V_eq_F I r (insert a W) (Finset.insert_nonempty a W)
  rcases Finset.mem_insert.mp hj with rfl | hjW
  ·
    refine ⟨rmin r, V I r W, V I (rsucc r (sz I j)) W, le_refl _, le_refl _, ?_, ?_⟩
    · rw [hV]; simp only [F, Finset.erase_insert ha, mu]; ring
    · intro x hx hsx
      have hsz : sz I x = sz I j := by simp [sz, hsx]
      have := V_le_F I r (insert x W) x (Finset.mem_insert_self x W)
      simp only [F, Finset.erase_insert hx, mu, hsz] at this
      linarith
  ·
    have hja : j ≠ a := by rintro rfl; exact ha hjW
    set W' := W.erase j with hW'
    have hcard : W'.card < n := by
      have := Finset.card_pos.mpr ⟨j, hjW⟩
      rw [hW', Finset.card_erase_of_mem hjW]; omega
    have haW' : a ∉ W' := fun h => ha (Finset.mem_of_mem_erase h)
    set r1 := rsucc r (sz I j) with hr1
    obtain ⟨S0, Rz0, Rp0, hS0, hRz0, hV0, hx0⟩ := ih _ hcard W' rfl r a haW'
    obtain ⟨S1, Rz1, Rp1, hS1, hRz1, hV1, hx1⟩ := ih _ hcard W' rfl r1 a haW'
    have hq0 := pr_nonneg I j
    have hq1 := pr_le_one I j
    have hr1min : rmin r ≤ rmin r1 := rmin_rsucc_ge r _ (sz_pos I j).le
    have herase : ∀ y, y ≠ j → (insert y W).erase j = insert y W' := by
      intro y hy; rw [hW', Finset.erase_insert_of_ne hy]
    refine ⟨(1 - pr I j) * S0 + pr I j * S1,
      rmin r + mu I j + (1 - pr I j) * Rz0 + pr I j * Rz1,
      rmin r + mu I j + (1 - pr I j) * Rp0 + pr I j * Rp1, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · have := V_le_F I r W j hjW
      simp only [F] at this
      rw [← hW', ← hr1] at this
      nlinarith
    · rw [hV]; simp only [F]; rw [herase a hja.symm, ← hr1, hV0, hV1]; ring
    · intro x hx hsx
      have hxj : x ≠ j := by rintro rfl; exact hx hjW
      have hxW' : x ∉ W' := fun h => hx (Finset.mem_of_mem_erase h)
      have h := V_le_F I r (insert x W) j (Finset.mem_insert_of_mem hjW)
      simp only [F] at h
      rw [herase x hxj, ← hr1] at h
      have e0 := hx0 x hxW' hsx
      have e1 := hx1 x hxW' hsx
      have hqx0 := pr_nonneg I x
      have hqx1 := pr_le_one I x
      have : V I r (insert x W) ≤ rmin r + mu I j +
          (1 - pr I j) * ((1 - pr I x) * (Rz0 + S0) + pr I x * (Rp0 + S0 + sz I a)) +
          pr I j * ((1 - pr I x) * (Rz1 + S1) + pr I x * (Rp1 + S1 + sz I a)) := by
        nlinarith
      linarith [show rmin r + mu I j +
          (1 - pr I j) * ((1 - pr I x) * (Rz0 + S0) + pr I x * (Rp0 + S0 + sz I a)) +
          pr I j * ((1 - pr I x) * (Rz1 + S1) + pr I x * (Rp1 + S1 + sz I a)) =
          (1 - pr I x) * (rmin r + mu I j + (1 - pr I j) * Rz0 + pr I j * Rz1 +
            ((1 - pr I j) * S0 + pr I j * S1)) +
          pr I x * (rmin r + mu I j + (1 - pr I j) * Rp0 + pr I j * Rp1 +
            ((1 - pr I j) * S0 + pr I j * S1) + sz I a) by ring]

theorem F_swap [NeZero m] (I : Instance N m) (r : Fin m → ℝ) (U : Finset (Fin N))
    (a x : Fin N) (ha : a ∈ U) (hx : x ∈ U) (hax : a ≠ x) (hs : I.size a = I.size x)
    (hq : I.probability a ≤ I.probability x) : F I r U a ≤ F I r U x := by
  set W := (U.erase a).erase x with hW
  have haW : a ∉ W := by simp [hW]
  have hxW : x ∉ W := by simp [hW]
  have hUx : U.erase x = insert a W := by
    rw [hW, Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.mpr ⟨hax, ha⟩)]
  have hUa : U.erase a = insert x W := by
    rw [hW, Finset.insert_erase (Finset.mem_erase.mpr ⟨hax.symm, hx⟩)]
  have hsz : sz I x = sz I a := by simp [sz, hs]
  set p := sz I a with hp
  set r1 := rsucc r p with hr1
  obtain ⟨s0, R0z, R0p, hs0, hR0, hV0, hx0⟩ := decomp I _ W rfl r a haW
  obtain ⟨s1, R1z, R1p, hs1, hR1, hV1, hx1⟩ := decomp I _ W rfl r1 a haW
  have hA := hx0 x hxW hs.symm
  have hB1 := hx1 x hxW hs.symm
  have hBx := V_le_F I r (insert x W) x (Finset.mem_insert_self x W)
  simp only [F, Finset.erase_insert hxW, mu, hsz, ← hr1] at hBx
  have hr1min : rmin r ≤ rmin r1 := rmin_rsucc_ge r _ (sz_pos I a).le
  have hqa0 := pr_nonneg I a
  have hqa1 := pr_le_one I a
  have hqx0 := pr_nonneg I x
  have hqx1 := pr_le_one I x
  have hqax : pr I a ≤ pr I x := by simp only [pr]; exact_mod_cast hq
  have hqxpos : 0 < pr I x := by simp only [pr]; exact_mod_cast I.probability_pos x
  set qa := pr I a
  set qx := pr I x
  set t0 := rmin r
  simp only [F, mu, hsz, ← hp, ← hr1, hUx, hUa]
  rw [hV0, hV1]
  set V0 := V I r (insert x W)
  set V1 := V I r1 (insert x W)
  have hBx' : V0 ≤ t0 + qx * p + (1 - qx) * R0z + qx * R1z := by nlinarith

  have hmix : qx * ((1 - qa) * V0) ≤ qa * (1 - qx) * ((1 - qx) * (R0z + s0) +
      qx * (R0p + s0 + p)) + (qx - qa) * (t0 + qx * p + (1 - qx) * R0z + qx * R1z) := by
    have e1 : qa * (1 - qx) * V0 ≤ qa * (1 - qx) * ((1 - qx) * (R0z + s0) +
        qx * (R0p + s0 + p)) := mul_le_mul_of_nonneg_left hA (by nlinarith)
    have e2 : (qx - qa) * V0 ≤ (qx - qa) * (t0 + qx * p + (1 - qx) * R0z + qx * R1z) :=
      mul_le_mul_of_nonneg_left hBx' (by linarith)
    nlinarith
  have hV1' : qx * (qa * V1) ≤ qx * (qa * ((1 - qx) * (R1z + s1) + qx * (R1p + s1 + p))) := by
    apply mul_le_mul_of_nonneg_left _ hqx0
    exact mul_le_mul_of_nonneg_left hB1 hqa0
  have key : qx * (t0 + qx * p + (1 - qx) * ((1 - qa) * (R0z + s0) + qa * (R0p + s0 + p)) +
      qx * ((1 - qa) * (R1z + s1) + qa * (R1p + s1 + p))) -
      (qx * (t0 + qa * p + qa * ((1 - qx) * (R1z + s1) + qx * (R1p + s1 + p))) +
        qa * (1 - qx) * ((1 - qx) * (R0z + s0) + qx * (R0p + s0 + p)) +
        (qx - qa) * (t0 + qx * p + (1 - qx) * R0z + qx * R1z)) =
      (1 - qx) * (qx - qa) * (s0 - t0) + qx * (qx - qa) * (s1 - t0) := by ring
  have hpos : 0 ≤ (1 - qx) * (qx - qa) * (s0 - t0) + qx * (qx - qa) * (s1 - t0) := by
    have : 0 ≤ (1 - qx) * (qx - qa) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ qx * (qx - qa) := mul_nonneg hqx0 (by linarith)
    have h3 : 0 ≤ s1 - t0 := by linarith
    nlinarith
  have : qx * (t0 + qa * p + (1 - qa) * V0 + qa * V1) ≤
      qx * (t0 + qx * p + (1 - qx) * ((1 - qa) * (R0z + s0) + qa * (R0p + s0 + p)) +
      qx * ((1 - qa) * (R1z + s1) + qa * (R1p + s1 + p))) := by nlinarith
  exact le_of_mul_le_mul_left this hqxpos

end C

theorem Vord_le_V [NeZero m] (I : Instance N m) (r : Fin m → ℝ) (U : Finset (Fin N)) :
    Vord I r U ≤ V I r U := by
  induction hn : U.card using Nat.strong_induction_on generalizing U r with
  | _ n ih =>
  rcases U.eq_empty_or_nonempty with rfl | hU
  · have h0 : ¬ (cf I ∅).Nonempty := by simp [cf]
    rw [Vord_eq, V_eq, dif_neg h0]; simp
  obtain ⟨x, hx, hVx⟩ := C.V_eq_F I r U hU
  obtain ⟨a, haU, hsa, hqa⟩ := exists_cf I U x hx
  have haU' : a ∈ U := (mem_cf.mp haU).1
  have hcf : (cf I U).Nonempty := ⟨a, haU⟩
  have hcard : (U.erase a).card < n := by
    rw [Finset.card_erase_of_mem haU']; have := Finset.card_pos.mpr hU; omega
  have h1 : Vord I r U ≤ rmin r + mu I a + (1 - pr I a) * Vord I r (U.erase a) +
      pr I a * Vord I (rsucc r (sz I a)) (U.erase a) := by
    rw [Vord_eq, dif_pos hcf]
    exact Finset.inf'_le (fun j => rmin r + mu I j + (1 - pr I j) * Vord I r (U.erase j) +
      pr I j * Vord I (rsucc r (sz I j)) (U.erase j)) haU
  have i1 := ih _ hcard r (U.erase a) rfl
  have i2 := ih _ hcard (rsucc r (sz I a)) (U.erase a) rfl
  have hq0 := C.pr_nonneg I a
  have hq1 := C.pr_le_one I a
  have h2 : Vord I r U ≤ C.F I r U a := by
    simp only [C.F]; nlinarith
  rw [hVx]
  by_cases hax : a = x
  · rw [← hax]; exact h2
  · refine le_trans h2 (C.F_swap I r U a x haU' hx hax hsa ?_)
    rcases hqa with h | h
    · exact h.le
    · exact h.1.le

end QP
end BernoulliQPTAS.Scheduling

end

section

open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

namespace BernoulliQPTAS.Scheduling
namespace QP

variable {N m : ℕ}

namespace C

theorem sum_set_add (l : List ℕ) (c : ℕ) (h : c < l.length) (a : ℕ) :
    (l.set c a).sum + l[c] = l.sum + a := by
  induction l generalizing c with
  | nil => simp at h
  | cons x xs ih =>
    cases c with
    | zero => simp; omega
    | succ c =>
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have := ih c (by simpa using h); omega

theorem mem_jobsOf {classes : List (DPClass N)} {counts : List ℕ}
    (hlen : counts.length = classes.length) (j : Fin N) :
    j ∈ jobsOf classes counts ↔ ∃ (c : ℕ) (h₁ : c < classes.length) (h₂ : c < counts.length),
      j ∈ classes[c].jobs.drop (classes[c].jobs.length - counts[c]) := by
  simp only [jobsOf, List.mem_toFinset, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hj⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_zip] at hi
    refine ⟨i, by omega, by omega, ?_⟩
    simpa [List.getElem_zip] using hj
  · rintro ⟨c, h₁, h₂, hj⟩
    refine ⟨(classes.zip counts)[c]'(by simp; omega), List.getElem_mem _, ?_⟩
    simpa [List.getElem_zip] using hj

theorem class_disj {I : Instance N m} {classes : List (DPClass N)} (hc : ClassesOK I classes)
    {c c' : ℕ} (h₁ : c < classes.length) (h₂ : c' < classes.length) (hne : c ≠ c')
    {j : Fin N} (hj : j ∈ classes[c].jobs) : j ∉ classes[c'].jobs := by
  have hp := (List.nodup_flatMap.mp hc.nodup).2
  rw [List.pairwise_iff_getElem] at hp
  intro hj'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hp c c' h₁ h₂ h hj hj'
  · exact hp c' c h₂ h₁ h hj' hj

theorem class_nodup {I : Instance N m} {classes : List (DPClass N)} (hc : ClassesOK I classes)
    {c : ℕ} (h₁ : c < classes.length) : classes[c].jobs.Nodup :=
  (List.nodup_flatMap.mp hc.nodup).1 _ (List.getElem_mem _)

theorem jobsOf_set {I : Instance N m} {classes : List (DPClass N)} (hc : ClassesOK I classes)
    {counts : List ℕ} (hlen : counts.length = classes.length) {c : ℕ}
    (h₁ : c < classes.length) (h₂ : c < counts.length) {ν' : ℕ} (hν : counts[c] = ν' + 1)
    (hle : ν' + 1 ≤ classes[c].jobs.length) :
    jobsOf classes (counts.set c ν') =
      (jobsOf classes counts).erase
        (classes[c].jobs[classes[c].jobs.length - (ν' + 1)]'(by omega)) := by
  set jobs := classes[c].jobs with hjobs
  set j := jobs[jobs.length - (ν' + 1)]'(by omega) with hj
  have hsplit : jobs.drop (jobs.length - (ν' + 1)) = j :: jobs.drop (jobs.length - ν') := by
    rw [List.drop_eq_getElem_cons (by omega)]
    congr 2; omega
  have hnd : (jobs.drop (jobs.length - (ν' + 1))).Nodup :=
    (class_nodup hc h₁).sublist (List.drop_sublist _ _)
  rw [hsplit, List.nodup_cons] at hnd
  have hlen' : (counts.set c ν').length = classes.length := by simp [hlen]
  ext j'
  rw [mem_jobsOf hlen', Finset.mem_erase, mem_jobsOf hlen]
  constructor
  · rintro ⟨c', h₁', h₂', hm⟩
    by_cases hcc : c = c'
    · subst hcc
      simp only [List.getElem_set_self] at hm
      refine ⟨?_, c, h₁', h₂, ?_⟩
      · rintro rfl; exact hnd.1 hm
      · rw [hν, ← hjobs, hsplit]; exact List.mem_cons_of_mem _ hm
    · rw [List.getElem_set_ne hcc] at hm
      refine ⟨?_, c', h₁', by simpa using h₂', hm⟩
      rintro rfl
      exact class_disj hc h₁ h₁' hcc (List.mem_of_mem_drop (by rw [hsplit]; simp))
        (List.mem_of_mem_drop hm)
  · rintro ⟨hne, c', h₁', h₂', hm⟩
    refine ⟨c', h₁', by simpa using h₂', ?_⟩
    by_cases hcc : c = c'
    · subst hcc
      simp only [List.getElem_set_self]
      rw [hν, ← hjobs, hsplit] at hm
      rcases List.mem_cons.mp hm with h | h
      · exact absurd h hne
      · exact h
    · rw [List.getElem_set_ne hcc]; exact hm

theorem cf_first {I : Instance N m} {classes : List (DPClass N)} (hc : ClassesOK I classes)
    {counts : List ℕ} (hcounts : CountsOK classes counts) {j : Fin N}
    (hj : ClassFirst I (jobsOf classes counts) j) :
    ∃ (c : ℕ) (h₁ : c < classes.length) (h₂ : c < counts.length) (ν' : ℕ)
      (hν : counts[c] = ν' + 1) (hle : ν' + 1 ≤ classes[c].jobs.length),
      classes[c].jobs[classes[c].jobs.length - (ν' + 1)]'(by omega) = j := by
  obtain ⟨hlen, hcle⟩ := hcounts
  obtain ⟨c, h₁, h₂, hm⟩ := (mem_jobsOf hlen j).mp hj.1
  have hcc := hcle c h₂ h₁
  obtain ⟨i, hi, hji⟩ := List.mem_iff_getElem.mp hm
  rw [List.getElem_drop] at hji
  rw [List.length_drop] at hi
  obtain ⟨ν', hν⟩ : ∃ ν', counts[c] = ν' + 1 := ⟨counts[c] - 1, by omega⟩
  have hle : ν' + 1 ≤ classes[c].jobs.length := by omega
  refine ⟨c, h₁, h₂, ν', hν, hle, ?_⟩
  have hidx : classes[c].jobs.length - counts[c] = classes[c].jobs.length - (ν' + 1) := by
    rw [hν]
  by_contra hne
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      exfalso; apply hne; rw [← hji]; congr 1; omega
    · exact h
  have hi0U : classes[c].jobs[classes[c].jobs.length - (ν' + 1)]'(by omega) ∈
      jobsOf classes counts := by
    rw [mem_jobsOf hlen]
    refine ⟨c, h₁, h₂, ?_⟩
    rw [hν]
    exact List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simp⟩
  have hsz : I.size (classes[c].jobs[classes[c].jobs.length - (ν' + 1)]'(by omega)) =
      I.size j := by
    rw [hc.size_eq _ (List.getElem_mem _) _ (List.getElem_mem _),
      hc.size_eq _ (List.getElem_mem _) j (by rw [← hji]; exact List.getElem_mem _)]
  have hsort := List.pairwise_iff_getElem.mp (hc.sorted _ (List.getElem_mem h₁))
    (classes[c].jobs.length - (ν' + 1)) (classes[c].jobs.length - counts[c] + i)
    (by omega) (by omega) (by omega)
  have hcf := hj.2 _ hi0U hsz
  rw [hji] at hsort
  rcases hsort with h | ⟨h1, h2⟩ <;> rcases hcf with h' | ⟨h1', h2'⟩
  · exact absurd (lt_trans h h') (lt_irrefl _)
  · rw [h1'] at h; exact lt_irrefl _ h
  · rw [h1] at h'; exact lt_irrefl _ h'
  · omega

theorem candQ_some (prob : Fin N → ℚ) (K : ℕ) (W : List ℚ → List ℕ → ℚ) (rel : List ℚ)
    (counts : List ℕ) (c : ℕ) (cl : DPClass N) (ν' : ℕ) (j : Fin N)
    (hj : cl.jobs[cl.jobs.length - (ν' + 1)]? = some j) :
    candQ prob K W rel counts c cl (ν' + 1) = some ⟨j, cl.size,
      rel.headD 0 + prob j * cl.size + (1 - prob j) * W rel (counts.set c ν') +
        prob j * W (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val
          (counts.set c ν'),
      .dp rel (counts.set c ν'),
      .dp (insertSorted (reuseRat cl.size K (rel.headD 0)) rel.tail).val (counts.set c ν')⟩ := by
  simp only [candQ, hj]

theorem bestQ_le (prob : Fin N → ℚ) (K : ℕ) (W : List ℚ → List ℕ → ℚ) (rel : List ℚ)
    (counts : List ℕ) :
    ∀ (l : List (DPClass N × ℕ)) (c : ℕ) (best : Option (Candidate N)) (x : ℚ),
      ((∃ b, best = some b ∧ b.value ≤ x) ∨
        ∃ (i : ℕ) (h : i < l.length) (cand : Candidate N),
          candQ prob K W rel counts (c + i) l[i].1 l[i].2 = some cand ∧ cand.value ≤ x) →
      ∃ res, bestQ prob K W rel counts c l best = some res ∧ res.value ≤ x := by
  intro l
  induction l with
  | nil =>
    intro c best x h
    rcases h with ⟨b, hb, hx⟩ | ⟨i, hi, _⟩
    · exact ⟨b, by simp [bestQ, hb], hx⟩
    · simp at hi
  | cons y rest ih =>
    intro c best x h
    obtain ⟨cl, ν⟩ := y
    simp only [bestQ]
    rcases hcq : candQ prob K W rel counts c cl ν with _ | cand
    · simp only
      apply ih (c + 1) best x
      rcases h with h | ⟨i, hi, cand', hcand', hx⟩
      · exact Or.inl h
      · cases i with
        | zero => simp [hcq] at hcand'
        | succ i =>
          right
          refine ⟨i, by simpa using hi, cand', ?_, hx⟩
          simpa [show c + 1 + i = c + (i + 1) by omega] using hcand'
    · simp only
      apply ih (c + 1) _ x
      rcases h with ⟨b, hb, hx⟩ | ⟨i, hi, cand', hcand', hx⟩
      · left
        subst hb
        by_cases hlt : cand.value < b.value
        · exact ⟨cand, by simp [hlt], by linarith⟩
        · exact ⟨b, by simp [hlt], hx⟩
      · cases i with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero, hcq, Option.some.injEq] at hcand'
          subst hcand'
          left
          rcases best with _ | b
          · exact ⟨cand, rfl, hx⟩
          · by_cases hlt : cand.value < b.value
            · exact ⟨cand, by simp [hlt], hx⟩
            · refine ⟨b, by simp [hlt], ?_⟩; push Not at hlt; linarith
        | succ i =>
          right
          refine ⟨i, by simpa using hi, cand', ?_, hx⟩
          simpa [show c + 1 + i = c + (i + 1) by omega] using hcand'

theorem Vord_empty [NeZero m] (I : Instance N m) (r : Fin m → ℝ) : Vord I r ∅ = 0 := by
  have h0 : ¬ (cf I ∅).Nonempty := by simp [cf]
  rw [Vord_eq, dif_neg h0]

theorem pr_nonneg' (I : Instance N m) (j : Fin N) : 0 ≤ pr I j := by
  simp only [pr]; exact_mod_cast (I.probability_pos j).le

theorem pr_le_one' (I : Instance N m) (j : Fin N) : pr I j ≤ 1 := by
  simp only [pr]; exact_mod_cast I.probability_le_one j

theorem castA_update [NeZero m] (A : Fin m → ℚ) (i : Fin m) (x : ℚ) :
    (fun k => ((Function.update A i x k : ℚ) : ℝ)) =
      Function.update (fun k => (A k : ℝ)) i (x : ℝ) := by
  funext k; by_cases h : k = i
  · subst h; simp
  · simp [Function.update_apply, h]

theorem gamma_rsucc [NeZero m] (γ : ℝ) (r : Fin m → ℝ) (p : ℝ) :
    (fun k => γ * rsucc r p k) = Function.update (fun k => γ * r k) (rarg r) (γ * (rmin r + p)) := by
  funext k; by_cases h : k = rarg r
  · subst h; simp [rsucc]
  · simp [rsucc, Function.update_apply, h]

end C

theorem VQ_le [NeZero m] (I : Instance N m) (K : ℕ) (hK : 1 ≤ K) (classes : List (DPClass N))
    (hc : ClassesOK I classes) (counts : List ℕ) (A : Fin m → ℚ) (r : Fin m → ℝ)
    (hcounts : CountsOK classes counts)
    (hA : PermLE (fun i => (A i : ℝ)) (fun i => (1 + 1 / (K : ℝ)) * r i)) :
    (VQ I.probability K classes counts.sum (sortL A) counts : ℝ) ≤
      Pm I (jobsOf classes counts) +
        (1 + 1 / (K : ℝ)) * (Vord I r (jobsOf classes counts) - Pm I (jobsOf classes counts)) := by
  set γ : ℝ := 1 + 1 / (K : ℝ) with hγ
  have hγ1 : 1 ≤ γ := by rw [hγ]; have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
                         linarith
  induction hn : counts.sum using Nat.strong_induction_on generalizing counts A r with
  | _ n ih =>
  obtain ⟨hlen, hcle⟩ := hcounts
  rcases hall : counts.all (· == 0) with _ | _
  ·
    obtain ⟨c0, hc0, hc0ne⟩ : ∃ x ∈ counts, x ≠ 0 := by
      by_contra hcon; push Not at hcon
      have : counts.all (· == 0) = true :=
        List.all_eq_true.mpr (fun x hx => by simp [hcon x hx])
      rw [this] at hall; exact absurd hall (by simp)

    set U := jobsOf classes counts with hU
    have hUne : U.Nonempty := by
      obtain ⟨c, hcl, rfl⟩ := List.mem_iff_getElem.mp hc0
      have hcl' : c < classes.length := by omega
      have hle := hcle c hcl hcl'
      have hpos : 0 < classes[c].jobs.length := by omega
      refine ⟨classes[c].jobs[classes[c].jobs.length - counts[c]]'(by omega), ?_⟩
      rw [hU, C.mem_jobsOf hlen]
      exact ⟨c, hcl', hcl, List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simp⟩⟩
    obtain ⟨x0, hx0⟩ := hUne
    obtain ⟨a0, ha0, -, -⟩ := exists_cf I U x0 hx0
    have hcfne : (cf I U).Nonempty := ⟨a0, ha0⟩

    obtain ⟨j, hjcf, hVj⟩ := Finset.exists_mem_eq_inf' hcfne (fun j =>
      rmin r + mu I j + (1 - pr I j) * Vord I r (U.erase j) +
        pr I j * Vord I (rsucc r (sz I j)) (U.erase j))
    have hVord : Vord I r U = rmin r + mu I j + (1 - pr I j) * Vord I r (U.erase j) +
        pr I j * Vord I (rsucc r (sz I j)) (U.erase j) := by
      rw [Vord_eq, dif_pos hcfne]; exact hVj
    have hjU : j ∈ U := (mem_cf.mp hjcf).1
    obtain ⟨c, h₁, h₂, ν', hν, hle, hjc⟩ := C.cf_first hc ⟨hlen, hcle⟩ (mem_cf.mp hjcf)
    set cl := classes[c] with hcl
    set counts' := counts.set c ν' with hcounts'
    have hsum : counts'.sum + (ν' + 1) = n + ν' := by
      have := C.sum_set_add counts c h₂ ν'; rw [hν, ← hcounts'] at this; omega
    have hn' : counts'.sum < n := by omega
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hsum' : counts'.sum = n' := by omega
    have hcounts'ok : CountsOK classes counts' := by
      refine ⟨by simp [hcounts', hlen], fun i hi1 hi2 => ?_⟩
      simp only [hcounts', List.getElem_set]
      split_ifs with h
      · subst h; omega
      · exact hcle i (by simpa [hcounts'] using hi1) hi2
    have hU' : jobsOf classes counts' = U.erase j := by
      rw [hcounts', C.jobsOf_set hc hlen h₁ h₂ hν hle, ← hjc]

    set i0 := qarg A with hi0
    have hi0min : ∀ k, A i0 ≤ A k := qmin_le A
    have hhead : (sortL A).headD 0 = A i0 := sortL_headD A i0 hi0min
    set R := reuseRat cl.size K (A i0) with hR
    have hpos : (insertSorted (reuseRat cl.size K ((sortL A).headD 0)) (sortL A).tail).val =
        sortL (Function.update A i0 R) := by
      rw [hhead]; exact sortL_update_min A i0 hi0min R
    have hjget : cl.jobs[cl.jobs.length - (ν' + 1)]? = some j := by
      rw [List.getElem?_eq_getElem (by omega)]; simp [hcl, hjc]
    have hcand := C.candQ_some I.probability K (VQ I.probability K classes n') (sortL A) counts c cl
      ν' j hjget
    obtain ⟨res, hres, hresv⟩ := C.bestQ_le I.probability K (VQ I.probability K classes n')
      (sortL A) counts (classes.zip counts) 0 none _
      (Or.inr ⟨c, by simp; omega, _, by simpa [List.getElem_zip, hν] using hcand, le_refl _⟩)
    have hVQ : VQ I.probability K classes (n' + 1) (sortL A) counts = res.value := by
      simp only [VQ, hall, Bool.false_eq_true, if_false, hres]
    have hhead2 : (sortL A).head?.getD 0 = A i0 := by
      rw [← hhead]; cases sortL A <;> rfl
    have hpos' : (insertSorted (reuseRat cl.size K (A i0)) (sortL A).tail).val =
        sortL (Function.update A i0 R) := sortL_update_min A i0 hi0min R
    simp only at hresv
    rw [hhead2, hpos'] at hresv

    have ih1 := ih n' (by omega) counts' A r hcounts'ok hA hsum'
    have hjsize : I.size j = cl.size := hc.size_eq cl (List.getElem_mem _) j
      (by rw [← hjc]; exact List.getElem_mem _)
    have hszpos : (0 : ℝ) < sz I j := by simp only [sz]; exact_mod_cast I.size_pos j

    have hAmin : (A i0 : ℝ) ≤ γ * rmin r := by
      have h1 := hA.rmin_le
      have h2 : (A i0 : ℝ) ≤ rmin (fun i => (A i : ℝ)) := by
        simp only [rmin]; exact_mod_cast hi0min _
      have h3 : rmin (fun i => γ * r i) ≤ γ * rmin r := rmin_le _ (rarg r)
      linarith
    have hRle : (R : ℝ) ≤ γ * (rmin r + sz I j) := by
      rw [hR, reuseRat_cast]
      have hcs : ((cl.size : ℚ) : ℝ) = sz I j := by simp [sz, hjsize]
      rw [hcs]
      have hmono := reuseReal_mono (sz I j) hszpos K hK hAmin
      have hlt := reuseReal_lt (sz I j) hszpos K hK (γ * rmin r)
      rw [← hγ] at hlt
      linarith
    have hA' : PermLE (fun i => ((Function.update A i0 R i : ℚ) : ℝ))
        (fun i => γ * rsucc r (sz I j) i) := by
      rw [C.castA_update, C.gamma_rsucc]
      apply hA.update_min
      · intro k; exact_mod_cast hi0min k
      · intro k
        have := rmin_le r k
        simp only [rmin] at this
        exact mul_le_mul_of_nonneg_left this (by linarith)
      · exact hRle
    have ih2 := ih n' (by omega) counts' (Function.update A i0 R) (rsucc r (sz I j))
      hcounts'ok hA' hsum'
    rw [hU'] at ih1 ih2

    have hP : Pm I U = mu I j + Pm I (U.erase j) := by
      simp only [Pm]; rw [← Finset.add_sum_erase U _ hjU]
    rw [hVQ, hVord, hP]
    have hres' : (res.value : ℝ) ≤ (A i0 : ℝ) + pr I j * sz I j +
        (1 - pr I j) * (VQ I.probability K classes n' (sortL A) counts' : ℝ) +
        pr I j * (VQ I.probability K classes n' (sortL (Function.update A i0 R)) counts' : ℝ) := by
      have : (res.value : ℝ) ≤ ((A i0 + I.probability j * cl.size +
          (1 - I.probability j) * VQ I.probability K classes n' (sortL A) counts' +
          I.probability j * VQ I.probability K classes n' (sortL (Function.update A i0 R))
            counts' : ℚ) : ℝ) := by exact_mod_cast hresv
      rw [← hjsize] at this
      push_cast at this
      simpa [pr, sz] using this
    have hq0 := C.pr_nonneg' I j
    have hq1 := C.pr_le_one' I j
    have e1 := mul_le_mul_of_nonneg_left ih1 (by linarith : (0 : ℝ) ≤ 1 - pr I j)
    have e2 := mul_le_mul_of_nonneg_left ih2 hq0
    simp only [mu]
    nlinarith
  ·
    have hU : jobsOf classes counts = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨c, h₁, h₂, hm⟩ := (C.mem_jobsOf hlen j).mp hj
      have h0 : counts[c] = 0 := by
        have := List.all_eq_true.mp hall _ (List.getElem_mem h₂)
        simpa using this
      rw [h0] at hm; simp at hm
    have hVQ : VQ I.probability K classes n (sortL A) counts = 0 := by
      cases n with
      | zero => rfl
      | succ n => simp [VQ, hall]
    rw [hU, hVQ, C.Vord_empty]
    simp [Pm]

end QP
end BernoulliQPTAS.Scheduling

end


