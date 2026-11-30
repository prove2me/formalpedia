-- Prove2me | solution 1 for SensitivityVariableWord.certificate_iff_word
-- status  : ACCEPTED   (prove)
-- author  : @dmilosch
-- created : 2026-10-28T23:55:45.245514+00:00
-- url     : https://prove2.me/submissions/a89e7a25-adaa-4079-adb1-a66f865a658d

import Definitions.hex_1a.hex_0f.Def_SensitivityVariableWord

set_option autoImplicit false
namespace SensitivityVariableWord
open SensitivityProfileCycle SensitivityProfileSearch

theorem envelope_witness {n : ℕ} (A : Matrix n) (i j : Fin n) (hij : i ≤ j) :
    ∃ a b, i ≤ a ∧ a ≤ b ∧ b ≤ j ∧ A a b = envelope A i j := by
  obtain ⟨ab, hab, heq⟩ :=
    Finset.exists_mem_eq_inf' (intervals_nonempty hij) (fun ab => A ab.1 ab.2)
  have hm : i ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ j := by
    simpa only [intervals, Finset.mem_filter, Finset.mem_univ, true_and] using hab
  exact ⟨ab.1, ab.2, hm.1, hm.2.1, hm.2.2, by simp [envelope, hij, heq]⟩

theorem envelope_le {n : ℕ} (A : Matrix n) {i j a b : Fin n}
    (hia : i ≤ a) (hab : a ≤ b) (hbj : b ≤ j) : envelope A i j ≤ A a b := by
  rw [envelope, dif_pos (hia.trans (hab.trans hbj))]
  exact Finset.inf'_le (fun ab : Fin n × Fin n => A ab.1 ab.2)
    (b := (a,b)) (by simp [intervals, hia, hab, hbj])

theorem envelope_nested {n : ℕ} (A : Matrix n) {i j a b : Fin n}
    (hia : i ≤ a) (hab : a ≤ b) (hbj : b ≤ j) :
    envelope A i j ≤ envelope A a b := by
  obtain ⟨c, d, hac, hcd, hdb, heq⟩ := envelope_witness A a b hab
  rw [← heq]
  exact envelope_le A (hia.trans hac) hcd (hdb.trans hbj)

theorem normalize_positive {n : ℕ} {P : Profile n} (hP : PositiveUpper P) :
    PositiveUpper (normalize P) := by
  intro i j hij
  obtain ⟨a,b,_,hab,_,hz⟩ := envelope_witness P.zero i j hij
  obtain ⟨c,d,_,hcd,_,hy⟩ := envelope_witness P.one i j hij
  exact ⟨by simpa only [SensitivityProfileSearch.normalize, ← hz] using (hP a b hab).1,
    by simpa only [SensitivityProfileSearch.normalize, ← hy] using (hP c d hcd).2⟩

theorem orbit_nested {n p : ℕ} (G : GraphData) (recipes : Fin (p+1) → Recipe n)
    (P : Profile n) (d : ℕ) {i j a b : Fin n}
    (hia : i ≤ a) (hab : a ≤ b) (hbj : b ≤ j) :
    (orbit G recipes P d).zero i j ≤ (orbit G recipes P d).zero a b ∧
    (orbit G recipes P d).one i j ≤ (orbit G recipes P d).one a b := by
  cases d with
  | zero => exact ⟨envelope_nested _ hia hab hbj, envelope_nested _ hia hab hbj⟩
  | succ d => exact ⟨envelope_nested _ hia hab hbj, envelope_nested _ hia hab hbj⟩

theorem orbit_compatible {n p : ℕ} (G : GraphData) (recipes : Fin (p+1) → Recipe n)
    (P : Profile n) (d : ℕ) (C : Recipe n) (hC : C.Valid) :
    Compatible C (orbit G recipes P d).zero (orbit G recipes P d).one := by
  intro i j hij hi
  have hg := hC.2.2 i j hij hi
  have ht := hC.1 hij
  constructor
  · exact (orbit_nested G recipes P d (hg.1.trans hg.2.2) ht le_rfl).1
  · exact (orbit_nested G recipes P d le_rfl hg.1 (hg.2.2.trans ht)).2

theorem periodicRecipe_at {n p : ℕ} (recipes : Fin (p+1) → Recipe n)
    (d : Fin (p+1)) : periodicRecipe recipes d.val = recipes d := by
  unfold periodicRecipe
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt d.isLt)

theorem orbit_step_zero {n p : ℕ} (G : GraphData) (recipes : Fin (p+1) → Recipe n)
    (P : Profile n) (d : Fin (p+1)) (i j : Fin n) (hij : i ≤ j) :
    ∃ a b, i ≤ a ∧ a ≤ b ∧ b ≤ j ∧
      rawZeroSourceCombined G.vertices G.ordinaryCutoff (extendCutoffs G.cutoffs) G.sourceCutoff
        (recipes d) (orbit G recipes P d.val).zero (orbit G recipes P d.val).one a b ≤
          (orbit G recipes P (d.val+1)).zero i j := by
  rw [orbit, periodicRecipe_at]
  obtain ⟨a,b,hia,hab,hbj,heq⟩ := envelope_witness
    (rawZeroSourceCombined G.vertices G.ordinaryCutoff (extendCutoffs G.cutoffs) G.sourceCutoff
      (recipes d) (orbit G recipes P d.val).zero (orbit G recipes P d.val).one) i j hij
  exact ⟨a,b,hia,hab,hbj,le_of_eq heq⟩

theorem orbit_step_one {n p : ℕ} (G : GraphData) (recipes : Fin (p+1) → Recipe n)
    (P : Profile n) (d : Fin (p+1)) (i j : Fin n) (hij : i ≤ j) :
    ∃ a b, i ≤ a ∧ a ≤ b ∧ b ≤ j ∧
      rawOne G.degree (recipes d) (orbit G recipes P d.val).zero
        (orbit G recipes P d.val).one a b ≤ (orbit G recipes P (d.val+1)).one i j := by
  rw [orbit, periodicRecipe_at]
  obtain ⟨a,b,hia,hab,hbj,heq⟩ := envelope_witness
    (rawOne G.degree (recipes d) (orbit G recipes P d.val).zero
      (orbit G recipes P d.val).one) i j hij
  exact ⟨a,b,hia,hab,hbj,le_of_eq heq⟩

end SensitivityVariableWord

namespace SensitivityVariableWord
open SensitivityProfileCycle SensitivityProfileSearch

theorem certificate_of_return (G : GraphData) (n p radius : ℕ)
    (recipes : Fin (p+1) → Recipe (n+1)) (initial : Profile (n+1))
    (hr : 1 < radius) (hgap : radius^43 < (G.vertices^(p+1))^20)
    (hpositive : PositiveUpper initial)
    (hrecipes : ∀ d, (recipes d).Valid ∧
      ∀ i, 3 ≤ i.val → 0 < (recipes d).tol i → (recipes d).tol i < G.toleranceCount)
    (hreturn : ReturnsWithin G recipes initial radius) :
    ∃ c : Certificate, 1 < c.radius ∧
      c.radius^43 < (c.vertices^c.period)^20 := by
  classical
  let c : Certificate := {
    states := n+1
    output := 0
    vertices := G.vertices
    vertices_gt_one := G.vertices_gt_one
    degree := G.degree
    period := p+1
    period_pos := Nat.zero_lt_succ p
    radius := radius
    ordinaryCutoff := G.ordinaryCutoff
    ordinary_ge_four := G.ordinary_ge_four
    sourceCutoff := G.sourceCutoff
    source_ge_four := G.source_ge_four
    toleranceCount := G.toleranceCount
    cutoffs := G.cutoffs
    cutoff_zero := G.cutoff_zero
    adj := G.adj
    loopless := G.loopless
    complement := G.complement
    outdegree := G.outdegree
    label := G.label
    coherent := G.coherent
    defect := G.defect
    source := G.source
    recipe := recipes
    valid := fun d => (hrecipes d).1
    tolerance_bound := fun d => (hrecipes d).2
    zeroProfile := fun d => (orbit G recipes initial d.val).zero
    oneProfile := fun d => (orbit G recipes initial d.val).one
    initial_positive := normalize_positive hpositive
    compatible := fun d => orbit_compatible G recipes initial d.val (recipes d) (hrecipes d).1
    zero_step := fun d i j hij => orbit_step_zero G recipes initial d i j hij
    one_step := fun d i j hij => orbit_step_one G recipes initial d i j hij
    zero_cycle := fun i j hij => (hreturn i j hij).1
    one_cycle := fun i j hij => (hreturn i j hij).2
  }
  exact ⟨c, hr, hgap⟩

end SensitivityVariableWord


namespace SensitivityVariableWord
open SensitivityProfileCycle SensitivityProfileSearch

theorem normalize_unit (n : ℕ) : normalize (unitProfile n) = unitProfile n := by
  have hval (i j : Fin n) :
      envelope (unitProfile n).zero i j = (unitProfile n).zero i j := by
    by_cases hij : i ≤ j
    · simp only [envelope, dif_pos hij]
      have hc : ∀ ab ∈ intervals i j, (unitProfile n).zero ab.1 ab.2 = 1 := by
        intro ab hab
        have hab' : ab.1 ≤ ab.2 := (Finset.mem_filter.mp hab).2.2.1
        simp [unitProfile, SensitivityProfileWord.unitProfile, hab']
      rw [Finset.inf'_eq_of_forall (intervals_nonempty hij)
        (fun ab => (unitProfile n).zero ab.1 ab.2) hc]
      simp [unitProfile, SensitivityProfileWord.unitProfile, hij]
    · simp [envelope, unitProfile, SensitivityProfileWord.unitProfile, hij]
  exact congrArg₂ Profile.mk
    (funext fun i => funext fun j => hval i j)
    (funext fun i => funext fun j => hval i j)

theorem unit_positive (n : ℕ) : PositiveUpper (unitProfile n) := by
  intro i j hij
  simp [unitProfile, SensitivityProfileWord.unitProfile, hij]

theorem two_le_height {n : ℕ} (P : Profile n) : 2 ≤ height P := le_max_left _ _

theorem zero_le_height {n : ℕ} (P : Profile n) (i j : Fin n) : P.zero i j ≤ height P := by
  apply le_trans (le_max_left (P.zero i j) (P.one i j))
  apply le_trans _ (le_max_right _ _)
  exact Finset.le_sup (f := fun ij : Fin n × Fin n =>
    max (P.zero ij.1 ij.2) (P.one ij.1 ij.2)) (Finset.mem_univ (i,j))

theorem one_le_height {n : ℕ} (P : Profile n) (i j : Fin n) : P.one i j ≤ height P := by
  apply le_trans (le_max_right (P.zero i j) (P.one i j))
  apply le_trans _ (le_max_right _ _)
  exact Finset.le_sup (f := fun ij : Fin n × Fin n =>
    max (P.zero ij.1 ij.2) (P.one ij.1 ij.2)) (Finset.mem_univ (i,j))

theorem orbit_eq_fold_take {n p : ℕ} (G : GraphData) (recipes : Fin (p+1) → Recipe n)
    (P : Profile n) (d : ℕ) (hd : d ≤ p+1) :
    orbit G recipes P d = ((List.ofFn recipes).take d).foldl
      (fun Q C => step G C Q) (normalize P) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hlt : d < p+1 := by omega
    have hlist : d < (List.ofFn recipes).length := by simpa using hlt
    rw [orbit, ih (by omega), List.take_succ_eq_append_getElem hlist,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    congr 1
    simp only [periodicRecipe, Nat.mod_eq_of_lt hlt, List.getElem_ofFn]

theorem run_ofFn {n p : ℕ} (G : GraphData) (recipes : Fin (p+1) → Recipe n) (P : Profile n) :
    run G (List.ofFn recipes) P = orbit G recipes P (p+1) := by
  rw [orbit_eq_fold_take G recipes P (p+1) le_rfl]
  have ht : (List.ofFn recipes).take (p+1) = List.ofFn recipes := by
    simpa only [List.length_ofFn] using (List.take_length (l := List.ofFn recipes))
  rw [ht]
  rfl

theorem orbit_exists_of_word (G : GraphData) (n : ℕ) (word : List (Recipe (n+1)))
    (hw : Crosses215 G word) :
    ∃ (n p radius : ℕ)
      (recipes : Fin (p+1) → Recipe (n+1)) (initial : Profile (n+1)),
      1 < radius ∧ radius^43 < (G.vertices^(p+1))^20 ∧
      PositiveUpper initial ∧
      (∀ d, (recipes d).Valid ∧
        ∀ i, 3 ≤ i.val → 0 < (recipes d).tol i → (recipes d).tol i < G.toleranceCount) ∧
      ReturnsWithin G recipes initial radius := by
  obtain ⟨hnil, hvalid, hgap⟩ := hw
  have hlen : 0 < word.length := List.length_pos_iff.mpr hnil
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen)
  let recipes : Fin (p+1) → Recipe (n+1) :=
    fun i => word[i.val]'(by omega)
  have hword : List.ofFn recipes = word := by
    apply List.ext_getElem
    · simp [hp]
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rfl
  let radius := height (run G word (unitProfile (n+1)))
  refine ⟨n,p,radius,recipes,unitProfile (n+1), ?_, ?_, unit_positive _, ?_, ?_⟩
  · exact lt_of_lt_of_le (by decide : 1 < 2) (two_le_height _)
  · simpa [radius, hp, pow_mul, Nat.mul_comm] using hgap
  · intro d
    exact hvalid _ (List.getElem_mem (by omega))
  · intro i j hij
    rw [← run_ofFn G recipes, hword, normalize_unit]
    change (run G word (unitProfile (n+1))).zero i j ≤
        (if i ≤ j then 1 else 0) * radius ∧
      (run G word (unitProfile (n+1))).one i j ≤
        (if i ≤ j then 1 else 0) * radius
    simp only [if_pos hij, one_mul]
    exact ⟨zero_le_height _ i j, one_le_height _ i j⟩


theorem word_sound (G : GraphData) (n : ℕ) (word : List (Recipe (n+1)))
    (hword : Crosses215 G word) :
    ∃ c : Certificate, 1 < c.radius ∧ c.radius^43 < (c.vertices^c.period)^20 := by
  obtain ⟨n,p,radius,recipes,initial,hr,hgap,hpositive,hrecipes,hreturn⟩ :=
    orbit_exists_of_word G n word hword
  exact certificate_of_return G n p radius recipes initial
    hr hgap hpositive hrecipes hreturn

end SensitivityVariableWord



/-! Homogeneity follows the corresponding proofs in accepted Prove2Me
submission a9d25c46-43bd-4fb1-826b-0ed075b8cf0a, by yousofy with Codex,
retaining the upstream attribution. Monotonicity is proved below directly.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.all false
namespace VariableProfileLemmas
open SensitivityProfileCycle SensitivityProfileSearch
variable {n : ℕ}

theorem targetCost_mul (q v a b u : ℕ) :
    targetCost q v (a*u) (b*u) = targetCost q v a b*u := by
  simp only [targetCost, Nat.add_mul, Nat.mul_assoc]

theorem coupledCost_mul (q v a b c e u : ℕ) :
    coupledCost q v (a*u) (b*u) (c*u) (e*u) = coupledCost q v a b c e*u := by
  unfold coupledCost
  rw [Finset.sup_mul₀]
  congr 1
  funext n
  rw [Finset.sup_mul₀]
  congr 1
  funext m
  split_ifs <;> simp only [Nat.zero_mul, Nat.add_mul, Nat.mul_assoc]

theorem ordinaryCost_mul (q v a b c e w : ℕ) :
    ordinaryCost q v (a*w) (b*w) (c*w) (e*w) =
      ordinaryCost q v a b c e*w := by
  unfold ordinaryCost
  rw [Finset.sup_mul₀]
  congr 1
  funext n
  rw [Finset.sup_mul₀]
  congr 1
  funext m
  rw [Finset.sup_mul₀]
  congr 1
  funext u
  split_ifs <;> simp only [Nat.zero_mul, Nat.add_mul, Nat.mul_assoc]

theorem sourceCost_mul (v w a b c e s : ℕ) :
    sourceCost v w (a*s) (b*s) (c*s) (e*s) = sourceCost v w a b c e*s := by
  unfold sourceCost
  rw [Finset.sup_mul₀]
  congr 1
  funext n
  rw [Finset.sup_mul₀]
  congr 1
  funext m
  rw [Finset.sup_mul₀]
  congr 1
  funext u
  split_ifs <;> simp only [Nat.zero_mul, Nat.add_mul, Nat.mul_assoc]

theorem strictSourceCost_mul (t w a b c e s : ℕ) :
    strictSourceCost t w (a*s) (b*s) (c*s) (e*s) =
      strictSourceCost t w a b c e*s := by
  simp only [strictSourceCost, Nat.add_mul, Nat.mul_assoc, max_mul]

theorem dedupCost_mul (internal : ℕ → ℕ) (q v a b c e w : ℕ) :
    dedupCost internal q v (a*w) (b*w) (c*w) (e*w) =
      dedupCost internal q v a b c e*w := by
  unfold dedupCost
  rw [Finset.sup_mul₀]
  congr 1
  funext n
  rw [Finset.sup_mul₀]
  congr 1
  funext m
  rw [Finset.sup_mul₀]
  congr 1
  funext u
  split_ifs <;> simp only [Nat.zero_mul, Nat.add_mul, Nat.mul_assoc]

theorem rawOne_mul (h : ℕ) (C : Recipe n) (Z Y : Fin n → Fin n → ℕ) (u : ℕ) (i j : Fin n) :
    rawOne h C (fun i j => Z i j*u) (fun i j => Y i j*u) i j = rawOne h C Z Y i j*u := by
  simp only [rawOne]
  split_ifs <;> simp only [Nat.add_mul, Nat.mul_assoc, Nat.zero_mul]

theorem rawZeroCoupled_mul (k t : ℕ) (v : ℕ → ℕ) (C : Recipe n)
    (Z Y : Fin n → Fin n → ℕ) (u : ℕ) (i j : Fin n) :
    rawZeroCoupled k t v C (fun i j => Z i j*u) (fun i j => Y i j*u) i j = rawZeroCoupled k t v C Z Y i j*u := by
  simp only [rawZeroCoupled]
  split_ifs <;> first | rfl | simp only [Nat.add_mul, Nat.mul_assoc, max_mul, Nat.zero_mul, ← min_mul, targetCost_mul, coupledCost_mul]

theorem rawZeroOrdinary_mul (k t : ℕ) (v : ℕ → ℕ) (C : Recipe n)
    (Z Y : Fin n → Fin n → ℕ) (w : ℕ) (i j : Fin n) :
    rawZeroOrdinary k t v C (fun i j => Z i j*w) (fun i j => Y i j*w) i j =
      rawZeroOrdinary k t v C Z Y i j*w := by
  unfold rawZeroOrdinary
  split_ifs <;> simp only [rawZeroCoupled_mul,
    ordinaryCost_mul, min_mul]

theorem rawZeroSource_mul (k t : ℕ) (v : ℕ → ℕ) (w : ℕ) (C : Recipe n)
    (Z Y : Fin n → Fin n → ℕ) (s : ℕ) (i j : Fin n) :
    rawZeroSource k t v w C (fun i j => Z i j*s) (fun i j => Y i j*s) i j =
      rawZeroSource k t v w C Z Y i j*s := by
  unfold rawZeroSource
  split_ifs <;> simp only [rawZeroOrdinary_mul,
    sourceCost_mul, min_mul]

theorem rawZeroSourceFull_mul (k t : ℕ) (v : ℕ → ℕ) (w : ℕ) (C : Recipe n)
    (Z Y : Fin n → Fin n → ℕ) (s : ℕ) (i j : Fin n) :
    rawZeroSourceFull k t v w C (fun i j => Z i j*s) (fun i j => Y i j*s) i j =
      rawZeroSourceFull k t v w C Z Y i j*s := by
  unfold rawZeroSourceFull
  split_ifs <;> simp only [rawZeroSource_mul, strictSourceCost_mul,
    Nat.add_mul, Nat.mul_assoc, max_mul, min_mul]

theorem rawZeroDedupBoth_mul (k t : ℕ) (v : ℕ → ℕ) (C : Recipe n)
    (Z Y : Fin n → Fin n → ℕ) (w : ℕ) (i j : Fin n) :
    rawZeroDedupBoth k t v C (fun i j => Z i j*w) (fun i j => Y i j*w) i j =
      rawZeroDedupBoth k t v C Z Y i j*w := by
  unfold rawZeroDedupBoth
  split_ifs <;> simp only [rawZeroCoupled_mul,
    ordinaryDedupInternalCost, dedupCost_mul, min_mul]

theorem rawZeroSourceCombined_mul (k t : ℕ) (v : ℕ → ℕ) (w : ℕ) (C : Recipe n)
    (Z Y : Fin n → Fin n → ℕ) (s : ℕ) (i j : Fin n) :
    rawZeroSourceCombined k t v w C (fun i j => Z i j*s) (fun i j => Y i j*s) i j =
      rawZeroSourceCombined k t v w C Z Y i j*s := by
  simp only [rawZeroSourceCombined, rawZeroSourceFull_mul, rawZeroDedupBoth_mul, min_mul]

@[gcongr] theorem targetCost_mono (q v a b a' b' : ℕ)
    (ha : a ≤ a') (hb : b ≤ b') :
    targetCost q v a b ≤ targetCost q v a' b' := by
  unfold targetCost
  gcongr

@[gcongr] theorem coupledCost_mono (q v a b c e a' b' c' e' : ℕ)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (he : e ≤ e') :
    coupledCost q v a b c e ≤ coupledCost q v a' b' c' e' := by
  unfold coupledCost
  apply Finset.sup_mono_fun
  intro x hx
  apply Finset.sup_mono_fun
  intro y hy
  split_ifs <;> gcongr

@[gcongr] theorem ordinaryCost_mono (q v a b c e a' b' c' e' : ℕ)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (he : e ≤ e') :
    ordinaryCost q v a b c e ≤ ordinaryCost q v a' b' c' e' := by
  unfold ordinaryCost
  apply Finset.sup_mono_fun
  intro x hx
  apply Finset.sup_mono_fun
  intro y hy
  apply Finset.sup_mono_fun
  intro z hz
  split_ifs <;> gcongr

@[gcongr] theorem sourceCost_mono (v w a b c e a' b' c' e' : ℕ)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (he : e ≤ e') :
    sourceCost v w a b c e ≤ sourceCost v w a' b' c' e' := by
  unfold sourceCost
  apply Finset.sup_mono_fun
  intro x hx
  apply Finset.sup_mono_fun
  intro y hy
  apply Finset.sup_mono_fun
  intro z hz
  split_ifs <;> gcongr

@[gcongr] theorem strictSourceCost_mono (t w a b c e a' b' c' e' : ℕ)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (he : e ≤ e') :
    strictSourceCost t w a b c e ≤ strictSourceCost t w a' b' c' e' := by
  unfold strictSourceCost
  gcongr

@[gcongr] theorem dedupCost_mono (internal : ℕ → ℕ) (q v a b c e a' b' c' e' : ℕ)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (he : e ≤ e') :
    dedupCost internal q v a b c e ≤ dedupCost internal q v a' b' c' e' := by
  unfold dedupCost
  apply Finset.sup_mono_fun
  intro x hx
  apply Finset.sup_mono_fun
  intro y hy
  apply Finset.sup_mono_fun
  intro z hz
  split_ifs <;> gcongr

@[gcongr] theorem ordinaryDedupInternalCost_mono (r q v a b c e a' b' c' e' : ℕ)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (he : e ≤ e') :
    ordinaryDedupInternalCost r q v a b c e ≤ ordinaryDedupInternalCost r q v a' b' c' e' := by
  unfold ordinaryDedupInternalCost
  gcongr

@[gcongr] theorem rawOne_mono (h : ℕ) (C : Recipe n)
    (Z Y Z' Y' : Fin n → Fin n → ℕ)
    (hZ : ∀ i j, Z i j ≤ Z' i j) (hY : ∀ i j, Y i j ≤ Y' i j)
    (i j : Fin n) :
    rawOne h C Z Y i j ≤ rawOne h C Z' Y' i j := by
  unfold rawOne
  try dsimp only
  try split_ifs
  all_goals gcongr <;> first | exact hZ _ _ | exact hY _ _ | exact hZ | exact hY

@[gcongr] theorem rawZeroCoupled_mono (k t : ℕ) (v : ℕ → ℕ) (C : Recipe n)
    (Z Y Z' Y' : Fin n → Fin n → ℕ)
    (hZ : ∀ i j, Z i j ≤ Z' i j) (hY : ∀ i j, Y i j ≤ Y' i j)
    (i j : Fin n) :
    rawZeroCoupled k t v C Z Y i j ≤ rawZeroCoupled k t v C Z' Y' i j := by
  unfold rawZeroCoupled
  try dsimp only
  try split_ifs
  all_goals gcongr <;> first | exact hZ _ _ | exact hY _ _ | exact hZ | exact hY

@[gcongr] theorem rawZeroOrdinary_mono (k t : ℕ) (v : ℕ → ℕ) (C : Recipe n)
    (Z Y Z' Y' : Fin n → Fin n → ℕ)
    (hZ : ∀ i j, Z i j ≤ Z' i j) (hY : ∀ i j, Y i j ≤ Y' i j)
    (i j : Fin n) :
    rawZeroOrdinary k t v C Z Y i j ≤ rawZeroOrdinary k t v C Z' Y' i j := by
  unfold rawZeroOrdinary
  try dsimp only
  try split_ifs
  all_goals gcongr <;> first | exact hZ _ _ | exact hY _ _ | exact hZ | exact hY

@[gcongr] theorem rawZeroSource_mono (k t : ℕ) (v : ℕ → ℕ) (w : ℕ) (C : Recipe n)
    (Z Y Z' Y' : Fin n → Fin n → ℕ)
    (hZ : ∀ i j, Z i j ≤ Z' i j) (hY : ∀ i j, Y i j ≤ Y' i j)
    (i j : Fin n) :
    rawZeroSource k t v w C Z Y i j ≤ rawZeroSource k t v w C Z' Y' i j := by
  unfold rawZeroSource
  try dsimp only
  try split_ifs
  all_goals gcongr <;> first | exact hZ _ _ | exact hY _ _ | exact hZ | exact hY

@[gcongr] theorem rawZeroSourceFull_mono (k t : ℕ) (v : ℕ → ℕ) (w : ℕ) (C : Recipe n)
    (Z Y Z' Y' : Fin n → Fin n → ℕ)
    (hZ : ∀ i j, Z i j ≤ Z' i j) (hY : ∀ i j, Y i j ≤ Y' i j)
    (i j : Fin n) :
    rawZeroSourceFull k t v w C Z Y i j ≤ rawZeroSourceFull k t v w C Z' Y' i j := by
  unfold rawZeroSourceFull
  try dsimp only
  try split_ifs
  all_goals gcongr <;> first | exact hZ _ _ | exact hY _ _ | exact hZ | exact hY

@[gcongr] theorem rawZeroDedupBoth_mono (k t : ℕ) (v : ℕ → ℕ) (C : Recipe n)
    (Z Y Z' Y' : Fin n → Fin n → ℕ)
    (hZ : ∀ i j, Z i j ≤ Z' i j) (hY : ∀ i j, Y i j ≤ Y' i j)
    (i j : Fin n) :
    rawZeroDedupBoth k t v C Z Y i j ≤ rawZeroDedupBoth k t v C Z' Y' i j := by
  unfold rawZeroDedupBoth
  try dsimp only
  try split_ifs
  all_goals gcongr <;> first | exact hZ _ _ | exact hY _ _ | exact hZ | exact hY

@[gcongr] theorem rawZeroSourceCombined_mono (k t : ℕ) (v : ℕ → ℕ) (w : ℕ) (C : Recipe n)
    (Z Y Z' Y' : Fin n → Fin n → ℕ)
    (hZ : ∀ i j, Z i j ≤ Z' i j) (hY : ∀ i j, Y i j ≤ Y' i j)
    (i j : Fin n) :
    rawZeroSourceCombined k t v w C Z Y i j ≤ rawZeroSourceCombined k t v w C Z' Y' i j := by
  unfold rawZeroSourceCombined
  try dsimp only
  try split_ifs
  all_goals gcongr <;> first | exact hZ _ _ | exact hY _ _ | exact hZ | exact hY

end VariableProfileLemmas

namespace SensitivityVariableWord
open VariableProfileLemmas
open SensitivityProfileCycle SensitivityProfileSearch
variable {n : ℕ}
variable (G : GraphData)

def ProfileLE (P Q : Profile n) : Prop :=
  ∀ i j, P.zero i j ≤ Q.zero i j ∧ P.one i j ≤ Q.one i j

def scale (P : Profile n) (u : ℕ) : Profile n :=
  ⟨fun i j => P.zero i j*u, fun i j => P.one i j*u⟩

theorem envelope_mono_complete (A B : Matrix n) (h : ∀ i j, A i j ≤ B i j)
    (i j : Fin n) : envelope A i j ≤ envelope B i j := by
  unfold envelope
  split_ifs with hij
  · exact Finset.inf'_mono_fun (fun ab _ => h ab.1 ab.2)
  · exact le_rfl

theorem envelope_mul_complete (A : Matrix n) (u : ℕ) (i j : Fin n) :
    envelope (fun a b => A a b*u) i j = envelope A i j*u := by
  unfold envelope
  split_ifs with hij
  · let S := intervals i j
    let hs := intervals_nonempty hij
    obtain ⟨ab, hab, heq⟩ := Finset.exists_mem_eq_inf' hs (fun ab => A ab.1 ab.2)
    apply le_antisymm
    · calc
        S.inf' hs (fun ab => A ab.1 ab.2*u) ≤ A ab.1 ab.2*u :=
          Finset.inf'_le _ hab
        _ = S.inf' hs (fun ab => A ab.1 ab.2)*u := by rw [heq]
    · apply Finset.le_inf'
      intro cd hcd
      exact Nat.mul_le_mul_right u (Finset.inf'_le _ hcd)
  · exact (Nat.zero_mul u).symm

theorem envelope_le_complete (A : Matrix n) (i j : Fin n) :
    envelope A i j ≤ A i j := by
  unfold envelope
  split_ifs with hij
  · exact Finset.inf'_le (b := (i,j)) _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hij, le_rfl⟩)
  · exact Nat.zero_le _

theorem envelope_interval_complete (A : Matrix n) (i j a b : Fin n)
    (hia : i ≤ a) (hab : a ≤ b) (hbj : b ≤ j) :
    envelope A i j ≤ envelope A a b := by
  have hij : i ≤ j := hia.trans (hab.trans hbj)
  simp only [envelope, dif_pos hij, dif_pos hab]
  apply Finset.le_inf'
  intro cd hcd
  have hcd' := (Finset.mem_filter.mp hcd).2
  apply Finset.inf'_le
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hia.trans hcd'.1, hcd'.2.1, hcd'.2.2.trans hbj⟩

theorem envelope_idempotent_complete (A : Matrix n) : envelope (envelope A) = envelope A := by
  funext i j
  apply le_antisymm (envelope_le_complete (envelope A) i j)
  unfold envelope at ⊢
  split_ifs with hij
  · apply Finset.le_inf'
    intro ab hab
    have hab' := (Finset.mem_filter.mp hab).2
    simpa only [envelope, dif_pos hij] using
      envelope_interval_complete A i j ab.1 ab.2 hab'.1 hab'.2.1 hab'.2.2
  · exact le_rfl

theorem normalize_idempotent (P : Profile n) : normalize (normalize P) = normalize P := by
  simp only [SensitivityProfileSearch.normalize, envelope_idempotent_complete]

theorem normalize_step (C : Recipe n) (P : Profile n) :
    normalize (step G C P) = step G C P := by
  simp only [SensitivityProfileSearch.normalize, step, envelope_idempotent_complete]

theorem normalize_mono (P Q : Profile n) (h : ProfileLE P Q) :
    ProfileLE (normalize P) (normalize Q) := by
  intro i j
  exact ⟨envelope_mono_complete P.zero Q.zero (fun a b => (h a b).1) i j,
    envelope_mono_complete P.one Q.one (fun a b => (h a b).2) i j⟩

theorem normalize_mul (P : Profile n) (u : ℕ) :
    normalize (scale P u) = scale (normalize P) u := by
  simp only [SensitivityProfileSearch.normalize, scale]
  congr 1 <;> funext i j <;> exact envelope_mul_complete _ u i j

theorem step_mono (C : Recipe n) (P Q : Profile n) (h : ProfileLE P Q) :
    ProfileLE (step G C P) (step G C Q) := by
  intro i j
  constructor
  · apply envelope_mono_complete
    intro a b
    exact rawZeroSourceCombined_mono _ _ _ _ C _ _ _ _
      (fun x y => (h x y).1) (fun x y => (h x y).2) a b
  · apply envelope_mono_complete
    intro a b
    exact rawOne_mono _ C _ _ _ _
      (fun x y => (h x y).1) (fun x y => (h x y).2) a b

theorem step_mul (C : Recipe n) (P : Profile n) (u : ℕ) :
    step G C (scale P u) = scale (step G C P) u := by
  simp only [step, scale]
  congr 1
  · have hraw := funext (fun i => funext (fun j =>
      rawZeroSourceCombined_mul G.vertices G.ordinaryCutoff (extendCutoffs G.cutoffs) G.sourceCutoff C P.zero P.one u i j))
    rw [hraw]
    funext i j
    exact envelope_mul_complete _ u i j
  · have hraw := funext (fun i => funext (fun j => rawOne_mul G.degree C P.zero P.one u i j))
    rw [hraw]
    funext i j
    exact envelope_mul_complete _ u i j


end SensitivityVariableWord



set_option autoImplicit false
namespace SensitivityVariableWord

/-- A strict integral power gap absorbs every fixed multiplicative overhead. -/
theorem exists_absorbing_power (C R G : ℕ) (hR : 0 < R)
    (hgap : R^43 < G^20) :
    ∃ m : ℕ, 0 < m ∧ (C * R^m)^43 < (G^m)^20 := by
  have ha : (0 : ℚ) < (R : ℚ)^43 := pow_pos (by exact_mod_cast hR) _
  have hg : (1 : ℚ) < (G : ℚ)^20 / (R : ℚ)^43 := by
    apply (one_lt_div ha).2
    exact_mod_cast hgap
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((C : ℚ)^43) hg
  have hm' : (C : ℚ)^43 < ((G : ℚ)^20 / (R : ℚ)^43)^(m+1) :=
    hm.trans (pow_lt_pow_right₀ hg (Nat.lt_succ_self m))
  have hh : (C : ℚ)^43 * ((R : ℚ)^43)^(m+1) <
      ((G : ℚ)^20)^(m+1) := by
    apply (lt_div_iff₀ (pow_pos ha _)).mp
    simpa only [div_pow] using hm'
  refine ⟨m+1, Nat.zero_lt_succ m, ?_⟩
  have hh' : ((C * R^(m+1)) : ℚ)^43 < ((G : ℚ)^(m+1))^20 := by
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm] using hh
  exact_mod_cast hh'

end SensitivityVariableWord

namespace SensitivityVariableWord
open SensitivityProfileCycle SensitivityProfileSearch
variable {n : ℕ}
variable (G : GraphData)

theorem profileLE_trans {P Q S : Profile n} (hPQ : ProfileLE P Q)
    (hQS : ProfileLE Q S) : ProfileLE P S := by
  intro i j
  exact ⟨(hPQ i j).1.trans (hQS i j).1, (hPQ i j).2.trans (hQS i j).2⟩

theorem scale_mono {P Q : Profile n} (hPQ : ProfileLE P Q) (u : ℕ) :
    ProfileLE (scale P u) (scale Q u) := by
  intro i j
  exact ⟨Nat.mul_le_mul_right u (hPQ i j).1, Nat.mul_le_mul_right u (hPQ i j).2⟩

theorem normalize_le (P : Profile n) : ProfileLE (normalize P) P := by
  intro i j
  exact ⟨envelope_le_complete P.zero i j, envelope_le_complete P.one i j⟩

theorem fold_mono (word : List (Recipe n)) (P Q : Profile n) (h : ProfileLE P Q) :
    ProfileLE (word.foldl (fun A C => step G C A) P)
      (word.foldl (fun A C => step G C A) Q) := by
  induction word generalizing P Q with
  | nil => exact h
  | cons C word ih => exact ih _ _ (step_mono G C P Q h)

theorem fold_mul (word : List (Recipe n)) (P : Profile n) (u : ℕ) :
    word.foldl (fun A C => step G C A) (scale P u) =
      scale (word.foldl (fun A C => step G C A) P) u := by
  induction word generalizing P with
  | nil => rfl
  | cons C word ih => simp only [List.foldl_cons, step_mul G, ih]

theorem normalize_fold (word : List (Recipe n)) (P : Profile n)
    (hP : normalize P = P) :
    normalize (word.foldl (fun A C => step G C A) P) =
      word.foldl (fun A C => step G C A) P := by
  induction word generalizing P with
  | nil => exact hP
  | cons C word ih => exact ih (step G C P) (normalize_step G C P)

theorem run_mono (word : List (Recipe n)) (P Q : Profile n) (h : ProfileLE P Q) :
    ProfileLE (run G word P) (run G word Q) :=
  fold_mono G word _ _ (normalize_mono P Q h)

theorem run_mul (word : List (Recipe n)) (P : Profile n) (u : ℕ) :
    run G word (scale P u) = scale (run G word P) u := by
  unfold run
  rw [normalize_mul, fold_mul G]

theorem normalize_run (word : List (Recipe n)) (P : Profile n) :
    normalize (run G word P) = run G word P :=
  normalize_fold G word _ (normalize_idempotent P)

theorem run_append (word₁ word₂ : List (Recipe n)) (P : Profile n) :
    run G (word₁ ++ word₂) P = run G word₂ (run G word₁ P) := by
  change (word₁ ++ word₂).foldl (fun A C => step G C A) (normalize P) =
    word₂.foldl (fun A C => step G C A) (normalize (run G word₁ P))
  rw [normalize_run, List.foldl_append]
  rfl

theorem unitProfile_le (P : Profile n) (hP : PositiveUpper P) :
    ProfileLE (unitProfile n) P := by
  intro i j
  by_cases hij : i ≤ j
  · simpa only [unitProfile, SensitivityProfileWord.unitProfile, if_pos hij] using hP i j hij
  · simp only [unitProfile, SensitivityProfileWord.unitProfile, if_neg hij, Nat.zero_le, and_self]

theorem le_height (P : Profile n) (i j : Fin n) :
    P.zero i j ≤ height P ∧ P.one i j ≤ height P := by
  have h : max (P.zero i j) (P.one i j) ≤
      Finset.univ.sup (fun ij : Fin n × Fin n => max (P.zero ij.1 ij.2) (P.one ij.1 ij.2)) :=
    Finset.le_sup (f := fun ij : Fin n × Fin n =>
      max (P.zero ij.1 ij.2) (P.one ij.1 ij.2)) (Finset.mem_univ (i,j))
  exact ⟨(le_max_left _ _).trans (h.trans (le_max_right _ _)),
    (le_max_right _ _).trans (h.trans (le_max_right _ _))⟩

theorem height_le {P : Profile n} {B : ℕ} (hB : 2 ≤ B)
    (h : ∀ i j, P.zero i j ≤ B ∧ P.one i j ≤ B) : height P ≤ B := by
  apply max_le hB
  apply Finset.sup_le
  intro ij _
  exact max_le (h ij.1 ij.2).1 (h ij.1 ij.2).2

def repeatWord (word : List (Recipe n)) : ℕ → List (Recipe n)
  | 0 => []
  | m+1 => repeatWord word m ++ word

theorem repeatWord_length (word : List (Recipe n)) (m : ℕ) :
    (repeatWord word m).length = m * word.length := by
  induction m with
  | zero => simp only [repeatWord, List.length_nil, Nat.zero_mul]
  | succ m ih => simp only [repeatWord, List.length_append, ih, Nat.succ_mul]

theorem repeatWord_admissible {word : List (Recipe n)} (hword : Admissible G word)
    (m : ℕ) : Admissible G (repeatWord word m) := by
  induction m with
  | zero => intro C hC; cases hC
  | succ m ih =>
      intro C hC
      rcases List.mem_append.mp hC with hm | hw
      · exact ih C hm
      · exact hword C hw

theorem repeatWord_nonempty {word : List (Recipe n)} (hword : word ≠ [])
    {m : ℕ} (hm : 0 < m) : repeatWord word m ≠ [] := by
  apply List.length_pos_iff.mp
  rw [repeatWord_length]
  exact Nat.mul_pos hm (List.length_pos_iff.mpr hword)

theorem run_repeat_bound (word : List (Recipe n)) (P : Profile n) (R : ℕ)
    (hreturn : ProfileLE (run G word P) (scale P R)) (m : ℕ) :
    ProfileLE (run G (repeatWord word m) P) (scale P (R^m)) := by
  induction m with
  | zero => simpa only [repeatWord, run, List.foldl_nil, pow_zero, scale, Nat.mul_one] using normalize_le P
  | succ m ih =>
      rw [repeatWord, run_append G]
      have h := run_mono G word _ _ ih
      rw [run_mul G] at h
      have hh := profileLE_trans h (scale_mono hreturn (R^m))
      simpa only [scale, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh

theorem height_run_repeat_unit_le (word : List (Recipe n)) (P : Profile n) (R : ℕ)
    (hR : 0 < R) (hP : PositiveUpper P)
    (hreturn : ProfileLE (run G word P) (scale P R)) (m : ℕ) :
    height (run G (repeatWord word m) (unitProfile n)) ≤ height P * R^m := by
  have hu := run_mono G (repeatWord word m) _ _ (unitProfile_le P hP)
  have hb := profileLE_trans hu (run_repeat_bound G word P R hreturn m)
  apply height_le
  · exact (le_max_left _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos hR m))
  · intro i j
    exact ⟨(hb i j).1.trans (Nat.mul_le_mul_right _ (le_height P i j).1),
      (hb i j).2.trans (Nat.mul_le_mul_right _ (le_height P i j).2)⟩

/-- Every strict return certificate admits a finite recipe word starting from
the canonical unit profile. This removes all freely chosen profile matrices. -/
theorem word_crossing_of_return (word : List (Recipe n)) (P : Profile n) (R : ℕ)
    (hword : word ≠ []) (hadm : Admissible G word) (hR : 1 < R)
    (hgap : R^43 < G.vertices^(20*word.length)) (hP : PositiveUpper P)
    (hreturn : ProfileLE (run G word P) (scale P R)) :
    ∃ w : List (Recipe n), Crosses215 G w := by
  have hgap' : R^43 < (G.vertices^word.length)^20 := by
    simpa only [← pow_mul, Nat.mul_comm] using hgap
  obtain ⟨m, hm, hpow⟩ := exists_absorbing_power (height P) R
    (G.vertices^word.length) (by omega) hgap'
  refine ⟨repeatWord word m, repeatWord_nonempty hword hm,
    repeatWord_admissible G hadm m, ?_⟩
  have hh := height_run_repeat_unit_le G word P R (by omega) hP hreturn m
  have hhpow : height (run G (repeatWord word m) (unitProfile n))^43 ≤
      (height P * R^m)^43 := by gcongr
  have hfinal := hhpow.trans_lt hpow
  simpa only [repeatWord_length, ← pow_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hfinal

end SensitivityVariableWord

namespace SensitivityVariableWord
open SensitivityProfileCycle SensitivityProfileSearch

def certificateProfile (c : Certificate) (d : Fin (c.period + 1)) : Profile c.states :=
  ⟨c.zeroProfile d, c.oneProfile d⟩

theorem certificate_step_le (c : Certificate) (d : Fin c.period)
    (P : Profile c.states) (hP : ProfileLE P (certificateProfile c d.castSucc)) :
    ProfileLE (step (GraphData.ofCertificate c) (c.recipe d) P)
      (certificateProfile c d.succ) := by
  intro i j
  by_cases hij : i ≤ j
  · constructor
    · obtain ⟨a, b, hia, hab, hbj, hraw⟩ := c.zero_step d i j hij
      have henv : envelope
          (rawZeroSourceCombined c.vertices c.ordinaryCutoff
            (extendCutoffs c.cutoffs) c.sourceCutoff (c.recipe d) P.zero P.one) i j ≤
          rawZeroSourceCombined c.vertices c.ordinaryCutoff
            (extendCutoffs c.cutoffs) c.sourceCutoff (c.recipe d) P.zero P.one a b := by
        simp only [envelope, dif_pos hij]
        exact Finset.inf'_le (b := (a, b)) _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hia, hab, hbj⟩)
      exact henv.trans ((VariableProfileLemmas.rawZeroSourceCombined_mono _ _ _ _
        (c.recipe d) _ _ _ _ (fun x y => (hP x y).1)
          (fun x y => (hP x y).2) a b).trans hraw)
    · obtain ⟨a, b, hia, hab, hbj, hraw⟩ := c.one_step d i j hij
      have henv : envelope (rawOne c.degree (c.recipe d) P.zero P.one) i j ≤
          rawOne c.degree (c.recipe d) P.zero P.one a b := by
        simp only [envelope, dif_pos hij]
        exact Finset.inf'_le (b := (a, b)) _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hia, hab, hbj⟩)
      exact henv.trans ((VariableProfileLemmas.rawOne_mono _ (c.recipe d)
        _ _ _ _ (fun x y => (hP x y).1) (fun x y => (hP x y).2) a b).trans hraw)
  · simp only [step, envelope, dif_neg hij, certificateProfile, Nat.zero_le, and_self]

theorem certificate_fold_le (c : Certificate) (d : ℕ) (hd : d ≤ c.period) :
    ProfileLE (((List.ofFn c.recipe).take d).foldl
      (fun Q C => step (GraphData.ofCertificate c) C Q)
        (normalize (certificateProfile c 0)))
      (certificateProfile c ⟨d, Nat.lt_succ_of_le hd⟩) := by
  induction d with
  | zero => exact normalize_le (certificateProfile c 0)
  | succ d ih =>
      have hlt : d < c.period := by omega
      have hlist : d < (List.ofFn c.recipe).length := by simpa using hlt
      rw [List.take_succ_eq_append_getElem hlist, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      simpa only [List.getElem_ofFn, Fin.succ_mk] using
        certificate_step_le c ⟨d, hlt⟩ _ (ih (by omega))

theorem run_lower_zero (G : GraphData) {n : ℕ} (word : List (Recipe n))
    (P : Profile n) (i j : Fin n) (hij : ¬ i ≤ j) :
    (run G word P).zero i j = 0 ∧ (run G word P).one i j = 0 := by
  have hz := congrArg (fun Q : Profile n => Q.zero i j) (normalize_run G word P)
  have hy := congrArg (fun Q : Profile n => Q.one i j) (normalize_run G word P)
  simp only [SensitivityProfileSearch.normalize, envelope, dif_neg hij] at hz hy
  exact ⟨hz.symm, hy.symm⟩

theorem certificate_run_returns (c : Certificate) :
    ProfileLE (run (GraphData.ofCertificate c) (List.ofFn c.recipe)
      (certificateProfile c 0)) (scale (certificateProfile c 0) c.radius) := by
  have hb := certificate_fold_le c c.period le_rfl
  have ht : (List.ofFn c.recipe).take c.period = List.ofFn c.recipe := by
    simpa only [List.length_ofFn] using List.take_length (l := List.ofFn c.recipe)
  rw [ht] at hb
  intro i j
  by_cases hij : i ≤ j
  · exact ⟨(hb i j).1.trans (c.zero_cycle i j hij),
      (hb i j).2.trans (c.one_cycle i j hij)⟩
  · obtain ⟨hz, hy⟩ := run_lower_zero (GraphData.ofCertificate c)
      (List.ofFn c.recipe) (certificateProfile c 0) i j hij
    exact ⟨by rw [hz]; exact Nat.zero_le _, by rw [hy]; exact Nat.zero_le _⟩

theorem word_complete (c : Certificate) (hR : 1 < c.radius)
    (hgap : c.radius ^ 43 < (c.vertices ^ c.period) ^ 20) :
    ∃ word : List (Recipe c.states), Crosses215 (GraphData.ofCertificate c) word := by
  have hword : List.ofFn c.recipe ≠ [] := by
    apply List.length_pos_iff.mp
    simpa only [List.length_ofFn] using c.period_pos
  have hadm : Admissible (GraphData.ofCertificate c) (List.ofFn c.recipe) := by
    intro C hC
    obtain ⟨d, rfl⟩ := List.mem_ofFn.mp hC
    exact ⟨c.valid d, c.tolerance_bound d⟩
  apply word_crossing_of_return (GraphData.ofCertificate c) (List.ofFn c.recipe)
    (certificateProfile c 0) c.radius hword hadm hR
  · simpa only [List.length_ofFn, GraphData.ofCertificate, ← pow_mul, Nat.mul_comm]
      using hgap
  · exact c.initial_positive
  · exact certificate_run_returns c

theorem exists_word_complete
    (hc : ∃ c : Certificate, 1 < c.radius ∧ c.radius ^ 43 < (c.vertices ^ c.period) ^ 20) :
    ∃ (G : GraphData) (n : ℕ) (word : List (Recipe (n+1))), Crosses215 G word := by
  obtain ⟨c, hR, hgap⟩ := hc
  obtain ⟨word, hw⟩ := word_complete c hR hgap
  refine ⟨GraphData.ofCertificate c, c.states - 1, ?_⟩
  have hs : c.states - 1 + 1 = c.states := Nat.sub_add_cancel (by
    have := c.output.isLt
    omega)
  rw [hs]
  exact ⟨word, hw⟩

end SensitivityVariableWord

theorem solution :
    (∃ c : SensitivityProfileCycle.Certificate,
      1 < c.radius ∧ c.radius ^ 43 < (c.vertices ^ c.period) ^ 20) ↔
    ∃ (G : SensitivityVariableWord.GraphData) (n : ℕ)
      (word : List (SensitivityProfileCycle.Recipe (n + 1))),
      SensitivityVariableWord.Crosses215 G word := by
  constructor
  · exact SensitivityVariableWord.exists_word_complete
  · rintro ⟨G, n, word, hw⟩
    exact SensitivityVariableWord.word_sound G n word hw

#print axioms solution
