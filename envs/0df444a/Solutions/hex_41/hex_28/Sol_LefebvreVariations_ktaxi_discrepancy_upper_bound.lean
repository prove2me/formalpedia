-- Prove2me | solution 1 for LefebvreVariations.ktaxi_discrepancy_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:43:20.979825+00:00
-- url     : https://prove2.me/submissions/123c5a83-88f6-4b51-9f8b-68977bc02ddc

import Mathlib
import Definitions.hex_33.hex_17.Def_KTaxi_Competitive_Supplement_Memoryless


open scoped ENNReal NNReal

namespace KTaxiDiscUB

open KTaxi.Competitive.Supplement

/-- Every configuration reachable with positive probability after `qs` satisfies `P`. -/
def Into (A : MemorylessPolicy) (P : Multiset ℝ → Prop) : Multiset ℝ → List (ℝ × ℝ) → Prop
  | X, [] => P X
  | X, q :: qs => ∀ a, A.law X q a ≠ 0 → Into A P ((X.erase a).cons q.2) qs

theorem into_append (A : MemorylessPolicy) {P Q : Multiset ℝ → Prop} :
    ∀ (X : Multiset ℝ) (qs rs : List (ℝ × ℝ)),
      Into A P X qs → (∀ Y, P Y → Into A Q Y rs) → Into A Q X (qs ++ rs)
  | X, [], _, h, h' => h' X h
  | _, _ :: qs, rs, h, h' => fun a ha => into_append A _ qs rs (h a ha) h'

theorem into_true (A : MemorylessPolicy) : ∀ (X : Multiset ℝ) (qs : List (ℝ × ℝ)),
    Into A (fun _ => True) X qs
  | _, [] => trivial
  | _, _ :: qs => fun _ _ => into_true A _ qs

theorem cost_append_ge (A : MemorylessPolicy) {P : Multiset ℝ → Prop} (c : ℝ≥0∞)
    (rs : List (ℝ × ℝ)) : ∀ (X : Multiset ℝ) (qs : List (ℝ × ℝ)),
      Into A P X qs → (∀ Y, P Y → c ≤ memorylessCost A Y rs) →
        memorylessCost A X qs + c ≤ memorylessCost A X (qs ++ rs)
  | X, [], h, h' => by simpa [memorylessCost] using h' X h
  | X, q :: qs, h, h' => by
      simp only [List.cons_append, memorylessCost]
      have e : (∑' a, A.law X q a * (edist a q.1 + memorylessCost A ((X.erase a).cons q.2) qs))
          + c = ∑' a, A.law X q a *
            (edist a q.1 + memorylessCost A ((X.erase a).cons q.2) qs + c) := by
        simp_rw [mul_add (A.law X q _) _ c]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [e]
      refine ENNReal.tsum_le_tsum fun a => ?_
      by_cases ha : A.law X q a = 0
      · simp [ha]
      · refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [add_assoc]
        exact add_le_add_right (cost_append_ge A c rs _ qs (h a ha) h') _

theorem cost_le_append (A : MemorylessPolicy) (X : Multiset ℝ) (qs rs : List (ℝ × ℝ)) :
    memorylessCost A X qs ≤ memorylessCost A X (qs ++ rs) := by
  simpa using cost_append_ge A 0 rs X qs (into_true A X qs) (fun _ _ => zero_le)

theorem law_mem (A : MemorylessPolicy) (a b : ℝ) (q : ℝ × ℝ) (c : ℝ)
    (h : A.law (a ::ₘ b ::ₘ 0) q c ≠ 0) : c = a ∨ c = b := by
  simpa using A.supported _ q c (by simp) h

theorem law_lazy (A : MemorylessPolicy) (a b : ℝ) (q : ℝ × ℝ) (hq : q.1 = a) (c : ℝ)
    (h : A.law (a ::ₘ b ::ₘ 0) q c ≠ 0) : c = a := by
  rw [A.lazy _ q (by simp) (by simp [hq])] at h
  simpa [PMF.pure_apply, hq] using h

theorem erase_right (a b : ℝ) : (a ::ₘ b ::ₘ 0).erase b = a ::ₘ 0 := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [Multiset.erase_cons_tail _ hab]; simp

theorem into_lazy (A : MemorylessPolicy) {P : Multiset ℝ → Prop} (a b : ℝ) (q : ℝ × ℝ)
    (qs : List (ℝ × ℝ)) (hq : q.1 = a) (h : Into A P (q.2 ::ₘ b ::ₘ 0) qs) :
    Into A P (a ::ₘ b ::ₘ 0) (q :: qs) := by
  intro c hc
  obtain rfl := law_lazy A a b q hq c hc
  simpa using h

theorem into_any (A : MemorylessPolicy) {P : Multiset ℝ → Prop} (a b : ℝ) (q : ℝ × ℝ)
    (qs : List (ℝ × ℝ)) (h₁ : Into A P (q.2 ::ₘ b ::ₘ 0) qs)
    (h₂ : Into A P (q.2 ::ₘ a ::ₘ 0) qs) :
    Into A P (a ::ₘ b ::ₘ 0) (q :: qs) := by
  intro c hc
  rcases law_mem A a b q c hc with rfl | rfl
  · simpa using h₁
  · rw [erase_right]; exact h₂


theorem into_mono (A : MemorylessPolicy) {P Q : Multiset ℝ → Prop} (X : Multiset ℝ)
    (qs : List (ℝ × ℝ)) (h : Into A P X qs) (hPQ : ∀ Y, P Y → Q Y) : Into A Q X qs := by
  simpa using into_append A X qs [] h (fun Y hY => hPQ Y hY)

/-- Algorithm configuration `{x, t}` with `t = x` or `t ∈ W`. -/
def Good (x : ℝ) (W : List ℝ) (X : Multiset ℝ) : Prop :=
  ∃ t, (t = x ∨ t ∈ W) ∧ X = x ::ₘ t ::ₘ 0

/-- Both taxis on points of `T`. -/
def Inv (T : List ℝ) (X : Multiset ℝ) : Prop :=
  ∃ a b, a ∈ T ∧ b ∈ T ∧ X = a ::ₘ b ::ₘ 0

/-- Reset gadget: free for an offline server with both taxis at `x`. -/
def gad (x s : ℝ) : List (ℝ × ℝ) := [(x, s), (x, x), (s, x)]

theorem into_gad (A : MemorylessPolicy) (x s : ℝ) (W : List ℝ) (X : Multiset ℝ)
    (hX : Good x (s :: W) X) : Into A (Good x W) X (gad x s) := by
  obtain ⟨t, ht, rfl⟩ := hX
  refine into_lazy A x t (x, s) _ rfl ?_
  refine into_any A s t (x, x) _ ?_ ?_
  · by_cases hts : t = s
    · subst hts
      rw [Multiset.cons_swap]
      exact into_lazy A t x (t, x) [] rfl ⟨x, Or.inl rfl, rfl⟩
    · refine into_any A x t (s, x) [] ?_ ?_
      · exact ⟨t, by simpa [hts] using ht, rfl⟩
      · exact ⟨x, Or.inl rfl, rfl⟩
  · rw [Multiset.cons_swap]
    exact into_lazy A s x (s, x) [] rfl ⟨x, Or.inl rfl, rfl⟩

theorem into_gads (A : MemorylessPolicy) (x : ℝ) : ∀ (T : List ℝ) (X : Multiset ℝ),
    Good x T X → Into A (Good x []) X (T.flatMap (gad x))
  | [], _, h => h
  | s :: T, X, h => by
      rw [List.flatMap_cons]
      exact into_append A X _ _ (into_gad A x s T X h) (fun Y hY => into_gads A x T Y hY)

theorem into_inv (A : MemorylessPolicy) (T : List ℝ) : ∀ (qs : List (ℝ × ℝ)) (X : Multiset ℝ),
    (∀ q ∈ qs, q.2 ∈ T) → Inv T X → Into A (Inv T) X qs
  | [], _, _, h => h
  | q :: qs, _, hq, ⟨a, b, ha, hb, h⟩ => by
      subst h
      have hq' : ∀ r ∈ qs, r.2 ∈ T := fun r hr => hq r (List.mem_cons_of_mem _ hr)
      have h2 : q.2 ∈ T := hq q List.mem_cons_self
      exact into_any A a b q qs (into_inv A T qs _ hq' ⟨q.2, b, h2, hb, rfl⟩)
        (into_inv A T qs _ hq' ⟨q.2, a, h2, ha, rfl⟩)

theorem into_last (A : MemorylessPolicy) (x : ℝ) (T : List ℝ) (p : ℝ) (X : Multiset ℝ)
    (h : Inv T X) : Into A (Good x T) X [(p, x)] := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact into_any A a b (p, x) [] ⟨b, Or.inr hb, rfl⟩ ⟨a, Or.inr ha, rfl⟩

/-- Final offline configuration after a schedule. -/
def fin : (Fin 2 → ℝ) → List ((ℝ × ℝ) × Fin 2) → (Fin 2 → ℝ)
  | z, [] => z
  | z, (q, i) :: r => fin (Function.update z i q.2) r

theorem sched_append : ∀ (z : Fin 2 → ℝ) (s t : List ((ℝ × ℝ) × Fin 2)),
    scheduleCost z (s ++ t) = scheduleCost z s + scheduleCost (fin z s) t
  | z, [], t => by simp [scheduleCost, fin]
  | z, (q, i) :: s, t => by
      simp only [List.cons_append, scheduleCost, fin]
      rw [sched_append, add_assoc]

theorem fin_append : ∀ (z : Fin 2 → ℝ) (s t : List ((ℝ × ℝ) × Fin 2)),
    fin z (s ++ t) = fin (fin z s) t
  | _, [], _ => rfl
  | _, (_, _) :: s, t => fin_append _ s t

theorem sched_shift : ∀ (s : List ((ℝ × ℝ) × Fin 2)) (z z' : Fin 2 → ℝ),
    scheduleCost z s ≤ edist (z 0) (z' 0) + edist (z 1) (z' 1) + scheduleCost z' s
  | [], z, z' => by simp [scheduleCost]
  | (q, i) :: s, z, z' => by
      simp only [scheduleCost]
      have ih := sched_shift s (Function.update z i q.2) (Function.update z' i q.2)
      have key : edist (z i) q.1 + (edist (Function.update z i q.2 0) (Function.update z' i q.2 0)
          + edist (Function.update z i q.2 1) (Function.update z' i q.2 1)) ≤
          edist (z 0) (z' 0) + edist (z 1) (z' 1) + edist (z' i) q.1 := by
        fin_cases i
        · have := edist_triangle (z 0) (z' 0) q.1
          simp
          calc edist (z 0) q.1 + edist (z 1) (z' 1)
              ≤ (edist (z 0) (z' 0) + edist (z' 0) q.1) + edist (z 1) (z' 1) :=
                add_le_add_left this _
            _ = _ := by ac_rfl
        · have := edist_triangle (z 1) (z' 1) q.1
          simp
          calc edist (z 1) q.1 + edist (z 0) (z' 0)
              ≤ (edist (z 1) (z' 1) + edist (z' 1) q.1) + edist (z 0) (z' 0) :=
                add_le_add_left this _
            _ = _ := by ac_rfl
      calc edist (z i) q.1 + scheduleCost (Function.update z i q.2) s
          ≤ edist (z i) q.1 + (edist (Function.update z i q.2 0) (Function.update z' i q.2 0)
            + edist (Function.update z i q.2 1) (Function.update z' i q.2 1)
            + scheduleCost (Function.update z' i q.2) s) := add_le_add_right ih _
        _ = (edist (z i) q.1 + (edist (Function.update z i q.2 0) (Function.update z' i q.2 0)
            + edist (Function.update z i q.2 1) (Function.update z' i q.2 1)))
            + scheduleCost (Function.update z' i q.2) s := by ac_rfl
        _ ≤ (edist (z 0) (z' 0) + edist (z 1) (z' 1) + edist (z' i) q.1)
            + scheduleCost (Function.update z' i q.2) s := add_le_add_left key _
        _ = _ := by ac_rfl

theorem opt_le (z : Fin 2 → ℝ) (s : List ((ℝ × ℝ) × Fin 2)) :
    optCost z (s.map Prod.fst) ≤ scheduleCost z s := by
  unfold optCost
  refine iInf_le_of_le (fun i => (s.get (i.cast (by simp))).2) (le_of_eq ?_)
  have h : List.ofFn (fun i : Fin (s.map Prod.fst).length => (s.get (i.cast (by simp))).2) =
      s.map Prod.snd := by
    apply List.ext_get <;> simp
  rw [h, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]

/-- Offline schedule of the gadget `gad x s`. -/
def gsched (x s : ℝ) : List ((ℝ × ℝ) × Fin 2) := [((x, s), 0), ((x, x), 1), ((s, x), 0)]

theorem gsched_spec (x s : ℝ) :
    scheduleCost (fun _ => x) (gsched x s) = 0 ∧ fin (fun _ => x) (gsched x s) = fun _ => x := by
  constructor
  · simp [gsched, scheduleCost]
  · funext i; fin_cases i <;> simp [gsched, fin]

theorem gss_spec (x : ℝ) : ∀ T : List ℝ,
    scheduleCost (fun _ => x) (T.flatMap (gsched x)) = 0 ∧
      fin (fun _ => x) (T.flatMap (gsched x)) = fun _ => x
  | [] => by simp [scheduleCost, fin]
  | s :: T => by
      rw [List.flatMap_cons, sched_append, fin_append, (gsched_spec x s).2]
      exact ⟨by rw [(gsched_spec x s).1, (gss_spec x T).1, add_zero], (gss_spec x T).2⟩


theorem main (A : MemorylessPolicy) (x₀ : Fin 2 → ℝ) (ρ β : ℝ≥0)
    (hcomp : ObliviousCompetitive A x₀ ρ β) (x y : ℝ) :
    discrepancy A x y ≤ (ρ : ℝ≥0∞) * edist x y := by
  unfold discrepancy
  refine iSup_le fun ⟨L, a, ha⟩ => ?_
  set z : Fin 2 → ℝ := fun _ => x with hz
  set sL := L.zip (List.ofFn a) with hsLdef
  have hsL : sL.map Prod.fst = L := List.map_fst_zip (by simp)
  set f := fin z sL with hf
  set T : List ℝ := x :: L.map Prod.snd with hT
  set R : List ((ℝ × ℝ) × Fin 2) :=
    sL ++ ([((f 0, x), 0)] ++ ([((f 1, x), 1)] ++ T.flatMap (gsched x))) with hR
  have hxx : locations z = x ::ₘ x ::ₘ 0 := by simp [locations, z, List.ofFn_succ]; rfl
  rw [hxx]
  -- offline round
  have hE1 : scheduleCost f [((f 0, x), 0)] = 0 := by simp [scheduleCost]
  have hE2 : scheduleCost (fin f [((f 0, x), 0)]) [((f 1, x), 1)] = 0 := by
    simp [scheduleCost, fin]
  have hEf : fin (fin f [((f 0, x), 0)]) [((f 1, x), 1)] = z := by
    funext i; fin_cases i <;> simp [fin, z]
  have hLc : scheduleCost z sL ≤ edist x y := by
    have := sched_shift sL z (fun i => if i = 0 then x else y)
    rw [ha] at this
    simpa [z] using this
  have hRc : scheduleCost z R ≤ edist x y := by
    rw [hR, sched_append, sched_append, sched_append, ← hf, hE1, hE2, hEf, (gss_spec x T).1]
    simpa using hLc
  have hRf : fin z R = z := by
    rw [hR, fin_append, fin_append, fin_append, ← hf, hEf, (gss_spec x T).2]
  -- algorithm round
  have hRmap : R.map Prod.fst = (L ++ [(f 0, x)]) ++ ([(f 1, x)] ++ T.flatMap (gad x)) := by
    simp only [hR, List.map_append, hsL, List.map_flatMap]
    simp [gsched, List.flatMap]; rfl
  have hRa : Into A (· = x ::ₘ x ::ₘ 0) (x ::ₘ x ::ₘ 0) (R.map Prod.fst) := by
    rw [hRmap]
    refine into_append A _ _ _ (into_inv A T _ _ ?_ ⟨x, x, by simp [hT], by simp [hT], rfl⟩) ?_
    · intro q hq
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hq)
      · simp [hT]
    · intro Y hY
      refine into_append A _ _ _ (into_last A x T (f 1) Y hY) ?_
      intro W hW
      refine into_mono A _ _ (into_gads A x T W hW) ?_
      rintro _ ⟨t, ht, rfl⟩
      simp at ht
      rw [ht]
  set c := memorylessCost A (x ::ₘ x ::ₘ 0) L with hc
  have hcR : c ≤ memorylessCost A (x ::ₘ x ::ₘ 0) (R.map Prod.fst) := by
    rw [hRmap, List.append_assoc]
    exact cost_le_append A _ _ _
  have hit : ∀ n : ℕ, (n : ℝ≥0∞) * c ≤
      memorylessCost A (x ::ₘ x ::ₘ 0) ((List.replicate n R).flatten.map Prod.fst) ∧
      scheduleCost z (List.replicate n R).flatten ≤ n * edist x y ∧
      fin z (List.replicate n R).flatten = z := by
    intro n
    induction n with
    | zero => simp [scheduleCost, fin]
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      simp only [List.replicate_succ, List.flatten_cons, List.map_append]
      refine ⟨?_, ?_, ?_⟩
      · calc ((n + 1 : ℕ) : ℝ≥0∞) * c = c + n * c := by push_cast; ring
          _ ≤ memorylessCost A (x ::ₘ x ::ₘ 0) (R.map Prod.fst) +
              memorylessCost A (x ::ₘ x ::ₘ 0) ((List.replicate n R).flatten.map Prod.fst) :=
                add_le_add hcR h1
          _ ≤ _ := cost_append_ge A _ _ _ _ hRa (fun Y hY => hY ▸ le_rfl)
      · rw [sched_append, hRf]
        calc scheduleCost z R + scheduleCost z (List.replicate n R).flatten
            ≤ edist x y + n * edist x y := add_le_add hRc h2
          _ = ((n + 1 : ℕ) : ℝ≥0∞) * edist x y := by push_cast; ring
      · rw [fin_append, hRf, h3]
  -- prefix from x₀
  set P : List ((ℝ × ℝ) × Fin 2) := [((x₀ 0, x), 0), ((x₀ 1, x), 1)] with hP
  have hPc : scheduleCost x₀ P = 0 := by simp [P, scheduleCost]
  have hPf : fin x₀ P = z := by funext i; fin_cases i <;> simp [P, fin, z]
  have hPa : Into A (· = x ::ₘ x ::ₘ 0) (locations x₀) (P.map Prod.fst) := by
    have : locations x₀ = x₀ 0 ::ₘ x₀ 1 ::ₘ 0 := by simp [locations, List.ofFn_succ]; rfl
    rw [this]
    refine into_lazy A (x₀ 0) (x₀ 1) (x₀ 0, x) [(x₀ 1, x)] rfl ?_
    show Into A _ (x ::ₘ x₀ 1 ::ₘ 0) _
    rw [Multiset.cons_swap x (x₀ 1)]
    exact into_lazy (P := fun X => X = x ::ₘ x ::ₘ 0) A (x₀ 1) x (x₀ 1, x) [] rfl rfl
  have hn : ∀ n : ℕ, (n : ℝ≥0∞) * c ≤ ρ * (n * edist x y) + β := by
    intro n
    obtain ⟨h1, h2, -⟩ := hit n
    have hc' := hcomp ((P ++ (List.replicate n R).flatten).map Prod.fst)
    have hopt : optCost x₀ ((P ++ (List.replicate n R).flatten).map Prod.fst) ≤ n * edist x y := by
      calc optCost x₀ ((P ++ (List.replicate n R).flatten).map Prod.fst)
          ≤ scheduleCost x₀ (P ++ (List.replicate n R).flatten) := opt_le _ _
        _ = scheduleCost z (List.replicate n R).flatten := by
          rw [sched_append, hPc, hPf, zero_add]
        _ ≤ _ := h2
    calc (n : ℝ≥0∞) * c
        ≤ memorylessCost A (x ::ₘ x ::ₘ 0) ((List.replicate n R).flatten.map Prod.fst) := h1
      _ ≤ memorylessCost A (locations x₀) ((P ++ (List.replicate n R).flatten).map Prod.fst) := by
          rw [List.map_append]
          exact le_trans le_add_self (cost_append_ge A _ _ _ _ hPa (fun Y hY => hY ▸ le_rfl))
      _ ≤ ρ * optCost x₀ ((P ++ (List.replicate n R).flatten).map Prod.fst) + β := hc'
      _ ≤ ρ * (n * edist x y) + β := by gcongr
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨n, hnε⟩ := exists_nat_gt (β / ε)
  have hβ : (β : ℝ≥0∞) ≤ n * ε := by
    have : β ≤ n * ε := ((div_lt_iff₀ hε).1 hnε).le
    exact_mod_cast this
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by
    rintro h
    have : n = 0 := by exact_mod_cast h
    subst this
    simp at hnε
  rw [← ENNReal.mul_le_mul_iff_right hn0 (ENNReal.natCast_ne_top n)]
  calc (n : ℝ≥0∞) * c ≤ ρ * (n * edist x y) + β := hn n
    _ ≤ ρ * (n * edist x y) + n * ε := by gcongr
    _ = n * (ρ * edist x y + ε) := by ring

end KTaxiDiscUB

open KTaxi.Competitive.Supplement in
theorem solution (A : MemorylessPolicy) (x₀ : Fin 2 → ℝ) (ρ β : ℝ≥0)
    (hρ : 1 ≤ ρ) (hcomp : ObliviousCompetitive A x₀ ρ β) (x y : ℝ) :
    discrepancy A x y ≤ (ρ : ℝ≥0∞) * edist x y :=
  KTaxiDiscUB.main A x₀ ρ β hcomp x y
