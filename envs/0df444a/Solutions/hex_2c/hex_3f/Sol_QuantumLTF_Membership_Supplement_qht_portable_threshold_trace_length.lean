-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_portable_threshold_trace_length
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T12:56:38.567055+00:00
-- url     : https://prove2.me/submissions/430f86aa-4d74-4118-aaa0-831071ef09a2

import Definitions.hex_25.hex_3d.Def_Section5Verified_HermitePortableTrace

open QAlgorithms QuantumLTF.Example HermiteIntegerEvaluator Section5Verified.HermiteArithmetic

set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

namespace HermiteArithmeticTrace

def Bound {m : ℕ} {α : Type} (e : Emitter m α) (n : ℕ) : Prop :=
  ∀ s, (e s).2.code.length ≤ s.code.length+n

theorem Bound.pure {m : ℕ} {α : Type} (a : α) : Bound (pure a : Emitter m α) 0 :=
  fun _ => le_rfl

theorem Bound.emit {m : ℕ} (op : Operation) : Bound (emit (m := m) op) 1 := by
  intro s
  change (s.code ++ [Instruction.mk op s.next]).length ≤ s.code.length+1
  simp

theorem Bound.bind {m n₁ n₂ : ℕ} {α β : Type} {a : Emitter m α} {b : α → Emitter m β}
    (ha : Bound a n₁) (hb : ∀ i, Bound (b i) n₂) : Bound (a >>= b) (n₁+n₂) := by
  intro s
  have H := ha s
  have J := hb (a s).1 (a s).2
  change (b (a s).1 (a s).2).2.code.length ≤ _
  omega

theorem Bound.weaken {m a b : ℕ} {α : Type} {e : Emitter m α} (h : Bound e a) (hs : a ≤ b) :
    Bound e b :=
  fun s => (h s).trans (Nat.add_le_add_left hs _)

theorem bound_const (m : ℕ) (a : ℤ) : Bound (constant (m := m) a) 1 :=
  Bound.emit (.constant a)
theorem bound_neg (m x : ℕ) : Bound (neg (m := m) x) 1 :=
  Bound.emit (.neg x)
theorem bound_add (m x y : ℕ) : Bound (add (m := m) x y) 1 :=
  Bound.emit (.add x y)
theorem bound_prod (m x y : ℕ) : Bound (prod (m := m) x y) 1 :=
  Bound.emit (.mul x y)
theorem bound_div (m x y : ℕ) : Bound (div (m := m) x y) 1 :=
  Bound.emit (.div x y)
theorem bound_root (r : ℕ) (hr : 3 ≤ r) (x : ℕ) : Bound (root hr x) 1 :=
  Bound.emit (.sqrt x)
theorem bound_select (m x y z : ℕ) : Bound (chooseBySign (m := m) x y z) 1 :=
  Bound.emit (.select x y z)

theorem bound_sub (m x y : ℕ) : Bound (sub (m := m) x y) 2 :=
  Bound.bind (bound_neg m y) (bound_add m x)


theorem bound_min (m x y : ℕ) : Bound (min (m := m) x y) 3 :=
  Bound.bind (bound_sub m x y) (fun u => bound_select m u x y)

theorem bound_max (m x y : ℕ) : Bound (max (m := m) x y) 3 :=
  Bound.bind (bound_sub m x y) (fun u => bound_select m u y x)

theorem bound_clip (m x y z : ℕ) : Bound (clip (m := m) x y z) 6 :=
  Bound.bind (bound_min m y z) (bound_max m x)

theorem bound_product (m scale a b : ℕ) : Bound (product (m := m) scale a b) 2 :=
  Bound.bind (bound_prod m a b) (fun u => bound_div m u scale)

theorem bound_quotient (m scale a b : ℕ) : Bound (quotient (m := m) scale a b) 2 :=
  Bound.bind (bound_prod m a scale) (fun u => bound_div m u b)

theorem bound_multiplyConst (m x : ℕ) (y : ℤ) : Bound (multiplyConst (m := m) x y) 2 :=
  Bound.bind (bound_const m y) (fun u => bound_prod m u x)

theorem bound_hornerFromWires (m scale t : ℕ) (cs : List ℕ) :
    Bound (hornerFromWires (m := m) scale t cs) (3*cs.length+1) := by
  induction cs with
  | nil => exact bound_const m 0
  | cons c cs ih =>
      have h := Bound.bind ih (fun u => Bound.bind (bound_product m scale t u) (bound_add m c))
      have E : 3*(c::cs).length+1 = (3*cs.length+1)+(2+1) := by
        simp only [List.length_cons]
        omega
      rw [E]
      exact h

theorem bound_selectScale (m : ℕ) (C : HermiteIntegerEvaluator.Constants) (q k current : ℕ)
    (xs : List ℕ) : Bound (selectScale (m := m) C q k current xs) (5*xs.length) := by
  induction xs generalizing current with
  | nil => exact Bound.pure current
  | cons w ws ih =>
      have H := Bound.bind (Bound.bind (bound_const m (widthThreshold q w)) (bound_sub m k))
        (fun pred => Bound.bind (Bound.bind (bound_const m (C.packetScale w))
          (bound_select m pred current)) (fun selected => ih selected))
      have E : 5*(w::ws).length = (1+2)+((1+1)+5*ws.length) := by
        simp only [List.length_cons]
        omega
      rw [E]
      exact H


theorem Bound.mapM {m k : ℕ} {α β : Type} (f : α → Emitter m β)
    (xs : List α) (h : ∀ a ∈ xs, Bound (f a) k) : Bound (xs.mapM f) (k*xs.length) := by
  induction xs with
  | nil => exact Bound.pure []
  | cons x xs ih =>
      rw [List.mapM_cons]
      have h' := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      have H := Bound.bind (h x (by simp)) (fun v =>
        Bound.bind h' (fun vs => Bound.pure (v::vs)))
      convert H using 1
      simp only [List.length_cons,Nat.mul_succ]
      omega

theorem bound_hornerConstants (m scale t : ℕ) (cs : List ℤ) :
    Bound (hornerConstants (m := m) scale t cs) (4*cs.length+1) := by
  have lengthMap (s : Build m) : ((cs.mapM (constant (m := m))) s).1.length = cs.length := by
    induction cs generalizing s with
    | nil => rfl
    | cons c cs ih =>
        rw [List.mapM_cons]
        change (((constant (m := m) c s).1) ::
          ((cs.mapM (constant (m := m))) (constant (m := m) c s).2).1).length = _
        rw [List.length_cons,ih,List.length_cons]
  have H := Bound.mapM (constant (m := m)) cs (fun a _ => bound_const m a)

  intro s
  let T := (cs.mapM (constant (m := m))) s
  change (hornerFromWires scale t T.1 T.2).2.code.length ≤ _
  have J := bound_hornerFromWires m scale t T.1 T.2
  have E : T.1.length = cs.length := lengthMap s
  have h₁ := H s
  have h₂ := J
  rw [E] at h₂
  have h₃ : T.2.code.length ≤ s.code.length + 1 * cs.length := h₁
  omega


private theorem bound_profileCoordinates (r : ℕ) (hr : 3 ≤ r) (p : ℕ) (C : HermiteIntegerEvaluator.Constants) (i : Inputs) :
    Bound (profileCoordinates hr p C i) (64) := by
  unfold profileCoordinates
  exact Bound.weaken
    (Bound.bind (bound_const _ _) (fun scale =>
    Bound.bind (bound_const _ _) (fun zero =>
    Bound.bind (bound_const _ _) (fun two =>
    Bound.bind (bound_const _ _) (fun four =>
    Bound.bind (bound_div _ _ _) (fun half =>
    Bound.bind (bound_prod _ _ _) (fun lam =>
    Bound.bind (bound_prod _ _ _) (fun tmp1 =>
    Bound.bind (bound_root _ _ _) (fun d =>
    Bound.bind (bound_const _ _) (fun grid =>
    Bound.bind (bound_prod _ _ _) (fun x =>
    Bound.bind (bound_const _ _) (fun ub =>
    Bound.bind (bound_neg _ _) (fun tmp2 =>
    Bound.bind (bound_prod _ _ _) (fun tmp3 =>
    Bound.bind (bound_quotient _ _ _ _) (fun tmp4 =>
    Bound.bind (bound_clip _ _ _ _) (fun u =>
    Bound.bind (bound_product _ _ _ _) (fun u₂ =>
      Bound.pure _)))))))))))))))))
    (by omega)

private theorem bound_profileWindow (m : ℕ) (scale zero u₂ : ℕ) :
    Bound (profileWindow (m := m) scale zero u₂) (48) := by
  unfold profileWindow
  exact Bound.weaken
    (Bound.bind (bound_multiplyConst _ _ _) (fun tmp5 =>
    Bound.bind (bound_multiplyConst _ _ _) (fun tmp6 =>
    Bound.bind (bound_sub _ _ _) (fun tmp7 =>
    Bound.bind (bound_const _ _) (fun tmp8 =>
    Bound.bind (bound_div _ _ _) (fun arg =>
    Bound.bind (bound_clip _ _ _ _) (fun v =>
    Bound.bind (bound_product _ _ _ _) (fun v₂ =>
    Bound.bind (bound_product _ _ _ _) (fun v₃ =>
    Bound.bind (bound_multiplyConst _ _ _) (fun tmp9 =>
    Bound.bind (bound_multiplyConst _ _ _) (fun tmp10 =>
    Bound.bind (bound_sub _ _ _) (fun tmp11 =>
    Bound.bind (bound_multiplyConst _ _ _) (fun tmp12 =>
    Bound.bind (bound_add _ _ _) (fun tmp13 =>
    Bound.bind (bound_product _ _ _ _) (fun ramp =>
      bound_sub _ _ _)))))))))))))))
    (by omega)

private theorem bound_profileLow (m : ℕ) (scale zero lam u u₂ : ℕ) (C : HermiteIntegerEvaluator.Constants) (i : Inputs) :
    Bound (profileLow (m := m) scale zero lam u u₂ C i) (12+4*C.expCoefficients.length+4*i.lowCoefficients.length) := by
  unfold profileLow
  exact Bound.weaken
    (Bound.bind (bound_select _ _ _ _) (fun lowLam =>
    Bound.bind (bound_product _ _ _ _) (fun tmp14 =>
    Bound.bind (bound_neg _ _) (fun tmp15 =>
    Bound.bind (bound_const _ _) (fun tmp16 =>
    Bound.bind (bound_div _ _ _) (fun lowExponent =>
    Bound.bind (bound_hornerConstants _ _ _ _) (fun lowExp =>
    Bound.bind (bound_hornerFromWires _ _ _ _) (fun tmp17 =>
      bound_product _ _ _ _))))))))
    (by omega)

private theorem bound_profilePhase (r : ℕ) (hr : 3 ≤ r) (scale two u u₂ lam : ℕ) (C : HermiteIntegerEvaluator.Constants) :
    Bound (profilePhase hr scale two u u₂ lam C) (22+4*C.arctanCoefficients.length) := by
  unfold profilePhase
  exact Bound.weaken
    (Bound.bind (bound_sub _ _ _) (fun tmp18 =>
    Bound.bind (bound_prod _ _ _) (fun tmp19 =>
    Bound.bind (bound_root _ _ _) (fun g =>
    Bound.bind (bound_add _ _ _) (fun tmp20 =>
    Bound.bind (bound_quotient _ _ _ _) (fun t =>
    Bound.bind (bound_product _ _ _ _) (fun t₂ =>
    Bound.bind (bound_hornerConstants _ _ _ _) (fun tmp21 =>
    Bound.bind (bound_product _ _ _ _) (fun arctan =>
    Bound.bind (bound_product _ _ _ _) (fun tmp22 =>
    Bound.bind (bound_prod _ _ _) (fun tmp23 =>
    Bound.bind (bound_add _ _ _) (fun tmp24 =>
    Bound.bind (bound_product _ _ _ _) (fun θ =>
      Bound.pure _)))))))))))))
    (by omega)

private theorem bound_profileHigh (r : ℕ) (hr : 3 ≤ r) (scale two four θ d g : ℕ) (C : HermiteIntegerEvaluator.Constants) (i : Inputs) :
    Bound (profileHigh hr scale two four θ d g C i) (40+4*C.cosCoefficients.length+4*C.sinCoefficients.length) := by
  unfold profileHigh
  exact Bound.weaken
    (Bound.bind (bound_const _ _) (fun period =>
    Bound.bind (bound_prod _ _ _) (fun tmp25 =>
    Bound.bind (bound_add _ _ _) (fun tmp26 =>
    Bound.bind (bound_prod _ _ _) (fun tmp27 =>
    Bound.bind (bound_div _ _ _) (fun wraps =>
    Bound.bind (bound_prod _ _ _) (fun tmp28 =>
    Bound.bind (bound_sub _ _ _) (fun reduced =>
    Bound.bind (bound_div _ _ _) (fun tTrig =>
    Bound.bind (bound_product _ _ _ _) (fun tTrig₂ =>
    Bound.bind (bound_hornerConstants _ _ _ _) (fun cos =>
    Bound.bind (bound_hornerConstants _ _ _ _) (fun tmp29 =>
    Bound.bind (bound_product _ _ _ _) (fun sin =>
    Bound.bind (bound_select _ _ _ _) (fun trig =>
    Bound.bind (bound_neg _ _) (fun tmp30 =>
    Bound.bind (bound_select _ _ _ _) (fun signed =>
    Bound.bind (bound_product _ _ _ _) (fun tmp31 =>
    Bound.bind (bound_prod _ _ _) (fun tmp32 =>
    Bound.bind (bound_root _ _ _) (fun denom =>
      bound_quotient _ _ _ _)))))))))))))))))))
    (by omega)

private theorem bound_profileThreshold (m : ℕ) (scale zero two low high window : ℕ) (i : Inputs) :
    Bound (profileThreshold (m := m) scale zero two low high window i) (16) := by
  unfold profileThreshold
  exact Bound.weaken
    (Bound.bind (bound_select _ _ _ _) (fun body =>
    Bound.bind (bound_product _ _ _ _) (fun tmp33 =>
    Bound.bind (bound_product _ _ _ _) (fun value =>
    Bound.bind (bound_const _ _) (fun tmp34 =>
    Bound.bind (bound_sub _ _ _) (fun top =>
    Bound.bind (bound_add _ _ _) (fun tmp35 =>
    Bound.bind (bound_div _ _ _) (fun tmp36 =>
      bound_clip _ _ _ _))))))))
    (by omega)

theorem bound_compileProfile (r p : ℕ) (hr : 3 ≤ r) (C : HermiteIntegerEvaluator.Constants) (i : Inputs) :
    Bound (compileProfile hr p C i)
      (256+4*(C.expCoefficients.length+C.arctanCoefficients.length+
        C.cosCoefficients.length+C.sinCoefficients.length+i.lowCoefficients.length))
      := by
  unfold compileProfile
  apply Bound.weaken
  · apply Bound.bind (bound_profileCoordinates r hr p C i)
    rintro ⟨scale, zero, two, four, lam, d, u, u₂⟩
    exact Bound.bind (bound_profileWindow _ scale zero u₂) (fun window =>
      Bound.bind (bound_profileLow _ scale zero lam u u₂ C i) (fun low =>
      Bound.bind (bound_profilePhase _ hr scale two u u₂ lam C) (fun phase => by
        obtain ⟨g, θ⟩ := phase
        exact Bound.bind (bound_profileHigh _ hr scale two four θ d g C i) (fun high =>
          bound_profileThreshold _ scale zero two low high window i))))
  · omega

theorem bound_selectLow (m : ℕ) (C : HermiteIntegerEvaluator.Constants) (k j current : ℕ)
    (xs : List ℕ) :
    Bound (selectLowCoefficient (m := m) C k j current xs) (5*xs.length) := by
  induction xs generalizing current with
  | nil => exact Bound.pure current
  | cons d ds ih =>
      have H := Bound.bind (Bound.bind (bound_const m d) (bound_sub m k))
        (fun pred => Bound.bind (Bound.bind (bound_const m ((C.lowCoefficients d).getD j 0))
          (bound_select m pred current)) (fun selected => ih selected))
      have E : 5*(d::ds).length = (1+2)+((1+1)+5*ds.length) := by
        simp only [List.length_cons]
        omega
      rw [E]
      exact H

theorem bound_compileTag (m K q k j odd neg : ℕ) (C : HermiteIntegerEvaluator.Constants) :
    Bound (compileTag (m := m) K q k j odd neg C)
      (11+5*(q+1)+5*K*(K+1)) := by
  unfold compileTag
  have H (z : ℕ) : Bound ((List.range (K+1)).mapM
      (fun j => selectLowCoefficient (m := m) C k j z (List.range K))) (5*K*(K+1)) := by
    have H' := Bound.mapM (fun j => selectLowCoefficient (m := m) C k j z (List.range K))
      (List.range (K+1)) (fun a _ => bound_selectLow m C k a z (List.range K))
    simpa only [List.length_range] using H'
  have Hs (z : ℕ) : Bound (selectScale (m := m) C q k z (List.range (q+1)))
      (5*(q+1)) := by
    simpa only [List.length_range] using bound_selectScale m C q k z (List.range (q+1))
  apply Bound.weaken
  · repeat first
    | exact H _
    | exact Hs _
    | apply Bound.pure
    | exact bound_const _ _
    | exact bound_sub _ _ _
    | exact bound_add _ _ _
    | exact bound_multiplyConst _ _ _
    | apply Bound.bind
    | intro
  · omega

theorem tag_coefficient_count (m K q k j odd neg : ℕ) (C : HermiteIntegerEvaluator.Constants)
    (s : Build m) :
    ((compileTag K q k j odd neg C) s).1.lowCoefficients.length = K+1 := by
  have hMap (xs : List ℕ) (f : ℕ → Emitter m ℕ) (s : Build m) :
      ((xs.mapM f) s).1.length = xs.length := by
    induction xs generalizing s with
    | nil => rfl
    | cons a xs ih =>
        rw [List.mapM_cons]
        change (((f a s).1)::((xs.mapM f) (f a s).2).1).length = _
        rw [List.length_cons,List.length_cons,ih]
  have run_bind {α β : Type} (f : Emitter m α) (g : α → Emitter m β) (s : Build m) :
      (f >>= g) s = g (f s).1 (f s).2 := by rfl
  have run_pure {α : Type} (a : α) (s : Build m) : (pure a : Emitter m α) s = (a,s) := rfl
  simp only [compileTag,run_bind,run_pure]
  simpa only [List.length_range] using hMap (List.range (K+1)) _ _


theorem comparator_instruction_budget (r K q p : ℕ) (hr : 3 ≤ r)
    (C : HermiteIntegerEvaluator.Constants) (deg sample odd neg random : ℕ) :
    Bound (compileComparator hr K q p C deg sample odd neg random)
      (272+5*(q+1)+5*K*(K+1)+4*(C.expCoefficients.length+C.arctanCoefficients.length+
        C.cosCoefficients.length+C.sinCoefficients.length+K+1)) := by
  intro s
  let tag := compileTag (m := r*2) K q deg sample odd neg C
  let z := (tag s).1
  let s' := (tag s).2

  have Hlen : z.lowCoefficients.length = K+1 := tag_coefficient_count _ _ _ _ _ _ _ _ _
  let tail : Emitter (r*2) ℕ :=
    compileProfile hr p C z >>= fun t =>
      sub random t >>= fun d =>
        constant 0 >>= fun z =>
          constant 1 >>= fun o =>
            chooseBySign d z o
  have HB : Bound tail (256+4*(C.expCoefficients.length+C.arctanCoefficients.length+
          C.cosCoefficients.length+C.sinCoefficients.length+K+1)+5) := by
    have H := bound_compileProfile r p hr C z
    rw [Hlen] at H
    exact Bound.bind H (fun t => Bound.bind (bound_sub _ random t) (fun d =>
      Bound.bind (bound_const _ 0) (fun z =>
        Bound.bind (bound_const _ 1) (fun o => bound_select _ d z o))))

  have h₁ := bound_compileTag (r*2) K q deg sample odd neg C s
  have h₂ := HB s'
  change (tail s').2.code.length ≤ _
  change s'.code.length ≤ _ at h₁
  omega

theorem trace_instruction_count (r K q p N : ℕ) (γ : ℝ) (hr : 3 ≤ r) :
    (trace r K q p hr (HermiteIntegerEvaluator.constants q p N K γ)).2.code.length ≤
      272+5*(q+1)+5*K*(K+1)+4*(N+N+N+N+K+1) := by
  have H := comparator_instruction_budget r K q p hr
    (HermiteIntegerEvaluator.constants q p N K γ) 0 1 2 3 4 ⟨5,[]⟩
  have J := H
  simpa only [trace,HermiteIntegerEvaluator.constants,List.length_ofFn,List.length_nil,zero_add]
    using J

theorem trace_instruction_linear_bound (r K q p N F : ℕ) (γ : ℝ) (hr : 3 ≤ r)
    (hN : N ≤ F*(q+1)) :
    (trace r K q p hr (HermiteIntegerEvaluator.constants q p N K γ)).2.code.length ≤
      (277+5*K*(K+1)+4*(K+1)+16*F)*(q+1) := by
  apply (trace_instruction_count r K q p N γ hr).trans
  have HN := Nat.mul_le_mul_left 16 hN
  let c := 272+5*K*(K+1)+4*(K+1)
  have hc : c ≤ c*(q+1) := by
    simpa using Nat.mul_le_mul_left c (show 1 ≤ q+1 by omega)
  calc
    _ = c+5*(q+1)+16*N := by dsimp [c]; ring
    _ ≤ c*(q+1)+5*(q+1)+16*(F*(q+1)) := by omega
    _ = _ := by dsimp [c]; ring

end HermiteArithmeticTrace

open HermiteArithmeticTrace

theorem solution :
  ∀ (r K q p n F : ℕ) (γ : ℝ) (hr : 3 ≤ r), n ≤ F*(q+1) →
    (trace r K q p hr (constants q p n K γ)).2.code.length ≤
      (277+5*K*(K+1)+4*(K+1)+16*F)*(q+1) := by
  intro r K q p n F γ hr hn
  exact trace_instruction_linear_bound r K q p n F γ hr hn
