-- Prove2me | solution 1 for DynBrooks.adaptive_coin_routing
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T12:28:34.482498+00:00
-- url     : https://prove2.me/submissions/86b37d0b-2f70-4068-8077-994be6142882

import Definitions.hex_c1.hex_7a.Def_DynBrooks_AdaptiveCoinRouting

open DynBrooks MeasureTheory ProbabilityTheory

private abbrev Tape (w : ℕ) := ℕ → BitVec w

private theorem fixed_read_law {w : ℕ} (a : ℕ → ℕ) (ha : Function.Injective a) :
    MeasurePreserving (fun v : Tape w => fun i => v (a i)) (coinMeasure w) (coinMeasure w) :=
  ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj ha⟩

private theorem measurable_addr {w : ℕ} (f : CoinRoute w) (n : ℕ) :
    Measurable (fun ω : Tape w => routeAddr f ω n) :=
  (measurable_of_countable (f n)).comp (measurable_pi_lambda _ fun i => measurable_pi_apply i.val)

private theorem measurable_reads {w : ℕ} (f : CoinRoute w) : Measurable (routedRead f) := by
  apply measurable_pi_lambda
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hm : Measurable fun v : Tape w => f n (fun i => routedRead f v i.val) :=
      (measurable_of_countable (f n)).comp (measurable_pi_lambda _ fun i => ih i.val i.isLt)
    have eqn : (fun v => routedRead f v n) =
        (fun v : Tape w => v (f n (fun i => routedRead f v i.val))) := funext (fun v => routedRead.eq_1 f v n)
    rw [eqn]
    have hev : Measurable (fun z : Tape w × ℕ => z.1 z.2) :=
      measurable_from_prod_countable_left (fun i => measurable_pi_apply i)
    exact hev.comp (measurable_id.prodMk hm)

private def pref {w : ℕ} (m : ℕ) (v : Tape w) : Fin m → BitVec w := fun i => v i

private theorem match_prefix {w : ℕ} (f : CoinRoute w) (v u : Tape w) (n : ℕ) :
    pref n (routedRead f v) = pref n u ↔ pref n (fun i => v (routeAddr f u i)) = pref n u := by
  constructor
  · intro h
    funext i
    have hbefore : (fun p : Fin i.val => routedRead f v p.val) = (fun p => u p.val) :=
      funext fun p => congrFun h ⟨p.val, p.isLt.trans i.isLt⟩
    have hnow := congrFun h i
    change routedRead f v i.val = u i.val at hnow
    rw [routedRead.eq_1, hbefore] at hnow
    exact hnow
  · intro h
    have step : ∀ m < n, routedRead f v m = u m := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro hm
        have hbefore : (fun p : Fin m => routedRead f v p.val) = (fun p => u p.val) :=
          funext fun p => ih p.val p.isLt (p.isLt.trans hm)
        rw [routedRead.eq_1, hbefore]
        exact congrFun h ⟨m, hm⟩
    exact funext fun i => step i.val i.isLt

private theorem prefix_law {w : ℕ} (f : CoinRoute w) (fresh : ∀ ω, Function.Injective (routeAddr f ω))
    (n : ℕ) :
    ((coinMeasure w).map (routedRead f)).map (pref n) = (coinMeasure w).map (pref n) := by
  classical
  have hp : Measurable (pref (w := w) n) := by unfold pref; fun_prop
  apply Measure.ext_of_singleton
  intro z
  let u : Tape w := fun i => if h : i < n then z ⟨i,h⟩ else 0
  have hu : pref n u = z := by funext i; simp [pref, u, i.isLt]
  let g : Tape w → Tape w := fun v i => v (routeAddr f u i)
  have heq : routedRead f ⁻¹' (pref n ⁻¹' {z}) = g ⁻¹' (pref n ⁻¹' {z}) := by
    ext v
    simpa only [Set.mem_preimage, Set.mem_singleton_iff, ← hu] using match_prefix f v u n
  rw [Measure.map_apply hp (measurableSet_singleton _), Measure.map_apply hp (measurableSet_singleton _)]
  rw [Measure.map_apply (measurable_reads f) (hp (measurableSet_singleton _)), heq]
  exact (fixed_read_law _ (fresh u)).measure_preimage (hp (measurableSet_singleton _)).nullMeasurableSet

private theorem forward_law {w : ℕ} (f : CoinRoute w) (fresh : ∀ ω, Function.Injective (routeAddr f ω)) :
    MeasurePreserving (routedRead f) (coinMeasure w) (coinMeasure w) := by
  classical
  refine ⟨measurable_reads f, ?_⟩
  apply (Measure.isProjectiveLimit_infinitePi (fun _ : ℕ => (PMF.uniformOfFintype (BitVec w)).toMeasure)).unique _ |>.symm
  intro I
  let n := I.sup id + 1
  let project : (Fin n → BitVec w) → (I → BitVec w) := fun z i =>
    z ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have hm : Measurable project := by unfold project; fun_prop
  have hp : Measurable (pref (w := w) n) := by unfold pref; fun_prop
  have heq := congrArg (Measure.map project) (prefix_law f fresh n)
  rw [Measure.map_map hm hp, Measure.map_map hm hp] at heq
  exact heq.trans (Measure.infinitePi_map_restrict _)

private theorem measurable_unpack {w : ℕ} (f : CoinRoute w)
    (fresh : ∀ ω, Function.Injective (routeAddr f ω)) : Measurable (unpackTape f) := by
  classical
  apply measurable_pi_lambda
  intro a
  apply measurable_to_countable'
  intro z
  let hits := fun n => {ω : Tape w | routeAddr f ω n = a}
  have hh (n : ℕ) : MeasurableSet (hits n) := (measurable_addr f n) (measurableSet_singleton a)
  have hword (n : ℕ) : MeasurableSet {ω : Tape w | ω n = z} :=
    (show Measurable (fun ω : Tape w => ω n) from measurable_pi_apply n) (measurableSet_singleton z)
  have heq : {ω : Tape w | unpackTape f ω a = z} =
      (((⋃ n, hits n)ᶜ) ∩ {ω : Tape w | (0 : BitVec w) = z}) ∪
        ⋃ n, hits n ∩ {ω | ω n = z} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_iUnion, hits]
    by_cases h : ∃ n, routeAddr f ω n = a
    · obtain ⟨m, hm⟩ := h
      have hhit : ∃ n, routeAddr f ω n = a := ⟨m, hm⟩
      have he : Nat.find hhit = m := fresh ω ((Nat.find_spec hhit).trans hm.symm)
      simp only [unpackTape, he, hhit, not_true_eq_false, false_and, false_or]
      exact ⟨fun hz => ⟨m, hm, hz⟩, fun ⟨i, hi, hz⟩ => (fresh ω (hm.trans hi.symm)) ▸ hz⟩
    · simp [unpackTape, h, show ¬ ∃ i, routeAddr f ω i = a ∧ ω i = z from
          fun ⟨i, hi, _⟩ => h ⟨i, hi⟩]
  change MeasurableSet {ω : Tape w | unpackTape f ω a = z}
  rw [heq]
  exact (((MeasurableSet.iUnion hh).compl).inter (MeasurableSet.const _)).union
    (MeasurableSet.iUnion fun n => (hh n).inter (hword n))

private theorem recover_reads {w : ℕ} (f : CoinRoute w)
    (fresh : ∀ ω, Function.Injective (routeAddr f ω)) (ω : Tape w) :
    routedRead f (unpackTape f ω) = ω := by
  classical
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [routedRead.eq_1]
    have hprefix : (fun i : Fin n => routedRead f (unpackTape f ω) i.val) = (fun i => ω i.val) :=
      funext (fun i => ih i.val i.isLt)
    rw [hprefix]
    change unpackTape f ω (routeAddr f ω n) = ω n
    have hex : ∃ i, routeAddr f ω i = routeAddr f ω n := ⟨n, rfl⟩
    rw [unpackTape, dif_pos hex, fresh ω (Nat.find_spec hex)]

theorem solution (w : ℕ) (f : CoinRoute w) (fresh : ∀ ω, Function.Injective (routeAddr f ω)) :
    MeasurePreserving (routedRead f) (coinMeasure w) (coinMeasure w) ∧
    (∀ ω, routedRead f (unpackTape f ω) = ω) ∧
    ((∀ᵐ v ∂(coinMeasure w), Function.Surjective (routeAddr f (routedRead f v))) →
      MeasurePreserving (unpackTape f) (coinMeasure w) (coinMeasure w)) := by
  classical
  have hf := forward_law f fresh
  refine ⟨hf, recover_reads f fresh, fun cover => ⟨measurable_unpack f fresh, ?_⟩⟩
  have inverse : (unpackTape f ∘ routedRead f) =ᵐ[coinMeasure w] id := by
    filter_upwards [cover] with v hv
    funext a
    have h := hv a
    change unpackTape f (routedRead f v) a = v a
    rw [unpackTape, dif_pos h, routedRead.eq_1]
    exact congrArg v (Nat.find_spec h)
  calc
    (coinMeasure w).map (unpackTape f) = ((coinMeasure w).map (routedRead f)).map (unpackTape f) :=
      congrArg (Measure.map (unpackTape f)) hf.map_eq.symm
    _ = _ := by
      rw [Measure.map_map (measurable_unpack f fresh) hf.measurable, Measure.map_congr inverse, Measure.map_id]
