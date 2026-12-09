-- Prove2me | solution 1 for PPSLattice.pps_hybrid8_hybrid9_negligible
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:29:00.25241+00:00
-- url     : https://prove2.me/submissions/e1cdbf31-ec4d-470b-aa45-b4b0703743ce

import Definitions.hex_34.hex_84.Def_PPSLattice_FourBlockHybridOutput
import Definitions.hex_c5.hex_22.Def_PPSLattice_UniformKeyHybrids
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Definitions.hex_8f.hex_25.Def_PPSLattice_lweSample
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

end PPSLattice
namespace BeyondDS

private theorem selfDelim_length (w : Str) : (selfDelim w).length = 2*w.length+2 := by
  have doubled (xs : Str) :
      (xs.flatMap fun b => [b,b]).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega
  simp [selfDelim,doubled]

/-- Each tuple field contributes twice its length and a two-bit separator. -/
theorem tup_length_eq (fields : List Str) :
    (tup fields).length = 2 * ((fields.map List.length).sum + fields.length) := by
  induction fields with
  | nil => rfl
  | cons w ws ih =>
    change (selfDelim w ++ tup ws).length =
      2 * ((w.length :: ws.map List.length).sum + (w :: ws).length)
    simp only [List.length_append,selfDelim_length,ih,List.sum_cons,List.length_cons]
    omega

end BeyondDS

namespace BeyondDS

private theorem length_of_mem_untupAux_le (cur w f : Str) (h : f ∈ untupAux cur w) :
    f.length ≤ cur.length + w.length := by
  cases w with
  | nil => simp [untupAux] at h
  | cons b w =>
    cases w with
    | nil => simp [untupAux] at h
    | cons c rest =>
      rw [untupAux] at h
      split at h
      · have hrec := length_of_mem_untupAux_le (b :: cur) rest f h
        simp only [List.length_cons] at hrec ⊢
        omega
      · split at h
        · rw [List.mem_cons] at h
          rcases h with rfl | hm
          · simp
          · have hrec := length_of_mem_untupAux_le [] rest f hm
            simp only [List.length_nil, List.length_cons] at hrec ⊢
            omega
        · have hrec := length_of_mem_untupAux_le cur rest f h
          simp only [List.length_cons] at hrec ⊢
          omega
termination_by w.length

theorem untup_field_length_le (w : Str) (k : ℕ) : ((untup w).getD k []).length ≤ w.length := by
  by_cases h : k < (untup w).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa only [List.length_nil, Nat.zero_add] using
      length_of_mem_untupAux_le [] w _ (List.getElem_mem h)
  · simp [Nat.le_of_not_lt h]

end BeyondDS
namespace PPSLattice

@[simp] theorem decBin_encBin_checked (n : ℕ) : decBin (encBin n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl,rfl⟩ := h
      rfl
    · have hb (hn : n = 0) : b = true := by
        cases b <;> simp_all
      change decBin (Nat.bit b n).bits = _
      rw [Nat.bits_append_bit n b hb]
      change Nat.bit b (decBin (encBin n)) = _
      rw [ih]

private theorem fixedBits_succ (w n : ℕ) :
    AvoidPlast.fixedBits (w + 1) n = n.testBit 0 :: AvoidPlast.fixedBits w (n/2) := by
  simp [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.testBit_succ]

theorem decBin_fixedBits_of_lt (w n : ℕ) (hn : n < 2^w) :
    decBin (AvoidPlast.fixedBits w n) = n := by
  induction w generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [fixedBits_succ]
    change Nat.bit (n.testBit 0) (decBin (AvoidPlast.fixedBits w (n/2))) = n
    have hdiv : n/2 < 2^w := by rw [pow_succ] at hn; omega
    rw [ih _ hdiv]
    exact Nat.bit_testBit_zero_shiftRight_one n

open scoped ENNReal BigOperators

/-- Event probabilities under either law are at most the corresponding
probabilities under the other law plus the stated additive error. -/
def EventApprox {α : Type} (p q : PMF α) (ε : ℝ≥0∞) : Prop :=
  ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε ∧
    q.toOuterMeasure S ≤ p.toOuterMeasure S + ε

namespace EventApprox

theorem refl {α : Type} (p : PMF α) (ε : ℝ≥0∞) : EventApprox p p ε :=
  fun _ => ⟨le_self_add,le_self_add⟩

theorem symm {α : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε) :
    EventApprox q p ε := fun S => (h S).symm

theorem trans {α : Type} {p q r : PMF α} {ε δ : ℝ≥0∞}
    (h₁ : EventApprox p q ε) (h₂ : EventApprox q r δ) :
    EventApprox p r (ε+δ) := by
  intro S
  constructor
  · calc
      _ ≤ q.toOuterMeasure S+ε := (h₁ S).1
      _ ≤ r.toOuterMeasure S+δ+ε := add_le_add (h₂ S).1 le_rfl
      _ = _ := by ac_rfl
  · calc
      _ ≤ q.toOuterMeasure S+δ := (h₂ S).2
      _ ≤ p.toOuterMeasure S+ε+δ := add_le_add (h₁ S).2 le_rfl
      _ = _ := by rw [add_assoc]

theorem map {α β : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε)
    (f : α → β) : EventApprox (p.map f) (q.map f) ε := by
  intro S
  simpa only [PMF.toOuterMeasure_map_apply] using h (f ⁻¹' S)

private theorem pmf_event_finite {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top S

/-- Convert an absolute error bound on real event probabilities to an additive
bound on the mission's ENNReal-valued events. -/
theorem ofReal_error {α : Type} {p q : PMF α} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ S, |(p.toOuterMeasure S).toReal - (q.toOuterMeasure S).toReal| ≤ ε) :
    EventApprox p q (ENNReal.ofReal ε) := by
  intro S
  have hp := pmf_event_finite p S
  have hq := pmf_event_finite q S
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h S)
  constructor
  · apply (ENNReal.toReal_le_toReal hp (ENNReal.add_ne_top.mpr ⟨hq,ENNReal.ofReal_ne_top⟩)).1
    rw [ENNReal.toReal_add hq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
    linarith
  · apply (ENNReal.toReal_le_toReal hq (ENNReal.add_ne_top.mpr ⟨hp,ENNReal.ofReal_ne_top⟩)).1
    rw [ENNReal.toReal_add hp ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
    linarith

private theorem positive_mass_le {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε) :
    (∑' x, (p x-q x)) ≤ ε := by
  classical
  let A : Set α := {x | q x < p x}
  have he : q.toOuterMeasure A + (∑' x, (p x-q x)) = p.toOuterMeasure A := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    apply tsum_congr
    intro x
    by_cases hx : q x < p x
    · simp [A, hx, add_comm (q x), tsub_add_cancel_of_le hx.le]
    · have hle : p x ≤ q x := le_of_not_gt hx
      simp [A, hx, tsub_eq_zero_of_le hle]
  exact (ENNReal.add_le_add_iff_left (pmf_event_finite q A)).1 (by rw [he]; exact h A)

private theorem bind_input_le {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε)
    (k : α → PMF β) (S : Set β) :
    (p.bind k).toOuterMeasure S ≤ (q.bind k).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, (q x + (p x-q x)) * (k x).toOuterMeasure S := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact le_add_tsub
    _ = (∑' x, q x * (k x).toOuterMeasure S) + (∑' x, (p x-q x) * (k x).toOuterMeasure S) := by
      simp_rw [add_mul, ENNReal.tsum_add]
    _ ≤ _ := by
      refine add_le_add le_rfl ((ENNReal.tsum_le_tsum ?_).trans (positive_mass_le h))
      intro x
      calc
        _ ≤ (p x-q x) * (k x).toOuterMeasure Set.univ := by
          gcongr
          exact Set.subset_univ S
        _ = p x - q x := by
          rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _), mul_one]

/-- Applying the same randomized kernel to two laws cannot increase their
additive event error. -/
theorem bind_input {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (k : α → PMF β) :
    EventApprox (p.bind k) (q.bind k) ε :=
  fun S => ⟨bind_input_le (fun T => (h T).1) k S,bind_input_le (fun T => (h T).2) k S⟩

private theorem bind_kernel_le {α β : Type} (p : PMF α) (f g : α → PMF β) (ε : ℝ≥0∞)
    (h : ∀ x S, (f x).toOuterMeasure S ≤ (g x).toOuterMeasure S + ε) (S : Set β) :
    (p.bind f).toOuterMeasure S ≤ (p.bind g).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, p x * ((g x).toOuterMeasure S + ε) := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact h x S
    _ = _ := by simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- A uniform error bound on each conditional kernel also bounds the error
after averaging over its initial state. -/
theorem bind_kernel {α β : Type} (p : PMF α) {f g : α → PMF β} {ε : ℝ≥0∞}
    (h : ∀ x, EventApprox (f x) (g x) ε) :
    EventApprox (p.bind f) (p.bind g) ε :=
  fun S => ⟨bind_kernel_le p f g ε (fun x T => (h x T).1) S,
    bind_kernel_le p g f ε (fun x T => (h x T).2) S⟩

/-- Sequential sampling adds the error in the input and the uniform error
of the conditional kernel. -/
theorem bind {α β : Type} {p q : PMF α} {f g : α → PMF β} {ε δ : ℝ≥0∞}
    (hpq : EventApprox p q ε) (hfg : ∀ x, EventApprox (f x) (g x) δ) :
    EventApprox (p.bind f) (q.bind g) (ε+δ) :=
  (hpq.bind_input f).trans (bind_kernel q hfg)

/-- Replacing a scalar distribution with an event approximation incurs at
most a linear loss for the mission's actual independent-vector law. -/
theorem iidVec_bound {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (n : ℕ) :
    EventApprox (PPSLattice.iidVec p n) (PPSLattice.iidVec q n) ((n : ℝ≥0∞)*ε) := by
  induction n with
  | zero => exact refl _ _
  | succ n ih =>
    have htail (a : α) : EventApprox
        ((PPSLattice.iidVec p n).map (Fin.cons (α:=fun _ : Fin (n+1) => α) a))
        ((PPSLattice.iidVec q n).map (Fin.cons (α:=fun _ : Fin (n+1) => α) a))
        ((n : ℝ≥0∞)*ε) :=
      EventApprox.map ih (Fin.cons (α:=fun _ : Fin (n+1) => α) a)
    simpa only [PPSLattice.iidVec, Nat.cast_succ, add_mul, one_mul, add_comm ε]
      using EventApprox.bind h htail

/-- A bounded event error entails the corresponding error for any one
outcome of a randomized test. -/
theorem bind_point {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (test : α → PMF β) (b : β) :
    (p.bind test) b ≤ (q.bind test) b + ε := by
  simpa only [PMF.toOuterMeasure_apply_singleton] using (h.bind_input test {b}).1
end EventApprox

open scoped ENNReal

private theorem map_apply_at_of_injective {α β : Type} (f : α → β) (p : PMF α)
    (h : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    exact if_neg (fun he => hb (h he).symm)

theorem map_uniformOfFintype_equiv {α β : Type}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [map_apply_at_of_injective _ _ e.injective,
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]

theorem iidVec_uniformOfFintype {α : Type} [Fintype α] [Nonempty α] (n : ℕ) :
    iidVec (PMF.uniformOfFintype α) n = PMF.uniformOfFintype (Fin n → α) := by
  classical
  induction n with
  | zero =>
    ext w
    simp [iidVec, PMF.pure_apply, PMF.uniformOfFintype_apply, Subsingleton.elim w Fin.elim0]
  | succ n ih =>
    ext w
    rw [iidVec, PMF.bind_apply, tsum_eq_single (w 0)]
    · have hc : Function.Injective (Fin.cons (α := fun _ : Fin (n+1) => α) (w 0) : (Fin n → α) → Fin (n+1) → α) := by
        intro a b h
        simpa only [Fin.tail_cons] using congrArg Fin.tail h
      have hm :
          ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons (w 0))) w =
            iidVec (PMF.uniformOfFintype α) n (Fin.tail w) := by
        conv_lhs => rw [← Fin.cons_self_tail w]
        exact map_apply_at_of_injective _ _ hc _
      rw [hm, ih, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
        PMF.uniformOfFintype_apply]
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_succ]
      simp only [Nat.cast_mul, Nat.cast_pow]
      rw [ENNReal.mul_inv] <;> simp [mul_comm]
    · intro a ha
      have hz : ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons a)) w = 0 := by
        apply (PMF.apply_eq_zero_iff _ _).mpr
        intro hw
        obtain ⟨v, _, hv⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
        apply ha
        simpa only [Fin.cons_zero] using congrFun hv 0
      rw [hz, mul_zero]

theorem uniformZq_is_uniform (q : ℕ) [NeZero q] :
    uniformZq q = PMF.uniformOfFintype (ZMod q) := by
  classical
  have hn : (Finset.range q).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne q))⟩
  ext a
  rw [uniformZq, MinSumClust.unifOr, dif_pos hn, PMF.map_apply,
    tsum_eq_single a.val]
  · simp [PMF.uniformOfFinset_apply, ZMod.val_lt a,
      PMF.uniformOfFintype_apply, ZMod.card]
  · intro b hb
    by_cases h : b < q
    · apply if_neg
      intro he
      apply hb
      rw [he, ZMod.val_natCast_of_lt h]
    · simp [PMF.uniformOfFinset_apply, h]

theorem uniformMat_is_uniform (q n m : ℕ) [NeZero q] :
    uniformMat q n m = PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q)) := by
  unfold uniformMat
  rw [uniformZq_is_uniform, iidVec_uniformOfFintype, iidVec_uniformOfFintype]
  exact map_uniformOfFintype_equiv Matrix.of

theorem iidVec_map_coordinates {α β : Type} (p : PMF α) (f : α → β) (n : ℕ) :
    (iidVec p n).map (fun v i => f (v i)) = iidVec (p.map f) n := by
  induction n with
  | zero =>
    simp only [iidVec, PMF.pure_map]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [iidVec, PMF.map_bind, PMF.bind_map, PMF.map_comp]
    congr 1
    funext a
    rw [← ih]
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1
    funext v i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem pmf_map_apply_inj {α β : Type} (p : PMF α) (f : α → β)
    (hf : Function.Injective f) (a : α) : (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply,tsum_eq_single a]
  · simp
  · intro b hb
    exact if_neg (fun h => hb (hf h).symm)

/-- The probability of a specified sequence of independent coordinates is the
product of their individual probabilities. -/
theorem iidVec_point_mass {α : Type} (p : PMF α) (n : ℕ) (v : Fin n → α) :
    iidVec p n v = ∏ i, p (v i) := by
  classical
  induction n with
  | zero =>
    simp [iidVec,PMF.pure_apply,Subsingleton.elim v Fin.elim0]
  | succ n ih =>
    rw [iidVec, PMF.bind_apply, tsum_eq_single (v 0)]
    · have hI : Function.Injective (Fin.cons (α := fun _ : Fin (n+1) => α) (v 0) :
          (Fin n → α) → Fin (n+1) → α) := by
        intro a b h
        simpa only [Fin.tail_cons] using congrArg Fin.tail h
      have hM : ((iidVec p n).map (Fin.cons (v 0))) v = iidVec p n (Fin.tail v) := by
        conv_lhs => rw [← Fin.cons_self_tail v]
        exact pmf_map_apply_inj _ _ hI _
      rw [hM, ih, Fin.prod_univ_succ]
      rfl
    · intro a ha
      have hz : ((iidVec p n).map (Fin.cons a)) v = 0 := by
        apply (PMF.apply_eq_zero_iff _ _).mpr
        intro hv
        obtain ⟨u,_,hu⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
        exact ha (by simpa only [Fin.cons_zero] using congrFun hu 0)
      rw [hz,mul_zero]

private theorem pair_mass {α β : Type} (p : PMF α) (q : PMF β) (a : α) (b : β) :
    (p.bind fun a => q.map fun b => (a,b)) (a,b) = p a * q b := by
  classical
  rw [PMF.bind_apply,tsum_eq_single a]
  · rw [pmf_map_apply_inj q _ (fun x y h => congrArg Prod.snd h) b]
  · intro a' h
    have hz : (q.map fun x => (a',x)) (a,b) = 0 := by
      apply (PMF.apply_eq_zero_iff _ _).mpr
      intro hw
      obtain ⟨x,_,hx⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
      exact h (congrArg Prod.fst hx)
    rw [hz,mul_zero]

/-- Combining independent streams by coordinate has the same law as sampling
independent pairs once for each coordinate. -/
theorem iidVec_pair (n : ℕ) {α β : Type} (p : PMF α) (q : PMF β) :
    ((iidVec p n).bind fun x =>
      (iidVec q n).map fun y => (fun i => (x i,y i))) =
    iidVec (p.bind fun a => q.map fun b => (a,b)) n := by
  classical
  ext v
  let x : Fin n → α := fun i => (v i).1
  let y : Fin n → β := fun i => (v i).2
  have he : (fun i => (x i,y i)) = v := by funext i; exact Prod.eta (v i)
  rw [PMF.bind_apply, tsum_eq_single x]
  · have hi : Function.Injective (fun u : Fin n → β => (fun i => (x i,u i))) := by
      intro a b hab
      funext i
      exact congrArg Prod.snd (congrFun hab i)
    have hM : ((iidVec q n).map (fun u => fun i => (x i,u i))) v = iidVec q n y := by
      rw [← he]
      exact pmf_map_apply_inj _ _ hi _
    rw [hM,iidVec_point_mass,iidVec_point_mass,iidVec_point_mass,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact (pair_mass p q (x i) (y i)).symm
  · intro x' hx
    have hz : ((iidVec q n).map (fun u => fun i => (x' i,u i))) v = 0 := by
      apply (PMF.apply_eq_zero_iff _ _).mpr
      intro hv
      obtain ⟨y',_,h⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
      apply hx
      funext i
      exact congrArg Prod.fst (congrFun h i)
    rw [hz,mul_zero]

/-- Uniform vectors from two blocks concatenate to a uniform vector. -/
theorem uniformVector_append {α : Type} [Fintype α] [Nonempty α] (n m : ℕ) :
    ((PMF.uniformOfFintype (Fin n → α)).bind fun u =>
      (PMF.uniformOfFintype (Fin m → α)).map fun v => Fin.append u v) =
    PMF.uniformOfFintype (Fin (n+m) → α) := by
  let left := PMF.uniformOfFintype (Fin n → α)
  let right := PMF.uniformOfFintype (Fin m → α)
  have pair :
      (left.bind fun u => right.map fun v => (u,v)) =
        PMF.uniformOfFintype ((Fin n → α) × (Fin m → α)) := by
    ext ⟨u,v⟩
    rw [pair_mass]
    dsimp only [left,right]
    simp only [PMF.uniformOfFintype_apply,Fintype.card_prod,Nat.cast_mul]
    rw [ENNReal.mul_inv] <;> simp
  have h := congrArg (fun law : PMF ((Fin n → α) × (Fin m → α)) =>
    law.map (Fin.appendEquiv n m)) pair
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,map_uniformOfFintype_equiv] at h
  exact h

/-- The acceptance probability of a Boolean test under a finite uniform law is its
accepting cardinality divided by the total cardinality. -/
theorem uniformFinset_test_probability {α : Type} (s : Finset α) (hs : s.Nonempty)
    (test : α → Bool) :
    (((PMF.uniformOfFinset s hs).map test) true).toReal =
      ((s.filter fun x => test x = true).card : ℝ) / s.card := by
  classical
  let accepted := s.filter fun x => test x = true
  rw [PMF.map_apply]
  rw [tsum_eq_sum (s := accepted)]
  · have hs' (x : α) (hx : x ∈ accepted) :
        PMF.uniformOfFinset s hs x = (s.card : ℝ≥0∞)⁻¹ := by
      rw [PMF.uniformOfFinset_apply, if_pos (Finset.mem_filter.mp hx).1]
    have hsum :
        (∑ x ∈ accepted, if true = test x then PMF.uniformOfFinset s hs x else 0) =
          ∑ _ ∈ accepted, (s.card : ℝ≥0∞)⁻¹ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [if_pos (Finset.mem_filter.mp hx).2.symm, hs' x hx]
    have hrewrite : (∑ x ∈ accepted, if true = test x
          then PMF.uniformOfFinset s hs x else 0).toReal =
          (∑ _ ∈ accepted, (s.card : ℝ≥0∞)⁻¹).toReal := congrArg ENNReal.toReal hsum
    calc
      _ = (∑ _ ∈ accepted, (s.card : ℝ≥0∞)⁻¹).toReal := by
        convert hrewrite using 1
        congr 1
        apply Finset.sum_congr rfl
        intro x hx
        have htest := (Finset.mem_filter.mp hx).2.symm
        simp only [if_pos htest]
      _ = _ := by
        simp [accepted,Finset.sum_const,nsmul_eq_mul,ENNReal.toReal_mul,
          ENNReal.toReal_inv,div_eq_mul_inv]
  · intro x h
    split
    · rename_i htest
      have hn : x ∉ s := fun hmem => h (Finset.mem_filter.mpr ⟨hmem,htest.symm⟩)
      rw [PMF.uniformOfFinset_apply, if_neg hn]
    · rfl

/-- Restricting a uniform law to a nonempty subset changes each Boolean acceptance
probability by at most the discarded fraction. -/
theorem uniformFinset_subset_bias {α : Type} [DecidableEq α] (s t : Finset α)
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ⊆ t) (test : α → Bool) :
    |(((PMF.uniformOfFinset s hs).map test) true).toReal -
        (((PMF.uniformOfFinset t ht).map test) true).toReal| ≤
      ((t.card : ℝ) - s.card) / t.card := by
  classical
  let sf := s.filter fun x => test x = true
  let tf := t.filter fun x => test x = true
  have hsub : sf ⊆ tf := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨hst (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have hdiff : tf \ sf ⊆ t \ s := by
    intro x hx
    have hh := Finset.mem_sdiff.mp hx
    have hm := Finset.mem_filter.mp hh.1
    exact Finset.mem_sdiff.mpr ⟨hm.1, fun h => hh.2 (Finset.mem_filter.mpr ⟨h,hm.2⟩)⟩
  have sf_pos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have tf_pos : (0 : ℝ) < t.card := by exact_mod_cast Finset.card_pos.mpr ht
  have hCard : (s.card : ℝ) ≤ t.card := by exact_mod_cast Finset.card_le_card hst
  have hWidth : (sf.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hLo : (sf.card : ℝ) ≤ tf.card := by exact_mod_cast Finset.card_le_card hsub
  have hB : (tf.card : ℝ) - sf.card ≤ (t.card : ℝ) - s.card := by
    have h : ((tf \ sf).card : ℝ) ≤ (t \ s).card := by
      exact_mod_cast Finset.card_le_card hdiff
    have hNum : ((tf \ sf).card : ℝ) + sf.card = tf.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
    have hDen : ((t \ s).card : ℝ) + s.card = t.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hst
    linarith
  rw [uniformFinset_test_probability s hs test,uniformFinset_test_probability t ht test]
  change |(sf.card : ℝ) / s.card - (tf.card : ℝ) / t.card| ≤ _
  have hfirst : 0 ≤ (sf.card : ℝ) / s.card * ((t.card : ℝ)-s.card) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hCard)
  have hfirst_le : (sf.card : ℝ) / s.card * ((t.card : ℝ)-s.card) ≤
      (t.card : ℝ)-s.card :=
    mul_le_of_le_one_left (sub_nonneg.mpr hCard) ((div_le_one sf_pos).2 hWidth)
  have hsecond : 0 ≤ (tf.card : ℝ)-sf.card := sub_nonneg.mpr hLo
  have he :
      (sf.card : ℝ) / s.card - (tf.card : ℝ) / t.card =
        ((sf.card : ℝ) / s.card * ((t.card : ℝ)-s.card) - ((tf.card : ℝ)-sf.card)) / t.card := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos tf_pos]
  apply div_le_div_of_nonneg_right _ tf_pos.le
  rw [abs_le]
  constructor <;> linarith

/-- Combining an independent quotient and residue gives an exactly uniform
representative in the largest initial segment consisting of complete blocks. -/
theorem uniformQuotientResidue (q k : ℕ) (hq : 0 < q) (hk : 0 < k) :
    (MinSumClust.unifOr (Finset.range k) (0 : ℕ)).bind
        (fun r => (MinSumClust.unifOr (Finset.range q) (0 : ℕ)).map fun v => v + q*r) =
      MinSumClust.unifOr (Finset.range (k*q)) 0 := by
  classical
  have hq' : (Finset.range q).Nonempty := ⟨0, Finset.mem_range.mpr hq⟩
  have hk' : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hk⟩
  have hp' : (Finset.range (k*q)).Nonempty := ⟨0,Finset.mem_range.mpr (Nat.mul_pos hk hq)⟩
  unfold MinSumClust.unifOr
  rw [dif_pos hq', dif_pos hk', dif_pos hp']
  ext x
  rw [PMF.bind_apply, PMF.uniformOfFinset_apply]
  simp only [Finset.mem_range, Finset.card_range]
  have inner (r : ℕ) :
      ((PMF.uniformOfFinset (Finset.range q) hq').map (fun v => v + q*r)) x =
        if x/q = r then (q : ℝ≥0∞)⁻¹ else 0 := by
    rw [PMF.map_apply]
    have hUnique (v : ℕ) (hv : v < q) (he : x = v + q*r) :
        x/q = r ∧ x%q = v := by
      rw [he, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hv, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
      exact ⟨rfl,rfl⟩
    by_cases h : x/q = r
    · rw [if_pos h, tsum_eq_single (x%q)]
      · have he : x = x%q + q*r := by
          rw [← h, Nat.mod_add_div]
        rw [if_pos he, PMF.uniformOfFinset_apply, Finset.card_range,
          if_pos (Finset.mem_range.mpr (Nat.mod_lt _ hq))]
      · intro v hv
        rw [PMF.uniformOfFinset_apply]
        split
        · rename_i he
          split
          · rename_i hvq
            exact (hv (hUnique v (Finset.mem_range.mp hvq) he).2.symm).elim
          · rfl
        · rfl
    · rw [if_neg h]
      calc
        _ = ∑' _ : ℕ, (0 : ℝ≥0∞) := by
          apply tsum_congr
          intro v
          rw [PMF.uniformOfFinset_apply]
          split
          · rename_i he
            split
            · rename_i hvq
              exact (h (hUnique v (Finset.mem_range.mp hvq) he).1).elim
            · rfl
          · rfl
        _ = _ := tsum_zero
  simp only [inner]
  rw [tsum_eq_single (x/q)]
  · rw [if_pos rfl, PMF.uniformOfFinset_apply, Finset.card_range]
    have hlt : x/q < k ↔ x < k*q := Nat.div_lt_iff_lt_mul hq
    simp only [Finset.mem_range, hlt]
    split
    · rw [← ENNReal.mul_inv, ← Nat.cast_mul] <;> simp
    · rw [zero_mul]
  · intro r hr
    have h : x/q ≠ r := Ne.symm hr
    simp only [if_neg h, mul_zero]

/-- Remark 4.9. At width `⌈log₂ q⌉ + λ` the encoded uniform field element,
including its quotient coin, has Boolean test bias at most `2⁻λ`. The test
may itself apply any fixed-width bit encoding before checking the result. -/
theorem smudgedEncoding_uniform_event_gap (q lam : ℕ) (hq : 0 < q) (test : ℕ → Bool) :
    let width := Nat.clog 2 q + lam
    let k := 2^width/q
    let coded := (MinSumClust.unifOr (Finset.range k) (0 : ℕ)).bind
      fun r => (MinSumClust.unifOr (Finset.range q) (0 : ℕ)).map fun v => v + q*r
    |((coded.map test) true).toReal -
      (((MinSumClust.unifOr (Finset.range (2^width)) (0 : ℕ)).map test) true).toReal|
      ≤ ((2 : ℝ)^lam)⁻¹ := by
  dsimp only
  let width := Nat.clog 2 q + lam
  let k := 2^width/q
  have hLog : q ≤ 2^(Nat.clog 2 q) := Nat.le_pow_clog (by decide) _
  have hPow : q ≤ 2^width := hLog.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hk : 0 < k := Nat.div_pos hPow hq
  rw [uniformQuotientResidue q k hq hk]
  have hp : (Finset.range (k*q)).Nonempty := ⟨0,Finset.mem_range.mpr (Nat.mul_pos hk hq)⟩
  have hw : (Finset.range (2^width)).Nonempty := ⟨0,Finset.mem_range.mpr (by positivity)⟩
  unfold MinSumClust.unifOr
  rw [dif_pos hp, dif_pos hw]
  have hsub : Finset.range (k*q) ⊆ Finset.range (2^width) :=
    Finset.range_subset_range.mpr (Nat.div_mul_le_self _ _)
  have hb := uniformFinset_subset_bias _ _ hp hw hsub test
  simp only [Finset.card_range] at hb
  refine hb.trans ?_
  have hremNat : 2^width = k*q + 2^width % q := by
    dsimp only [k]
    rw [Nat.mul_comm (2^width / q) q, Nat.add_comm, Nat.mod_add_div]
  have hrem : (2 : ℝ)^width = ((k*q : ℕ) : ℝ) + ((2^width % q : ℕ) : ℝ) := by
    exact_mod_cast hremNat
  have hlt : ((2^width % q : ℕ) : ℝ) ≤ q := by
    exact_mod_cast (Nat.mod_lt (2^width) hq).le
  have hqR : (q : ℝ) ≤ 2^(Nat.clog 2 q) := by exact_mod_cast hLog
  rw [div_le_iff₀ (by positivity)]
  have hcancel : ((2 : ℝ)^lam)⁻¹ * (2 : ℝ)^width = 2^(Nat.clog 2 q) := by
    dsimp only [width]
    rw [pow_add, ← mul_assoc, mul_comm ((2^lam : ℝ)⁻¹), mul_assoc,
      inv_mul_cancel₀ (by positivity), mul_one]
  push_cast
  push_cast at hrem
  rw [hcancel]
  linarith [hlt.trans hqR]

private theorem fixedBits_length_one (w x : ℕ) : (AvoidPlast.fixedBits w x).length = w := by
  simp [AvoidPlast.fixedBits]

private theorem uniformOfFintype_fin_val (n : ℕ) (hn : 0 < n) :
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    (PMF.uniformOfFintype (Fin n)).map Fin.val =
      MinSumClust.unifOr (Finset.range n) 0 := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h := (Finset.nonempty_range_iff.2 hn.ne')
  unfold MinSumClust.unifOr
  rw [dif_pos h]
  ext x
  by_cases hx : x < n
  · rw [PMF.map_apply, tsum_eq_single (⟨x,hx⟩ : Fin n)]
    · simp [hx,PMF.uniformOfFinset_apply]
    · intro y hy
      exact if_neg (fun he => hy (Fin.ext he.symm))
  · rw [PMF.uniformOfFinset_apply, if_neg (fun h => hx (Finset.mem_range.mp h))]
    rw [PMF.map_apply]
    calc
      _ = ∑' _ : Fin n, (0 : ℝ≥0∞) := by
        apply tsum_congr
        intro i
        split
        · rename_i he
          exact (hx (by rw [he]; exact i.isLt)).elim
        · rfl
      _ = _ := tsum_zero

/-- Writing a uniformly chosen integer smaller than the full bit range in
fixed-width binary gives the mission's uniform bit-string law. -/
theorem fixedBits_uniform_range (w : ℕ) :
    (MinSumClust.unifOr (Finset.range (2^w)) 0).map (AvoidPlast.fixedBits w) =
      AvgPHETH.uniformDist w := by
  classical
  have hpos : 0 < (2 : ℕ)^w := by positivity
  let : Nonempty (Fin (2^w)) := ⟨⟨0,hpos⟩⟩
  let bitFun (x : Fin (2^w)) (i : Fin w) := x.val.testBit i.val
  have hOf (x : Fin (2^w)) : List.ofFn (bitFun x) = AvoidPlast.fixedBits w x.val := by
    apply List.ext_getElem
    · simp [AvoidPlast.fixedBits]
    · intro i hi hj
      simp [bitFun, AvoidPlast.fixedBits]
  have hBij : Function.Bijective bitFun := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro x y he
      have hl := congrArg List.ofFn he
      rw [hOf,hOf] at hl
      apply Fin.ext
      have hDecode := congrArg decBin hl
      simpa only [decBin_fixedBits_of_lt w x.val x.isLt, decBin_fixedBits_of_lt w y.val y.isLt] using hDecode
    · simp
  let e := Equiv.ofBijective bitFun hBij
  rw [← uniformOfFintype_fin_val (2^w) hpos, PMF.map_comp, AvgPHETH.uniformDist]
  have ht : (AvoidPlast.fixedBits w ∘ (Fin.val : Fin (2^w) → ℕ)) = List.ofFn ∘ e := by
    funext x
    exact (hOf x).symm
  rw [ht, ← PMF.map_comp, map_uniformOfFintype_equiv]

private theorem uniformZq_natval {q : ℕ} [NeZero q] :
    (uniformZq q).map ZMod.val = MinSumClust.unifOr (Finset.range q) 0 := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have h := Finset.nonempty_range_iff.2 hq.ne'
  rw [uniformZq, MinSumClust.unifOr, dif_pos h, PMF.map_comp]
  ext x
  rw [PMF.map_apply, tsum_eq_single x]
  · by_cases hx : x < q
    · rw [if_pos (show x = (ZMod.val ∘ fun v : ℕ => (v : ZMod q)) x by
          exact (ZMod.val_natCast_of_lt hx).symm)]
    · simp [PMF.uniformOfFinset_apply,hx]
  · intro y hy
    by_cases hy' : y < q
    · apply if_neg
      intro he
      exact hy ((ZMod.val_natCast_of_lt hy').symm.trans he.symm)
    · simp [PMF.uniformOfFinset_apply,hy']

/-- Scalar encoded field elements are within the loss of Remark 4.9 from the
actual uniform bit-string law, with the precise Figure 1 quotient coin. -/
theorem encodedFieldBlock_eventApprox (q lam : ℕ) [NeZero q] :
    let w := Nat.clog 2 q + lam
    let coins := MinSumClust.unifOr (Finset.range (2^w/q)) 0
    let encoded := coins.bind fun r =>
      (uniformZq q).map fun z => AvoidPlast.fixedBits w (z.val + q*r)
    EventApprox encoded (AvgPHETH.uniformDist w) (ENNReal.ofReal ((2:ℝ)^lam)⁻¹) := by
  classical
  dsimp only
  let w := Nat.clog 2 q + lam
  let coins := MinSumClust.unifOr (Finset.range (2^w/q)) 0
  let reps := MinSumClust.unifOr (Finset.range q) 0
  let combined := coins.bind fun r => reps.map fun v => v + q*r
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hEncoded :
      (coins.bind fun r => (uniformZq q).map (fun z => AvoidPlast.fixedBits w (z.val + q*r))) =
        combined.map (AvoidPlast.fixedBits w) := by
    unfold combined
    rw [PMF.map_bind]
    congr 1
    funext r
    simp only [PMF.map_comp,Function.comp_def]
    rw [show reps = MinSumClust.unifOr (Finset.range q) 0 by rfl,
      ← uniformZq_natval (q := q),PMF.map_comp]
    rfl
  rw [hEncoded, ← fixedBits_uniform_range w]
  apply EventApprox.map
  apply EventApprox.ofReal_error (by positivity)
  intro S
  have hEvent (p : PMF ℕ) :
      p.toOuterMeasure S = ((p.map fun a => decide (a ∈ S)) true) := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1
    ext a
    simp
  rw [hEvent, hEvent]
  exact smudgedEncoding_uniform_event_gap q lam hq (fun a => decide (a ∈ S))

/-- Concatenating independent uniform words preserves exact word uniformity. -/
theorem uniformWord_append (n m : ℕ) :
    ((AvgPHETH.uniformDist n).bind fun u => (AvgPHETH.uniformDist m).map fun v => u ++ v) =
      AvgPHETH.uniformDist (n+m) := by
  have h := congrArg (fun law : PMF (Fin (n+m) → Bool) => law.map List.ofFn)
    (uniformVector_append (α:=Bool) n m)
  unfold AvgPHETH.uniformDist
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,List.ofFn_fin_append] at h
  simp only [PMF.bind_map,PMF.map_comp,Function.comp_def]
  exact h

/-- The flat concatenation of `k` independent uniform width-`w` words is the
uniform word of length `k*w`. -/
theorem uniformWords_flatten (w k : ℕ) :
    (iidVec (AvgPHETH.uniformDist w) k).map (fun v => (List.ofFn v).flatten) =
      AvgPHETH.uniformDist (k*w) := by
  induction k with
  | zero =>
    rw [iidVec,PMF.pure_map]
    simp only [List.ofFn_zero,List.flatten_nil,zero_mul]
    rw [AvgPHETH.uniformDist, PMF.ext_iff]
    intro x
    let empty : Fin 0 → Bool := Fin.elim0
    have hUnique : Unique (Fin 0 → Bool) := inferInstance
    rw [PMF.map_apply,tsum_eq_single empty]
    · simp [empty,PMF.pure_apply, Fintype.card_unique]
    · intro a ha
      exact (ha (Subsingleton.elim _ _)).elim
  | succ k ih =>
    rw [iidVec,PMF.map_bind]
    simp only [PMF.map_comp,Function.comp_def,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,
      List.flatten_cons]
    trans (AvgPHETH.uniformDist w).bind fun u =>
      (AvgPHETH.uniformDist (k*w)).map fun v => u ++ v
    · congr 1
      funext u
      change (iidVec (AvgPHETH.uniformDist w) k).map
        (List.append u ∘ fun v => (List.ofFn v).flatten) = _
      rw [← PMF.map_comp, ih]
      rfl
    · rw [uniformWord_append,Nat.succ_mul,Nat.add_comm]

/-- The list encoder of Figure 1 is the concatenate-map of its coordinate
blocks when the quotient-coin and value vectors have their specified length. -/
theorem encElems_eq_vector_flatten {q lam k : ℕ} (z : Fin k → ZMod q) (r : Fin k → ℕ) :
    encElems q lam 0 (List.ofFn r) (List.ofFn z) =
      (List.ofFn fun j : Fin k =>
        AvoidPlast.fixedBits (Nat.clog 2 q + lam) ((z j).val + q*r j)).flatten := by
  unfold encElems
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < k := by simpa using hi
    simp [hi']

/-- All encoded independent uniform field coordinates together have loss at
most the number of coordinates times the one-block bound. -/
theorem encodeUniformFieldVector_gap (q lam k : ℕ) [NeZero q] :
    let w := Nat.clog 2 q + lam
    let quotient := MinSumClust.unifOr (Finset.range (2^w/q)) 0
    let actual := (iidVec quotient k).bind fun r =>
      (iidVec (uniformZq q) k).map fun z => encElems q lam 0 (List.ofFn r) (List.ofFn z)
    EventApprox actual (AvgPHETH.uniformDist (k*w))
      ((k : ℝ≥0∞) * ENNReal.ofReal ((2:ℝ)^lam)⁻¹) := by
  dsimp only
  let w := Nat.clog 2 q + lam
  let quotient := MinSumClust.unifOr (Finset.range (2^w/q)) 0
  let packed (x : ℕ × ZMod q) := AvoidPlast.fixedBits w (x.2.val + q*x.1)
  let pairLaw := quotient.bind fun r => (uniformZq q).map fun z => (r,z)
  let lay := fun words : Fin k → Str => (List.ofFn words).flatten
  have hp : pairLaw.map packed =
      quotient.bind (fun r => (uniformZq q).map fun z => AvoidPlast.fixedBits w (z.val + q*r)) := by
    simp only [pairLaw,PMF.map_bind,PMF.map_comp,Function.comp_def,packed]
  have hv := (encodedFieldBlock_eventApprox q lam).iidVec_bound k
  rw [← hp, ← iidVec_map_coordinates] at hv
  have hz := hv.map lay
  rw [uniformWords_flatten,PMF.map_comp] at hz
  have hPair := congrArg (fun p : PMF (Fin k → ℕ × ZMod q) =>
    p.map (lay ∘ fun v i => packed (v i))) (iidVec_pair k quotient (uniformZq q))
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,lay,packed] at hPair
  simp only [encElems_eq_vector_flatten]
  rw [hPair]
  exact hz

private def matrixFlattenEquiv {q n m : ℕ} :
    Matrix (Fin n) (Fin m) (ZMod q) ≃ (Fin (n*m) → ZMod q) where
  toFun P i := P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun v := Matrix.of fun i j => v (finProdFinEquiv (i,j))
  left_inv P := by
    ext i j
    simp
  right_inv v := by
    funext j
    change v (finProdFinEquiv (finProdFinEquiv.symm j)) = v j
    exact congrArg v (finProdFinEquiv.apply_symm_apply j)

/-- Group the three independently sampled field blocks into one uniform vector
without changing the Figure 1 serialization order. -/
theorem uniformFieldBlocks_join (q a n lam : ℕ) [NeZero q] :
    ((iidVec (uniformZq q) a).bind fun c =>
      (uniformMat q n lam).bind fun P =>
        (iidVec (uniformZq q) lam).map fun d =>
          Fin.append (Fin.append c (matrixFlattenEquiv P)) d) =
    iidVec (uniformZq q) (a+n*lam+lam) := by
  rw [uniformZq_is_uniform, iidVec_uniformOfFintype, iidVec_uniformOfFintype,
    uniformMat_is_uniform]
  simp only [iidVec_uniformOfFintype]
  let rest (combined : Fin (a+n*lam) → ZMod q) :=
    (PMF.uniformOfFintype (Fin lam → ZMod q)).map (Fin.append combined)
  change ((PMF.uniformOfFintype (Fin a → ZMod q)).bind fun c =>
    (PMF.uniformOfFintype (Matrix (Fin n) (Fin lam) (ZMod q))).bind fun P =>
      rest (Fin.append c (matrixFlattenEquiv P))) = _
  have hMid :
      (PMF.uniformOfFintype (Matrix (Fin n) (Fin lam) (ZMod q))).map matrixFlattenEquiv =
        PMF.uniformOfFintype (Fin (n*lam) → ZMod q) := map_uniformOfFintype_equiv _
  have hPart (c : Fin a → ZMod q) :
      ((PMF.uniformOfFintype (Matrix (Fin n) (Fin lam) (ZMod q))).bind fun P =>
        rest (Fin.append c (matrixFlattenEquiv P))) =
      ((PMF.uniformOfFintype (Fin (n*lam) → ZMod q)).map (Fin.append c)).bind rest := by
    rw [PMF.bind_map]
    rw [← hMid, PMF.bind_map]
    rfl
  simp only [hPart,← PMF.bind_bind,uniformVector_append]
  exact uniformVector_append (a+n*lam) lam

/-- The full four-block encoder loses only one Remark 4.9 scalar factor for
each encoded field coordinate. Its trailing payload string is already uniform. -/
theorem uniformFourBlocks_eventApprox (P : Params) (lam N : ℕ) [NeZero (P.q lam N)] :
    EventApprox (ppsUniformFourBlocks P lam N) (AvgPHETH.uniformDist (c46OutLen P lam N))
      (((Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal ((2:ℝ)^lam)⁻¹) := by
  let q := P.q lam N
  let n := P.n lam N
  let a := Nat.clog 2 N * P.m lam N
  let k := a+n*lam+lam
  let w := Nat.clog 2 q + lam
  let quotient := MinSumClust.unifOr (Finset.range (2^w/q)) 0
  let raw := (iidVec quotient k).bind fun r =>
    (iidVec (uniformZq q) k).map fun z => encElems q lam 0 (List.ofFn r) (List.ofFn z)
  let trailer := AvgPHETH.uniformDist lam
  let finish (head : Str) := trailer.map fun h => head ++ h
  have hE : ppsUniformFourBlocks P lam N = raw.bind finish := by
    unfold ppsUniformFourBlocks packPPSBlocks raw
    dsimp only
    let rest (z : Fin k → ZMod q) := (iidVec quotient k).bind fun r =>
      trailer.map fun h => encElems q lam 0 (List.ofFn r) (List.ofFn z) ++ h
    rw [PMF.bind_bind]
    simp only [PMF.bind_map,Function.comp_def]
    change _ = (iidVec quotient k).bind fun r =>
      (iidVec (uniformZq q) k).bind fun z =>
        trailer.map fun h => encElems q lam 0 (List.ofFn r) (List.ofFn z) ++ h
    rw [PMF.bind_comm (iidVec quotient k) (iidVec (uniformZq q) k)]
    change _ = (iidVec (uniformZq q) k).bind rest
    rw [← uniformFieldBlocks_join q a n lam]
    simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
    congr 1
    funext c
    congr 1
    funext Pm
    congr 1
    funext d
    unfold rest
    simp only [PMF.map,Function.comp_def]
    rw [PMF.bind_comm trailer (iidVec quotient k)]
    congr 1
    funext r
    congr 1
    funext h
    simp only [List.ofFn_fin_append]
    rfl
  have hUniform : (AvgPHETH.uniformDist (k*w)).bind finish =
      AvgPHETH.uniformDist (c46OutLen P lam N) := uniformWord_append (k*w) lam
  have h := (encodeUniformFieldVector_gap q lam k).bind_input finish
  rw [← hE, hUniform] at h
  exact h

/-- Pointwise changes to a conditional acceptance probability are averaged by the outer law. -/
theorem bind_true_le_add_average {α : Type} (p : PMF α)
    (f g : α → PMF Bool) (error : α → ℝ≥0∞)
    (h : ∀ a, f a true ≤ g a true + error a) :
    (p.bind f) true ≤ (p.bind g) true + ∑' a, p a * error a := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro a
  rw [← mul_add]
  gcongr
  exact h a

/-- Uniform pointwise probability errors remain bounded by the same error after sampling. -/
theorem bind_true_le_add_uniform {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (ε : ℝ≥0∞) (h : ∀ a, f a true ≤ g a true + ε) :
    (p.bind f) true ≤ (p.bind g) true + ε := by
  simpa only [ENNReal.tsum_mul_right, p.tsum_coe, one_mul] using
    bind_true_le_add_average p f g (fun _ => ε) h

theorem bind_true_mono {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (h : ∀ a, f a true ≤ g a true) : (p.bind f) true ≤ (p.bind g) true := by
  rw [PMF.bind_apply, PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro a
  gcongr
  exact h a

/-- Aborting on an event can reduce acceptance by at most its probability plus the
uniform difference in the trials that continue. -/
theorem bind_abort_true_le {α : Type} (p : PMF α) (bad : α → Bool)
    (f g : α → PMF Bool) (ε : ℝ≥0∞)
    (h : ∀ a, f a true ≤ g a true + ε) :
    (p.bind f) true ≤
      (p.bind fun a => if bad a then PMF.pure false else g a) true + ε + (p.map bad) true := by
  let error (a : α) : ℝ≥0∞ := ε + if bad a then 1 else 0
  have h1 : ∀ a, f a true ≤ (if bad a then PMF.pure false else g a) true + error a := by
    intro a
    cases hb : bad a
    · simpa [hb,error] using h a
    · simpa [hb,error] using ((f a).coe_le_one true).trans
        (show (1 : ℝ≥0∞) ≤ ε + 1 from le_add_self)
  have hs : (∑' a, p a * (if bad a then (1 : ℝ≥0∞) else 0)) = (p.map bad) true := by
    rw [PMF.map_apply]
    apply tsum_congr
    intro a
    cases bad a <;> simp
  have hsum : (∑' a, p a * error a) = ε + (p.map bad) true := by
    simp only [error,mul_add,ENNReal.tsum_add, ENNReal.tsum_mul_right,p.tsum_coe,one_mul,hs]
  rw [add_assoc, ← hsum]
  exact bind_true_le_add_average p f _ error h1

/-- A middle-hybrid run can request its challenge key at most once. A uniform
pointwise bound on that single law therefore survives all adaptive query steps
with no factor for the number of allowed queries. -/
theorem runMiddleHybrid_key_gap (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (nonce : Str)
    (keyLaw keyLaw' : Finset ℕ → PMF Str) (ε : ℝ≥0∞)
    (hLaw : ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 N →
      ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S)) →
      ∀ (test : Str → PMF Bool),
        ((keyLaw S).bind test) true ≤ ((keyLaw' S).bind test) true + ε) :
    ∀ (fuel : ℕ) (state input : Str),
      (runMiddleHybrid E A lam N crs msk istar payload nonce keyLaw fuel state input) true ≤
      (runMiddleHybrid E A lam N crs msk istar payload nonce keyLaw' fuel state input) true + ε := by
  intro fuel
  induction fuel with
  | zero =>
    intro state input
    exact le_self_add
  | succ fuel ih =>
    intro state input
    unfold runMiddleHybrid
    rw [ppsRunAbortQuery,ppsRunAbortQuery]
    apply bind_true_le_add_uniform
    intro reply
    cases decPMove reply.2 with
    | guess guess =>
      exact le_self_add
    | query i mu =>
      by_cases hQuery : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
      · simp only [if_pos hQuery]
        apply bind_true_le_add_uniform
        intro ct
        by_cases hit : decide (ciphertextNonce ct = nonce) = true
        · simp only [if_pos hit]
          exact le_self_add
        · simp only [if_neg hit]
          exact ih reply.1 ct
      · simp only [if_neg hQuery]
        exact ih reply.1 []
    | setS S =>
      by_cases valid :
          S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      · simp only [if_pos valid]
        exact hLaw S valid.1 valid.2 _
      · simp only [if_neg valid]
        exact le_self_add

/-- Positive input and output widths force positive garbling width. Two
zero-gate circuits differing in a projection cannot both garble to []. -/
theorem blindGarb_glen_pos (G : Garb) (hG : G.IsBlindGarb)
    {lam s ell lo : ℕ} (hl : 1 ≤ lam) (hs : 1 ≤ s) (he : 1 ≤ ell) (ho : 1 ≤ lo) :
    1 ≤ G.glen lam s ell lo := by
  obtain ⟨gk,hk⟩ := (G.setup lam s ell).support_nonempty
  let cTrue : RestrictedDec.Circuit := ⟨[],List.replicate lo 0⟩
  let cFalse : RestrictedDec.Circuit := ⟨[],List.replicate lo ell⟩
  let x : Str := List.replicate ell true
  have hx : x.length = ell := List.length_replicate
  have hCT : circSize cTrue ≤ s := Nat.zero_le _
  have hCF : circSize cFalse ≤ s := Nat.zero_le _
  obtain ⟨t,ht⟩ := (G.circGarb gk cTrue).support_nonempty
  obtain ⟨f,hf⟩ := (G.circGarb gk cFalse).support_nonempty
  have hLT := hG.1 lam s ell hl hs he gk hk cTrue hCT t ht
  have hLF := hG.1 lam s ell hl hs he gk hk cFalse hCF f hf
  have hET := hG.2.1 lam s ell hl hs he gk hk cTrue hCT x hx t ht
  have hEF := hG.2.1 lam s ell hl hs he gk hk cFalse hCF x hx f hf
  have hFirst : (List.replicate ell true).getD 0 false = true :=
    List.getD_replicate true (by omega : 0 < ell)
  have hTrue : cTrue.eval x = List.replicate lo true := by
    simp only [cTrue, x, RestrictedDec.Circuit.eval, List.foldl_nil,List.map_replicate,hFirst]
  have hFalse : cFalse.eval x = List.replicate lo false := by
    simp [cFalse, x, RestrictedDec.Circuit.eval]
  by_contra! hz
  have hz' : G.glen lam s ell lo = 0 := by omega
  have ht' : t = [] := List.length_eq_zero_iff.mp (by simpa [cTrue,hz'] using hLT)
  have hf' : f = [] := List.length_eq_zero_iff.mp (by simpa [cFalse,hz'] using hLF)
  rw [ht', hTrue] at hET
  rw [hf', hFalse] at hEF
  have : (List.replicate lo true).headD false = (List.replicate lo false).headD false :=
    congrArg (fun a : Str => a.headD false) (hET.symm.trans hEF)
  cases lo with
  | zero => omega
  | succ n => simp [List.replicate_succ] at this

/-- A correct Figure 1 compiler allocates at least one gate at positive
security parameter: with all-zero inputs a chosen payload can require true. -/
theorem figCompilerValid_size_pos (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (lam N n q : ℕ) (hl : 1 ≤ lam) (hN : 1 ≤ N) (hq : q.Prime) :
    1 ≤ sC lam N n q := by
  let m := n * Nat.clog 2 q
  let a := Nat.clog 2 N * m
  let ell := n * m * Nat.clog 2 q
  let A : Matrix (Fin n) (Fin a) (ZMod q) := 0
  let s : Fin n → ZMod q := 0
  let e : Fin a → ZMod q := 0
  let P : Matrix (Fin n) (Fin lam) (ZMod q) := 0
  let et : Fin lam → ZMod q := 0
  let tg : Fin lam → ZMod q := 0
  let mu : Str := List.replicate lam true
  let r : List ℕ := List.replicate (a+n*lam+lam) 0
  let x : Str := List.replicate ell false
  have hp : 0 < 2 ^ (Nat.clog 2 q + lam) / q := by
    apply Nat.div_pos _ hq.pos
    exact (Nat.le_pow_clog (by decide) q).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hr : ∀ v ∈ r, v < 2 ^ (Nat.clog 2 q + lam) / q := by
    intro v hv
    have he := List.eq_of_mem_replicate hv
    simpa only [he] using hp
  have hi : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl,hN⟩
  obtain ⟨hSize,hEval⟩ := hK.2.2 lam N n q hq A s e P et tg 1 mu r hi
    (by simp [mu]) (by simp [r,a,m]) hr
  have hE := hEval x (by simp [x,ell,m])
  let C := K (figCode lam N n q A s e P et tg 1 mu r)
  change C.eval x = _ at hE
  have hTail : true ∈ figOut q n m N lam A s e P et tg 1 mu r x := by
    rw [figOut_eq_pre_append_dynamic, List.mem_append]
    right
    unfold figDynamicOut
    rw [List.mem_append]
    right
    rw [List.mem_ofFn]
    refine ⟨⟨0,by omega⟩, ?_⟩
    have hDiv : q / (2*q) = 0 := Nat.div_eq_of_lt (by have := hq.pos; omega)
    unfold round2
    simp [tg, mu, Nat.zero_lt_of_lt hl,hDiv]
  by_contra! hZ
  have hEmpty : C.gates = [] := List.length_eq_zero_iff.mp (by
    change C.gates.length ≤ sC lam N n q at hSize
    omega)
  rw [← hE, RestrictedDec.Circuit.eval, hEmpty] at hTail
  simp [x] at hTail

/-- The challenge width used by the SEPRF reductions is positive for every
admissible population under the exact compiler and garbling interfaces. -/
theorem construction46_garbled_width_pos (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (G : Garb) (hG : G.IsBlindGarb) (lam N : ℕ) (hl : 1 ≤ lam) (hN : 1 ≤ N) :
    1 ≤ c46L P sC G lam N := by
  obtain ⟨hQ,hNum,_⟩ := hP.1 lam N hN
  have hLog : 0 < Nat.clog 2 (P.q lam N) := Nat.clog_pos (by decide) hQ.one_lt
  have hM : 0 < P.m lam N := Nat.mul_pos (by omega) hLog
  have hEll : 1 ≤ c46InLen P lam N := by
    unfold c46InLen
    have h := Nat.mul_pos (Nat.mul_pos (by omega : 0 < P.n lam N) hM) hLog
    omega
  have hOut : 1 ≤ c46OutLen P lam N := by unfold c46OutLen; omega
  unfold c46L
  exact blindGarb_glen_pos G hG hl
    (figCompilerValid_size_pos K sC hK lam N (P.n lam N) (P.q lam N) hl hN hQ)
    hEll hOut

private theorem encVec_width (q n : ℕ) (v : Fin n → ZMod q) :
    (encVec q v).length = n * Nat.clog 2 q := by
  simp [encVec,List.length_flatten,List.map_ofFn,Function.comp_def,AvoidPlast.fixedBits]

private theorem encMat_width (q n m : ℕ) (v : Matrix (Fin n) (Fin m) (ZMod q)) :
    (encMat q v).length = n * m * Nat.clog 2 q := by
  simp [encMat,List.length_flatten,List.map_ofFn,Function.comp_def,encVec_width,Nat.mul_assoc]

private theorem bind_true_gap_support {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (ε : ℝ≥0∞)
    (h : ∀ a ∈ p.support, f a true ≤ g a true + ε ∧ g a true ≤ f a true + ε) :
    (p.bind f) true ≤ (p.bind g) true + ε ∧ (p.bind g) true ≤ (p.bind f) true + ε := by
  have hl (u v : α → PMF Bool) (hb : ∀ a ∈ p.support, u a true ≤ v a true + ε) :
      (p.bind u) true ≤ (p.bind v) true + ε := by
    rw [PMF.bind_apply,PMF.bind_apply,← show (∑' x, p x * ε) = ε by
      rw [ENNReal.tsum_mul_right,p.tsum_coe,one_mul],← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro a
    rw [← mul_add]
    by_cases hA : a ∈ p.support
    · gcongr
      exact hb a hA
    · simp [(PMF.apply_eq_zero_iff _ _).2 hA]
  exact ⟨hl f g (fun a ha => (h a ha).1), hl g f (fun a ha => (h a ha).2)⟩

/-- The encoded matrix has the supported input width needed by the pointwise
garbling blindness hypothesis. -/
theorem pps_sim_uniform_pmf (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC) (G : Garb)
    (hG : G.IsBlindGarb) (lam N : ℕ) (hl : 1 ≤ lam) (hN : 1 ≤ N)
    (hq : (P.q lam N).Prime) (hn : 1 ≤ P.n lam N)
    (gk : Str) (hgk : gk ∈ (G.setup lam (sC lam N (P.n lam N) (P.q lam N))
      (c46InLen P lam N)).support)
    (AS : Matrix (Fin (P.n lam N)) (Fin (P.m lam N)) (ZMod (P.q lam N))) :
    (AvgPHETH.uniformDist (c46OutLen P lam N)).bind (G.sim gk (encMat (P.q lam N) AS)) =
      AvgPHETH.uniformDist (c46L P sC G lam N) := by
  have hs := figCompilerValid_size_pos K sC hK lam N (P.n lam N) (P.q lam N) hl hN hq
  have hc : 0 < Nat.clog 2 (P.q lam N) := Nat.clog_pos (by decide) hq.one_lt
  have hp : 0 < P.m lam N := Nat.mul_pos (by omega) hc
  have hi : 1 ≤ c46InLen P lam N := by
    unfold c46InLen
    have hPos := Nat.mul_pos (Nat.mul_pos (by omega : 0 < P.n lam N) hp) hc
    omega
  let C : RestrictedDec.Circuit := ⟨[],List.replicate (c46OutLen P lam N) 0⟩
  have hh := hG.2.2.2 lam (sC lam N (P.n lam N) (P.q lam N)) (c46InLen P lam N)
    hl hs hi gk hgk C (Nat.zero_le _) (encMat (P.q lam N) AS) (encMat_width _ _ _ AS)
  simpa only [C,List.length_replicate,c46L] using hh

/-- The ciphertext garbling laws differ only by the Figure 1 encoding loss,
even after equivocation and an arbitrary test. -/
theorem pps_hybrid89_key_law_gap (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC) (G : Garb)
    (hG : G.IsBlindGarb) (F : SEPRF) (lam N : ℕ) (hl : 1 ≤ lam) (hN : 1 ≤ N)
    (hq : (P.q lam N).Prime) (hn : 1 ≤ P.n lam N)
    (gk eqKey mask : Str) (hgk : gk ∈ (G.setup lam (sC lam N (P.n lam N) (P.q lam N))
      (c46InLen P lam N)).support)
    (AS : Matrix (Fin (P.n lam N)) (Fin (P.m lam N)) (ZMod (P.q lam N)))
    (test : Str → PMF Bool) :
    let input := encMat (P.q lam N) AS
    let garbledInput := G.inpGarb gk input
    let finish := fun Ct => (F.sim2 eqKey (xorStr mask Ct)).map fun k => BeyondDS.tup [k,garbledInput]
    let left := (((ppsUniformFourBlocks P lam N).bind (G.sim gk input)).bind finish).bind test
    let right := ((AvgPHETH.uniformDist (c46L P sC G lam N)).bind finish).bind test
    let err := (((Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal ((2:ℝ)^lam)⁻¹)
    left true ≤ right true + err ∧ right true ≤ left true + err := by
  let : NeZero (P.q lam N) := ⟨hq.ne_zero⟩
  dsimp only
  have bound := (uniformFourBlocks_eventApprox P lam N).bind_input (G.sim gk (encMat (P.q lam N) AS))
  rw [pps_sim_uniform_pmf P K sC hK G hG lam N hl hN hq hn gk hgk AS] at bound
  let finish (Ct : Str) :=
    ((F.sim2 eqKey (xorStr mask Ct)).map
      (fun k => BeyondDS.tup [k,G.inpGarb gk (encMat (P.q lam N) AS)])).bind test
  exact ⟨by simpa only [finish,PMF.bind_bind] using bound.bind_point finish true,
    by simpa only [finish,PMF.bind_bind] using bound.symm.bind_point finish true⟩

/-- Lift the whole encoded-output estimate through the adaptive Hybrid 8 and
Hybrid 9 games. The encoding cost may be bounded using the supported first move
because the population size is chosen during that move. -/
theorem pps_hybrid8_hybrid9_bounds (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (F : SEPRF) (G : Garb) (hG : G.IsBlindGarb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (hl : 1 ≤ lam) (ε : ℝ≥0∞)
    (hSize : ∀ r ∈ (A.activate lam [] (BeyondDS.tup [])).support,
      let N := decBin ((BeyondDS.untup r.2).getD 0 [])
      1 ≤ N → (((Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal ((2:ℝ)^lam)⁻¹) ≤ ε) :
    let left := ppsMiddleHybrid P K sC H F G payload A lam (fun N _ _ _ _ => ppsUniformFourBlocks P lam N)
    let right := ppsHybrid910 P K sC H F G payload false A lam
    left true ≤ right true + ε ∧ right true ≤ left true + ε := by
  dsimp only
  unfold ppsMiddleHybrid ppsHybrid910
  apply bind_true_gap_support
  intro r hr
  dsimp only
  by_cases hInit : decBin ((BeyondDS.untup r.2).getD 1 []) ∈
      Finset.Icc 1 (decBin ((BeyondDS.untup r.2).getD 0 [])) ∧
      (payload = true → ((BeyondDS.untup r.2).getD 2 []).length = lam)
  · simp only [if_pos hInit, Bool.false_eq_true, if_false]
    have hN := (Finset.mem_Icc.mp hInit.1).1.trans (Finset.mem_Icc.mp hInit.1).2
    obtain ⟨hq,hn,_⟩ := hP.1 lam _ hN
    have hε := hSize r hr hN
    apply bind_true_gap_support
    intro nonce _
    apply bind_true_gap_support
    intro crs _
    apply bind_true_gap_support
    intro gk hgk
    apply bind_true_gap_support
    intro eqKey _
    apply bind_true_gap_support
    intro mask _
    unfold ppsHybrid9Run
    dsimp only
    let N := decBin ((BeyondDS.untup r.2).getD 0 [])
    let q := P.q lam N
    let n := P.n lam N
    let m := P.m lam N
    let AS (S : Finset ℕ) := H.evalF q n m (Nat.clog 2 N)
      (decMat q n (Nat.clog 2 N*m) crs) (memCircuit N S)
    constructor
    · apply runMiddleHybrid_key_gap
      intro S _ _ test
      have h := pps_hybrid89_key_law_gap P K sC hK G hG F lam N hl hN hq hn
        gk eqKey mask hgk (AS S) test
      have bound := h.1.trans (add_le_add_right hε _)
      simpa only [middleKeyLaw,PMF.bind_bind,Function.comp_def] using bound
    · apply runMiddleHybrid_key_gap
      intro S _ _ test
      have h := pps_hybrid89_key_law_gap P K sC hK G hG F lam N hl hN hq hn
        gk eqKey mask hgk (AS S) test
      have bound := h.2.trans (add_le_add_right hε _)
      simpa only [middleKeyLaw,PMF.bind_bind,Function.comp_def] using bound
  · simp only [if_neg hInit]
    exact ⟨le_self_add,le_self_add⟩

theorem real_abs_le_of_probability_bounds (p q : PMF Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : p true ≤ q true + ENNReal.ofReal ε)
    (h₂ : q true ≤ p true + ENNReal.ofReal ε) :
    |(p true).toReal - (q true).toReal| ≤ ε := by
  have hp := p.apply_ne_top true
  have hq := q.apply_ne_top true
  have h₁' := (ENNReal.toReal_le_toReal hp
    (ENNReal.add_ne_top.mpr ⟨hq, ENNReal.ofReal_ne_top⟩)).2 h₁
  have h₂' := (ENNReal.toReal_le_toReal hq
    (ENNReal.add_ne_top.mpr ⟨hp, ENNReal.ofReal_ne_top⟩)).2 h₂
  rw [ENNReal.toReal_add hq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at h₁'
  rw [ENNReal.toReal_add hp ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at h₂'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

open Polynomial

private theorem decBin_lt_two_pow_length (w : Str) : decBin w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    change Nat.bit b (decBin w) < 2^(w.length + 1)
    rw [pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

private theorem clog_le_encBin_length (x : ℕ) : Nat.clog 2 x ≤ (encBin x).length := by
  apply Nat.clog_le_of_le_pow
  simpa only [decBin_encBin_checked] using (decBin_lt_two_pow_length (encBin x)).le

private theorem encBin_length_le_of_lt_pow (x width : ℕ) (h : x < 2 ^ width) :
    (encBin x).length ≤ width := by
  induction x using Nat.binaryRec' generalizing width with
  | zero => simp [encBin]
  | bit b x hb ih =>
    cases width with
    | zero =>
      have hz : x = 0 := by
        rw [Nat.bit_val] at h
        omega
      have he : b = true := hb hz
      subst x
      subst b
      norm_num [Nat.bit] at h
    | succ width =>
      have hx : x < 2 ^ width := by
        rw [Nat.bit_val, pow_succ] at h
        omega
      have hlen := ih width hx
      change (Nat.bit b x).bits.length ≤ _
      rw [Nat.bits_append_bit x b hb, List.length_cons]
      exact Nat.succ_le_succ hlen

private theorem adversary_supported_population_size (A : RestrictedDec.Adversary)
    (lam : ℕ) (r : Str × Str) (hr : r ∈ (A.activate lam [] (BeyondDS.tup [])).support) :
    (encBin (decBin ((BeyondDS.untup r.2).getD 0 []))).length ≤ A.p.eval lam := by
  have hm : r.2.length ≤ A.p.eval lam := by
    rw [RestrictedDec.Adversary.activate,PMF.support_map] at hr
    obtain ⟨coins,_,rfl⟩ := hr
    simp only [List.length_take]
    exact min_le_left _ _
  have hl := BeyondDS.untup_field_length_le r.2 0
  exact (encBin_length_le_of_lt_pow _ _ (decBin_lt_two_pow_length _)).trans (hl.trans hm)

/-- The number of field coordinates in the Figure 1 output is bounded by
one polynomial on every population that a given adversary can choose. -/
theorem pps_output_field_count_polynomial (P : Params) (c : ℕ) (hP : P.Valid c)
    (A : RestrictedDec.Adversary) :
    ∃ p : Polynomial ℕ, ∀ lam r, r ∈ (A.activate lam [] (BeyondDS.tup [])).support →
      let N := decBin ((BeyondDS.untup r.2).getD 0 [])
      1 ≤ N → Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam ≤ p.eval lam := by
  obtain ⟨expN,hNum⟩ := hP.2.1
  let code (a : ℕ × ℕ) := BeyondDS.tup [encNat a.1,encBin a.2]
  let base (a : ℕ × ℕ) := a.1+(encBin a.2).length+3
  have hQ : PolyTimeOn code (fun a => encBin (P.q a.1 a.2)) := hP.2.2.1 P.q (by simp)
  have hbase (a : ℕ × ℕ) : 2 ≤ base a := by dsimp [base]; omega
  have hCode (a : ℕ × ℕ) : (code a).length ≤ (base a)^2 := by
    have he : (code a).length = 2*base a := by
      unfold code base
      rw [BeyondDS.tup_length_eq]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
        List.length_nil,add_zero,encNat,List.length_append,List.length_replicate]
      omega
    rw [he,pow_two]
    exact Nat.mul_le_mul_right _ (hbase a)
  obtain ⟨expQ,hMod⟩ := hQ.outputLength_le_pow_of_inputLength_le_pow base 2 hbase hCode
  let exp := expN+expQ+1
  let polynomial := (X + A.p + C 3 : Polynomial ℕ)^(exp+2)
  refine ⟨polynomial, ?_⟩
  intro lam r hr
  dsimp only
  let N := decBin ((BeyondDS.untup r.2).getD 0 [])
  intro hN
  let b := lam + A.p.eval lam + 3
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hEnc : (encBin N).length ≤ A.p.eval lam := adversary_supported_population_size A lam r hr
  have hClog := (clog_le_encBin_length N).trans hEnc
  have hL : lam ≤ b := by dsimp [b]; omega
  have hC : Nat.clog 2 N ≤ b := by dsimp [b]; omega
  have hBase : base (lam,N) ≤ b := by dsimp [base,b]; omega
  have hq : Nat.clog 2 (P.q lam N) ≤ b^expQ :=
    ((clog_le_encBin_length _).trans (hMod (lam,N))).trans (Nat.pow_le_pow_left hBase _)
  have hn : P.n lam N ≤ b^expN :=
    (hNum lam N hN).1.trans (Nat.pow_le_pow_left (by dsimp [b]; omega) _)
  have hFirst : Nat.clog 2 N * P.m lam N ≤ b^exp := by
    calc
      _ ≤ b * (b^expN * b^expQ) := Nat.mul_le_mul hC (Nat.mul_le_mul hn hq)
      _ = _ := by dsimp [exp]; rw [pow_succ,pow_add,mul_comm]
  have hSecond : P.n lam N * lam ≤ b^exp := by
    refine (Nat.mul_le_mul hn hL).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by dsimp [exp]; omega)
  have hThird : lam ≤ b^exp := hL.trans (by
    conv_lhs => rw [← pow_one b]
    exact Nat.pow_le_pow_right (by omega) (by dsimp [exp]; omega))
  have hThree : 3 ≤ b^2 := by calc
    3 ≤ 2^2 := by decide
    _ ≤ b^2 := Nat.pow_le_pow_left hb _
  change Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam ≤ polynomial.eval lam
  simp only [polynomial,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  change _ ≤ b^(exp+2)
  calc
    _ ≤ b^exp + b^exp + b^exp := Nat.add_le_add (Nat.add_le_add hFirst hSecond) hThird
    _ = b^exp * 3 := by ring
    _ ≤ b^exp * b^2 := Nat.mul_le_mul_left _ hThree
    _ = _ := (pow_add _ _ _).symm

open Filter Asymptotics
open scoped Topology

private theorem polynomial_eval_le_monomial (p : Polynomial ℕ) (n : ℕ) (hn : 1 ≤ n) :
    p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range 1]
  simp only [one_pow, mul_one, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by simpa [Finset.mem_range] using hi))

/-- Polynomially many trials of a probability at most `2⁻λ` incur negligible loss. -/
theorem polynomial_times_inverse_pow_two_negligible (p : Polynomial ℕ) :
    NoisyOWMPC.Negligible (fun lam => ((p.eval lam : ℕ) : ℝ) * ((2 : ℝ) ^ lam)⁻¹) := by
  refine ⟨fun _ => by positivity, ?_⟩
  intro c hc
  let d := p.natDegree
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLittle := isLittleO_rpow_exp_pos_mul_atTop ((d : ℝ) + c) hlog
  have hScaled := hLittle.const_mul_left ((p.eval 1 : ℕ) : ℝ)
  have he := hScaled.eventuallyLE.filter_mono tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  refine ⟨max N 1, fun lam hlam => ?_⟩
  have hl1 : 1 ≤ lam := le_trans (le_max_right _ _) hlam
  have hlpos : (0 : ℝ) < lam := by exact_mod_cast (Nat.zero_lt_of_lt hl1)
  have hExp : Real.exp (Real.log 2 * (lam : ℝ)) = (2 : ℝ) ^ lam := by
    simpa only [Real.rpow_natCast] using (Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)
      (lam : ℝ)).symm
  have h := hN lam (le_trans (le_max_left _ _) hlam)
  change ‖((p.eval 1 : ℕ) : ℝ) * (lam : ℝ) ^ ((d : ℝ) + c)‖ ≤
    ‖Real.exp (Real.log 2 * (lam : ℝ))‖ at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    hExp, Real.rpow_add hlpos, Real.rpow_natCast, ← mul_assoc] at h
  have hPower : 0 < (lam : ℝ) ^ c := Real.rpow_pos_of_pos hlpos c
  have hTwo : 0 < (2 : ℝ) ^ lam := by positivity
  rw [Real.rpow_neg hlpos.le, ← one_div]
  apply (le_div_iff₀ hPower).mpr
  change (((p.eval lam : ℕ) : ℝ) * ((2 : ℝ)^lam)⁻¹) * (lam : ℝ)^c ≤ 1
  rw [mul_right_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hTwo).mpr
  have hp : ((p.eval lam : ℕ) : ℝ) ≤ ((p.eval 1 : ℕ) : ℝ) * (lam : ℝ) ^ d := by
    exact_mod_cast polynomial_eval_le_monomial p lam hl1
  simpa using (mul_le_mul_of_nonneg_right hp hPower.le).trans h

/-- The valid-parameter guard estimate is negligible uniformly over an adaptively
chosen nonzero population size. -/
theorem validParams_guard_rate_negligible (P : Params) (c : ℕ) (hP : P.Valid c)
    (population : ℕ → ℕ) (hPop : ∀ l, 1 ≤ population l) :
    NoisyOWMPC.Negligible (fun lam =>
      (lam : ℝ) * (4 * P.B lam (population lam) + 2) / P.q lam (population lam)) := by
  refine ⟨fun _ => by positivity, ?_⟩
  intro exponent hexp
  let k := ⌈exponent⌉₊
  have hk : exponent ≤ (k : ℝ) := Nat.le_ceil exponent
  obtain ⟨N,hN⟩ := hP.2.2.2.2 k
  refine ⟨max N 1, fun lam hlam => ?_⟩
  have h1 : 1 ≤ lam := le_trans (le_max_right _ _) hlam
  have h1R : (1 : ℝ) ≤ lam := by exact_mod_cast h1
  have hpos : (0 : ℝ) < lam := by linarith
  have hq : (0 : ℝ) < P.q lam (population lam) := by
    exact_mod_cast (hP.1 lam (population lam) (hPop lam)).1.pos
  have hp : (0 : ℝ) < (lam : ℝ) ^ exponent := Real.rpow_pos_of_pos hpos exponent
  have hb := hN lam ((le_max_left _ _).trans hlam) (population lam) (hPop lam)
  have hex : (lam : ℝ) ^ exponent ≤ (lam : ℝ) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1R hk
  rw [Real.rpow_neg hpos.le, ← one_div]
  apply (le_div_iff₀ hp).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hq).mpr
  rw [one_mul]
  calc
    _ ≤ ((lam : ℝ) * (4 * P.B lam (population lam) + 2)) * (lam : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hex (by positivity)
    _ ≤ _ := by
      calc
        _ = (lam : ℝ)^k * lam * (4 * P.B lam (population lam) + 2) := by ring
        _ ≤ _ := hb

/-- Complete adaptive Hybrid 8 to Hybrid 9 transition for both experiments.
The encoded challenge differs from uniform negligibly; pointwise blindness
allows the independently uniform garbled challenge to replace it. -/
theorem _root_.solution (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (F : SEPRF) (G : Garb) (hG : G.IsBlindGarb)
    (payload : Bool) (A : RestrictedDec.Adversary) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsMiddleHybrid P K sC H F G payload A lam
          (fun N _ _ _ _ => ppsUniformFourBlocks P lam N)) true).toReal -
        ((ppsHybrid910 P K sC H F G payload false A lam) true).toReal| := by
  refine ⟨fun _ => abs_nonneg _, ?_⟩
  intro exponent hexp
  obtain ⟨p,hp⟩ := pps_output_field_count_polynomial P c hP A
  obtain ⟨start,hStart⟩ := (polynomial_times_inverse_pow_two_negligible p).2 exponent hexp
  refine ⟨max 1 start, ?_⟩
  intro lam hlam
  have hPos : 1 ≤ lam := (le_max_left _ _).trans hlam
  let rate : ℝ := ((p.eval lam : ℕ) : ℝ) * ((2 : ℝ)^lam)⁻¹
  have hRate : 0 ≤ rate := by dsimp only [rate]; positivity
  have hSize (r : Str × Str) (hr : r ∈ (A.activate lam [] (BeyondDS.tup [])).support) :
      let N := decBin ((BeyondDS.untup r.2).getD 0 [])
      1 ≤ N → (((Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal ((2:ℝ)^lam)⁻¹) ≤ ENNReal.ofReal rate := by
    dsimp only
    intro hN
    dsimp only [rate]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    gcongr
    exact Nat.cast_le.mpr (hp lam r hr hN)
  have hs := pps_hybrid8_hybrid9_bounds P c hP K sC hK H F G hG payload A lam hPos _
    hSize
  exact (real_abs_le_of_probability_bounds _ _ hRate hs.1 hs.2).trans
    (hStart lam ((le_max_right _ _).trans hlam))

end PPSLattice

#print axioms solution
