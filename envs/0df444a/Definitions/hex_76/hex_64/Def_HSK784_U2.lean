-- Prove2me | Definitions.hex_76.hex_64.Def_HSK784_U2
-- name    : HSK784_U2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T08:21:55.418186+00:00
-- url     : https://prove2.me/theorems/76647f69-ba16-5362-9b1a-31fc755cd55d
-- title:
--   d-Hitting Set element kernel: proof library unit U2
-- statement:
--   Library unit `HSK784_U2` of the machine-checked proof of Theorem 1.1 of Sheng–Xiao, *A Near-Linear Element-Kernel for d-Hitting Set*: the pure kernelization function (core-rule kernel, greedy packing, two-level hashing, the CNF $\Phi_F$ and the variable-pair reduction), its correctness and size analysis (Lemmas 2.2, 2.4, 3.2, 4.2–4.5), its polynomial-time computability, and its implementation on the log-cost RAM with fair coins (structured-command compiler, bootstrap/preprocessing, multitape Turing machine simulator, output decoder). The unit consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   Sheng–Xiao, A Near-Linear Element-Kernel for d-Hitting Set (STOC 2027 #784, mission resources), Theorem 1.1 and Sections 2-4

import Definitions.hex_a7.hex_8b.Def_HSK784_U0
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool

section
open HSElemKernel Turing.MultiTapeTM
namespace HSK
def preF (d : ℕ) (L : List ℕ) : ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ) :=
  let k := L.getD 1 0
  let S0 := (parseBlocks (L.getD 0 0) (L.drop 2)).map (List.take d)
  let S1n := relabel (kernel d k S0)
  (k, S1n.1, S1n.2, gpack S1n.1)
def phiR (d : ℕ) (q : List Bool × ℕ × List (List ℕ) × ℕ × List ℕ) :
    ℕ × List (List (ℕ × Bool)) :=
  let coins := q.1
  let k := q.2.1
  let S1 := q.2.2.1
  let n1 := q.2.2.2.1
  let X := q.2.2.2.2
  let n1' := min n1 (S1.map List.length).sum
  let k' := min k n1'
  let y : Lay := ⟨X.length, Nat.size n1', k'⟩
  (y.N, phi y coins X (S1.map (List.take d)))
def outR (p : ℕ × List (List (ℕ × Bool))) : List ℕ :=
  instCode (2 * p.1) p.1 (pairSets p.1 p.2)
def branchR (d : ℕ) (coins : List Bool) (q : ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ)) :
    List ℕ :=
  if q.2.2.1 ≤ q.1 then (if [] ∈ q.2.1 then noCode else yesCode)
  else if q.1 < q.2.2.2.2 then noCode
  else outR (phiR d (coins, q.1, q.2.1, q.2.2.1, q.2.2.2.1))
def encPre : ℕ × List (List ℕ) × ℕ × (List ℕ × ℕ) ↪ List Bool :=
  encPair encNat (encPair (encList (encList encNat)) (encPair encNat (encPair (encList encNat) encNat)))
def encPhiIn : List Bool × ℕ × List (List ℕ) × ℕ × List ℕ ↪ List Bool :=
  encPair encBits (encPair encNat (encPair (encList (encList encNat)) (encPair encNat (encList encNat))))
def encPhiOut : ℕ × List (List (ℕ × Bool)) ↪ List Bool :=
  encPair encUnary (encList (encList (encPair encNat encBool)))
end HSK

end

section
open HSElemKernel Turing.MultiTapeTM MeasureTheory
open scoped ENNReal
namespace HSK
theorem step_congr_tape (P : TimeSpaceMA.Program) (τ τ' : ℕ → Bool) (st : TimeSpaceMA.State)
    (h : τ st.cursor = τ' st.cursor) : P.step τ st = P.step τ' st := by
  simp only [TimeSpaceMA.Program.step, h]
theorem step_cursor_le (P : TimeSpaceMA.Program) (τ : ℕ → Bool) (st : TimeSpaceMA.State) :
    (P.step τ st).cursor ≤ st.cursor + 1 := by
  unfold TimeSpaceMA.Program.step
  split_ifs
  · omega
  · split <;> simp
theorem run_cursor_le (P : TimeSpaceMA.Program) (mem : ℕ → ℕ) (τ : ℕ → Bool) (n : ℕ) :
    (SoftmaxAttnFD.run P mem τ n).cursor ≤ n := by
  induction n with
  | zero => simp [SoftmaxAttnFD.run, TimeSpaceMA.State.init]
  | succ n ih =>
    have h := step_cursor_le P τ (SoftmaxAttnFD.run P mem τ n)
    have e : SoftmaxAttnFD.run P mem τ (n + 1) = P.step τ (SoftmaxAttnFD.run P mem τ n) := by
      simp only [SoftmaxAttnFD.run, Function.iterate_succ_apply']
    rw [e]; omega
theorem run_congr (P : TimeSpaceMA.Program) (mem : ℕ → ℕ) (τ τ' : ℕ → Bool) (T : ℕ)
    (h : ∀ i < T, τ i = τ' i) : ∀ n ≤ T, SoftmaxAttnFD.run P mem τ n = SoftmaxAttnFD.run P mem τ' n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have e : ∀ σ, SoftmaxAttnFD.run P mem σ (n + 1) = P.step σ (SoftmaxAttnFD.run P mem σ n) := by
      intro σ; simp only [SoftmaxAttnFD.run, Function.iterate_succ_apply']
    rw [e, e, ih (by omega)]
    apply step_congr_tape
    have := run_cursor_le P mem τ' n
    exact h _ (by omega)
theorem measurableSet_of_dep (T : ℕ) (Φ : (ℕ → Bool) → Prop)
    (h : ∀ τ τ', (∀ i < T, τ i = τ' i) → (Φ τ ↔ Φ τ')) : MeasurableSet {τ | Φ τ} := by
  let g : (ℕ → Bool) → (Fin T → Bool) := fun τ i => τ i
  let ext : (Fin T → Bool) → (ℕ → Bool) := fun w i => if hi : i < T then w ⟨i, hi⟩ else false
  have hg : Measurable g := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have hset : {τ | Φ τ} = g ⁻¹' {w | Φ (ext w)} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    apply h
    intro i hi
    simp [ext, g, hi]
  rw [hset]
  exact hg (Set.toFinite _).measurableSet
open Classical in
theorem measurableSet_firstHalt {α : Type*} (P : TimeSpaceMA.Program) (mem : ℕ → ℕ)
    (f : TimeSpaceMA.State → α) (d : α) (S : Set α) :
    MeasurableSet {τ : ℕ → Bool |
      (if h : ∃ T, (SoftmaxAttnFD.run P mem τ T).halted = true then
        f (SoftmaxAttnFD.run P mem τ (Nat.find h)) else d) ∈ S} := by
  have hset : {τ : ℕ → Bool |
      (if h : ∃ T, (SoftmaxAttnFD.run P mem τ T).halted = true then
        f (SoftmaxAttnFD.run P mem τ (Nat.find h)) else d) ∈ S} =
      (⋃ T, {τ | (SoftmaxAttnFD.run P mem τ T).halted = true ∧
          (∀ t < T, ¬ (SoftmaxAttnFD.run P mem τ t).halted = true) ∧
          f (SoftmaxAttnFD.run P mem τ T) ∈ S}) ∪
        ((⋃ T, {τ | (SoftmaxAttnFD.run P mem τ T).halted = true})ᶜ ∩ {_τ | d ∈ S}) := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff]
    split_ifs with h
    · constructor
      · intro hs
        exact Or.inl ⟨Nat.find h, Nat.find_spec h, fun t ht => Nat.find_min h ht, hs⟩
      · rintro (⟨T, hT, hmin, hs⟩ | ⟨hno, _⟩)
        · have : Nat.find h = T := (Nat.find_eq_iff h).2 ⟨hT, hmin⟩
          rw [this]; exact hs
        · exact absurd h hno
    · constructor
      · intro hs; exact Or.inr ⟨h, hs⟩
      · rintro (⟨T, hT, _, _⟩ | ⟨_, hs⟩)
        · exact absurd ⟨T, hT⟩ h
        · exact hs
  rw [hset]
  refine MeasurableSet.union (MeasurableSet.iUnion fun T => ?_)
    (MeasurableSet.inter (MeasurableSet.compl (MeasurableSet.iUnion fun T => ?_))
      (MeasurableSet.const _))
  · apply measurableSet_of_dep T
    intro τ τ' hτ
    have hr := run_congr P mem τ τ' T hτ
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by rw [← hr T le_rfl]; exact h1, fun t ht => ?_, by rw [← hr T le_rfl]; exact h3⟩
      rw [← hr t ht.le]; exact h2 t ht
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by rw [hr T le_rfl]; exact h1, fun t ht => ?_, by rw [hr T le_rfl]; exact h3⟩
      rw [hr t ht.le]; exact h2 t ht
  · apply measurableSet_of_dep T
    intro τ τ' hτ
    rw [run_congr P mem τ τ' T hτ T le_rfl]
theorem measurable_cost (P : TimeSpaceMA.Program) (mem : ℕ → ℕ) :
    Measurable (SoftmaxAttnFD.cost P mem) := by
  intro s _
  exact measurableSet_firstHalt P mem (fun st => ((st.work : ℕ) : ℝ≥0∞)) ⊤ s
theorem measurableSet_event (P : TimeSpaceMA.Program) (mem : ℕ → ℕ) (Q : (ℕ → ℕ) → Prop) :
    MeasurableSet {τ : ℕ → Bool | SoftmaxAttnFD.cost P mem τ < ⊤ ∧
      Q (SoftmaxAttnFD.final P mem τ)} := by
  classical
  have h := measurableSet_firstHalt P mem (fun st => (some st.mem : Option (ℕ → ℕ))) none
    {o | ∃ m, o = some m ∧ Q m}
  convert h using 1
  ext τ
  simp only [Set.mem_ofPred_eq, SoftmaxAttnFD.cost, SoftmaxAttnFD.final]
  split_ifs with hh
  · simp
  · simp
theorem coinTape_map_prefix (R : ℕ) :
    SoftmaxAttnFD.coinTape.map (fun τ : ℕ → Bool => fun i : Fin R => τ i) =
      Measure.pi fun _ : Fin R => (PMF.uniformOfFintype Bool).toMeasure := by
  have hg : Measurable (fun τ : ℕ → Bool => fun i : Fin R => τ i) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  symm
  refine Measure.pi_eq fun t _ => ?_
  rw [Measure.map_apply hg (MeasurableSet.univ_pi fun i => (Set.toFinite _).measurableSet)]
  have hpre : (fun τ : ℕ → Bool => fun i : Fin R => τ i) ⁻¹' Set.pi Set.univ t =
      Set.pi (↑(Finset.range R)) (fun i => if hi : i < R then t ⟨i, hi⟩ else Set.univ) := by
    ext τ
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_range,
      Set.mem_Iio]
    constructor
    · intro hτ i hi
      rw [dif_pos hi]; exact hτ ⟨i, hi⟩
    · intro hτ i
      have := hτ i i.2
      rw [dif_pos i.2] at this; exact this
  rw [hpre, SoftmaxAttnFD.coinTape]
  rw [Measure.infinitePi_pi _ (fun i _ => (Set.toFinite _).measurableSet)]
  rw [← Fin.prod_univ_eq_prod_range]
  simp
open Classical in
theorem coinTape_prefix (R : ℕ) (G : List Bool → Prop) :
    SoftmaxAttnFD.coinTape {τ | G (coinsOf τ R)} =
      ((Finset.univ.filter fun w : Fin R → Bool => G (List.ofFn w)).card : ℝ≥0∞) / 2 ^ R := by
  have hg : Measurable (fun τ : ℕ → Bool => fun i : Fin R => τ i) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have hco : ∀ τ : ℕ → Bool, coinsOf τ R = List.ofFn (fun i : Fin R => τ i) := by
    intro τ
    apply List.ext_getElem
    · simp [coinsOf]
    · intro n h1 h2
      simp [coinsOf]
  have hset : {τ : ℕ → Bool | G (coinsOf τ R)} =
      (fun τ : ℕ → Bool => fun i : Fin R => τ i) ⁻¹'
        ↑(Finset.univ.filter fun w : Fin R → Bool => G (List.ofFn w)) := by
    ext τ; simp [hco]
  rw [hset, ← Measure.map_apply hg (Set.toFinite _).measurableSet, coinTape_map_prefix,
    ← sum_measure_singleton]
  have hs : ∀ w : Fin R → Bool,
      (Measure.pi fun _ : Fin R => (PMF.uniformOfFintype Bool).toMeasure) {w} = (2 ^ R)⁻¹ := by
    intro w
    rw [← Set.univ_pi_singleton, Measure.pi_pi]
    simp [ENNReal.inv_pow]
  simp only [hs, Finset.sum_const, nsmul_eq_mul]
  rw [div_eq_mul_inv]
instance coinTape_isProbabilityMeasure : IsProbabilityMeasure SoftmaxAttnFD.coinTape := by
  unfold SoftmaxAttnFD.coinTape; infer_instance
theorem lintegral_cost_le (P : TimeSpaceMA.Program) (mem : ℕ → ℕ) (b : ℝ)
    (h : ∀ τ, SoftmaxAttnFD.cost P mem τ ≤ ENNReal.ofReal b) :
    ∫⁻ τ, SoftmaxAttnFD.cost P mem τ ∂SoftmaxAttnFD.coinTape ≤ ENNReal.ofReal b := by
  refine (lintegral_mono h).trans ?_
  simp
end HSK

end

section
namespace HSK.RAM
open TimeSpaceMA
def upd (s : St) (a v : ℕ) : St := ⟨Function.update s.mem a v, s.cur⟩
theorem upd_mem (s : St) (a v b : ℕ) : (upd s a v).mem b = if b = a then v else s.mem b := by
  simp only [upd, Function.update_apply]
theorem upd_eq (s : St) (a v : ℕ) : (upd s a v).mem a = v := by simp [upd_mem]
theorem upd_ne (s : St) {a b : ℕ} (v : ℕ) (h : b ≠ a) : (upd s a v).mem b = s.mem b := by
  simp [upd_mem, h]
def Cmd.wt : Cmd → ℕ
  | .skip => 0
  | .op _ => 1
  | .seq a b => a.wt + b.wt
  | .ite _ _ a b => max a.wt b.wt + 2
  | .loop _ _ _ => 0
def cu (J V : ℕ) : ℕ := 7 * (V.size + J + 1)
def EW (τ : ℕ → Bool) (J V : ℕ) (c : Cmd) (s t : St) : Prop :=
  ∃ k, Exec τ J c s t k ∧ k ≤ c.wt * cu J V
section EWlemmas
variable {τ : ℕ → Bool} {J V : ℕ}
theorem sz {x : ℕ} (h : x ≤ V) : x.size ≤ V.size := Nat.size_le_size h
theorem EW.skip (s : St) : EW τ J V .skip s s := ⟨0, Exec.skip s, by simp [Cmd.wt]⟩
theorem EW.seq {a b : Cmd} {s m t : St} (h1 : EW τ J V a s m) (h2 : EW τ J V b m t) :
    EW τ J V (.seq a b) s t := by
  obtain ⟨k1, e1, c1⟩ := h1
  obtain ⟨k2, e2, c2⟩ := h2
  exact ⟨_, Exec.seq e1 e2, by simp only [Cmd.wt, add_mul]; omega⟩
theorem jc_le {s : St} {x y : ℕ} (hx : x ≤ V) (hy : y ≤ V) (hmx : s.mem x ≤ V)
    (hmy : s.mem y ≤ V) : jc J s x y ≤ cu J V := by
  unfold jc cu
  have := sz hx; have := sz hy; have := sz hmx; have := sz hmy
  omega
theorem EW.iteT {x y : ℕ} {a b : Cmd} {s t : St} (hc : s.mem x ≤ s.mem y) (hx : x ≤ V)
    (hy : y ≤ V) (hmx : s.mem x ≤ V) (hmy : s.mem y ≤ V) (h : EW τ J V a s t) :
    EW τ J V (.ite x y a b) s t := by
  obtain ⟨k, e, c⟩ := h
  refine ⟨_, Exec.iteT hc e, ?_⟩
  have h1 := jc_le (J := J) (s := s) hx hy hmx hmy
  have h2 : a.wt ≤ max a.wt b.wt := le_max_left _ _
  have h3 := Nat.mul_le_mul_right (cu J V) h2
  simp only [Cmd.wt, add_mul]; omega
theorem EW.iteF {x y : ℕ} {a b : Cmd} {s t : St} (hc : ¬ s.mem x ≤ s.mem y) (hx : x ≤ V)
    (hy : y ≤ V) (hmx : s.mem x ≤ V) (hmy : s.mem y ≤ V) (ht : t.mem 0 ≤ V)
    (h : EW τ J V b s t) : EW τ J V (.ite x y a b) s t := by
  obtain ⟨k, e, c⟩ := h
  refine ⟨_, Exec.iteF hc e, ?_⟩
  have h1 := jc_le (J := J) (s := s) hx hy hmx hmy
  have h1' := jc_le (J := J) (s := t) (Nat.zero_le V) (Nat.zero_le V) ht ht
  have h2 : b.wt ≤ max a.wt b.wt := le_max_right _ _
  have h3 := Nat.mul_le_mul_right (cu J V) h2
  simp only [Cmd.wt, add_mul]; omega
theorem EW.const {d c : ℕ} (s : St) (hd : d ≤ V) (hc : c ≤ V) :
    EW τ J V (.op (.const d c)) s (upd s d c) := by
  refine ⟨_, Exec.op (i := .const d c) s trivial, ?_⟩
  have := sz hd; have := sz hc
  show 1 + d.size + c.size ≤ 1 * (7 * (V.size + J + 1))
  omega
theorem EW.add {d a b : ℕ} (s : St) (hd : d ≤ V) (ha : a ≤ V) (hb : b ≤ V)
    (hv : s.mem a + s.mem b ≤ V) :
    EW τ J V (.op (.add d a b)) s (upd s d (s.mem a + s.mem b)) := by
  refine ⟨_, Exec.op (i := .add d a b) s trivial, ?_⟩
  have := sz hd; have := sz ha; have := sz hb; have := sz hv
  have := sz (V := V) (x := s.mem a) (by omega); have := sz (V := V) (x := s.mem b) (by omega)
  show 1 + d.size + a.size + b.size + (s.mem a).size + (s.mem b).size + (s.mem a + s.mem b).size
    ≤ 1 * (7 * (V.size + J + 1))
  omega
theorem EW.monus {d a b : ℕ} (s : St) (hd : d ≤ V) (ha : a ≤ V) (hb : b ≤ V)
    (hu : s.mem a ≤ V) (hv : s.mem b ≤ V) :
    EW τ J V (.op (.monus d a b)) s (upd s d (s.mem a - s.mem b)) := by
  refine ⟨_, Exec.op (i := .monus d a b) s trivial, ?_⟩
  have := sz hd; have := sz ha; have := sz hb; have := sz hu; have := sz hv
  have := sz (V := V) (x := s.mem a - s.mem b) (by omega)
  show 1 + d.size + a.size + b.size + (s.mem a).size + (s.mem b).size + (s.mem a - s.mem b).size
    ≤ 1 * (7 * (V.size + J + 1))
  omega
theorem EW.load {d a : ℕ} (s : St) (hd : d ≤ V) (ha : a ≤ V) (hu : s.mem a ≤ V)
    (hv : s.mem (s.mem a) ≤ V) :
    EW τ J V (.op (.load d a)) s (upd s d (s.mem (s.mem a))) := by
  refine ⟨_, Exec.op (i := .load d a) s trivial, ?_⟩
  have := sz hd; have := sz ha; have := sz hu; have := sz hv
  show 1 + d.size + a.size + (s.mem a).size + (s.mem (s.mem a)).size
    ≤ 1 * (7 * (V.size + J + 1))
  omega
theorem EW.store {a b : ℕ} (s : St) (ha : a ≤ V) (hb : b ≤ V) (hu : s.mem a ≤ V)
    (hv : s.mem b ≤ V) :
    EW τ J V (.op (.store a b)) s (upd s (s.mem a) (s.mem b)) := by
  refine ⟨_, Exec.op (i := .store a b) s trivial, ?_⟩
  have := sz ha; have := sz hb; have := sz hu; have := sz hv
  show 1 + a.size + b.size + (s.mem a).size + (s.mem b).size
    ≤ 1 * (7 * (V.size + J + 1))
  omega
end EWlemmas
theorem size_le_of_le {x c A B : ℕ} (h : x ≤ c * (A + B + 1)) :
    x.size ≤ c.size + A.size + B.size + 1 := by
  rw [Nat.size_le]
  have hA : A < 2 ^ A.size := Nat.lt_size_self A
  have hB : B < 2 ^ B.size := Nat.lt_size_self B
  have hc : c < 2 ^ c.size := Nat.lt_size_self c
  have h1 : 2 ^ A.size ≤ 2 ^ (A.size + B.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ B.size ≤ 2 ^ (A.size + B.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : A + B + 1 ≤ 2 ^ (A.size + B.size + 1) := by rw [pow_succ]; omega
  have h4 : c * (A + B + 1) ≤ c * 2 ^ (A.size + B.size + 1) := Nat.mul_le_mul_left _ h3
  have h5 : c * 2 ^ (A.size + B.size + 1) < 2 ^ c.size * 2 ^ (A.size + B.size + 1) :=
    Nat.mul_lt_mul_of_pos_right hc (by positivity)
  rw [← pow_add] at h5
  have : c.size + (A.size + B.size + 1) = c.size + A.size + B.size + 1 := by ring
  rw [this] at h5
  omega
def symCode : Option Bool → ℕ
  | none => 0
  | some b => b.toNat + 1
theorem symCode_le (o : Option Bool) : symCode o ≤ 2 := by
  cases o with
  | none => simp [symCode]
  | some b => cases b <;> simp [symCode]
def zz (p : ℤ) : ℕ := if 0 ≤ p then 2 * p.toNat else 2 * (-p).toNat - 1
theorem zz_inj {p q : ℤ} (h : zz p = zz q) : p = q := by
  unfold zz at h; split_ifs at h <;> omega
theorem zz_le {p : ℤ} {B : ℕ} (h1 : -(B : ℤ) ≤ p) (h2 : p ≤ B) : zz p ≤ 2 * B := by
  unfold zz; split_ifs <;> omega
def cellA (kk TB i : ℕ) (p : ℤ) : ℕ := TB + i + (kk + 1) * zz p
def outA (kk TB j : ℕ) : ℕ := TB + (kk + 1) * j + kk
theorem stride_inj {kk i j a b : ℕ} (hi : i ≤ kk) (hj : j ≤ kk)
    (h : i + (kk + 1) * a = j + (kk + 1) * b) : i = j ∧ a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have : (kk + 1) * (a + 1) ≤ (kk + 1) * b := Nat.mul_le_mul_left _ hab
    rw [Nat.mul_succ] at this; omega
  · subst hab; omega
  · have : (kk + 1) * (b + 1) ≤ (kk + 1) * a := Nat.mul_le_mul_left _ hab
    rw [Nat.mul_succ] at this; omega
theorem cellA_inj {kk TB i j : ℕ} {p q : ℤ} (hi : i < kk) (hj : j < kk)
    (h : cellA kk TB i p = cellA kk TB j q) : i = j ∧ p = q := by
  unfold cellA at h
  have := stride_inj (kk := kk) (i := i) (j := j) (a := zz p) (b := zz q) (by omega) (by omega)
    (by omega)
  exact ⟨this.1, zz_inj this.2⟩
theorem cellA_ne_outA {kk TB i j : ℕ} {p : ℤ} (hi : i < kk) : cellA kk TB i p ≠ outA kk TB j := by
  intro h
  unfold cellA outA at h
  have := stride_inj (kk := kk) (i := i) (j := kk) (a := zz p) (b := j) (by omega) le_rfl
    (by omega)
  omega
theorem outA_inj {kk TB j j' : ℕ} (h : outA kk TB j = outA kk TB j') : j = j' := by
  unfold outA at h
  exact (stride_inj (kk := kk) (i := kk) (j := kk) (a := j) (b := j') le_rfl le_rfl
    (by omega)).2
def Free (kk a : ℕ) : Prop := (70 ≤ a ∧ a ≤ 73) ∨ (80 ≤ a ∧ a < 80 + 5 * kk ∧ 2 ≤ (a - 80) % 5)
section Rel
variable {kk : ℕ} {State : Type} [Fintype State]
structure Rel (u : List Bool) (IB TB : ℕ) (cfg : Turing.Cfg kk Bool State u) (s : St) : Prop where
  m0 : s.mem 0 = 0
  m1 : s.mem 1 = IB
  m2 : s.mem 2 = u.length
  m3 : s.mem 3 = TB
  inp : ∀ j < u.length, s.mem (IB + j) = (u[j]!).toNat
  one : s.mem 64 = 1
  run : s.mem 65 = if cfg.state = none then 0 else 1
  st : ∀ q, cfg.state = some q → s.mem 66 = (Fintype.equivFin State q).val
  ipos : s.mem 68 = cfg.inputPos.val
  out : s.mem 4 = cfg.output.length
  oaddr : s.mem 69 = outA kk TB cfg.output.length
  pp : ∀ i : Fin kk, s.mem (80 + 5 * i.val) = (cfg.workTapePos i).toNat
  np : ∀ i : Fin kk, s.mem (81 + 5 * i.val) = (-cfg.workTapePos i).toNat
  tape : ∀ (i : Fin kk) (p : ℤ), s.mem (cellA kk TB i p) = symCode (cfg.workTapes i p)
  outc : ∀ j < cfg.output.length, s.mem (outA kk TB j) = (cfg.output[j]!).toNat
def Lay (kk : ℕ) (u : List Bool) (IB TB : ℕ) : Prop := 80 + 5 * kk ≤ IB ∧ IB + u.length < TB
theorem Rel.frame {u : List Bool} {IB TB : ℕ} {cfg : Turing.Cfg kk Bool State u} {s t : St}
    (hL : Lay kk u IB TB) (h : Rel u IB TB cfg s) (hf : ∀ a, ¬ Free kk a → t.mem a = s.mem a) :
    Rel u IB TB cfg t := by
  obtain ⟨hL1, hL2⟩ := hL
  have nf : ∀ a, (a < 70 ∨ (73 < a ∧ a < 80) ∨ 80 + 5 * kk ≤ a ∨
      (80 ≤ a ∧ (a - 80) % 5 < 2)) → t.mem a = s.mem a := by
    intro a ha; apply hf; unfold Free; omega
  have big : ∀ a, IB ≤ a → t.mem a = s.mem a := fun a ha => nf a (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nf 0 (by omega)]; exact h.m0
  · rw [nf 1 (by omega)]; exact h.m1
  · rw [nf 2 (by omega)]; exact h.m2
  · rw [nf 3 (by omega)]; exact h.m3
  · intro j hj; rw [big _ (by omega)]; exact h.inp j hj
  · rw [nf 64 (by omega)]; exact h.one
  · rw [nf 65 (by omega)]; exact h.run
  · intro q hq; rw [nf 66 (by omega)]; exact h.st q hq
  · rw [nf 68 (by omega)]; exact h.ipos
  · rw [nf 4 (by omega)]; exact h.out
  · rw [nf 69 (by omega)]; exact h.oaddr
  · intro i; rw [nf _ (by omega)]; exact h.pp i
  · intro i; rw [nf _ (by omega)]; exact h.np i
  · intro i p; rw [big _ (by unfold cellA; omega)]; exact h.tape i p
  · intro j hj; rw [big _ (by unfold outA; omega)]; exact h.outc j hj
end Rel
end HSK.RAM

end

section
open HSElemKernel
namespace HSK
namespace ES
open EB
lemma lsum_flatMap_range (f : ℕ → ℕ) (g : ℕ → List ℕ) : ∀ n : ℕ,
    (((List.range n).flatMap g).map f).sum = ∑ c ∈ Finset.range n, ((g c).map f).sum
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append,
      lsum_flatMap_range f g n, Finset.sum_range_succ]
    simp
section
variable (y : Lay) (a : ℕ → Bool)
lemma chain_W (hch : ∀ cl ∈ y.chainCls, ∃ l ∈ cl, a l.1 = l.2) (c : ℕ) (hc : c < y.B) :
    ∃ r < y.t, a (y.vW c r) = true := by
  by_contra hno
  push Not at hno
  have ht : 1 ≤ y.t := by simp [Lay.t, tt]
  have mem0 : [(y.vY c 0, false), (y.vW c 0, true)] ∈ y.chainCls :=
    List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc,
      List.mem_append_left _ (List.mem_cons_self ..)⟩
  have memr : ∀ r < y.t - 1,
      [(y.vY c (r + 1), false), (y.vY c r, true), (y.vW c (r + 1), true)] ∈ y.chainCls :=
    fun r hr => List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc,
      List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩))⟩
  have memt : [(y.vY c (y.t - 1), true)] ∈ y.chainCls :=
    List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc,
      List.mem_append_right _ (List.mem_singleton_self _)⟩
  have hY : ∀ r < y.t, a (y.vY c r) = false := by
    intro r
    induction r with
    | zero =>
      intro _
      have h := hch _ mem0
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left] at h
      rcases h with h | h
      · exact h
      · exact absurd h (hno 0 ht)
    | succ r ih =>
      intro hr
      have h := hch _ (memr r (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left] at h
      rcases h with h | h | h
      · exact h
      · rw [ih (by omega)] at h; exact absurd h (by simp)
      · exact absurd h (hno _ hr)
  have h := hch _ memt
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left] at h
  rw [hY _ (by omega)] at h
  exact absurd h (by simp)
lemma cnt_sum (hcnt : ∀ cl ∈ y.cntCls, ∃ l ∈ cl, a l.1 = l.2) :
    ∑ i ∈ Finset.range y.M0, (a (y.xs.getD i 0)).toNat ≤ y.k := by
  have hkp : y.k < 2 ^ y.p := Nat.lt_size_self _
  have h0 : ∑ β ∈ Finset.range y.p, (a (y.vCB 0 β)).toNat * 2 ^ β = 2 ^ y.p - 1 - y.k := by
    have e : ∀ β ∈ Finset.range y.p, (a (y.vCB 0 β)).toNat * 2 ^ β =
        ((2 ^ y.p - 1 - y.k).testBit β).toNat * 2 ^ β := by
      intro β hβ
      have hm : [(y.vCB 0 β, (2 ^ y.p - 1 - y.k).testBit β)] ∈ y.cntCls :=
        List.mem_append_left _ (List.mem_map.mpr ⟨β, List.mem_range.mpr
          (Finset.mem_range.mp hβ), rfl⟩)
      have h := hcnt _ hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left] at h
      rw [h]
    rw [Finset.sum_congr rfl e, bits_sum _ _ (by omega)]
  have hstep : ∀ i < y.M0, ∑ β ∈ Finset.range y.p, (a (y.vCB (i + 1) β)).toNat * 2 ^ β =
      ∑ β ∈ Finset.range y.p, (a (y.vCB i β)).toNat * 2 ^ β + (a (y.xs.getD i 0)).toNat := by
    intro i hi
    have memi : ∀ cl, cl ∈ ([[(y.vCC i 0, false), (y.xs.getD i 0, true)],
        [(y.vCC i 0, true), (y.xs.getD i 0, false)]] ++
        ((List.range y.p).flatMap fun β =>
          [[(y.vCB (i + 1) β, false), (y.vCB i β, true), (y.vCC i β, true)],
           [(y.vCB (i + 1) β, false), (y.vCB i β, false), (y.vCC i β, false)],
           [(y.vCB (i + 1) β, true), (y.vCB i β, false), (y.vCC i β, true)],
           [(y.vCB (i + 1) β, true), (y.vCB i β, true), (y.vCC i β, false)],
           [(y.vCC i (β + 1), false), (y.vCB i β, true)],
           [(y.vCC i (β + 1), false), (y.vCC i β, true)],
           [(y.vCC i (β + 1), true), (y.vCB i β, false), (y.vCC i β, false)]]) ++
        [[(y.vCC i y.p, false)]]) → cl ∈ y.cntCls :=
      fun cl h => List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, h⟩)
    have hc0 : a (y.vCC i 0) = a (y.xs.getD i 0) := by
      have h1 := hcnt _ (memi _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_self ..))))
      have h2 := hcnt _ (memi _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left] at h1 h2
      cases h3 : a (y.vCC i 0) <;> cases h4 : a (y.xs.getD i 0) <;> simp_all
    have htop : a (y.vCC i y.p) = false := by
      have h := hcnt _ (memi _ (List.mem_append_right _ (List.mem_singleton_self _)))
      simpa using h
    have hT : ∀ β < y.p, a (y.vCB (i + 1) β) = xor (a (y.vCB i β)) (a (y.vCC i β)) ∧
        a (y.vCC i (β + 1)) = (a (y.vCB i β) && a (y.vCC i β)) := by
      intro β hβ
      have mb : ∀ cl, cl ∈ [[(y.vCB (i + 1) β, false), (y.vCB i β, true), (y.vCC i β, true)],
           [(y.vCB (i + 1) β, false), (y.vCB i β, false), (y.vCC i β, false)],
           [(y.vCB (i + 1) β, true), (y.vCB i β, false), (y.vCC i β, true)],
           [(y.vCB (i + 1) β, true), (y.vCB i β, true), (y.vCC i β, false)],
           [(y.vCC i (β + 1), false), (y.vCB i β, true)],
           [(y.vCC i (β + 1), false), (y.vCC i β, true)],
           [(y.vCC i (β + 1), true), (y.vCB i β, false), (y.vCC i β, false)]] →
          ∃ l ∈ cl, a l.1 = l.2 := fun cl h => hcnt _ (memi _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨β, List.mem_range.mpr hβ, h⟩))))
      have h1 := mb [(y.vCB (i + 1) β, false), (y.vCB i β, true), (y.vCC i β, true)] (by simp)
      have h2 := mb [(y.vCB (i + 1) β, false), (y.vCB i β, false), (y.vCC i β, false)] (by simp)
      have h3 := mb [(y.vCB (i + 1) β, true), (y.vCB i β, false), (y.vCC i β, true)] (by simp)
      have h4 := mb [(y.vCB (i + 1) β, true), (y.vCB i β, true), (y.vCC i β, false)] (by simp)
      have h5 := mb [(y.vCC i (β + 1), false), (y.vCB i β, true)] (by simp)
      have h6 := mb [(y.vCC i (β + 1), false), (y.vCC i β, true)] (by simp)
      have h7 := mb [(y.vCC i (β + 1), true), (y.vCB i β, false), (y.vCC i β, false)] (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left] at h1 h2 h3 h4 h5 h6 h7
      exact tseitin _ _ _ _ h1 h2 h3 h4 h5 h6 h7
    have hs := step_sum (fun β => a (y.vCB i β)) (fun β => a (y.vCC i β))
      (fun β => a (y.vCB (i + 1) β)) y.p (fun β hβ => (hT β hβ).1) (fun β hβ => (hT β hβ).2)
    simp only [htop, hc0, Bool.toNat_false, zero_mul, add_zero] at hs
    exact hs
  have hall : ∀ i ≤ y.M0, ∑ β ∈ Finset.range y.p, (a (y.vCB i β)).toNat * 2 ^ β =
      2 ^ y.p - 1 - y.k + ∑ i' ∈ Finset.range i, (a (y.xs.getD i' 0)).toNat := by
    intro i
    induction i with
    | zero => intro _; simp [h0]
    | succ i ih =>
      intro hi
      rw [hstep i (by omega), ih (by omega), Finset.sum_range_succ]; ring
  have hb := bits_le (fun β => a (y.vCB y.M0 β)) y.p
  rw [hall _ le_rfl] at hb
  omega
lemma check_sound (hck : ∀ cl ∈ y.checkCls, ∃ l ∈ cl, a l.1 = l.2) (c r j : ℕ)
    (hc : c < y.B) (hr : r < y.t) (hj : j < y.Q) (hW : a (y.vW c r) = true) :
    (a (y.vP c r j 0) = true → a (y.vA c j) = true) ∧
      ∀ β < y.ℓ, (a (y.vP c r j (2 * β + 1)) = true → a (y.vZ c j β) = false) ∧
        (a (y.vP c r j (2 * β + 2)) = true → a (y.vZ c j β) = true) := by
  have memj : ∀ cl, cl ∈ ([(y.vP c r j 0, false), (y.vW c r, false), (y.vA c j, true)] ::
        (List.range y.ℓ).flatMap fun β =>
          [[(y.vP c r j (2 * β + 1), false), (y.vW c r, false), (y.vZ c j β, false)],
           [(y.vP c r j (2 * β + 2), false), (y.vW c r, false), (y.vZ c j β, true)]]) →
      ∃ l ∈ cl, a l.1 = l.2 :=
    fun cl h => hck _ (List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc,
      List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, List.mem_flatMap.mpr
        ⟨j, List.mem_range.mpr hj, h⟩⟩⟩)
  refine ⟨fun hP => ?_, fun β hβ => ⟨fun hP => ?_, fun hP => ?_⟩⟩
  · have h := memj _ (List.mem_cons_self ..)
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, hP, hW] at h
    simpa using h
  · have h := memj _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨β, List.mem_range.mpr hβ, List.mem_cons_self ..⟩))
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, hP, hW] at h
    simpa using h
  · have h := memj _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨β, List.mem_range.mpr hβ, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, hP, hW] at h
    simpa using h
end
lemma xs_length (y : Lay) : y.xs.length = y.M0 := by
  simp [Lay.xs, Lay.M0, List.length_flatMap]
lemma xs_sum (y : Lay) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range y.M0, f (y.xs.getD i 0) =
      ∑ i ∈ Finset.range y.nX, f i + ∑ c ∈ Finset.range y.B, ∑ j ∈ Finset.range y.Q, f (y.vA c j) := by
  rw [← xs_length, ← lsum_range, map_getD_range]
  unfold Lay.xs
  rw [List.map_append, List.sum_append, lsum_range, lsum_flatMap_range]
  refine congrArg (fun z => (∑ i ∈ Finset.range y.nX, f i) + z)
    (Finset.sum_congr rfl fun c _ => ?_)
  rw [List.map_map, lsum_range]
  exact Finset.sum_congr rfl fun j _ => rfl
open Classical in
theorem sound_gen (X : List ℕ) (ℓ k : ℕ) (S1 : List (List ℕ)) (coins : List Bool)
    (hlt : ∀ A ∈ S1, ∀ x ∈ A, x < 2 ^ ℓ)
    (hsat : satL (phi ⟨X.length, ℓ, k⟩ coins X S1)) : yesL S1 k := by
  set y : Lay := ⟨X.length, ℓ, k⟩ with hy
  obtain ⟨a, ha⟩ := hsat
  have hch : ∀ cl ∈ y.chainCls, ∃ l ∈ cl, a l.1 = l.2 := fun cl h =>
    ha cl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
  have hcnt : ∀ cl ∈ y.cntCls, ∃ l ∈ cl, a l.1 = l.2 := fun cl h =>
    ha cl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
  have hck : ∀ cl ∈ y.checkCls, ∃ l ∈ cl, a l.1 = l.2 := fun cl h =>
    ha cl (List.mem_append_left _ (List.mem_append_right _ h))
  have hht : ∀ cl ∈ S1.flatMap (hitCls y coins X), ∃ l ∈ cl, a l.1 = l.2 := fun cl h =>
    ha cl (List.mem_append_right _ h)
  have ht : 1 ≤ y.t := by simp [Lay.t, tt]
  have hσ : ∀ c, ∃ r, r < y.t ∧ (c < y.B → a (y.vW c r) = true) := by
    intro c
    by_cases hc : c < y.B
    · obtain ⟨r, hr, h⟩ := chain_W y a hch c hc
      exact ⟨r, hr, fun _ => h⟩
    · exact ⟨0, ht, fun h => absurd h hc⟩
  choose σ hσt hσW using hσ
  let D : ℕ → Prop := fun v => ∀ l ∈ opts y coins v, a l.1 = l.2
  have key : ∀ v, D v → a (y.vA (hsh coins k v) (gsh coins k (σ (hsh coins k v)) v)) = true ∧
      ∀ β < ℓ, a (y.vZ (hsh coins k v) (gsh coins k (σ (hsh coins k v)) v) β) = v.testBit β := by
    intro v hD
    have hc : hsh coins k v < y.B := hsh_lt coins k v
    have hj : gsh coins k (σ (hsh coins k v)) v < y.Q := gsh_lt coins k _ v
    have hW := hσW _ hc
    have hcs := check_sound y a hck _ _ _ hc (hσt _) hj hW
    refine ⟨hcs.1 (hD _ (List.mem_flatMap.mpr ⟨σ (hsh coins k v),
      List.mem_range.mpr (hσt _), List.mem_cons_self ..⟩)), fun β hβ => ?_⟩
    have hP := hD _ (List.mem_flatMap.mpr ⟨σ (hsh coins k v),
      List.mem_range.mpr (hσt _), List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨β, List.mem_range.mpr hβ, rfl⟩)⟩)
    simp only at hP
    cases hb : v.testBit β
    · rw [hb, Bool.toNat_false, add_zero] at hP
      exact (hcs.2 β hβ).1 hP
    · rw [hb, Bool.toNat_true] at hP
      exact (hcs.2 β hβ).2 hP
  let Zx : Finset ℕ :=
    (((List.range X.length).filter fun i => a i).map fun i => X.getD i 0).toFinset
  let Zw : Finset ℕ := (S1.flatten.filter fun v => decide (v ∉ X ∧ D v)).toFinset
  let Pset : Finset (ℕ × ℕ) :=
    (Finset.range y.B ×ˢ Finset.range y.Q).filter fun cj => a (y.vA cj.1 cj.2) = true
  have hZw : Zw.card ≤ Pset.card := by
    refine Finset.card_le_card_of_injOn
      (fun v => (hsh coins k v, gsh coins k (σ (hsh coins k v)) v)) ?_ ?_
    · intro v hv
      simp only [Zw, Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hv
      simp only [Pset, Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨⟨hsh_lt coins k v, gsh_lt coins k _ v⟩, (key v hv.2.2).1⟩
    · intro v hv w hw hvw
      simp only [Zw, Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
        List.mem_flatten] at hv hw
      obtain ⟨⟨A, hA, hvA⟩, -, hDv⟩ := hv
      obtain ⟨⟨B', hB', hwB⟩, -, hDw⟩ := hw
      have hv2 := hlt A hA v hvA
      have hw2 := hlt B' hB' w hwB
      simp only [Prod.mk.injEq] at hvw
      obtain ⟨e1, e2⟩ := hvw
      apply Nat.eq_of_testBit_eq
      intro β
      by_cases hβ : β < ℓ
      · have h1 := (key v hDv).2 β hβ
        have h2 := (key w hDw).2 β hβ
        rw [e1] at h1; rw [e1] at e2; rw [e2] at h1
        rw [← h1, ← h2]
      · push Not at hβ
        have hp : 2 ^ ℓ ≤ 2 ^ β := Nat.pow_le_pow_right (by norm_num) hβ
        rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  have hP : Pset.card = ∑ c ∈ Finset.range y.B, ∑ j ∈ Finset.range y.Q, (a (y.vA c j)).toNat := by
    simp only [Pset]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
    cases a (y.vA c j) <;> simp
  have hZx : Zx.card ≤ ∑ i ∈ Finset.range X.length, (a i).toNat := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map, length_filter_sum, lsum_range]
  have hcs := cnt_sum y a hcnt
  rw [xs_sum y (fun v => (a v).toNat)] at hcs
  refine ⟨Zx ∪ Zw, ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have : y.nX = X.length := rfl
    have hk : y.k = k := rfl
    rw [this, hk] at hcs
    omega
  · intro A hA
    by_contra hno
    push Not at hno
    have hopt : ∀ o ∈ (A.filter fun x => decide (x ∉ X)).map (opts y coins),
        ∃ l ∈ o, ¬ a l.1 = l.2 := by
      intro o ho
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ho
      simp only [List.mem_filter, decide_eq_true_eq] at hv
      by_contra hall
      push Not at hall
      apply hno v hv.1
      refine Finset.mem_union_right _ ?_
      simp only [Zw, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, List.mem_flatten]
      exact ⟨⟨A, hA, hv.1⟩, hv.2, hall⟩
    obtain ⟨ch, hch, hchf⟩ := prod_avoid (fun l : ℕ × Bool => a l.1 = l.2) _ hopt
    have hmem : ((A.filter fun x => decide (x ∈ X)).map fun x => (X.idxOf x, true)) ++ ch ∈
        S1.flatMap (hitCls y coins X) :=
      List.mem_flatMap.mpr ⟨A, hA, List.mem_map.mpr ⟨ch, hch, rfl⟩⟩
    obtain ⟨l, hl, hal⟩ := hht _ hmem
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
      simp only [List.mem_filter, decide_eq_true_eq] at hx
      apply hno x hx.1
      refine Finset.mem_union_left _ ?_
      have hidx : X.idxOf x < X.length := List.idxOf_lt_length_of_mem hx.2
      simp only [Zx, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range]
      refine ⟨X.idxOf x, ⟨hidx, hal⟩, ?_⟩
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx]
    · exact hchf l hl hal
end ES
end HSK

end


