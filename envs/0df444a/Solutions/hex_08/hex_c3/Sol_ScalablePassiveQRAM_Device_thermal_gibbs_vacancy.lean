-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.thermal_gibbs_vacancy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:12:44.297657+00:00
-- url     : https://prove2.me/submissions/011a4485-6c29-4f94-b1d2-06be887bef9e

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Theorems.hex_f6.hex_ae.Thm_ScalablePassiveQRAM_Device_parameter_bounds
import Mathlib

section -- BRANCH_core
open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance BRcDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance BRcDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem BR_ket_apply {a : Type} [inst : DecidableEq a] (x y : a) :
    @ket a inst x y = if y = x then 1 else 0 := by
  unfold ket; split_ifs <;> simp_all

def BRel {n : ℕ} (q : Qubit n) (o i : Bool) : Op (Basis n) :=
  fun y c => if (∀ r, r ≠ q → y r = c r) ∧ y q = o ∧ c q = i then 1 else 0

theorem BR_onQubit_outer {n : ℕ} (q : Qubit n) (o i : Bool) [inst : DecidableEq Bool] :
    onQubit q (outer (@ket Bool inst o) (@ket Bool inst i)) = BRel q o i := by
  ext y c
  unfold onQubit outer BRel
  simp only [BR_ket_apply]
  split_ifs <;> simp_all

theorem BR_raising {n : ℕ} (q : Qubit n) : raising q = BRel q true false := by
  unfold raising; exact BR_onQubit_outer q true false

theorem BR_lowering {n : ℕ} (q : Qubit n) : lowering q = BRel q false true := by
  unfold lowering; rw [BR_raising]
  ext y c
  simp only [Matrix.conjTranspose_apply, BRel]
  have : ((∀ r, r ≠ q → c r = y r) ∧ c q = true ∧ y q = false) ↔
      ((∀ r, r ≠ q → y r = c r) ∧ y q = false ∧ c q = true) := by
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨fun r hr => (h1 r hr).symm, h3, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨fun r hr => (h1 r hr).symm, h3, h2⟩
  by_cases h : (∀ r, r ≠ q → y r = c r) ∧ y q = false ∧ c q = true
  · rw [if_pos (this.2 h), if_pos h]; simp
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h]; simp

def BRgm {n : ℕ} (g : List (Qubit n × Bool × Bool)) : Op (Basis n) :=
  (g.map fun e => BRel e.1 e.2.1 e.2.2).prod

def BRcond {n : ℕ} (g : List (Qubit n × Bool × Bool)) (y c : Basis n) : Prop :=
  (∀ r, r ∉ g.map Prod.fst → y r = c r) ∧ ∀ e ∈ g, y e.1 = e.2.1 ∧ c e.1 = e.2.2

theorem BRgm_apply {n : ℕ} (g : List (Qubit n × Bool × Bool)) (hg : (g.map Prod.fst).Nodup)
    (y c : Basis n) : BRgm g y c = if BRcond g y c then 1 else 0 := by
  induction g generalizing y with
  | nil =>
    simp only [BRgm, List.map_nil, List.prod_nil, Matrix.one_apply, BRcond, List.not_mem_nil,
      not_false_eq_true, forall_const, false_imp_iff, implies_true, and_true]
    have : (y = c) ↔ ∀ r, y r = c r := funext_iff
    by_cases h : y = c
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]
  | cons e g ih =>
    rw [List.map_cons, List.nodup_cons] at hg
    obtain ⟨hq, hg⟩ := hg
    have hrw : BRgm (e :: g) = BRel e.1 e.2.1 e.2.2 * BRgm g := by
      simp [BRgm, List.map_cons, List.prod_cons]
    rw [hrw, Matrix.mul_apply]
    set z0 : Basis n := Function.update y e.1 e.2.2 with hz0
    rw [Finset.sum_eq_single z0]
    · rw [ih hg z0]
      have hz0q : z0 e.1 = e.2.2 := by simp [hz0]
      have hz0r : ∀ r, r ≠ e.1 → z0 r = y r := fun r hr => by simp [hz0, hr]
      have hiff : (y e.1 = e.2.1 ∧ BRcond g z0 c) ↔ BRcond (e :: g) y c := by
        unfold BRcond
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun r hr => ?_, ?_⟩
          · simp only [List.map_cons, List.mem_cons, not_or] at hr
            rw [← hz0r r hr.1]; exact h2 r hr.2
          · intro e' he'
            rcases List.mem_cons.1 he' with rfl | he'
            · refine ⟨h1, ?_⟩
              have := h2 e'.1 hq; rw [hz0q] at this; exact this.symm
            · have hne : e'.1 ≠ e.1 := by
                intro h; apply hq; rw [← h]; exact List.mem_map_of_mem he'
              rw [← hz0r _ hne]; exact h3 e' he'
        · rintro ⟨h2, h3⟩
          refine ⟨(h3 e (List.mem_cons_self)).1, fun r hr => ?_, fun e' he' => ?_⟩
          · by_cases hre : r = e.1
            · subst hre; rw [hz0q]; exact (h3 e (List.mem_cons_self)).2.symm
            · rw [hz0r r hre]; apply h2
              simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hre, hr⟩
          · have hne : e'.1 ≠ e.1 := by
              intro h; apply hq; rw [← h]; exact List.mem_map_of_mem he'
            rw [hz0r _ hne]; exact h3 e' (List.mem_cons_of_mem _ he')
      have hel : BRel e.1 e.2.1 e.2.2 y z0 = if y e.1 = e.2.1 then 1 else 0 := by
        unfold BRel
        by_cases h : y e.1 = e.2.1
        · rw [if_pos ⟨fun r hr => (hz0r r hr).symm, h, hz0q⟩, if_pos h]
        · rw [if_neg (fun h' => h h'.2.1), if_neg h]
      rw [hel]
      by_cases h1 : y e.1 = e.2.1
      · by_cases h2 : BRcond g z0 c
        · rw [if_pos h1, if_pos h2, if_pos (hiff.1 ⟨h1, h2⟩)]; simp
        · rw [if_pos h1, if_neg h2, if_neg (fun h' => h2 (hiff.2 h').2)]; simp
      · rw [if_neg h1, if_neg (fun h' => h1 (hiff.2 h').1)]; simp
    · intro z _ hz
      have : BRel e.1 e.2.1 e.2.2 y z = 0 := by
        unfold BRel
        rw [if_neg]
        rintro ⟨h1, _, h3⟩
        apply hz; funext r
        by_cases hr : r = e.1
        · subst hr; simp [hz0, h3]
        · rw [← h1 r hr]; simp [hz0, hr]
      rw [this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! Locality -/

def BRLoc {n : ℕ} (S : Finset (Qubit n)) (M : Op (Basis n)) : Prop :=
  (∀ y c, M y c ≠ 0 → ∀ r ∉ S, y r = c r) ∧
  (∀ y c y' c', (∀ r ∈ S, y r = y' r) → (∀ r ∈ S, c r = c' r) → (∀ r ∉ S, y r = c r) →
    (∀ r ∉ S, y' r = c' r) → M y c = M y' c')

theorem BRLoc.transplant {n : ℕ} {S : Finset (Qubit n)} {M : Op (Basis n)} (h : BRLoc S M)
    {y c y' c' : Basis n} (hy : ∀ r ∈ S, y r = y' r) (hc : ∀ r ∈ S, c r = c' r)
    (hoff : ∀ r ∉ S, (y r = c r ↔ y' r = c' r)) : M y c = M y' c' := by
  by_cases ha : ∀ r ∉ S, y r = c r
  · exact h.2 y c y' c' hy hc ha (fun r hr => (hoff r hr).1 (ha r hr))
  · push Not at ha
    obtain ⟨r, hr, hne⟩ := ha
    have h1 : M y c = 0 := by
      by_contra h0; exact hne (h.1 y c h0 r hr)
    have h2 : M y' c' = 0 := by
      by_contra h0; exact hne ((hoff r hr).2 (h.1 y' c' h0 r hr))
    rw [h1, h2]

theorem BRLoc_add {n : ℕ} {S : Finset (Qubit n)} {M N : Op (Basis n)} (hM : BRLoc S M)
    (hN : BRLoc S N) : BRLoc S (M + N) := by
  refine ⟨fun y c h r hr => ?_, fun y c y' c' h1 h2 h3 h4 => ?_⟩
  · by_contra hne
    apply h
    have a : M y c = 0 := by by_contra h0; exact hne (hM.1 y c h0 r hr)
    have b : N y c = 0 := by by_contra h0; exact hne (hN.1 y c h0 r hr)
    simp [a, b]
  · simp only [Matrix.add_apply]; rw [hM.2 y c y' c' h1 h2 h3 h4, hN.2 y c y' c' h1 h2 h3 h4]

theorem BRLoc_zero {n : ℕ} (S : Finset (Qubit n)) : BRLoc S (0 : Op (Basis n)) :=
  ⟨fun y c h => absurd rfl h, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem BRLoc_smul {n : ℕ} {S : Finset (Qubit n)} {M : Op (Basis n)} (a : ℂ) (hM : BRLoc S M) :
    BRLoc S (a • M) := by
  refine ⟨fun y c h r hr => ?_, fun y c y' c' h1 h2 h3 h4 => ?_⟩
  · apply hM.1 y c _ r hr; intro h0; apply h; simp [h0]
  · simp only [Matrix.smul_apply]; rw [hM.2 y c y' c' h1 h2 h3 h4]

theorem BRLoc_ct {n : ℕ} {S : Finset (Qubit n)} {M : Op (Basis n)} (hM : BRLoc S M) :
    BRLoc S M.conjTranspose := by
  refine ⟨fun y c h r hr => ?_, fun y c y' c' h1 h2 h3 h4 => ?_⟩
  · simp only [Matrix.conjTranspose_apply] at h
    exact (hM.1 c y (fun h0 => h (by simp [h0])) r hr).symm
  · simp only [Matrix.conjTranspose_apply]
    rw [hM.2 c y c' y' h2 h1 (fun r hr => (h3 r hr).symm) (fun r hr => (h4 r hr).symm)]

theorem BRLoc_gm {n : ℕ} {S : Finset (Qubit n)} (g : List (Qubit n × Bool × Bool))
    (hg : (g.map Prod.fst).Nodup) (hS : ∀ e ∈ g, e.1 ∈ S) : BRLoc S (BRgm g) := by
  refine ⟨fun y c h r hr => ?_, fun y c y' c' h1 h2 h3 h4 => ?_⟩
  · rw [BRgm_apply g hg] at h
    have hc : BRcond g y c := by by_contra h0; exact h (if_neg h0)
    apply hc.1
    intro hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
    exact hr (hS e he)
  · rw [BRgm_apply g hg, BRgm_apply g hg]
    have : BRcond g y c ↔ BRcond g y' c' := by
      unfold BRcond
      constructor
      · rintro ⟨a, b⟩
        refine ⟨fun r hr => ?_, fun e he => ?_⟩
        · by_cases hrS : r ∈ S
          · rw [← h1 r hrS, ← h2 r hrS]; exact a r hr
          · exact h4 r hrS
        · rw [← h1 _ (hS e he), ← h2 _ (hS e he)]; exact b e he
      · rintro ⟨a, b⟩
        refine ⟨fun r hr => ?_, fun e he => ?_⟩
        · by_cases hrS : r ∈ S
          · rw [h1 r hrS, h2 r hrS]; exact a r hr
          · exact h3 r hrS
        · rw [h1 _ (hS e he), h2 _ (hS e he)]; exact b e he
    by_cases hc : BRcond g y c
    · rw [if_pos hc, if_pos (this.1 hc)]
    · rw [if_neg hc, if_neg (fun h' => hc (this.2 h'))]

end ScalablePassiveQRAM.Device

end
end

section -- BRANCH_sched
open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance BRsDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance BRsDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

def BRsrc (n : ℕ) : Operation → ℕ
  | .exchange _ _ d => d
  | .route d down _ => if down then d else d + 1
  | .read => n

def BRchain (n : ℕ) : ℕ → List Operation → ℕ → Prop
  | a, [], b => a = b
  | a, op :: ops, b => BRsrc n op = a ∧ BRchain n (op.targetDepth n) ops b

theorem BRchain_append {n : ℕ} : ∀ {a m b : ℕ} {l1 l2 : List Operation},
    BRchain n a l1 m → BRchain n m l2 b → BRchain n a (l1 ++ l2) b
  | a, m, b, [], l2, h1, h2 => by simp only [BRchain] at h1; subst h1; simpa using h2
  | a, m, b, op :: ops, l2, h1, h2 => by
    simp only [BRchain, List.cons_append] at h1 ⊢
    exact ⟨h1.1, BRchain_append h1.2 h2⟩

theorem BRchain_flatMap {n a : ℕ} {α : Type} (f : α → List Operation) :
    ∀ (ks : List α), (∀ k ∈ ks, BRchain n a (f k) a) → BRchain n a (ks.flatMap f) a
  | [], _ => by simp [BRchain]
  | k :: ks, h => by
    rw [List.flatMap_cons]
    exact BRchain_append (h k List.mem_cons_self)
      (BRchain_flatMap f ks (fun k' hk' => h k' (List.mem_cons_of_mem _ hk')))

theorem BRchain_down {n : ℕ} (bit : Bool) : ∀ k : ℕ,
    BRchain n 0 ((List.range k).map fun d => Operation.route d true bit) k
  | 0 => by simp [BRchain]
  | k + 1 => by
    rw [List.range_succ, List.map_append]
    refine BRchain_append (BRchain_down bit k) ?_
    simp [BRchain, BRsrc, Operation.targetDepth]

theorem BRchain_up {n : ℕ} (bit : Bool) : ∀ k : ℕ,
    BRchain n k ((List.range k).reverse.map fun d => Operation.route d false bit) 0
  | 0 => by simp [BRchain]
  | k + 1 => by
    rw [List.range_succ, List.reverse_append, List.map_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, BRchain, BRsrc, Operation.targetDepth]
    exact ⟨by simp, BRchain_up bit k⟩

theorem BRchain_load (n k : ℕ) : BRchain n 0 (load k) 0 := by
  unfold load
  refine BRchain_append (BRchain_append (BRchain_append ?_ (BRchain_down true k)) ?_) (BRchain_up false k)
  · simp [BRchain, BRsrc, Operation.targetDepth]
  · simp [BRchain, BRsrc, Operation.targetDepth]

theorem BRchain_query (n : ℕ) : BRchain n 0 (query n) 0 := by
  unfold query
  refine BRchain_append (BRchain_append (BRchain_append (BRchain_append ?_ (BRchain_down true n)) ?_)
    (BRchain_up true n)) ?_
  · simp [BRchain, BRsrc, Operation.targetDepth]
  · simp [BRchain, BRsrc, Operation.targetDepth]
  · simp [BRchain, BRsrc, Operation.targetDepth]

theorem BRchain_unload (n k : ℕ) : BRchain n 0 (unload n k) 0 := by
  unfold unload
  refine BRchain_append (BRchain_append (BRchain_append (BRchain_down false k) ?_) (BRchain_up true k)) ?_
  · simp [BRchain, BRsrc, Operation.targetDepth]
  · simp [BRchain, BRsrc, Operation.targetDepth]

theorem BRchain_schedule (n : ℕ) : BRchain n 0 (schedule n) 0 := by
  unfold schedule
  refine BRchain_append (BRchain_append ?_ (BRchain_query n)) ?_
  · exact BRchain_flatMap _ _ (fun k _ => BRchain_load n k)
  · exact BRchain_flatMap _ _ (fun k _ => BRchain_unload n k)

theorem BRchain_get {n : ℕ} : ∀ {a b : ℕ} {l : List Operation}, BRchain n a l b →
    ∀ k (hk : k < l.length), BRsrc n l[k] = if h : k = 0 then a else (l[k-1]'(by omega)).targetDepth n
  | a, b, [], _, k, hk => by simp at hk
  | a, b, op :: ops, h, 0, _ => by simp only [BRchain] at h; simpa using h.1
  | a, b, op :: ops, h, k + 1, hk => by
    simp only [BRchain] at h
    have := BRchain_get h.2 k (by simpa using hk)
    simp only [List.getElem_cons_succ, Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel]
    rw [this]
    rcases k with _ | k
    · simp
    · simp

theorem BR_layerDepth_src {n k : ℕ} {op : Operation} (h : (schedule n)[k]? = some op) :
    layerDepth n k = BRsrc n op := by
  have hk : k < (schedule n).length := by
    rcases (List.getElem?_eq_some_iff.1 h) with ⟨hk, _⟩; exact hk
  have hop : (schedule n)[k] = op := (List.getElem?_eq_some_iff.1 h).2
  have := BRchain_get (BRchain_schedule n) k hk
  rw [hop] at this
  rw [this]
  rcases k with _ | k
  · simp [layerDepth]
  · simp only [Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel, layerDepth]
    rw [List.getElem?_eq_getElem (by omega)]
    simp

theorem BR_layerDepth_tgt {n k : ℕ} {op : Operation} (h : (schedule n)[k]? = some op) :
    layerDepth n (k+1) = op.targetDepth n := by
  simp [layerDepth, h]

def BRexOK : Operation → Prop
  | .exchange (.address _) _ d => d = 0
  | .exchange .bus _ d => d = 0
  | .exchange (.switch d' _) _ d => d' = d
  | _ => True

theorem BR_exOK_schedule (n : ℕ) : ∀ op ∈ schedule n, BRexOK op := by
  intro op hop
  simp only [schedule, load, query, unload, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range, List.mem_singleton, List.mem_reverse] at hop
  rcases hop with ((⟨k, _, (((h | ⟨d, _, h⟩) | h) | ⟨d, _, h⟩)⟩ |
      ((((h | ⟨d, _, h⟩) | h) | ⟨d, _, h⟩) | h)) | ⟨k, _, (((⟨d, _, h⟩ | h) | ⟨d, _, h⟩) | h)⟩) <;>
    subst h <;> simp [BRexOK]

theorem BR_get_some {n k : ℕ} (hk : k < length n) : ∃ op, (schedule n)[k]? = some op :=
  ⟨_, List.getElem?_eq_getElem hk⟩

theorem BR_get_mem {n k : ℕ} {op : Operation} (h : (schedule n)[k]? = some op) : op ∈ schedule n :=
  List.mem_of_getElem? h

theorem BR_mem_trans {n k : ℕ} {t : Transition n} (ht : t ∈ transitions n k) :
    (∃ (r : ExchangePort) (d : ℕ) (v : Address d) (c : Bool) (q : Qubit n), (schedule n)[k]? = some (.exchange r true d) ∧
      exchangeQ n (bits d v) r c = some q ∧
      t = monomial [(carrierQ n (k+1) (bits d v) (bitFlavor c),true),
          (carrierQ n k (bits d v) 0,false), (q,false)]) ∨
    (∃ (r : ExchangePort) (d : ℕ) (v : Address d) (c : Bool) (q : Qubit n), (schedule n)[k]? = some (.exchange r false d) ∧
      exchangeQ n (bits d v) r c = some q ∧
      t = monomial [(carrierQ n (k+1) (bits d v) 0,true),
          (carrierQ n k (bits d v) (bitFlavor c),false), (q,true)]) ∨
    (∃ (d : ℕ) (down bit : Bool) (v : Address d) (c : Bool) (s : Fin 3) (old new : Qubit n) (ch : ℕ → Bool),
      (schedule n)[k]? = some (.route d down bit) ∧ s ∈ flavors bit ∧
      (∀ i, i ≠ d → ch i = bits d v i) ∧ ch d = c ∧
      switchQ n d (routeCount n k d) (bits d v) c = some old ∧
      switchQ n d (routeCount n k d + 1) (bits d v) c = some new ∧
      t = monomial [(carrierQ n (k+1) (if down then ch else bits d v) s,true),
            (carrierQ n k (if down then bits d v else ch) s,false), (old,false), (new,true)]) ∨
    (∃ (x' : Address n) (c : Bool), (schedule n)[k]? = some .read ∧
      t.operator = raising (carrierQ n (k+1) (bits n x') (bitFlavor c)) *
          lowering (carrierQ n k (bits n x') (bitFlavor c)) * BRel (memoryQ n x') false false +
        raising (carrierQ n (k+1) (bits n x') (bitFlavor (!c))) *
          lowering (carrierQ n k (bits n x') (bitFlavor c)) * BRel (memoryQ n x') true true ∧
      ∀ q, q ∈ t.support ↔ (q = carrierQ n k (bits n x') (bitFlavor c) ∨
        q = carrierQ n (k+1) (bits n x') 1 ∨ q = carrierQ n (k+1) (bits n x') 2 ∨ q = memoryQ n x')) := by
  unfold transitions at ht
  rcases hs : (schedule n)[k]? with _ | op
  · rw [hs] at ht; simp at ht
  rw [hs] at ht
  rcases op with ⟨r, into, d⟩ | ⟨d, down, bit⟩ | _
  · simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at ht
    obtain ⟨v, _, c, _, q, hq, rfl⟩ := ht
    cases into
    · right; left; exact ⟨r, d, v, c, q, rfl, hq, by simp⟩
    · left; exact ⟨r, d, v, c, q, rfl, hq, by simp⟩
  · simp only [List.mem_flatMap, List.mem_filterMap] at ht
    obtain ⟨v, _, c, _, s, hs', ht⟩ := ht
    right; right; left
    rcases ho : switchQ n d (routeCount n k d) (bits d v) c with _ | old
    · rw [ho] at ht; simp at ht
    rcases hn' : switchQ n d (routeCount n k d + 1) (bits d v) c with _ | new
    · rw [ho, hn'] at ht; simp at ht
    rw [ho, hn'] at ht
    simp only [Option.some.injEq] at ht
    exact ⟨d, down, bit, v, c, s, old, new, _, rfl, hs', fun i hi => if_neg hi, if_pos rfl, ho, hn',
      ht.symm⟩
  · simp only [List.mem_flatMap, List.mem_map] at ht
    obtain ⟨x', _, c, _, rfl⟩ := ht
    right; right; right
    refine ⟨x', c, rfl, ?_, ?_⟩
    · simp only [BR_onQubit_outer]
    · intro q; simp

end ScalablePassiveQRAM.Device

end
end

section -- BRANCH_good
open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance BRgDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance BRgDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

def BRkind {n : ℕ} : Qubit n → ℕ
  | .inl _ => 0
  | .inr (.inl (.inl _)) => 1
  | .inr (.inl (.inr _)) => 2
  | .inr (.inr _) => 3

def BRlayer {n : ℕ} : Qubit n → ℕ
  | .inr (.inl (.inl ⟨j, _⟩)) => j.val
  | _ => 0

def BRslice {n : ℕ} : Qubit n → ℕ
  | .inr (.inl (.inr ⟨_, _, r, _⟩)) => r.val
  | _ => 0

theorem BR_kind_carrier {n k : ℕ} (p : ℕ → Bool) (s : Fin 3) : BRkind (carrierQ n k p s) = 1 := rfl
theorem BR_kind_mem {n : ℕ} (a : Address n) : BRkind (memoryQ n a) = 3 := rfl
theorem BR_layer_carrier {n k : ℕ} (hk : k ≤ length n) (p : ℕ → Bool) (s : Fin 3) :
    BRlayer (carrierQ n k p s) = k := by
  simp [BRlayer, carrierQ, Nat.mod_eq_of_lt (show k < length n + 1 by omega)]

theorem BR_switch_some {n d r : ℕ} {p : ℕ → Bool} {c : Bool} {q : Qubit n}
    (h : switchQ n d r p c = some q) :
    ∃ hd : d < n, q = .inr (.inl (.inr ⟨⟨d,hd⟩, (fun i => p i,
      ⟨r % (visits n d + 1), Nat.mod_lt _ (by omega)⟩, c)⟩)) := by
  unfold switchQ at h
  split_ifs at h with hd
  exact ⟨hd, (Option.some.inj h).symm⟩

theorem BR_kind_switch {n d r : ℕ} {p : ℕ → Bool} {c : Bool} {q : Qubit n}
    (h : switchQ n d r p c = some q) : BRkind q = 2 := by
  obtain ⟨_, rfl⟩ := BR_switch_some h; rfl

theorem BR_slice_switch {n d r : ℕ} {p : ℕ → Bool} {c : Bool} {q : Qubit n}
    (h : switchQ n d r p c = some q) : BRslice q = r % (visits n d + 1) := by
  obtain ⟨_, rfl⟩ := BR_switch_some h; rfl

theorem BR_visits_ge {n d : ℕ} (hd : d < n) : 2 ≤ visits n d := by
  unfold visits; omega

theorem BR_mod_succ_ne {r m : ℕ} (hm : 2 ≤ m) : r % m ≠ (r + 1) % m := by
  rw [Nat.add_mod]
  have h1 : r % m < m := Nat.mod_lt _ (by omega)
  have h2 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h2]
  by_cases h : r % m + 1 < m
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : r % m + 1 = m := by omega
    rw [this, Nat.mod_self]; omega

theorem BR_exchangeQ_kind {n : ℕ} {p : ℕ → Bool} {r : ExchangePort} {c : Bool} {q : Qubit n}
    (h : exchangeQ n p r c = some q) :
    ((∃ pp, q = Sum.inl pp) ∧ ((∃ k, r = .address k) ∨ r = .bus)) ∨
    (∃ d s, r = .switch d s ∧ switchQ n d s p c = some q) := by
  cases r with
  | address k => left; simp only [exchangeQ, Option.some.injEq] at h; exact ⟨⟨_, by rw [← h]; rfl⟩, Or.inl ⟨k, rfl⟩⟩
  | bus => left; simp only [exchangeQ, Option.some.injEq] at h; exact ⟨⟨_, by rw [← h]; rfl⟩, Or.inr rfl⟩
  | switch d s => right; exact ⟨d, s, rfl, h⟩

/-! footprint membership -/

theorem BR_carrier_fp {n k : ℕ} (hk : k ≤ length n) (x : Address n) (p : ℕ → Bool) (s : Fin 3) :
    carrierQ n k p s ∈ footprint n x ↔ ∀ i < layerDepth n k, p i = bits n x i := by
  have hm : k % (length n + 1) = k := Nat.mod_eq_of_lt (by omega)
  unfold footprint carrierQ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Fin.forall_iff]
  rw [hm]

theorem BR_switch_fp {n d r : ℕ} {p : ℕ → Bool} {c : Bool} {q : Qubit n}
    (h : switchQ n d r p c = some q) (x : Address n) :
    q ∈ footprint n x ↔ ∀ i < d, p i = bits n x i := by
  obtain ⟨hd, rfl⟩ := BR_switch_some h
  unfold footprint
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Fin.forall_iff]

theorem BR_port_nfp {n : ℕ} (x : Address n) (pp : Ports n) : (Sum.inl pp : Qubit n) ∉ footprint n x := by
  unfold footprint; simp

theorem BR_mem_nfp {n : ℕ} (x a : Address n) : memoryQ n a ∉ footprint n x := by
  unfold footprint memoryQ; simp

def BRinB (n : ℕ) (x : Address n) (q : Qubit n) : Prop := (∃ p, q = Sum.inl p) ∨ q ∈ footprint n x
def BRinB' (n : ℕ) (x : Address n) (q : Qubit n) : Prop := BRinB n x q ∨ q = memoryQ n x

def BRwrong (n : ℕ) (x : Address n) (q : Qubit n) : Prop :=
  ∃ (d : Fin n) (v : Fin d.val → Bool) (r : Fin (visits n d + 1)) (c : Bool),
    q = .inr (.inl (.inr ⟨d, (v, r, c)⟩)) ∧ c ≠ bits n x d

theorem BR_switch_wrong {n d r : ℕ} {p : ℕ → Bool} {c : Bool} {q : Qubit n}
    (h : switchQ n d r p c = some q) (x : Address n) (hc : c ≠ bits n x d) : BRwrong n x q := by
  obtain ⟨hd, rfl⟩ := BR_switch_some h
  exact ⟨⟨d, hd⟩, _, _, c, rfl, hc⟩

theorem BR_inB_aux {n : ℕ} (x : Address n) (q : Qubit n) (hq : BRkind q = 1 ∨ BRkind q = 2) :
    (BRinB n x q ↔ q ∈ footprint n x) ∧ (BRinB' n x q ↔ q ∈ footprint n x) := by
  have h1 : ¬ ∃ p, q = Sum.inl p := by
    rintro ⟨p, rfl⟩; simp [BRkind] at hq
  have h2 : q ≠ memoryQ n x := by
    rintro rfl; simp [BRkind, memoryQ] at hq
  unfold BRinB' BRinB
  constructor
  · constructor
    · rintro (h | h); exact absurd h h1; exact h
    · exact Or.inr
  · constructor
    · rintro ((h | h) | h); exact absurd h h1; exact h; exact absurd h h2
    · exact fun h => Or.inl (Or.inr h)

/-! monomials -/

theorem BR_monomial_op {n : ℕ} (qs : List (Qubit n × Bool)) :
    (monomial qs).operator = BRgm (qs.map fun e => (e.1, e.2, !e.2)) := by
  unfold monomial BRgm
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  rcases e with ⟨q, _ | _⟩
  · simp [BR_lowering]
  · simp [BR_raising]

theorem BR_monomial_supp {n : ℕ} (qs : List (Qubit n × Bool)) (q : Qubit n) :
    q ∈ (monomial qs).support ↔ q ∈ qs.map Prod.fst := by
  unfold monomial; simp

/-! good terms -/

def BRwsum {n : ℕ} (g : List (Qubit n × Bool × Bool)) : ℝ :=
  (g.map fun e => pinningWeight e.1 * ((if e.2.1 then (1:ℝ) else 0) - (if e.2.2 then 1 else 0))).sum

def BRgoodG (n k : ℕ) (t : Transition n) (g : List (Qubit n × Bool × Bool)) : Prop :=
  (g.map Prod.fst).Nodup ∧ (∀ e ∈ g, e.1 ∈ t.support) ∧
  (∀ e ∈ g, ∀ a, e.1 = memoryQ n a → e.2.1 = e.2.2) ∧
  (∃ p s, (carrierQ n k p s, false, true) ∈ g) ∧ (∃ p s, (carrierQ n (k+1) p s, true, false) ∈ g) ∧
  BRwsum g = 0

def BRgood (n k : ℕ) (x : Address n) (t : Transition n) : Prop :=
  ∃ gs : List (List (Qubit n × Bool × Bool)), t.operator = (gs.map BRgm).sum ∧
    (∀ g ∈ gs, BRgoodG n k t g) ∧
    ((∀ q ∈ t.support, BRinB' n x q) ∨ (∀ q ∈ t.support, ¬ BRinB n x q) ∨
     (∀ g ∈ gs, (∃ q, (q, false, true) ∈ g ∧ q ∈ footprint n x ∧ BRwrong n x q) ∧
       (∃ q, (q, true, false) ∈ g ∧ q ∈ footprint n x ∧ BRwrong n x q)))

theorem BR_pw_carrier {n k : ℕ} (p : ℕ → Bool) (s : Fin 3) :
    pinningWeight (carrierQ n k p s) = if s = 0 then 1 else 2 := rfl

theorem BR_pw_kind {n : ℕ} (q : Qubit n) (h : BRkind q = 0 ∨ BRkind q = 2) : pinningWeight q = 1 := by
  rcases q with q | (q | q) | q
  · rfl
  · simp [BRkind] at h
  · rfl
  · simp [BRkind] at h

theorem BR_bitFlavor_ne {c : Bool} : bitFlavor c ≠ 0 := by cases c <;> decide

/-- exchange-type terms -/
theorem BR_good_exch {n k d : ℕ} (hk : k < length n) (x : Address n) (p : ℕ → Bool)
    (s1 s0 : Fin 3) (q : Qubit n) (b : Bool) (t : Transition n)
    (ht : t = monomial [(carrierQ n (k+1) p s1, true), (carrierQ n k p s0, false), (q, b)])
    (hq : BRkind q = 0 ∨ BRkind q = 2)
    (hd0 : layerDepth n k = d) (hd1 : layerDepth n (k+1) = d)
    (hqB : BRinB n x q ↔ ∀ i < d, p i = bits n x i)
    (hw : pinningWeight (carrierQ n (k+1) p s1) - pinningWeight (carrierQ n k p s0) +
      (if b then 1 else -1) = 0) : BRgood n k x t := by
  subst ht
  set g : List (Qubit n × Bool × Bool) :=
    [(carrierQ n (k+1) p s1, true, false), (carrierQ n k p s0, false, true), (q, b, !b)] with hg
  have hne01 : carrierQ n (k+1) p s1 ≠ carrierQ n k p s0 := by
    intro h; have := congrArg BRlayer h
    rw [BR_layer_carrier (by omega), BR_layer_carrier (by omega)] at this; omega
  have hne0q : carrierQ n k p s0 ≠ q := by
    intro h; have := congrArg BRkind h; rw [BR_kind_carrier] at this; omega
  have hne1q : carrierQ n (k+1) p s1 ≠ q := by
    intro h; have := congrArg BRkind h; rw [BR_kind_carrier] at this; omega
  refine ⟨[g], ?_, ?_, ?_⟩
  · rw [BR_monomial_op]; simp [hg]
  · intro g' hg'
    simp only [List.mem_singleton] at hg'
    subst hg'
    refine ⟨?_, ?_, ?_, ⟨p, s0, by simp [hg]⟩, ⟨p, s1, by simp [hg]⟩, ?_⟩
    · simp [hg, hne01, hne0q, hne1q]
    · intro e he; rw [BR_monomial_supp]; simp only [hg, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp
    · intro e he a ha; simp only [hg, List.mem_cons, List.not_mem_nil, or_false] at he
      exfalso
      rcases he with rfl | rfl | rfl
      · have := congrArg BRkind ha; simp [BR_kind_carrier, BR_kind_mem] at this
      · have := congrArg BRkind ha; simp [BR_kind_carrier, BR_kind_mem] at this
      · have := congrArg BRkind ha; dsimp only at this; rw [BR_kind_mem] at this; omega
    · have := BR_pw_kind q hq
      unfold BRwsum; cases b <;> simp [hg] at hw ⊢ <;> linarith
  · have hc1 := BR_carrier_fp (show k+1 ≤ length n by omega) x p s1
    have hc0 := BR_carrier_fp (show k ≤ length n by omega) x p s0
    rw [hd1] at hc1; rw [hd0] at hc0
    have a1 := BR_inB_aux x (carrierQ n (k+1) p s1) (Or.inl (BR_kind_carrier _ _))
    have a0 := BR_inB_aux x (carrierQ n k p s0) (Or.inl (BR_kind_carrier _ _))
    by_cases hP : ∀ i < d, p i = bits n x i
    · left
      intro q' hq'
      rw [BR_monomial_supp] at hq'; simp only [List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl
      · exact a1.2.2 (hc1.2 hP)
      · exact a0.2.2 (hc0.2 hP)
      · exact Or.inl (hqB.2 hP)
    · right; left
      intro q' hq'
      rw [BR_monomial_supp] at hq'; simp only [List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl
      · rw [a1.1, hc1]; exact hP
      · rw [a0.1, hc0]; exact hP
      · rw [hqB]; exact hP

/-- route-type terms -/
theorem BR_good_route {n k d R : ℕ} (hk : k < length n) (x : Address n) (pp p1 p0 : ℕ → Bool)
    (c : Bool) (s : Fin 3) (old new : Qubit n) (t : Transition n)
    (ht : t = monomial [(carrierQ n (k+1) p1 s, true), (carrierQ n k p0 s, false), (old, false),
      (new, true)])
    (ho : switchQ n d R pp c = some old) (hnw : switchQ n d (R+1) pp c = some new)
    (hA : (carrierQ n (k+1) p1 s ∈ footprint n x → ∀ i < d, pp i = bits n x i) ∧
      (carrierQ n k p0 s ∈ footprint n x → ∀ i < d, pp i = bits n x i))
    (hB : (∀ i < d, pp i = bits n x i) → c = bits n x d →
      carrierQ n (k+1) p1 s ∈ footprint n x ∧ carrierQ n k p0 s ∈ footprint n x) :
    BRgood n k x t := by
  subst ht
  set C1 := carrierQ n (k+1) p1 s with hC1
  set C0 := carrierQ n k p0 s with hC0
  set g : List (Qubit n × Bool × Bool) :=
    [(C1, true, false), (C0, false, true), (old, false, true), (new, true, false)] with hg
  have h1 : BRkind C1 = 1 := BR_kind_carrier _ _
  have h0 : BRkind C0 = 1 := BR_kind_carrier _ _
  have hl1 : BRlayer C1 = k + 1 := BR_layer_carrier (by omega) _ _
  have hl0 : BRlayer C0 = k := BR_layer_carrier (by omega) _ _
  have ko := BR_kind_switch ho
  have kn := BR_kind_switch hnw
  have hne01 : C1 ≠ C0 := by intro h; have := congrArg BRlayer h; omega
  have hne1o : C1 ≠ old := by intro h; have := congrArg BRkind h; omega
  have hne1n : C1 ≠ new := by intro h; have := congrArg BRkind h; omega
  have hne0o : C0 ≠ old := by intro h; have := congrArg BRkind h; omega
  have hne0n : C0 ≠ new := by intro h; have := congrArg BRkind h; omega
  have hd : d < n := (BR_switch_some ho).1
  have hneon : old ≠ new := by
    intro h; have := congrArg BRslice h
    rw [BR_slice_switch ho, BR_slice_switch hnw] at this
    exact BR_mod_succ_ne (by have := BR_visits_ge hd; omega) this
  have a1 := BR_inB_aux x C1 (Or.inl h1)
  have a0 := BR_inB_aux x C0 (Or.inl h0)
  have ao := BR_inB_aux x old (Or.inr ko)
  have an := BR_inB_aux x new (Or.inr kn)
  have fo := BR_switch_fp ho x
  have fn := BR_switch_fp hnw x
  refine ⟨[g], ?_, ?_, ?_⟩
  · rw [BR_monomial_op]; simp [hg]
  · intro g' hg'
    simp only [List.mem_singleton] at hg'
    subst hg'
    refine ⟨?_, ?_, ?_, ⟨p0, s, by simp [hg, hC0]⟩, ⟨p1, s, by simp [hg, hC1]⟩, ?_⟩
    · simp [hg, hne01, hne1o, hne1n, hne0o, hne0n, hneon]
    · intro e he; rw [BR_monomial_supp]; simp only [hg, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp
    · intro e he a ha; simp only [hg, List.mem_cons, List.not_mem_nil, or_false] at he
      exfalso
      rcases he with rfl | rfl | rfl | rfl <;>
      · have := congrArg BRkind ha; dsimp only at this; rw [BR_kind_mem] at this; omega
    · unfold BRwsum; simp [hg, hC1, hC0, BR_pw_carrier, BR_pw_kind old (Or.inr ko), BR_pw_kind new (Or.inr kn)]
  · by_cases hP : ∀ i < d, pp i = bits n x i
    · by_cases hc : c = bits n x d
      · left
        intro q hq
        rw [BR_monomial_supp] at hq
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact a1.2.2 (hB hP hc).1
        · exact a0.2.2 (hB hP hc).2
        · exact ao.2.2 (fo.2 hP)
        · exact an.2.2 (fn.2 hP)
      · right; right
        intro g' hg'
        simp only [List.mem_singleton] at hg'
        subst hg'
        exact ⟨⟨old, by simp [hg], fo.2 hP, BR_switch_wrong ho x hc⟩,
          ⟨new, by simp [hg], fn.2 hP, BR_switch_wrong hnw x hc⟩⟩
    · right; left
      intro q hq
      rw [BR_monomial_supp] at hq
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · rw [a1.1]; exact fun h => hP (hA.1 h)
      · rw [a0.1]; exact fun h => hP (hA.2 h)
      · rw [ao.1, fo]; exact hP
      · rw [an.1, fn]; exact hP

theorem BR_bits_eq_iff {n : ℕ} (x x' : Address n) : (∀ i < n, bits n x' i = bits n x i) ↔ x' = x := by
  constructor
  · intro h; funext i; have := h i.val i.2; simpa [bits] using this
  · rintro rfl _ _; rfl

theorem BR_good_read {n k : ℕ} (hk : k < length n) (x x' : Address n) (c : Bool) (t : Transition n)
    (hop : t.operator = raising (carrierQ n (k+1) (bits n x') (bitFlavor c)) *
          lowering (carrierQ n k (bits n x') (bitFlavor c)) * BRel (memoryQ n x') false false +
        raising (carrierQ n (k+1) (bits n x') (bitFlavor (!c))) *
          lowering (carrierQ n k (bits n x') (bitFlavor c)) * BRel (memoryQ n x') true true)
    (hsupp : ∀ q, q ∈ t.support ↔ (q = carrierQ n k (bits n x') (bitFlavor c) ∨
        q = carrierQ n (k+1) (bits n x') 1 ∨ q = carrierQ n (k+1) (bits n x') 2 ∨ q = memoryQ n x'))
    (hd0 : layerDepth n k = n) (hd1 : layerDepth n (k+1) = n) : BRgood n k x t := by
  set p := bits n x' with hp
  set C1 := carrierQ n (k+1) p (bitFlavor c) with hC1
  set C1' := carrierQ n (k+1) p (bitFlavor (!c)) with hC1'
  set C0 := carrierQ n k p (bitFlavor c) with hC0
  set m := memoryQ n x' with hm
  set ga : List (Qubit n × Bool × Bool) := [(C1, true, false), (C0, false, true), (m, false, false)]
    with hga
  set gb : List (Qubit n × Bool × Bool) := [(C1', true, false), (C0, false, true), (m, true, true)]
    with hgb
  have hl1 : ∀ s, BRlayer (carrierQ n (k+1) p s) = k + 1 := fun s => BR_layer_carrier (by omega) _ _
  have hl0 : BRlayer C0 = k := BR_layer_carrier (by omega) _ _
  have hk1 : ∀ s, BRkind (carrierQ n (k+1) p s) = 1 := fun s => BR_kind_carrier _ _
  have hk0 : BRkind C0 = 1 := BR_kind_carrier _ _
  have hkm : BRkind m = 3 := BR_kind_mem _
  have hne10 : ∀ s, carrierQ n (k+1) p s ≠ C0 := by
    intro s h; have := congrArg BRlayer h; rw [hl1, hl0] at this; omega
  have hne1m : ∀ s, carrierQ n (k+1) p s ≠ m := by
    intro s h; have := congrArg BRkind h; rw [hk1, hkm] at this; omega
  have hne0m : C0 ≠ m := by intro h; have := congrArg BRkind h; omega
  have hsupp1 : ∀ s, s ≠ 0 → carrierQ n (k+1) p s ∈ t.support := by
    intro s hs; rw [hsupp]; right
    match s, hs with
    | 1, _ => left; rfl
    | 2, _ => right; left; rfl
  have hgood : ∀ (s : Fin 3) (b : Bool), s ≠ 0 →
      BRgoodG n k t [(carrierQ n (k+1) p s, true, false), (C0, false, true), (m, b, b)] := by
    intro s b hs
    refine ⟨?_, ?_, ?_, ⟨p, bitFlavor c, by simp [hC0]⟩, ⟨p, s, by simp⟩, ?_⟩
    · simp [hne10 s, hne1m s, hne0m]
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hsupp1 s hs
      · rw [hsupp]; left; rfl
      · rw [hsupp]; right; right; right; rfl
    · intro e he a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · have := congrArg BRkind ha; dsimp only at this; rw [hk1, BR_kind_mem] at this; omega
      · have := congrArg BRkind ha; dsimp only at this; rw [hk0, BR_kind_mem] at this; omega
      · rfl
    · unfold BRwsum
      simp [hC0, BR_pw_carrier, hs, BR_bitFlavor_ne]
  refine ⟨[ga, gb], ?_, ?_, ?_⟩
  · rw [hop]; simp [hga, hgb, BRgm, BR_raising, BR_lowering, mul_assoc]
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hgood _ false BR_bitFlavor_ne
    · exact hgood _ true BR_bitFlavor_ne
  · have hcf : ∀ j (s : Fin 3), j ≤ length n → layerDepth n j = n →
        (carrierQ n j p s ∈ footprint n x ↔ x' = x) := by
      intro j s hj hdj
      rw [BR_carrier_fp hj, hdj, hp, BR_bits_eq_iff]
    by_cases hx : x' = x
    · left
      intro q hq
      rw [hsupp] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact (BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).2.2 ((hcf k _ (by omega) hd0).2 hx)
      · exact (BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).2.2 ((hcf (k+1) _ (by omega) hd1).2 hx)
      · exact (BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).2.2 ((hcf (k+1) _ (by omega) hd1).2 hx)
      · right; rw [hm, hx]
    · right; left
      intro q hq
      rw [hsupp] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · rw [(BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).1, hcf k _ (by omega) hd0]; exact hx
      · rw [(BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).1, hcf (k+1) _ (by omega) hd1]; exact hx
      · rw [(BR_inB_aux x _ (Or.inl (BR_kind_carrier _ _))).1, hcf (k+1) _ (by omega) hd1]; exact hx
      · rintro (⟨pp, hpp⟩ | h)
        · simp [hm, memoryQ] at hpp
        · exact BR_mem_nfp x x' h

theorem BR_ch_fp {n d : ℕ} (ch pp : ℕ → Bool) (c : Bool) (hch : ∀ i, i ≠ d → ch i = pp i)
    (hchd : ch d = c) (x : Address n) :
    (∀ i < d + 1, ch i = bits n x i) ↔ (∀ i < d, pp i = bits n x i) ∧ c = bits n x d := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [← hch i (by omega)]; exact h i (by omega)
    · rw [← hchd]; exact h d (by omega)
  · rintro ⟨h1, h2⟩ i hi
    by_cases hid : i = d
    · subst hid; rw [hchd]; exact h2
    · rw [hch i hid]; exact h1 i (by omega)

theorem BR_all_good {n k : ℕ} (hk : k < length n) (x : Address n) {t : Transition n}
    (ht : t ∈ transitions n k) : BRgood n k x t := by
  rcases BR_mem_trans ht with ⟨r, d, v, c, q, hs, hq, rfl⟩ | ⟨r, d, v, c, q, hs, hq, rfl⟩ |
    ⟨d, down, bit, v, c, s, old, new, ch, hs, _, hch, hchd, ho, hnw, rfl⟩ | ⟨x', c, hs, hop, hsupp⟩
  · have hd0 : layerDepth n k = d := by rw [BR_layerDepth_src hs]; rfl
    have hd1 : layerDepth n (k+1) = d := by rw [BR_layerDepth_tgt hs]; rfl
    have hex := BR_exOK_schedule n _ (BR_get_mem hs)
    rcases BR_exchangeQ_kind hq with ⟨⟨pp, rfl⟩, hr⟩ | ⟨d', s', rfl, hsw⟩
    · have h0 : d = 0 := by rcases hr with ⟨k', rfl⟩ | rfl <;> exact hex
      refine BR_good_exch hk x _ _ _ _ false _ rfl (Or.inl rfl) hd0 hd1 ?_ ?_
      · subst h0; simp [BRinB]
      · simp [BR_pw_carrier, BR_bitFlavor_ne]; norm_num
    · have h0 : d' = d := hex
      subst h0
      have kq := BR_kind_switch hsw
      refine BR_good_exch hk x _ _ _ _ false _ rfl (Or.inr kq) hd0 hd1 ?_ ?_
      · rw [(BR_inB_aux x q (Or.inr kq)).1, BR_switch_fp hsw]
      · simp [BR_pw_carrier, BR_bitFlavor_ne, BR_pw_kind q (Or.inr kq)]; norm_num
  · have hd0 : layerDepth n k = d := by rw [BR_layerDepth_src hs]; rfl
    have hd1 : layerDepth n (k+1) = d := by rw [BR_layerDepth_tgt hs]; rfl
    have hex := BR_exOK_schedule n _ (BR_get_mem hs)
    rcases BR_exchangeQ_kind hq with ⟨⟨pp, rfl⟩, hr⟩ | ⟨d', s', rfl, hsw⟩
    · have h0 : d = 0 := by rcases hr with ⟨k', rfl⟩ | rfl <;> exact hex
      refine BR_good_exch hk x _ _ _ _ true _ rfl (Or.inl rfl) hd0 hd1 ?_ ?_
      · subst h0; simp [BRinB]
      · simp [BR_pw_carrier, BR_bitFlavor_ne]; norm_num
    · have h0 : d' = d := hex
      subst h0
      have kq := BR_kind_switch hsw
      refine BR_good_exch hk x _ _ _ _ true _ rfl (Or.inr kq) hd0 hd1 ?_ ?_
      · rw [(BR_inB_aux x q (Or.inr kq)).1, BR_switch_fp hsw]
      · simp [BR_pw_carrier, BR_bitFlavor_ne, BR_pw_kind q (Or.inr kq)]; norm_num
  · have hd0 := BR_layerDepth_src hs
    have hd1 := BR_layerDepth_tgt hs
    have hcf := BR_ch_fp ch (bits d v) c hch hchd x
    cases down
    · simp only [Bool.false_eq_true, if_false, ↓reduceIte]
      simp only [BRsrc, Bool.false_eq_true, if_false, ↓reduceIte] at hd0
      simp only [Operation.targetDepth, Bool.false_eq_true, if_false, ↓reduceIte] at hd1
      refine BR_good_route hk x (bits d v) _ _ c s old new _ rfl ho hnw ?_ ?_
      · rw [BR_carrier_fp (by omega), BR_carrier_fp (by omega), hd0, hd1, hcf]
        exact ⟨id, fun h => h.1⟩
      · intro hP hc
        rw [BR_carrier_fp (by omega), BR_carrier_fp (by omega), hd0, hd1, hcf]
        exact ⟨hP, hP, hc⟩
    · simp only [if_true, ↓reduceIte]
      simp only [BRsrc, if_true, ↓reduceIte] at hd0
      simp only [Operation.targetDepth, if_true, ↓reduceIte] at hd1
      refine BR_good_route hk x (bits d v) _ _ c s old new _ rfl ho hnw ?_ ?_
      · rw [BR_carrier_fp (by omega), BR_carrier_fp (by omega), hd0, hd1, hcf]
        exact ⟨fun h => h.1, id⟩
      · intro hP hc
        rw [BR_carrier_fp (by omega), BR_carrier_fp (by omega), hd0, hd1, hcf]
        exact ⟨⟨hP, hc⟩, hP⟩
  · have hd0 : layerDepth n k = n := by rw [BR_layerDepth_src hs]; rfl
    have hd1 : layerDepth n (k+1) = n := by rw [BR_layerDepth_tgt hs]; rfl
    exact BR_good_read hk x x' c t hop hsupp hd0 hd1

end ScalablePassiveQRAM.Device

end
end

section -- ENERGY_gen
open scoped BigOperators Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace ENERGYG
open Matrix Kronecker

theorem quad_le {a : Type} [Fintype a] [DecidableEq a] (A : Matrix a a ℂ) (x : a → ℂ) :
    ‖star x ⬝ᵥ (A *ᵥ x)‖ ≤ ‖A‖ * ∑ k, ‖x k‖ ^ 2 := by
  have h1 : star x ⬝ᵥ (A *ᵥ x) = inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 (A *ᵥ x)) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [h1]
  refine (norm_inner_le_norm _ _).trans ?_
  have h2 : ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ a)‖ ≤ ‖A‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ a)‖ := by
    rw [← Matrix.toEuclideanCLM_toLp, Matrix.cstar_norm_def]
    exact ContinuousLinearMap.le_opNorm _ _
  have h3 : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ a)‖ ^ 2 = ∑ k, ‖x k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  calc _ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ a)‖ * (‖A‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ a)‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖A‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ a)‖ ^ 2 := by ring
    _ = _ := by rw [h3]

theorem tr_mul_psd_le {a : Type} [Fintype a] [DecidableEq a] (A ρ : Matrix a a ℂ)
    (hρ : ρ.PosSemidef) : ‖(A * ρ).trace‖ ≤ ‖A‖ * ρ.trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [star_eq_conjTranspose]
  have e1 : (A * (Bᴴ * B)).trace = ∑ i, star (fun k => star (B i k)) ⬝ᵥ (A *ᵥ fun k => star (B i k)) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, mulVec, Pi.star_apply, star_star,
      conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have e2 : (Bᴴ * B).trace.re = ∑ i, ∑ k, ‖star (B i k)‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [norm_star, Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [e1, e2, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => quad_le A _)


theorem tr_ptrace {r b : Type} [Fintype r] [DecidableEq r] [Fintype b] (K : Matrix b b ℂ)
    (X : Matrix (r × b) (r × b) ℂ) :
    (K * Matrix.of (fun k l => ∑ i, X (i, k) (i, l))).trace = (((1 : Matrix r r ℂ) ⊗ₖ K) * X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    one_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.mul_sum]
  have h1 : ∀ x x1, (∑ x2 : r, ∑ x3 : b, if x = x2 then K x1 x3 * X (x2, x3) (x, x1) else 0) =
      ∑ x3, K x1 x3 * X (x, x3) (x, x1) := by
    intro x x1; rw [Finset.sum_comm]; simp
  simp only [h1]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
  exact Finset.sum_comm

theorem ptrace_psd {r b : Type} [Fintype r] [Fintype b] (X : Matrix (r × b) (r × b) ℂ)
    (hX : X.PosSemidef) : (Matrix.of (fun k l => ∑ i, X (i, k) (i, l)) : Matrix b b ℂ).PosSemidef := by
  have : (Matrix.of (fun k l => ∑ i, X (i, k) (i, l)) : Matrix b b ℂ) =
      ∑ i, X.submatrix (fun k => (i, k)) (fun k => (i, k)) := by
    ext k l; simp [Matrix.sum_apply]
  rw [this]
  exact Matrix.posSemidef_sum _ fun i _ => hX.submatrix _

theorem ptrace_trace {r b : Type} [Fintype r] [Fintype b] (X : Matrix (r × b) (r × b) ℂ) :
    (Matrix.of (fun k l => ∑ i, X (i, k) (i, l)) : Matrix b b ℂ).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem norm_one_le {a : Type} [Fintype a] [DecidableEq a] : ‖(1 : Matrix a a ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

theorem norm_le_of_mulVec {a : Type} [Fintype a] [DecidableEq a] (M : Matrix a a ℂ)
    (h : ∀ x : a → ℂ, ∑ u, ‖(M *ᵥ x) u‖ ^ 2 ≤ ∑ u, ‖x u‖ ^ 2) : ‖M‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have h1 := h (WithLp.ofLp x)
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  have : (Matrix.toEuclideanCLM (𝕜 := ℂ) M) x = WithLp.toLp 2 (M *ᵥ WithLp.ofLp x) := by
    rw [← Matrix.toEuclideanCLM_toLp]
  rw [this]
  exact h1

theorem partial_perm_norm {a : Type} [Fintype a] [DecidableEq a] (P : a → Prop) [DecidablePred P]
    (g : a → a) (hg : ∀ u v, P u → P v → g u = g v → u = v) :
    ‖(Matrix.of fun u v => if P u ∧ v = g u then (1:ℂ) else 0 : Matrix a a ℂ)‖ ≤ 1 := by
  refine norm_le_of_mulVec _ fun x => ?_
  have e : ∀ u, (Matrix.of (fun u v => if P u ∧ v = g u then (1:ℂ) else 0) *ᵥ x) u =
      if P u then x (g u) else 0 := by
    intro u
    by_cases hu : P u <;> simp [hu, mulVec, dotProduct]
  simp only [e]
  have e2 : ∑ u, ‖(if P u then x (g u) else 0)‖ ^ 2 = ∑ u ∈ Finset.univ.filter P, ‖x (g u)‖ ^ 2 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ => ?_; split_ifs <;> simp
  rw [e2, ← Finset.sum_image (f := fun v => ‖x v‖ ^ 2) (fun u hu v hv huv => hg u v
    (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)

theorem norm_submatrix_le {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (A : Matrix a a ℂ) (f : b → a) (hf : Function.Injective f) : ‖A.submatrix f f‖ ≤ ‖A‖ := by
  let P : Matrix a b ℂ := Matrix.of fun x y => if x = f y then 1 else 0
  have hP : Pᴴ * P = 1 := by
    ext y y'
    simp only [P, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, one_apply]
    by_cases h : y = y'
    · subst h; simp
    · simp [h]
      intro x; exact h (hf x).symm
  have hsub : A.submatrix f f = Pᴴ * A * P := by
    ext y y'
    simp [P, Matrix.mul_apply, conjTranspose_apply]
  have hPn : ‖P‖ ≤ 1 := by
    have h1 : ‖P‖ * ‖P‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hP]; exact norm_one_le
    nlinarith [norm_nonneg P]
  rw [hsub]
  calc ‖Pᴴ * A * P‖ ≤ ‖Pᴴ * A‖ * ‖P‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Pᴴ‖ * ‖A‖) * ‖P‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖A‖) * 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]; gcongr
    _ = ‖A‖ := by ring

end ENERGYG

end

section -- ENERGY_rep
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace ENERGYG
open Matrix ScalablePassiveQRAM.Device

section Rep
variable {r p Q : Type} [Fintype r] [DecidableEq r] [Fintype p] [DecidableEq p] [Fintype Q] [DecidableEq Q]
  [Fintype (Q → Bool)] [DecidableEq (Q → Bool)]

abbrev EE (r p Q : Type) := r × (p × (Q → Bool))

def upd (R : Finset Q) (u : Q → Bool) (w : {s // s ∈ R} → Bool) : Q → Bool :=
  fun s => if h : s ∈ R then w ⟨s, h⟩ else u s

def krausM (R : Finset Q) (c : Q → Bool) (w : {s // s ∈ R} → Bool) :
    Matrix (r × (p × (Q → Bool))) (r × (p × (Q → Bool))) ℂ :=
  Matrix.of fun i a => if (∀ s ∈ R, i.2.2 s = c s) ∧ a = (i.1, (i.2.1, upd R i.2.2 w)) then 1 else 0

theorem kraus_term (R : Finset Q) (c : Q → Bool) (w : {s // s ∈ R} → Bool)
    (X : Matrix (r × (p × (Q → Bool))) (r × (p × (Q → Bool))) ℂ) (i j : r × (p × (Q → Bool))) :
    (krausM R c w * X * (krausM R c w)ᴴ : Matrix (EE r p Q) (EE r p Q) ℂ) i j =
      if (∀ s ∈ R, i.2.2 s = c s) ∧ (∀ s ∈ R, j.2.2 s = c s) then
        X (i.1, (i.2.1, upd R i.2.2 w)) (j.1, (j.2.1, upd R j.2.2 w)) else 0 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, krausM, Matrix.of_apply]
  by_cases hi : ∀ s ∈ R, i.2.2 s = c s <;> by_cases hj : ∀ s ∈ R, j.2.2 s = c s
  · have hi' : (∀ s ∈ R, i.2.2 s = c s) = True := eq_true hi
    have hj' : (∀ s ∈ R, j.2.2 s = c s) = True := eq_true hj
    simp only [hi', hj', true_and, and_self, if_true]
    simp
  all_goals simp [hi, hj]

theorem rep_eq_kraus (R : Finset Q) (c : Q → Bool) (X : Matrix (EE r p Q) (EE r p Q) ℂ) (i j : EE r p Q) :
    replace R c (fun a b => X (i.1,(i.2.1,a)) (j.1,(j.2.1,b))) i.2.2 j.2.2 =
    (∑ w, (krausM R c w * X * (krausM R c w)ᴴ : Matrix (EE r p Q) (EE r p Q) ℂ)) i j := by
  rw [Matrix.sum_apply]
  simp only [kraus_term]
  simp only [replace]
  by_cases hi : ∀ s ∈ R, i.2.2 s = c s
  · by_cases hj : ∀ s ∈ R, j.2.2 s = c s
    · rw [if_pos (fun s hs => ⟨hi s hs, hj s hs⟩)]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [if_pos ⟨hi, hj⟩]; rfl
    · rw [if_neg (fun h => hj fun s hs => (h s hs).2)]
      simp [hj]
  · rw [if_neg (fun h => hi fun s hs => (h s hs).1)]
    simp [hi]

theorem upd_key (R : Finset Q) (c : Q → Bool) (w : {s // s ∈ R} → Bool) (u a : r × (p × (Q → Bool))) :
    ((∀ s ∈ R, u.2.2 s = c s) ∧ a = (u.1, (u.2.1, upd R u.2.2 w))) ↔
      (u = (a.1, (a.2.1, upd R a.2.2 (fun s => c s))) ∧ (fun s : {s // s ∈ R} => a.2.2 s) = w) := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨a1, a2, a3⟩ := a
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hu, rfl, rfl, rfl⟩
    refine ⟨⟨rfl, rfl, ?_⟩, ?_⟩
    · funext s; by_cases hs : s ∈ R <;> simp [upd, hs, hu]
    · funext s; simp [upd, s.2]
  · rintro ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    refine ⟨fun s hs => by simp [upd, hs], rfl, rfl, ?_⟩
    funext s; by_cases hs : s ∈ R <;> simp [upd, hs]

theorem kraus_inv (R : Finset Q) (c : Q → Bool) (L : Matrix (r × (p × (Q → Bool))) (r × (p × (Q → Bool))) ℂ)
    (h0 : ∀ i j, (∃ s ∈ R, i.2.2 s ≠ j.2.2 s) → L i j = 0)
    (h1 : ∀ i j, (∀ s ∈ R, i.2.2 s = j.2.2 s) →
      L (i.1, (i.2.1, upd R i.2.2 (fun s => c s))) (j.1, (j.2.1, upd R j.2.2 (fun s => c s))) = L i j) :
    ∑ w, ((krausM R c w)ᴴ * L * krausM R c w : Matrix (EE r p Q) (EE r p Q) ℂ) = L := by
  ext a b
  have hM : ∀ w u x, (krausM (r := r) (p := p) R c w) u x =
      if u = (x.1, (x.2.1, upd R x.2.2 (fun s => c s))) ∧ (fun s : {s // s ∈ R} => x.2.2 s) = w then 1 else 0 := by
    intro w u x
    simp only [krausM, Matrix.of_apply]
    exact if_congr (upd_key R c w u x) rfl rfl
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, hM]
  have e : ∀ w, (∑ v, (∑ u, star (if u = (a.1, (a.2.1, upd R a.2.2 (fun s => c s))) ∧
      (fun s : {s // s ∈ R} => a.2.2 s) = w then (1:ℂ) else 0) * L u v) *
      (if v = (b.1, (b.2.1, upd R b.2.2 (fun s => c s))) ∧ (fun s : {s // s ∈ R} => b.2.2 s) = w then 1 else 0)) =
      if (fun s : {s // s ∈ R} => a.2.2 s) = w ∧ (fun s : {s // s ∈ R} => b.2.2 s) = w then
        L (a.1, (a.2.1, upd R a.2.2 (fun s => c s))) (b.1, (b.2.1, upd R b.2.2 (fun s => c s))) else 0 := by
    intro w
    by_cases ha : (fun s : {s // s ∈ R} => a.2.2 s) = w <;> by_cases hb : (fun s : {s // s ∈ R} => b.2.2 s) = w <;>
      simp [ha, hb]
  simp only [e]
  by_cases hab : (fun s : {s // s ∈ R} => a.2.2 s) = (fun s : {s // s ∈ R} => b.2.2 s)
  · rw [Finset.sum_eq_single (fun s : {s // s ∈ R} => a.2.2 s)]
    · rw [if_pos ⟨rfl, hab.symm⟩]
      exact h1 a b fun s hs => congrFun hab ⟨s, hs⟩
    · intro w _ hw; rw [if_neg (fun h => hw h.1.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero (fun w _ => if_neg (fun h => hab (h.1.trans h.2.symm)))]
    symm; apply h0
    by_contra hne
    push Not at hne
    exact hab (funext fun s => hne s s.2)


theorem kraus_inv_lift (R : Finset Q) (c : Q → Bool) (Ka : Matrix (p × (Q → Bool)) (p × (Q → Bool)) ℂ)
    (S0 : ∀ a b : p × (Q → Bool), (∃ s ∈ R, a.2 s ≠ b.2 s) → Ka a b = 0)
    (S1 : ∀ a b a' b' : p × (Q → Bool), (∀ s ∈ R, a.2 s = b.2 s) → (∀ s ∈ R, a'.2 s = b'.2 s) →
      (∀ s, s ∉ R → a'.2 s = a.2 s ∧ b'.2 s = b.2 s) → a'.1 = a.1 → b'.1 = b.1 → Ka a' b' = Ka a b) :
    ∑ w, ((krausM R c w)ᴴ * ((1 : Matrix r r ℂ) ⊗ₖ Ka) * krausM R c w : Matrix (EE r p Q) (EE r p Q) ℂ) =
      (1 : Matrix r r ℂ) ⊗ₖ Ka := by
  apply kraus_inv
  · intro i j h
    simp only [kroneckerMap_apply]
    rw [S0 i.2 j.2 h, mul_zero]
  · intro i j h
    simp only [kroneckerMap_apply]
    congr 1
    apply S1 i.2 j.2 _ _ h
    · intro s hs; simp [upd, hs]
    · intro s hs; simp [upd, hs]
    · rfl
    · rfl

theorem kraus_one (R : Finset Q) (c : Q → Bool) :
    ∑ w, ((krausM R c w)ᴴ * 1 * krausM R c w : Matrix (EE r p Q) (EE r p Q) ℂ) = 1 := by
  apply kraus_inv
  · intro i j h
    rw [one_apply_ne]
    rintro rfl; obtain ⟨s, _, hs⟩ := h; exact hs rfl
  · intro i j h
    by_cases hij : i = j
    · subst hij; simp
    · rw [one_apply_ne hij, one_apply_ne]
      intro e
      apply hij
      obtain ⟨i1, i2, i3⟩ := i
      obtain ⟨j1, j2, j3⟩ := j
      simp only [Prod.mk.injEq] at e ⊢
      refine ⟨e.1, e.2.1, funext fun s => ?_⟩
      by_cases hs : s ∈ R
      · exact h s hs
      · have := congrFun e.2.2 s
        simpa [upd, hs] using this

theorem kraus_psd (R : Finset Q) (c : Q → Bool) (X : Matrix (EE r p Q) (EE r p Q) ℂ) (hX : X.PosSemidef) :
    (∑ w, (krausM R c w * X * (krausM R c w)ᴴ : Matrix (EE r p Q) (EE r p Q) ℂ)).PosSemidef :=
  Matrix.posSemidef_sum _ fun w _ => hX.mul_mul_conjTranspose_same _

theorem kraus_trace (R : Finset Q) (c : Q → Bool) (L X : Matrix (EE r p Q) (EE r p Q) ℂ) :
    (L * ∑ w, (krausM R c w * X * (krausM R c w)ᴴ : Matrix (EE r p Q) (EE r p Q) ℂ)).trace =
      ((∑ w, ((krausM R c w)ᴴ * L * krausM R c w : Matrix (EE r p Q) (EE r p Q) ℂ)) * X).trace := by
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

end Rep

section Swap
variable {P A : Type} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]

theorem swap_inv (Z : P → Prop) (sw : (P → Bool) × ((P → Bool) × A) → (P → Bool) × ((P → Bool) × A))
    (hsw1 : ∀ i q, Z q → (sw i).1 q = i.2.1 q ∧ (sw i).2.1 q = i.1 q)
    (hsw2 : ∀ i q, ¬ Z q → (sw i).1 q = i.1 q ∧ (sw i).2.1 q = i.2.1 q)
    (hsw3 : ∀ i, (sw i).2.2 = i.2.2)
    (Ka : Matrix ((P → Bool) × A) ((P → Bool) × A) ℂ)
    (P0 : ∀ a b : (P → Bool) × A, (∃ q, Z q ∧ a.1 q ≠ b.1 q) → Ka a b = 0)
    (P1 : ∀ a b a' b' : (P → Bool) × A, (∀ q, Z q → a.1 q = b.1 q) → (∀ q, Z q → a'.1 q = b'.1 q) →
      (∀ q, ¬ Z q → a'.1 q = a.1 q ∧ b'.1 q = b.1 q) → a'.2 = a.2 → b'.2 = b.2 → Ka a' b' = Ka a b)
    (i j : (P → Bool) × ((P → Bool) × A)) :
    ((1 : Matrix (P → Bool) (P → Bool) ℂ) ⊗ₖ Ka) (sw i) (sw j) = ((1 : Matrix (P → Bool) (P → Bool) ℂ) ⊗ₖ Ka) i j := by
  simp only [kroneckerMap_apply]
  by_cases hA : ∃ q, Z q ∧ i.2.1 q ≠ j.2.1 q
  · obtain ⟨q, hq, hne⟩ := hA
    rw [P0 i.2 j.2 ⟨q, hq, hne⟩, one_apply_ne, zero_mul, mul_zero]
    intro e; apply hne
    have := congrFun e q
    rwa [(hsw1 i q hq).1, (hsw1 j q hq).1] at this
  · push Not at hA
    by_cases hB : i.1 = j.1
    · have e : (sw i).1 = (sw j).1 := by
        funext q
        by_cases hq : Z q
        · rw [(hsw1 i q hq).1, (hsw1 j q hq).1, hA q hq]
        · rw [(hsw2 i q hq).1, (hsw2 j q hq).1, hB]
      rw [e, hB, one_apply_eq, one_apply_eq, one_mul, one_mul]
      apply P1 i.2 j.2 _ _ hA
      · intro q hq; rw [(hsw1 i q hq).2, (hsw1 j q hq).2, hB]
      · intro q hq; exact ⟨(hsw2 i q hq).2, (hsw2 j q hq).2⟩
      · exact hsw3 i
      · exact hsw3 j
    · rw [one_apply_ne hB, zero_mul]
      by_cases e : (sw i).1 = (sw j).1
      · have : ∃ q, Z q ∧ i.1 q ≠ j.1 q := by
          by_contra hc
          push Not at hc
          apply hB; funext q
          by_cases hq : Z q
          · exact hc q hq
          · have := congrFun e q
            rwa [(hsw2 i q hq).1, (hsw2 j q hq).1] at this
        obtain ⟨q, hq, hne⟩ := this
        rw [P0 _ _ ⟨q, hq, by rw [(hsw1 i q hq).2, (hsw1 j q hq).2]; exact hne⟩, mul_zero]
      · rw [one_apply_ne e, zero_mul]

end Swap

theorem trace_submatrix_inv {E : Type} [Fintype E] (sw : E → E) (hinv : Function.Involutive sw)
    (L X : Matrix E E ℂ) (hL : ∀ i j, L (sw i) (sw j) = L i j) :
    (L * X.submatrix sw sw).trace = (L * X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp hinv.toPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp hinv.toPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [hL, hinv i, hinv j]

theorem trace_submatrix_inv' {E : Type} [Fintype E] (sw : E → E) (hinv : Function.Involutive sw)
    (X : Matrix E E ℂ) : (X.submatrix sw sw).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp hinv.toPerm (fun i => X i i)

end ENERGYG

end

section -- ENERGY_triv
open scoped BigOperators Matrix

namespace ENERGYG
open Matrix ScalablePassiveQRAM.Device

section Triv
variable {V : Type}

def flipB (z u : V → Bool) : V → Bool := fun q => xor (u q) (z q)

theorem flipB_flipB (z u : V → Bool) : flipB z (flipB z u) = u := by
  funext q; simp [flipB]

def Triv (T : Finset V) (A : Matrix (V → Bool) (V → Bool) ℂ) : Prop :=
  (∀ u v, (∃ q ∈ T, u q ≠ v q) → A u v = 0) ∧
  (∀ z : V → Bool, (∀ q, q ∉ T → z q = false) → ∀ u v, A (flipB z u) (flipB z v) = A u v)

variable {T : Finset V}

theorem Triv.zero : Triv T (0 : Matrix (V → Bool) (V → Bool) ℂ) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem Triv.add {A B : Matrix (V → Bool) (V → Bool) ℂ} (hA : Triv T A) (hB : Triv T B) : Triv T (A + B) :=
  ⟨fun u v h => by simp [hA.1 u v h, hB.1 u v h], fun z hz u v => by simp [hA.2 z hz u v, hB.2 z hz u v]⟩

theorem Triv.smul {A : Matrix (V → Bool) (V → Bool) ℂ} (c : ℂ) (hA : Triv T A) : Triv T (c • A) :=
  ⟨fun u v h => by simp [hA.1 u v h], fun z hz u v => by simp [hA.2 z hz u v]⟩

theorem Triv.conjTranspose {A : Matrix (V → Bool) (V → Bool) ℂ} (hA : Triv T A) : Triv T Aᴴ :=
  ⟨fun u v h => by
    obtain ⟨q, hq, h⟩ := h
    simp [hA.1 v u ⟨q, hq, Ne.symm h⟩], fun z hz u v => by simp [hA.2 z hz v u]⟩

theorem Triv.one [DecidableEq (V → Bool)] : Triv T (1 : Matrix (V → Bool) (V → Bool) ℂ) := by
  refine ⟨fun u v h => ?_, fun z hz u v => ?_⟩
  · obtain ⟨q, _, h⟩ := h
    rw [one_apply_ne]; intro e; exact h (congrFun e q)
  · by_cases h : u = v
    · subst h; simp
    · rw [one_apply_ne h, one_apply_ne]
      intro e; apply h
      have := congrArg (flipB z) e
      rwa [flipB_flipB, flipB_flipB] at this

theorem Triv.mul [Fintype (V → Bool)] {A B : Matrix (V → Bool) (V → Bool) ℂ} (hA : Triv T A) (hB : Triv T B) :
    Triv T (A * B) := by
  refine ⟨fun u v h => ?_, fun z hz u v => ?_⟩
  · obtain ⟨q, hq, h⟩ := h
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x q = u q
    · rw [hB.1 x v ⟨q, hq, by rw [hx]; exact h⟩, mul_zero]
    · rw [hA.1 u x ⟨q, hq, Ne.symm hx⟩, zero_mul]
  · simp only [Matrix.mul_apply]
    let e : (V → Bool) ≃ (V → Bool) := ⟨flipB z, flipB z, flipB_flipB z, flipB_flipB z⟩
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    show A (flipB z u) (flipB z x) * B (flipB z x) (flipB z v) = _
    rw [hA.2 z hz, hB.2 z hz]

theorem Triv.list_sum {l : List (Matrix (V → Bool) (V → Bool) ℂ)} (h : ∀ A ∈ l, Triv T A) : Triv T l.sum := by
  induction l with
  | nil => exact Triv.zero
  | cons A l ih =>
    rw [List.sum_cons]
    exact (h A (by simp)).add (ih fun B hB => h B (by simp [hB]))

theorem Triv.list_prod [Fintype (V → Bool)] [DecidableEq (V → Bool)] {l : List (Matrix (V → Bool) (V → Bool) ℂ)}
    (h : ∀ A ∈ l, Triv T A) : Triv T l.prod := by
  induction l with
  | nil => exact Triv.one
  | cons A l ih =>
    rw [List.prod_cons]
    exact (h A (by simp)).mul (ih fun B hB => h B (by simp [hB]))

theorem Triv.finset_sum {ι : Type} (s : Finset ι) {f : ι → Matrix (V → Bool) (V → Bool) ℂ}
    (h : ∀ i ∈ s, Triv T (f i)) : Triv T (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Triv.zero : Triv T (0 : Matrix (V → Bool) (V → Bool) ℂ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

/-- relational form -/
theorem Triv.rel {A : Matrix (V → Bool) (V → Bool) ℂ} (hA : Triv T A) (u v u' v' : V → Bool)
    (h1 : ∀ q ∈ T, u q = v q) (h2 : ∀ q ∈ T, u' q = v' q) (h3 : ∀ q, q ∉ T → u' q = u q ∧ v' q = v q) :
    A u' v' = A u v := by
  have hz : ∀ q, q ∉ T → (fun q => xor (u q) (u' q)) q = false := by
    intro q hq; simp [(h3 q hq).1]
  have e1 : flipB (fun q => xor (u q) (u' q)) u = u' := by
    funext q; simp [flipB]
  have e2 : flipB (fun q => xor (u q) (u' q)) v = v' := by
    funext q
    by_cases hq : q ∈ T
    · simp [flipB, h1 q hq, h2 q hq]
    · simp [flipB, (h3 q hq).1, (h3 q hq).2]
  rw [← e1, ← e2, hA.2 _ hz]

end Triv

section Dev
variable {n : ℕ}

theorem triv_onQubit (T : Finset (Qubit n)) (q : Qubit n) (hq : q ∉ T) (B : Op Bool) :
    Triv T (onQubit q B) := by
  refine ⟨fun u v h => ?_, fun z hz u v => ?_⟩
  · obtain ⟨s, hs, h⟩ := h
    simp only [onQubit]
    rw [if_neg]
    intro hall
    exact h (hall s (fun e => hq (e ▸ hs)))
  · simp only [onQubit, flipB]
    have hzq : z q = false := hz q hq
    simp only [hzq, Bool.xor_false]
    congr 1
    apply propext
    refine forall_congr' fun r => imp_congr_right fun _ => ?_
    cases z r <;> simp

theorem triv_raising (T : Finset (Qubit n)) (q : Qubit n) (hq : q ∉ T) : Triv T (raising q) :=
  triv_onQubit T q hq _

theorem triv_lowering (T : Finset (Qubit n)) (q : Qubit n) (hq : q ∉ T) : Triv T (lowering q) :=
  (triv_raising T q hq).conjTranspose

theorem triv_number (T : Finset (Qubit n)) (q : Qubit n) (hq : q ∉ T) : Triv T (number q) :=
  triv_onQubit T q hq _

end Dev
end ENERGYG

end

section -- ENERGY_dev
open scoped BigOperators Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section

namespace ENERGYD
open Matrix ScalablePassiveQRAM.Device ENERGYG
variable {n : ℕ}

theorem raising_eq (q : Qubit n) :
    raising q = Matrix.of fun u v => if u q = true ∧ v = Function.update u q false then (1:ℂ) else 0 := by
  ext u v
  have key : (u q = true ∧ v = Function.update u q false) ↔
      ((∀ r, r ≠ q → u r = v r) ∧ (u q = true ∧ v q = false)) := by
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨fun r hr => by simp [hr], h1, by simp⟩
    · rintro ⟨h2, h1, hv⟩
      refine ⟨h1, funext fun r => ?_⟩
      by_cases hr : r = q
      · subst hr; simp [hv]
      · simp [hr, h2 r hr]
  simp only [raising, onQubit, outer, ket, Matrix.of_apply, key]
  by_cases h2 : ∀ r, r ≠ q → u r = v r <;> by_cases hu : u q = true <;> by_cases hv : v q = false <;>
    simp [h2, hu, hv]

theorem number_eq (q : Qubit n) :
    number q = Matrix.of fun u v => if u q = true ∧ v = u then (1:ℂ) else 0 := by
  ext u v
  have key : (u q = true ∧ v = u) ↔ ((∀ r, r ≠ q → u r = v r) ∧ (u q = true ∧ v q = true)) := by
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨fun r hr => rfl, h1, h1⟩
    · rintro ⟨h2, h1, hv⟩
      refine ⟨h1, funext fun r => ?_⟩
      by_cases hr : r = q
      · subst hr; simp [hv, h1]
      · exact (h2 r hr).symm
  simp only [number, onQubit, outer, ket, Matrix.of_apply, key]
  by_cases h2 : ∀ r, r ≠ q → u r = v r <;> by_cases hu : u q = true <;> by_cases hv : v q = true <;>
    simp [h2, hu, hv]

theorem norm_raising (q : Qubit n) : ‖raising q‖ ≤ 1 := by
  rw [raising_eq]
  refine partial_perm_norm (fun u : Basis n => u q = true) (fun u => Function.update u q false) ?_
  intro u v hu hv huv
  funext r
  by_cases hr : r = q
  · subst hr; rw [hu, hv]
  · have := congrFun huv r; simpa [hr] using this

theorem norm_lowering (q : Qubit n) : ‖lowering q‖ ≤ 1 := by
  unfold lowering; rw [l2_opNorm_conjTranspose]; exact norm_raising q

theorem norm_number (q : Qubit n) : ‖number q‖ ≤ 1 := by
  rw [number_eq]
  exact partial_perm_norm (fun u : Basis n => u q = true) id (fun u v _ _ h => h)

theorem number_herm (q : Qubit n) : (number q).IsHermitian := by
  rw [number_eq]
  ext u v
  simp only [conjTranspose_apply, Matrix.of_apply]
  by_cases h : v = u
  · subst h; split_ifs <;> simp
  · rw [if_neg (fun h' => h h'.2.symm), if_neg (fun h' => h h'.2)]; simp

theorem monomial_op (qs : List (Qubit n × Bool)) :
    (monomial qs).operator = (qs.map fun x => if x.2 then raising x.1 else lowering x.1).prod := rfl

theorem mem_monomial_support (qs : List (Qubit n × Bool)) (q : Qubit n) :
    q ∈ (monomial qs).support ↔ ∃ b, (q, b) ∈ qs := by
  unfold monomial; simp

theorem norm_monomial (qs : List (Qubit n × Bool)) : ‖(monomial qs).operator‖ ≤ 1 := by
  rw [monomial_op]
  induction qs with
  | nil => exact norm_one_le
  | cons x qs ih =>
    rw [List.map_cons, List.prod_cons]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    have hx : ‖(if x.2 then raising x.1 else lowering x.1)‖ ≤ 1 := by
      split_ifs
      · exact norm_raising _
      · exact norm_lowering _
    calc _ ≤ 1 * 1 := mul_le_mul hx ih (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem triv_monomial (qs : List (Qubit n × Bool)) (T : Finset (Qubit n))
    (h : Disjoint (monomial qs).support T) : Triv T (monomial qs).operator := by
  rw [monomial_op]
  apply Triv.list_prod
  intro A hA
  rw [List.mem_map] at hA
  obtain ⟨x, hx, rfl⟩ := hA
  have hxT : x.1 ∉ T := by
    exact Finset.disjoint_left.mp h ((mem_monomial_support qs x.1).mpr ⟨x.2, hx⟩)
  split_ifs
  · exact triv_raising T x.1 hxT
  · exact triv_lowering T x.1 hxT


def PortOK (n j : ℕ) (q : Qubit n) : Prop :=
  ∃ k b into d, q = portQ n k b ∧ ((schedule n)[j]? = some (.exchange (.address k) into d) ∨
     (k = n ∧ (schedule n)[j]? = some (.exchange .bus into d)))

def SuppOK (n j : ℕ) (q : Qubit n) : Prop :=
  (∃ p s, q = carrierQ n j p s) ∨ (∃ p s, q = carrierQ n (j+1) p s) ∨
  (∃ x, q = Sum.inr (Sum.inl (Sum.inr x))) ∨ (∃ x, q = Sum.inr (Sum.inr x)) ∨ PortOK n j q

def IsExch (n j : ℕ) : Prop := ∃ r i d, (schedule n)[j]? = some (.exchange r i d)

def Good (n j : ℕ) (t : Transition n) : Prop :=
  (∀ T, Disjoint t.support T → Triv T t.operator) ∧ (∀ q ∈ t.support, SuppOK n j q) ∧
  (IsExch n j → ‖t.operator‖ ≤ 1)

theorem good_monomial (j : ℕ) (qs : List (Qubit n × Bool)) (h : ∀ x ∈ qs, SuppOK n j x.1) :
    Good n j (monomial qs) :=
  ⟨fun T hT => triv_monomial qs T hT, fun q hq => by
    obtain ⟨b, hb⟩ := (mem_monomial_support qs q).mp hq
    exact h _ hb, fun _ => norm_monomial qs⟩

theorem switch_ok {d r : ℕ} {p : ℕ → Bool} {c : Bool} {q : Qubit n} (h : switchQ n d r p c = some q) :
    ∃ x, q = Sum.inr (Sum.inl (Sum.inr x)) := by
  unfold switchQ at h
  split_ifs at h
  exact ⟨_, (Option.some.inj h).symm⟩

theorem good_of_mem {j : ℕ} {t : Transition n} (ht : t ∈ transitions n j) : Good n j t := by
  unfold transitions at ht
  split at ht
  · simp at ht
  · rename_i r into d hsch
    simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at ht
    obtain ⟨v, _, c, _, q, hq, rfl⟩ := ht
    have hqok : SuppOK n j q := by
      cases r with
      | address k =>
        simp only [exchangeQ, Option.some.injEq] at hq; subst hq
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, c, into, d, rfl, Or.inl hsch⟩)))
      | bus =>
        simp only [exchangeQ, Option.some.injEq] at hq; subst hq
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n, c, into, d, rfl, Or.inr ⟨rfl, hsch⟩⟩)))
      | switch dd rr =>
        simp only [exchangeQ] at hq
        exact Or.inr (Or.inr (Or.inl (switch_ok hq)))
    split_ifs
    · apply good_monomial
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · exact Or.inl ⟨_, _, rfl⟩
      · exact hqok
    · apply good_monomial
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · exact Or.inl ⟨_, _, rfl⟩
      · exact hqok
  · rename_i d down bit hsch
    simp only [List.mem_flatMap, List.mem_filterMap] at ht
    obtain ⟨v, _, c, _, s, _, h⟩ := ht
    split at h
    · rename_i old new hold hnew
      obtain rfl := Option.some.inj h
      apply good_monomial
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · exact Or.inl ⟨_, _, rfl⟩
      · exact Or.inr (Or.inr (Or.inl (switch_ok hold)))
      · exact Or.inr (Or.inr (Or.inl (switch_ok hnew)))
    · simp at h
  · rename_i hsch
    simp only [List.mem_flatMap, List.mem_map] at ht
    obtain ⟨x, _, c, _, rfl⟩ := ht
    refine ⟨fun T hT => ?_, fun q hq => ?_, fun hex => ?_⟩
    · have hm := fun q (hq : q ∈ _) => Finset.disjoint_left.mp hT hq
      have h1 := hm (carrierQ n j (bits n x) (bitFlavor c)) (by simp)
      have h2 := hm (carrierQ n (j+1) (bits n x) (bitFlavor c)) (by cases c <;> simp [bitFlavor])
      have h3 := hm (carrierQ n (j+1) (bits n x) (bitFlavor !c)) (by cases c <;> simp [bitFlavor])
      have h4 := hm (memoryQ n x) (by simp)
      exact (((triv_raising T _ h2).mul (triv_lowering T _ h1)).mul (triv_onQubit T _ h4 _)).add
        (((triv_raising T _ h3).mul (triv_lowering T _ h1)).mul (triv_onQubit T _ h4 _))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨_, _, rfl⟩
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩)))
    · obtain ⟨r, i, d, h⟩ := hex
      rw [hsch] at h
      simp at h


theorem list_sum_map_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem range_sum_single (L j0 : ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ j < L, f j ≤ if j = j0 then c else 0) :
    ((List.range L).map f).sum ≤ c := by
  have : ∀ M, M ≤ L → ((List.range M).map f).sum ≤ if j0 < M then c else 0 := by
    intro M
    induction M with
    | zero => intro _; simp
    | succ M ih =>
      intro hM
      rw [List.range_succ, List.map_append, List.sum_append]
      have h1 := ih (by omega)
      have h2 := h M (by omega)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      by_cases hj : j0 < M
      · rw [if_pos hj] at h1; rw [if_neg (by omega)] at h2; rw [if_pos (by omega)]; omega
      · rw [if_neg hj] at h1
        by_cases hjM : M = j0
        · rw [if_pos hjM] at h2; rw [if_pos (by omega)]; omega
        · rw [if_neg hjM] at h2; rw [if_neg (by omega)]; omega
  refine (this L le_rfl).trans ?_
  split_ifs <;> omega

theorem nodes_length (d : ℕ) : (nodes d).length = 2 ^ d := by
  simp [nodes]

theorem trans_length_exch {j : ℕ} {r : ExchangePort} {i : Bool} {d : ℕ}
    (h : (schedule n)[j]? = some (.exchange r i d)) : (transitions n j).length ≤ 2 * 2 ^ d := by
  unfold transitions
  simp only [h]
  rw [List.length_flatMap]
  have hb : ∀ x ∈ (nodes d).map (fun v => ([false, true].filterMap fun c =>
      (exchangeQ n (bits d v) r c).map fun q =>
        if i = true then monomial [(carrierQ n (j+1) (bits d v) (bitFlavor c),true),
          (carrierQ n j (bits d v) 0,false), (q,false)]
        else monomial [(carrierQ n (j+1) (bits d v) 0,true),
          (carrierQ n j (bits d v) (bitFlavor c),false), (q,true)]).length), x ≤ 2 := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨v, _, rfl⟩ := hx
    exact (List.length_filterMap_le _ _).trans (by simp)
  refine (List.sum_le_card_nsmul _ _ hb).trans ?_
  rw [List.length_map, nodes_length, smul_eq_mul, mul_comm]

theorem sched_zero (hn : 1 ≤ n) : (schedule n)[0]? = some (.exchange (.address 0) true 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [schedule, List.range_succ_eq_map, load]

theorem sched_last (hn : 1 ≤ n) : ∃ Y, schedule n = Y ++ [.exchange (.address 0) false 0] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨(List.range (m+1)).flatMap load ++ query (m+1) ++
    ((List.range m).map Nat.succ).reverse.flatMap (unload (m+1)) ++
    [.exchange (.switch 0 (visits (m+1) 0)) true 0], ?_⟩
  simp [schedule, List.range_succ_eq_map (n := m), unload, List.flatMap_append]

theorem length_pos (hn : 1 ≤ n) : 1 ≤ length n := by
  obtain ⟨Y, hY⟩ := sched_last hn
  unfold length; rw [hY]; simp

theorem sched_last' (hn : 1 ≤ n) : (schedule n)[length n - 1]? = some (.exchange (.address 0) false 0) := by
  obtain ⟨Y, hY⟩ := sched_last hn
  unfold length; rw [hY]; simp

def gk (n k : ℕ) : Option Operation → ℕ
  | some (.exchange (.address k') _ d) => if k' % (n+1) = k % (n+1) then 2 * 2 ^ d else 0
  | some (.exchange .bus _ d) => if n % (n+1) = k % (n+1) then 2 * 2 ^ d else 0
  | _ => 0

theorem range_getElem_sum {α : Type} (l : List α) (f : Option α → ℕ) :
    ((List.range l.length).map fun j => f l[j]?).sum = (l.map fun a => f (some a)).sum := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map] at h2
    simp [List.getElem?_eq_getElem h2]

theorem flatMap_map_sum {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem gk_sum (k : ℕ) (hk : k ≤ n) : ((schedule n).map fun o => gk n k (some o)).sum ≤ 4 := by
  have hk' : k % (n+1) = k := Nat.mod_eq_of_lt (by omega)
  have hn' : n % (n+1) = n := Nat.mod_eq_of_lt (by omega)
  have hload : ∀ m, ((load m).map fun o => gk n k (some o)).sum = if m % (n+1) = k % (n+1) then 2 else 0 := by
    intro m; simp [load, gk, Function.comp_def]
  have hunload : ∀ m, ((unload n m).map fun o => gk n k (some o)).sum =
      if m % (n+1) = k % (n+1) then 2 else 0 := by
    intro m; simp [unload, gk, Function.comp_def]
  have hquery : ((query n).map fun o => gk n k (some o)).sum = if n % (n+1) = k % (n+1) then 4 else 0 := by
    simp [query, gk, Function.comp_def]; split_ifs <;> rfl
  simp only [schedule, List.map_append, List.sum_append, flatMap_map_sum, hload, hunload, hquery]
  rw [List.map_reverse, List.sum_reverse, hk', hn']
  rcases Nat.lt_or_ge k n with hkn | hkn
  · have hr : ((List.range n).map fun a => if a % (n + 1) = k then 2 else 0).sum ≤ 2 := by
      apply range_sum_single n k _ 2
      intro j hj
      rw [Nat.mod_eq_of_lt (by omega : j < n + 1)]
    rw [if_neg (by omega)]
    omega
  · have hr : ((List.range n).map fun a => if a % (n + 1) = k then 2 else 0).sum ≤ 0 := by
      apply range_sum_single n k _ 0
      intro j hj
      rw [Nat.mod_eq_of_lt (by omega : j < n + 1), if_neg (by omega)]; simp
    split_ifs <;> omega


theorem portQ_inj {k k' : ℕ} {b b' : Bool} (h : portQ n k b = portQ n k' b') : k % (n+1) = k' % (n+1) := by
  simp only [portQ, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h; exact h.1

theorem port_touch_le (k j : ℕ) (S : Finset (Qubit n)) (hS : ∀ q ∈ S, ∃ b, q = portQ n k b)
    (p : Transition n → Bool) (hp : ∀ t, p t = true → ¬ Disjoint t.support S) :
    ((transitions n j).filter p).length ≤ gk n k (schedule n)[j]? := by
  by_cases hex : ∃ k' into d, ((schedule n)[j]? = some (.exchange (.address k') into d) ∧ k' % (n+1) = k % (n+1)) ∨
      ((schedule n)[j]? = some (.exchange .bus into d) ∧ n % (n+1) = k % (n+1))
  · obtain ⟨k', into, d, h⟩ := hex
    rcases h with ⟨h, hk⟩ | ⟨h, hk⟩
    · rw [h]; simp only [gk, if_pos hk]
      exact (List.length_filter_le _ _).trans (trans_length_exch h)
    · rw [h]; simp only [gk, if_pos hk]
      exact (List.length_filter_le _ _).trans (trans_length_exch h)
  · have : (transitions n j).filter p = [] := by
      rw [List.filter_eq_nil_iff]
      intro t ht hpt
      obtain ⟨q, hq1, hq2⟩ := Finset.not_disjoint_iff.mp (hp t hpt)
      obtain ⟨b, rfl⟩ := hS q hq2
      rcases (good_of_mem ht).2.1 _ hq1 with ⟨p', s, h⟩ | ⟨p', s, h⟩ | ⟨x, h⟩ | ⟨x, h⟩ | ⟨k', b', into, d, h, hs⟩
      · simp [portQ, carrierQ] at h
      · simp [portQ, carrierQ] at h
      · simp [portQ] at h
      · simp [portQ] at h
      · have hk := portQ_inj h
        rcases hs with hs | ⟨hkn, hs⟩
        · exact hex ⟨k', into, d, Or.inl ⟨hs, hk.symm⟩⟩
        · exact hex ⟨k', into, d, Or.inr ⟨hs, by rw [hk, hkn]⟩⟩
    rw [this]; simp

theorem port_count (k : ℕ) (hk : k ≤ n) (S : Finset (Qubit n)) (hS : ∀ q ∈ S, ∃ b, q = portQ n k b)
    (p : Transition n → Bool) (hp : ∀ t, p t = true → ¬ Disjoint t.support S) :
    ((List.range (length n)).map fun j => ((transitions n j).filter p).length).sum ≤ 4 := by
  refine (list_sum_map_le _ _ (fun j => gk n k (schedule n)[j]?) fun j _ => port_touch_le k j S hS p hp).trans ?_
  unfold length
  rw [range_getElem_sum]
  exact gk_sum k hk

theorem mem_rootCarrier {l : ℕ} {c : Auxiliary n} (h : c ∈ rootCarrier n l) :
    ∃ k v s, c = Sum.inl ⟨k, v, s⟩ ∧ k.val = l := by
  unfold rootCarrier at h
  simp only [Finset.mem_filter] at h
  rcases c with ⟨k, v, s⟩ | x
  · exact ⟨k, v, s, rfl, h.2.1⟩
  · simp at h

theorem root_touch (l j : ℕ) (hj : j < length n) (S : Finset (Qubit n))
    (hS : ∀ q ∈ S, ∃ c ∈ rootCarrier n l, q = Sum.inr (Sum.inl c)) (t : Transition n)
    (ht : t ∈ transitions n j) (h : ¬ Disjoint t.support S) : j = l ∨ j + 1 = l := by
  obtain ⟨q, hq1, hq2⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨c, hc, rfl⟩ := hS q hq2
  obtain ⟨k, v, s, rfl, hk⟩ := mem_rootCarrier hc
  rcases (good_of_mem ht).2.1 _ hq1 with ⟨p', s', h⟩ | ⟨p', s', h⟩ | ⟨x, h⟩ | ⟨x, h⟩ | ⟨k', b', into, d, h, hs⟩
  · left
    simp only [carrierQ, Sum.inr.injEq, Sum.inl.injEq] at h
    have := congrArg (fun z : Carrier n => z.1.val) h
    simp only at this
    rw [← hk, this, Nat.mod_eq_of_lt (by omega)]
  · right
    simp only [carrierQ, Sum.inr.injEq, Sum.inl.injEq] at h
    have := congrArg (fun z : Carrier n => z.1.val) h
    simp only at this
    rw [← hk, this, Nat.mod_eq_of_lt (by omega)]
  · simp at h
  · simp at h
  · simp [portQ] at h

theorem root_count0 (hn : 1 ≤ n) (S : Finset (Qubit n))
    (hS : ∀ q ∈ S, ∃ c ∈ rootCarrier n 0, q = Sum.inr (Sum.inl c))
    (p : Transition n → Bool) (hp : ∀ t, p t = true → ¬ Disjoint t.support S) :
    ((List.range (length n)).map fun j => ((transitions n j).filter p).length).sum ≤ 2 := by
  apply range_sum_single _ 0 _ 2
  intro j hj
  split_ifs with h0
  · subst h0
    exact (List.length_filter_le _ _).trans (trans_length_exch (sched_zero hn))
  · rw [Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro t ht hpt
    rcases root_touch 0 j hj S hS t ht (hp t hpt) with h | h <;> omega

theorem root_countL (hn : 1 ≤ n) (S : Finset (Qubit n))
    (hS : ∀ q ∈ S, ∃ c ∈ rootCarrier n (length n), q = Sum.inr (Sum.inl c))
    (p : Transition n → Bool) (hp : ∀ t, p t = true → ¬ Disjoint t.support S) :
    ((List.range (length n)).map fun j => ((transitions n j).filter p).length).sum ≤ 2 := by
  apply range_sum_single _ (length n - 1) _ 2
  intro j hj
  split_ifs with h0
  · subst h0
    exact (List.length_filter_le _ _).trans (trans_length_exch (sched_last' hn))
  · rw [Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro t ht hpt
    rcases root_touch (length n) j hj S hS t ht (hp t hpt) with h | h <;> omega

end ENERGYD

end
end

section -- ENERGY_dev2
open scoped BigOperators Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section

namespace ENERGYD
open Matrix ScalablePassiveQRAM.Device ENERGYG
variable {n : ℕ}

theorem list_norm_sum_le {E : Type} [SeminormedAddCommGroup E] (l : List E) :
    ‖l.sum‖ ≤ (l.map norm).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le _ _).trans (by linarith)

theorem foldl_max_ge (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max a y)
    refine ⟨(le_max_left a y).trans h1, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact (le_max_right a x).trans h1
    · exact h2 x hx

theorem jStar_nonneg (Ω : ℝ) : 0 ≤ jStar n Ω := (foldl_max_ge _ 0).1

theorem coupling_le_jStar (Ω : ℝ) {j : ℕ} (hj : j < length n) : coupling n Ω j ≤ jStar n Ω :=
  (foldl_max_ge _ 0).2 _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

theorem coupling_nonneg {Ω : ℝ} (hΩ : 0 ≤ Ω) (j : ℕ) : 0 ≤ coupling n Ω j := by
  unfold coupling; positivity

theorem norm_interaction {Ω : ℝ} (hΩ : 0 ≤ Ω) {j : ℕ} (hj : j < length n) {t : Transition n}
    (ht : ‖t.operator‖ ≤ 1) : ‖interaction n Ω j t‖ ≤ 2 * jStar n Ω := by
  unfold interaction
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (coupling_nonneg hΩ j)]
  have h2 : ‖t.operator + t.operatorᴴ‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [l2_opNorm_conjTranspose]; linarith
  have := coupling_le_jStar (n := n) Ω hj
  have h0 := coupling_nonneg (n := n) hΩ j
  nlinarith

theorem assemble_inj (D : Database n) {a b : Sector n} (h : assemble n a.1 a.2 D = assemble n b.1 b.2 D) :
    a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have e1 : a1 = b1 := funext fun q => congrFun h (Sum.inl q)
  have e2 : a2 = b2 := funext fun q => congrFun h (Sum.inr (Sum.inl q))
  rw [e1, e2]

theorem norm_sector [DecidableEq (Sector n)] (D : Database n) (A : Op (Basis n)) :
    ‖sectorMatrix n D A‖ ≤ ‖A‖ := by
  have : sectorMatrix n D A = A.submatrix (fun i : Sector n => assemble n i.1 i.2 D)
      (fun i : Sector n => assemble n i.1 i.2 D) := rfl
  rw [this]
  exact norm_submatrix_le A _ (fun a b h => assemble_inj D h)

theorem touch_eq (Ω Δ : ℝ) (D : Database n) (S : Finset (Qubit n)) :
    ∃ p : Transition n → Bool, (∀ t, p t = true ↔ ¬ Disjoint t.support S) ∧
      touchHamiltonian n Ω Δ D S = sectorMatrix n D (
        ((List.range (length n)).map fun j => (((transitions n j).filter p).map (interaction n Ω j)).sum).sum +
        ∑ q ∈ S, (Δ * pinningWeight q : ℂ) • number q) :=
  ⟨_, fun t => by simp, rfl⟩

theorem pinningWeight_le (q : Qubit n) : 0 ≤ pinningWeight q ∧ pinningWeight q ≤ 2 := by
  rcases q with q | (⟨j, v, s⟩ | q) | q <;> simp only [pinningWeight] <;> norm_num
  split_ifs <;> norm_num

theorem touch_norm [DecidableEq (Sector n)] {Ω Δ : ℝ} (hΩ : 0 ≤ Ω) (hΔ : 0 ≤ Δ) (D : Database n)
    (S : Finset (Qubit n)) (N : ℕ)
    (hex : ∀ j < length n, ∀ t ∈ transitions n j, ¬ Disjoint t.support S → IsExch n j)
    (hN : ∀ p : Transition n → Bool, (∀ t, p t = true → ¬ Disjoint t.support S) →
      ((List.range (length n)).map fun j => ((transitions n j).filter p).length).sum ≤ N) :
    ‖touchHamiltonian n Ω Δ D S‖ ≤ 2 * jStar n Ω * N + 2 * Δ * S.card := by
  obtain ⟨p, hp, heq⟩ := touch_eq Ω Δ D S
  rw [heq]
  refine (norm_sector D _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · refine (list_norm_sum_le _).trans ?_
    rw [List.map_map]
    have hj : ∀ j ∈ List.range (length n),
        ((norm ∘ fun j => (((transitions n j).filter p).map (interaction n Ω j)).sum) j) ≤
          (((transitions n j).filter p).length : ℝ) * (2 * jStar n Ω) := by
      intro j hjr
      have hjL := List.mem_range.mp hjr
      simp only [Function.comp]
      refine (list_norm_sum_le _).trans ?_
      have hb : ∀ x ∈ (((transitions n j).filter p).map (interaction n Ω j)).map norm, x ≤ 2 * jStar n Ω := by
        intro x hx
        simp only [List.map_map, List.mem_map, List.mem_filter, Function.comp] at hx
        obtain ⟨t, ⟨ht, hpt⟩, rfl⟩ := hx
        exact norm_interaction hΩ hjL ((good_of_mem ht).2.2 (hex j hjL t ht ((hp t).mp hpt)))
      refine (List.sum_le_card_nsmul _ _ hb).trans ?_
      simp [nsmul_eq_mul]
    refine (List.sum_le_sum hj).trans ?_
    rw [List.sum_map_mul_right]
    have hNp := hN p (fun t ht => (hp t).mp ht)
    have hcast : ((List.range (length n)).map fun j => (((transitions n j).filter p).length : ℝ)).sum =
        (((List.range (length n)).map fun j => ((transitions n j).filter p).length).sum : ℝ) := by
      rw [Nat.cast_list_sum, List.map_map]; rfl
    rw [hcast]
    have := jStar_nonneg (n := n) Ω
    have hN' : (((List.range (length n)).map fun j => ((transitions n j).filter p).length).sum : ℝ) ≤ N := by
      exact_mod_cast hNp
    nlinarith
  · refine (norm_sum_le _ _).trans ?_
    have : ∀ q ∈ S, ‖(Δ * pinningWeight q : ℂ) • number q‖ ≤ 2 * Δ := by
      intro q _
      rw [norm_smul]
      have hw := pinningWeight_le q
      have h1 : ‖(Δ * pinningWeight q : ℂ)‖ = Δ * pinningWeight q := by
        rw [show (Δ * pinningWeight q : ℂ) = ((Δ * pinningWeight q : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hΔ hw.1)]
      rw [h1]
      have := norm_number q
      have h3 : Δ * pinningWeight q ≤ 2 * Δ := by nlinarith
      calc Δ * pinningWeight q * ‖number q‖ ≤ Δ * pinningWeight q * 1 :=
            mul_le_mul_of_nonneg_left this (mul_nonneg hΔ hw.1)
        _ ≤ 2 * Δ := by linarith
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]; linarith


theorem filter_split {α β : Type} [AddCommMonoid β] (l : List α) (p : α → Bool) (f : α → β) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter (fun a => !p a)).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a = true
    · simp [List.filter_cons, h, ih, add_assoc]
    · simp [List.filter_cons, h, ih]; abel

theorem triv_interaction (Ω : ℝ) {j : ℕ} {t : Transition n} (ht : t ∈ transitions n j) (S : Finset (Qubit n))
    (hd : Disjoint t.support S) : Triv S (interaction n Ω j t) := by
  have hT := (good_of_mem ht).1 S hd
  exact (hT.add hT.conjTranspose).smul _

theorem decomp (Ω Δ : ℝ) (D : Database n) (S : Finset (Qubit n)) :
    ∃ B, sectorHamiltonian n Ω Δ D = touchHamiltonian n Ω Δ D S + sectorMatrix n D B ∧ Triv S B := by
  classical
  obtain ⟨p, hp, heq⟩ := touch_eq Ω Δ D S
  refine ⟨((List.range (length n)).map fun j =>
      (((transitions n j).filter (fun t => !p t)).map (interaction n Ω j)).sum).sum +
      ∑ q ∈ Sᶜ, (Δ * pinningWeight q : ℂ) • number q, ?_, ?_⟩
  · rw [heq]
    have hadd : ∀ A B, sectorMatrix n D (A + B) = sectorMatrix n D A + sectorMatrix n D B := fun A B => rfl
    rw [← hadd]
    unfold sectorHamiltonian
    congr 1
    unfold physicalHamiltonian hamiltonian pinning
    rw [← Finset.sum_add_sum_compl S]
    have : ((List.range (length n)).map fun j => ((transitions n j).map (interaction n Ω j)).sum).sum =
        ((List.range (length n)).map fun j => (((transitions n j).filter p).map (interaction n Ω j)).sum).sum +
        ((List.range (length n)).map fun j =>
          (((transitions n j).filter (fun t => !p t)).map (interaction n Ω j)).sum).sum := by
      rw [← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      exact filter_split _ p _
    rw [this]; abel
  · refine Triv.add (Triv.list_sum ?_) (Triv.finset_sum _ ?_)
    · intro A hA
      rw [List.mem_map] at hA
      obtain ⟨j, _, rfl⟩ := hA
      refine Triv.list_sum fun B hB => ?_
      rw [List.mem_map] at hB
      obtain ⟨t, ht, rfl⟩ := hB
      rw [List.mem_filter] at ht
      refine triv_interaction Ω ht.1 S ?_
      by_contra hc
      have := (hp t).mpr hc
      simp [this] at ht
    · intro q hq
      exact (triv_number S q (Finset.mem_compl.mp hq)).smul _

theorem herm_list_sum {a : Type} (l : List (Matrix a a ℂ)) (h : ∀ A ∈ l, A.IsHermitian) : l.sum.IsHermitian := by
  induction l with
  | nil => exact isHermitian_zero
  | cons A l ih =>
    rw [List.sum_cons]
    exact (h A (by simp)).add (ih fun B hB => h B (by simp [hB]))

theorem herm_smul_real {a : Type} (r : ℝ) (A : Matrix a a ℂ) (hA : A.IsHermitian) :
    ((r : ℂ) • A).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul, hA.eq]
  congr 1
  simp [Complex.conj_ofReal]

theorem interaction_herm (Ω : ℝ) (j : ℕ) (t : Transition n) : (interaction n Ω j t).IsHermitian := by
  unfold interaction
  apply herm_smul_real
  unfold IsHermitian
  rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]

theorem K_herm (Ω Δ : ℝ) (D : Database n) : (sectorHamiltonian n Ω Δ D).IsHermitian := by
  unfold sectorHamiltonian
  have hP : (physicalHamiltonian n Ω Δ).IsHermitian := by
    unfold physicalHamiltonian hamiltonian pinning
    refine IsHermitian.add (herm_list_sum _ ?_) ?_
    · intro A hA
      rw [List.mem_map] at hA
      obtain ⟨j, _, rfl⟩ := hA
      refine herm_list_sum _ fun B hB => ?_
      rw [List.mem_map] at hB
      obtain ⟨t, _, rfl⟩ := hB
      exact interaction_herm Ω j t
    · refine Finset.sum_induction _ IsHermitian (fun _ _ h1 h2 => h1.add h2) isHermitian_zero ?_
      intro q _
      have : (Δ * pinningWeight q : ℂ) = ((Δ * pinningWeight q : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      exact herm_smul_real _ _ (number_herm q)
  exact hP.submatrix _

theorem port_eq {k : ℕ} (hk : k ≤ n) (q : Ports n) (hq : q.1.val = k) : (Sum.inl q : Qubit n) = portQ n k q.2 := by
  obtain ⟨⟨qv, qh⟩, qb⟩ := q
  simp only at hq
  subst hq
  simp only [portQ, Sum.inl.injEq, Prod.mk.injEq, and_true]
  exact Fin.ext (Nat.mod_eq_of_lt qh).symm

theorem sector_port (D : Database n) {k : ℕ} (hk : k ≤ n) (S : Finset (Qubit n))
    (hS : ∀ q, q ∈ S ↔ ∃ b, q = portQ n k b) (B : Op (Basis n)) (hB : Triv S B) :
    (∀ a b : Sector n, (∃ q : Ports n, q.1.val = k ∧ a.1 q ≠ b.1 q) → sectorMatrix n D B a b = 0) ∧
    (∀ a b a' b' : Sector n, (∀ q : Ports n, q.1.val = k → a.1 q = b.1 q) →
      (∀ q : Ports n, q.1.val = k → a'.1 q = b'.1 q) →
      (∀ q : Ports n, ¬ q.1.val = k → a'.1 q = a.1 q ∧ b'.1 q = b.1 q) → a'.2 = a.2 → b'.2 = b.2 →
      sectorMatrix n D B a' b' = sectorMatrix n D B a b) := by
  have hval : ∀ b : Bool, ∃ q : Ports n, portQ n k b = Sum.inl q ∧ q.1.val = k := fun b =>
    ⟨(⟨k % (n+1), Nat.mod_lt _ (by omega)⟩, b), rfl, Nat.mod_eq_of_lt (by omega)⟩
  refine ⟨fun a b h => ?_, fun a b a' b' h1 h2 h3 e1 e2 => ?_⟩
  · obtain ⟨q, hq, hne⟩ := h
    exact hB.1 _ _ ⟨Sum.inl q, (hS _).mpr ⟨q.2, port_eq hk q hq⟩, hne⟩
  · apply hB.rel
    · intro x hx
      obtain ⟨bb, rfl⟩ := (hS x).mp hx
      obtain ⟨q, hq1, hq2⟩ := hval bb
      rw [hq1]; exact h1 q hq2
    · intro x hx
      obtain ⟨bb, rfl⟩ := (hS x).mp hx
      obtain ⟨q, hq1, hq2⟩ := hval bb
      rw [hq1]; exact h2 q hq2
    · intro x hx
      rcases x with q | c | m
      · have hq : ¬ q.1.val = k := fun hq => hx ((hS _).mpr ⟨q.2, port_eq hk q hq⟩)
        exact h3 q hq
      · exact ⟨congrFun e1 c, congrFun e2 c⟩
      · exact ⟨rfl, rfl⟩

theorem sector_aux (D : Database n) (R : Finset (Auxiliary n)) (S : Finset (Qubit n))
    (hS : ∀ q, q ∈ S ↔ ∃ c ∈ R, q = Sum.inr (Sum.inl c)) (B : Op (Basis n)) (hB : Triv S B) :
    (∀ a b : Sector n, (∃ s ∈ R, a.2 s ≠ b.2 s) → sectorMatrix n D B a b = 0) ∧
    (∀ a b a' b' : Sector n, (∀ s ∈ R, a.2 s = b.2 s) → (∀ s ∈ R, a'.2 s = b'.2 s) →
      (∀ s, s ∉ R → a'.2 s = a.2 s ∧ b'.2 s = b.2 s) → a'.1 = a.1 → b'.1 = b.1 →
      sectorMatrix n D B a' b' = sectorMatrix n D B a b) := by
  refine ⟨fun a b h => ?_, fun a b a' b' h1 h2 h3 e1 e2 => ?_⟩
  · obtain ⟨s, hs, hne⟩ := h
    exact hB.1 _ _ ⟨Sum.inr (Sum.inl s), (hS _).mpr ⟨s, hs, rfl⟩, hne⟩
  · apply hB.rel
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := (hS x).mp hx
      exact h1 c hc
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := (hS x).mp hx
      exact h2 c hc
    · intro x hx
      rcases x with q | c | m
      · exact ⟨congrFun e1 q, congrFun e2 q⟩
      · have hc : c ∉ R := fun hc => hx ((hS _).mpr ⟨c, hc, rfl⟩)
        exact h3 c hc
      · exact ⟨rfl, rfl⟩

end ENERGYD

end
end

section -- ENERGY_t1
open scoped BigOperators Matrix ComplexOrder
noncomputable section

namespace ENERGYT
open Matrix

set_option linter.unusedSectionVars false
section Gen
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- quadratic form `⟨v, A v⟩` -/
def qf (A : Matrix ι ι ℂ) (v : ι → ℂ) : ℂ := ∑ i, ∑ j, star (v i) * A i j * v j

theorem qf_add (A B : Matrix ι ι ℂ) (v : ι → ℂ) : qf (A + B) v = qf A v + qf B v := by
  simp only [qf, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem qf_smul (c : ℂ) (A : Matrix ι ι ℂ) (v : ι → ℂ) : qf (c • A) v = c * qf A v := by
  simp only [qf, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem qf_one (v : ι → ℂ) : qf (1 : Matrix ι ι ℂ) v = ∑ i, star (v i) * v i := by
  simp only [qf, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]; simp

theorem qf_diag (d : ι → ℂ) (v : ι → ℂ) : qf (diagonal d) v = ∑ i, star (v i) * d i * v i := by
  simp only [qf, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]; simp

def cvec (W : Matrix ι ι ℂ) (v : ι → ℂ) : ι → ℂ := fun k => ∑ j, star (W j k) * v j

theorem qf_conj (W : Matrix ι ι ℂ) (d : ι → ℂ) (v : ι → ℂ) :
    qf (W * diagonal d * Wᴴ) v = ∑ k, d k * (star (cvec W v k) * cvec W v k) := by
  have h1 : ∀ i j, star (v i) * (W * diagonal d * Wᴴ) i j * v j =
      ∑ k, star (v i) * W i k * d k * star (W j k) * v j := by
    intro i j
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]; ring
  have h2 : ∀ k, d k * (star (cvec W v k) * cvec W v k) =
      ∑ i, ∑ j, star (v i) * W i k * d k * star (W j k) * v j := by
    intro k
    unfold cvec
    rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul, star_star]; ring
  simp only [qf, h1, h2]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm), Finset.sum_comm]

theorem star_mul_self_eq (z : ℂ) : star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]; rfl

theorem qf_conj_real (W : Matrix ι ι ℂ) (d : ι → ℝ) (v : ι → ℂ) :
    qf (W * diagonal (fun k => (d k : ℂ)) * Wᴴ) v =
      ((∑ k, d k * Complex.normSq (cvec W v k) : ℝ) : ℂ) := by
  rw [qf_conj]; push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul_self_eq]

theorem cvec_norm (W : Matrix ι ι ℂ) (hW : W * Wᴴ = 1) (v : ι → ℂ) :
    ∑ k, Complex.normSq (cvec W v k) = ∑ i, Complex.normSq (v i) := by
  have h := qf_conj_real W (fun _ => 1) v
  have h1 : (diagonal (fun _ => ((1:ℝ):ℂ)) : Matrix ι ι ℂ) = 1 := by
    rw [show (fun _ : ι => ((1:ℝ):ℂ)) = fun _ => (1:ℂ) by simp]; rfl
  rw [h1, Matrix.mul_one, hW, qf_one] at h
  simp only [one_mul] at h
  have h2 : ∑ i, star (v i) * v i = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
    push_cast; exact Finset.sum_congr rfl fun i _ => star_mul_self_eq _
  rw [h2] at h
  exact_mod_cast h.symm

theorem trace_conj (W : Matrix ι ι ℂ) (hW : Wᴴ * W = 1) (X : Matrix ι ι ℂ) :
    (W * X * Wᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]

/-- trace as a sum of quadratic forms over the columns of a unitary -/
theorem trace_eq_sum_qf (W : Matrix ι ι ℂ) (hW : W * Wᴴ = 1) (X : Matrix ι ι ℂ) :
    X.trace = ∑ k, qf X (fun i => W i k) := by
  have : X.trace = (Wᴴ * X * W).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  rw [this]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, qf,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]

end Gen

section Spec
set_option backward.isDefEq.respectTransparency false in
theorem mexp_series {a : Type} [Fintype a] [DecidableEq a] (X : Matrix a a ℂ) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) (NormedSpace.exp X) :=
  open scoped Matrix.Norms.Operator in NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X

theorem mexp_intertwine {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (X : Matrix a a ℂ) (Y : Matrix b b ℂ) (V : Matrix a b ℂ) (h : X * V = V * Y) :
    NormedSpace.exp X * V = V * NormedSpace.exp Y := by
  have hp : ∀ n : ℕ, X ^ n * V = V * Y ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  let gR : Matrix a a ℂ →+ Matrix a b ℂ :=
    { toFun := fun M => M * V, map_zero' := Matrix.zero_mul V,
      map_add' := fun M N => Matrix.add_mul M N V }
  let gL : Matrix b b ℂ →+ Matrix a b ℂ :=
    { toFun := fun M => V * M, map_zero' := Matrix.mul_zero V,
      map_add' := fun M N => Matrix.mul_add V M N }
  have h1 := (mexp_series X).map gR (Continuous.matrix_mul continuous_id continuous_const)
  have h2 := (mexp_series Y).map gL (Continuous.matrix_mul continuous_const continuous_id)
  have heq : (gR ∘ fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) =
      (gL ∘ fun n : ℕ => ((n.factorial : ℂ)⁻¹) • Y ^ n) := by
    funext n
    simp only [Function.comp, gR, gL, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Matrix.smul_mul, Matrix.mul_smul, hp]
  rw [heq] at h1
  exact h1.unique h2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- exponential of a matrix given by a unitary diagonalization -/
theorem exp_of_diag (K W : Matrix ι ι ℂ) (hW1 : W * Wᴴ = 1) (hW2 : Wᴴ * W = 1) (μ : ι → ℝ)
    (hK : K = W * diagonal (fun k => (μ k : ℂ)) * Wᴴ) (c : ℝ) :
    NormedSpace.exp ((c : ℂ) • K) = W * diagonal (fun k => (Real.exp (c * μ k) : ℂ)) * Wᴴ := by
  have hint : ((c : ℂ) • K) * W = W * ((c:ℂ) • diagonal (fun k => (μ k : ℂ))) := by
    rw [hK, Matrix.smul_mul, Matrix.mul_assoc, hW2, Matrix.mul_one, Matrix.mul_smul]
  have h := mexp_intertwine _ _ W hint
  have h2 : NormedSpace.exp ((c : ℂ) • K) = NormedSpace.exp ((c : ℂ) • K) * W * Wᴴ := by
    rw [Matrix.mul_assoc, hW1, Matrix.mul_one]
  rw [h2, h, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  have he : NormedSpace.exp ((c:ℂ) • fun k => (μ k : ℂ)) = fun k => (Real.exp (c * μ k) : ℂ) := by
    funext k
    rw [Pi.coe_exp]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Complex.exp_eq_exp_ℂ]; push_cast; rfl
  rw [he]

variable {K : Matrix ι ι ℂ} (hK : K.IsHermitian)

def EU : Matrix ι ι ℂ := (hK.eigenvectorUnitary : Matrix ι ι ℂ)

theorem EU1 : EU hK * (EU hK)ᴴ = 1 := by
  unfold EU; rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _

theorem EU2 : (EU hK)ᴴ * EU hK = 1 := by
  unfold EU; rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _

theorem K_diag : K = EU hK * diagonal (fun k => (hK.eigenvalues k : ℂ)) * (EU hK)ᴴ := by
  conv_lhs => rw [hK.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

theorem qf_K (v : ι → ℂ) : qf K v =
    ((∑ k, hK.eigenvalues k * Complex.normSq (cvec (EU hK) v k) : ℝ) : ℂ) := by
  conv_lhs => rw [K_diag hK]
  exact qf_conj_real _ _ v

theorem qf_expK (c : ℝ) (v : ι → ℂ) : qf (NormedSpace.exp ((c:ℂ) • K)) v =
    ((∑ k, Real.exp (c * hK.eigenvalues k) * Complex.normSq (cvec (EU hK) v k) : ℝ) : ℂ) := by
  rw [exp_of_diag K (EU hK) (EU1 hK) (EU2 hK) _ (K_diag hK) c]
  exact qf_conj_real _ _ v

theorem trace_expK (c : ℝ) : (NormedSpace.exp ((c:ℂ) • K)).trace =
    ((∑ k, Real.exp (c * hK.eigenvalues k) : ℝ) : ℂ) := by
  rw [exp_of_diag K (EU hK) (EU1 hK) (EU2 hK) _ (K_diag hK) c, trace_conj _ (EU2 hK)]
  simp [Matrix.trace, Matrix.diag]

include hK in
theorem jensen (v : ι → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1) (c : ℝ) :
    Real.exp (c * (qf K v).re) ≤ (qf (NormedSpace.exp ((c:ℂ) • K)) v).re := by
  rw [qf_K hK, qf_expK hK, Complex.ofReal_re, Complex.ofReal_re]
  have hw : ∑ k, Complex.normSq (cvec (EU hK) v k) = 1 := by rw [cvec_norm _ (EU1 hK), hv]
  have := (convexOn_exp).map_sum_le (t := Finset.univ) (w := fun k => Complex.normSq (cvec (EU hK) v k))
    (p := fun k => c * hK.eigenvalues k) (fun k _ => Complex.normSq_nonneg _) hw (fun k _ => Set.mem_univ _)
  simp only [smul_eq_mul] at this
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun k _ => by ring

include hK in
theorem qf_expK_im (c : ℝ) (v : ι → ℂ) : (qf (NormedSpace.exp ((c:ℂ) • K)) v).im = 0 := by
  rw [qf_expK hK, Complex.ofReal_im]

theorem cvec_col (W : Matrix ι ι ℂ) (hW : Wᴴ * W = 1) (k m : ι) :
    cvec W (fun i => W i k) m = if m = k then 1 else 0 := by
  have := congrFun (congrFun hW m) k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
  exact this

theorem col_norm (W : Matrix ι ι ℂ) (hW1 : W * Wᴴ = 1) (hW2 : Wᴴ * W = 1) (k : ι) :
    ∑ i, Complex.normSq (W i k) = 1 := by
  rw [← cvec_norm W hW1 (fun i => W i k)]
  simp only [cvec_col W hW2]
  simp [apply_ite Complex.normSq]

theorem qf_K_col (k : ι) : (qf K (fun i => EU hK i k)).re = hK.eigenvalues k := by
  rw [qf_K hK, Complex.ofReal_re]
  simp only [cvec_col _ (EU2 hK)]
  simp [apply_ite Complex.normSq]

include hK in
/-- Peierls / trace monotonicity of `exp(-βK)` -/
theorem peierls {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hle : ∀ v, (qf M v).re ≤ (qf K v).re)
    {β : ℝ} (hβ : 0 ≤ β) :
    (NormedSpace.exp (((-β : ℝ) : ℂ) • K)).trace.re ≤ (NormedSpace.exp (((-β : ℝ) : ℂ) • M)).trace.re := by
  rw [trace_expK hK, Complex.ofReal_re, trace_eq_sum_qf (EU hK) (EU1 hK), Complex.re_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  calc Real.exp (-β * hK.eigenvalues k) ≤ Real.exp (-β * (qf M (fun i => EU hK i k)).re) := by
        rw [Real.exp_le_exp, ← qf_K_col hK k]
        exact mul_le_mul_of_nonpos_left (hle _) (by linarith)
    _ ≤ _ := jensen hM _ (col_norm _ (EU1 hK) (EU2 hK) k) (-β)

end Spec

end ENERGYT

end
end

section -- ENERGY_t2
open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
set_option linter.unusedSectionVars false
noncomputable section

namespace ENERGYT
open Matrix ScalablePassiveQRAM.Device

section TouchGen
variable {ι Q : Type} [Fintype ι] [DecidableEq ι]

def occ (o : Q → ι → Bool) (q : Q) (v : ι → ℂ) : ℝ :=
  ∑ i, if o q i then Complex.normSq (v i) else 0

theorem occ_nonneg (o : Q → ι → Bool) (q : Q) (v : ι → ℂ) : 0 ≤ occ o q v :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> simp [Complex.normSq_nonneg]

/-- column-count bound -/
theorem col_bound (T : Matrix ι ι ℂ) (h01 : ∀ i j, T i j = 0 ∨ T i j = 1)
    (hcol : ∀ i i' j, T i j ≠ 0 → T i' j ≠ 0 → i = i') (o : Q → ι → Bool) (L : Finset Q)
    (hL : ∀ i j, T i j ≠ 0 → ∃ q ∈ L, o q j = true) (v : ι → ℂ) (j : ι) :
    (∑ i, ‖T i j‖) * Complex.normSq (v j) ≤
      ∑ q ∈ L, (if o q j then Complex.normSq (v j) else 0) := by
  by_cases h : ∃ i, T i j ≠ 0
  · obtain ⟨i0, hi0⟩ := h
    have hs : ∑ i, ‖T i j‖ = ‖T i0 j‖ := by
      refine Finset.sum_eq_single i0 (fun i _ hi => ?_) (by simp)
      by_contra hc
      exact hi (hcol i i0 j (by simpa using hc) hi0)
    have h1 : T i0 j = 1 := (h01 i0 j).resolve_left hi0
    rw [hs, h1, norm_one, one_mul]
    obtain ⟨q, hq, hoq⟩ := hL i0 j hi0
    calc Complex.normSq (v j) = (if o q j then Complex.normSq (v j) else 0) := by rw [if_pos hoq]
      _ ≤ _ := Finset.single_le_sum (f := fun q => if o q j then Complex.normSq (v j) else 0)
          (fun q _ => by split_ifs <;> simp [Complex.normSq_nonneg]) hq
  · push Not at h
    have : ∑ i, ‖T i j‖ = 0 := Finset.sum_eq_zero fun i _ => by simp [h i]
    rw [this, zero_mul]
    exact Finset.sum_nonneg fun q _ => by split_ifs <;> simp [Complex.normSq_nonneg]

theorem sum_occ_swap (o : Q → ι → Bool) (L : Finset Q) (v : ι → ℂ) :
    ∑ j, ∑ q ∈ L, (if o q j then Complex.normSq (v j) else 0) = ∑ q ∈ L, occ o q v := by
  unfold occ; rw [Finset.sum_comm]

theorem qf_ct (T : Matrix ι ι ℂ) (v : ι → ℂ) : qf Tᴴ v = star (qf T v) := by
  simp only [qf, star_sum, star_mul, star_star, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- the basic touching estimate: `T + T† ⪰ -(n_L + n_R)` for a 0/1 partial bijection -/
theorem touch_gen (T : Matrix ι ι ℂ) (h01 : ∀ i j, T i j = 0 ∨ T i j = 1)
    (hrow : ∀ i j j', T i j ≠ 0 → T i j' ≠ 0 → j = j')
    (hcol : ∀ i i' j, T i j ≠ 0 → T i' j ≠ 0 → i = i') (o : Q → ι → Bool) (L R : Finset Q)
    (hL : ∀ i j, T i j ≠ 0 → ∃ q ∈ L, o q j = true)
    (hR : ∀ i j, T i j ≠ 0 → ∃ q ∈ R, o q i = true) (v : ι → ℂ) :
    -(qf (T + Tᴴ) v).re ≤ ∑ q ∈ L, occ o q v + ∑ q ∈ R, occ o q v := by
  have hn : ∀ i, Complex.normSq (v i) = ‖v i‖ ^ 2 := fun i => Complex.normSq_eq_norm_sq _
  have key : ‖qf T v‖ * 2 ≤ ∑ q ∈ L, occ o q v + ∑ q ∈ R, occ o q v := by
    have h1 : ‖qf T v‖ ≤ ∑ i, ∑ j, ‖T i j‖ * ((Complex.normSq (v i) + Complex.normSq (v j)) / 2) := by
      unfold qf
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_mul, norm_star, hn, hn]
      have : ‖v i‖ * ‖v j‖ ≤ (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
      calc ‖v i‖ * ‖T i j‖ * ‖v j‖ = ‖T i j‖ * (‖v i‖ * ‖v j‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    have h2 : ∑ i, ∑ j, ‖T i j‖ * ((Complex.normSq (v i) + Complex.normSq (v j)) / 2) =
        ((∑ i, (∑ j, ‖Tᴴ j i‖) * Complex.normSq (v i)) + ∑ j, (∑ i, ‖T i j‖) * Complex.normSq (v j)) / 2 := by
      simp only [Matrix.conjTranspose_apply, norm_star, Finset.sum_mul, mul_add, add_div,
        Finset.sum_add_distrib, Finset.sum_div]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h01' : ∀ i j, Tᴴ i j = 0 ∨ Tᴴ i j = 1 := by
      intro i j; rcases h01 j i with h | h <;> simp [Matrix.conjTranspose_apply, h]
    have hcol' : ∀ i i' j, Tᴴ i j ≠ 0 → Tᴴ i' j ≠ 0 → i = i' := by
      intro i i' j h h'
      simp only [Matrix.conjTranspose_apply, ne_eq, star_eq_zero] at h h'
      exact hrow j i i' h h'
    have hR' : ∀ i j, Tᴴ i j ≠ 0 → ∃ q ∈ R, o q j = true := by
      intro i j h
      simp only [Matrix.conjTranspose_apply, ne_eq, star_eq_zero] at h
      exact hR j i h
    have b1 := fun i => col_bound Tᴴ h01' hcol' o R hR' v i
    have b2 := fun j => col_bound T h01 hcol o L hL v j
    have s1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => b1 i)
    have s2 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => b2 j)
    rw [sum_occ_swap] at s1 s2
    rw [h2] at h1
    linarith
  rw [qf_add, qf_ct]
  have : (qf T v + star (qf T v)).re = 2 * (qf T v).re := by
    simp [Complex.add_re, Complex.conj_re]; ring
  rw [this]
  have := Complex.abs_re_le_norm (qf T v)
  have := neg_abs_le (qf T v).re
  linarith

end TouchGen

section TouchDev
variable {n : ℕ}

/-- basis-level touching data of an operator -/
def TouchP (F S : Finset (Qubit n)) (A : Op (Basis n)) : Prop :=
  ∃ L R : Finset (Qubit n), Disjoint L R ∧ L ⊆ S ∩ F ∧ R ⊆ S ∩ F ∧
    (∀ y c, A y c = 0 ∨ A y c = 1) ∧ (∀ y c c', A y c ≠ 0 → A y c' ≠ 0 → c = c') ∧
    (∀ y y' c, A y c ≠ 0 → A y' c ≠ 0 → y = y') ∧
    (∀ y c, A y c ≠ 0 → (∃ q ∈ L, c q = true) ∧ (∃ q ∈ R, y q = true))

theorem brcond_row (g : List (Qubit n × Bool × Bool)) {y c c' : Basis n}
    (h1 : BRcond g y c) (h2 : BRcond g y c') : c = c' := by
  funext r
  by_cases hr : r ∈ g.map Prod.fst
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    rw [(h1.2 e he).2, (h2.2 e he).2]
  · rw [← h1.1 r hr, h2.1 r hr]

theorem brcond_col (g : List (Qubit n × Bool × Bool)) {y y' c : Basis n}
    (h1 : BRcond g y c) (h2 : BRcond g y' c) : y = y' := by
  funext r
  by_cases hr : r ∈ g.map Prod.fst
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    rw [(h1.2 e he).1, (h2.2 e he).1]
  · rw [h1.1 r hr, ← h2.1 r hr]

theorem gm_01 (g : List (Qubit n × Bool × Bool)) (hg : (g.map Prod.fst).Nodup) (y c : Basis n) :
    (BRgm g y c = 0 ∨ BRgm g y c = 1) ∧ (BRgm g y c ≠ 0 → BRcond g y c) := by
  rw [BRgm_apply g hg]
  split_ifs with h
  · exact ⟨Or.inr rfl, fun _ => h⟩
  · exact ⟨Or.inl rfl, fun h' => absurd rfl h'⟩

theorem gm_touch (F S : Finset (Qubit n)) (g : List (Qubit n × Bool × Bool))
    (hg : (g.map Prod.fst).Nodup) (ql qr : Qubit n) (hl : (ql, false, true) ∈ g)
    (hr : (qr, true, false) ∈ g) (hlS : ql ∈ S ∩ F) (hrS : qr ∈ S ∩ F) : TouchP F S (BRgm g) := by
  have hne : ql ≠ qr := by
    intro h; subst h
    have := List.inj_on_of_nodup_map hg hl hr rfl
    simp at this
  refine ⟨{ql}, {qr}, by simpa using hne, by simpa using hlS, by simpa using hrS,
    fun y c => (gm_01 g hg y c).1, fun y c c' h h' => ?_, fun y y' c h h' => ?_, fun y c h => ?_⟩
  · exact brcond_row g ((gm_01 g hg y c).2 h) ((gm_01 g hg y c').2 h')
  · exact brcond_col g ((gm_01 g hg y c).2 h) ((gm_01 g hg y' c).2 h')
  · have hc := (gm_01 g hg y c).2 h
    exact ⟨⟨ql, by simp, (hc.2 _ hl).2⟩, ⟨qr, by simp, (hc.2 _ hr).1⟩⟩

theorem mono_touch (F : Finset (Qubit n)) (qs : List (Qubit n × Bool))
    (hnd : (qs.map Prod.fst).Nodup) (ql qr : Qubit n) (hl : (ql, false) ∈ qs) (hr : (qr, true) ∈ qs)
    (hlF : ql ∈ F) (hrF : qr ∈ F) : TouchP F (monomial qs).support (monomial qs).operator := by
  rw [BR_monomial_op]
  have hnd' : ((qs.map fun e => (e.1, e.2, !e.2)).map Prod.fst).Nodup := by
    rw [List.map_map]; exact hnd
  refine gm_touch F _ _ hnd' ql qr ?_ ?_ ?_ ?_
  · exact List.mem_map.2 ⟨_, hl, rfl⟩
  · exact List.mem_map.2 ⟨_, hr, rfl⟩
  · rw [Finset.mem_inter, BR_monomial_supp]; exact ⟨List.mem_map.2 ⟨_, hl, rfl⟩, hlF⟩
  · rw [Finset.mem_inter, BR_monomial_supp]; exact ⟨List.mem_map.2 ⟨_, hr, rfl⟩, hrF⟩

end TouchDev

end ENERGYT

end
end

section -- ENERGY_t3
open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
set_option linter.unusedSectionVars false
noncomputable section

namespace ENERGYT
open Matrix ScalablePassiveQRAM.Device

section Trans
variable {n : ℕ}

theorem exch_touch {k d : ℕ} (hk : k < length n) (x : Address n) (p : ℕ → Bool) (s1 s0 : Fin 3)
    (q : Qubit n) (b : Bool) (hq : BRkind q = 0 ∨ BRkind q = 2) (hd0 : layerDepth n k = d)
    (hd1 : layerDepth n (k+1) = d) (hqF : q ∈ footprint n x → ∀ i < d, p i = bits n x i)
    (htouch : ∃ q' ∈ (monomial [(carrierQ n (k+1) p s1, true), (carrierQ n k p s0, false),
      (q, b)]).support, q' ∈ footprint n x) :
    TouchP (footprint n x) (monomial [(carrierQ n (k+1) p s1, true), (carrierQ n k p s0, false),
      (q, b)]).support (monomial [(carrierQ n (k+1) p s1, true), (carrierQ n k p s0, false),
      (q, b)]).operator := by
  have hne01 : carrierQ n (k+1) p s1 ≠ carrierQ n k p s0 := by
    intro h; have := congrArg BRlayer h
    rw [BR_layer_carrier (by omega), BR_layer_carrier (by omega)] at this; omega
  have hne0q : carrierQ n k p s0 ≠ q := by
    intro h; have := congrArg BRkind h; rw [BR_kind_carrier] at this; omega
  have hne1q : carrierQ n (k+1) p s1 ≠ q := by
    intro h; have := congrArg BRkind h; rw [BR_kind_carrier] at this; omega
  have hnd : (([(carrierQ n (k+1) p s1, true), (carrierQ n k p s0, false), (q, b)] :
      List (Qubit n × Bool)).map Prod.fst).Nodup := by
    simp [hne01, hne0q, hne1q]
  have f1 := BR_carrier_fp (show k+1 ≤ length n by omega) x p s1
  have f0 := BR_carrier_fp (show k ≤ length n by omega) x p s0
  rw [hd1] at f1; rw [hd0] at f0
  have hP : ∀ i < d, p i = bits n x i := by
    obtain ⟨q', hq', hF⟩ := htouch
    rw [BR_monomial_supp] at hq'
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl
    · exact f1.1 hF
    · exact f0.1 hF
    · exact hqF hF
  exact mono_touch _ _ hnd _ _ (by simp) (by simp) (f0.2 hP) (f1.2 hP)

theorem route_touch {k d R : ℕ} (hk : k < length n) (x : Address n) (pp p1 p0 : ℕ → Bool)
    (c : Bool) (s : Fin 3) (old new : Qubit n)
    (ho : switchQ n d R pp c = some old) (hnw : switchQ n d (R+1) pp c = some new)
    (hA : (carrierQ n (k+1) p1 s ∈ footprint n x → ∀ i < d, pp i = bits n x i) ∧
      (carrierQ n k p0 s ∈ footprint n x → ∀ i < d, pp i = bits n x i))
    (htouch : ∃ q' ∈ (monomial [(carrierQ n (k+1) p1 s, true), (carrierQ n k p0 s, false),
      (old, false), (new, true)]).support, q' ∈ footprint n x) :
    TouchP (footprint n x) (monomial [(carrierQ n (k+1) p1 s, true), (carrierQ n k p0 s, false),
      (old, false), (new, true)]).support (monomial [(carrierQ n (k+1) p1 s, true),
      (carrierQ n k p0 s, false), (old, false), (new, true)]).operator := by
  set C1 := carrierQ n (k+1) p1 s with hC1
  set C0 := carrierQ n k p0 s with hC0
  have h1 : BRkind C1 = 1 := BR_kind_carrier _ _
  have h0 : BRkind C0 = 1 := BR_kind_carrier _ _
  have hl1 : BRlayer C1 = k + 1 := BR_layer_carrier (by omega) _ _
  have hl0 : BRlayer C0 = k := BR_layer_carrier (by omega) _ _
  have ko := BR_kind_switch ho
  have kn := BR_kind_switch hnw
  have hne01 : C1 ≠ C0 := by intro h; have := congrArg BRlayer h; omega
  have hne1o : C1 ≠ old := by intro h; have := congrArg BRkind h; omega
  have hne1n : C1 ≠ new := by intro h; have := congrArg BRkind h; omega
  have hne0o : C0 ≠ old := by intro h; have := congrArg BRkind h; omega
  have hne0n : C0 ≠ new := by intro h; have := congrArg BRkind h; omega
  have hd : d < n := (BR_switch_some ho).1
  have hneon : old ≠ new := by
    intro h; have := congrArg BRslice h
    rw [BR_slice_switch ho, BR_slice_switch hnw] at this
    exact BR_mod_succ_ne (by have := BR_visits_ge hd; omega) this
  have hnd : (([(C1, true), (C0, false), (old, false), (new, true)] :
      List (Qubit n × Bool)).map Prod.fst).Nodup := by
    simp [hne01, hne1o, hne1n, hne0o, hne0n, hneon]
  have fo := BR_switch_fp ho x
  have fn := BR_switch_fp hnw x
  have hP : ∀ i < d, pp i = bits n x i := by
    obtain ⟨q', hq', hF⟩ := htouch
    rw [BR_monomial_supp] at hq'
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl | rfl
    · exact hA.1 hF
    · exact hA.2 hF
    · exact fo.1 hF
    · exact fn.1 hF
  exact mono_touch _ _ hnd old new (by simp) (by simp) (fo.2 hP) (fn.2 hP)

theorem read_touch {k : ℕ} (hk : k < length n) (x x' : Address n) (c : Bool) (t : Transition n)
    (hop : t.operator = raising (carrierQ n (k+1) (bits n x') (bitFlavor c)) *
          lowering (carrierQ n k (bits n x') (bitFlavor c)) * BRel (memoryQ n x') false false +
        raising (carrierQ n (k+1) (bits n x') (bitFlavor (!c))) *
          lowering (carrierQ n k (bits n x') (bitFlavor c)) * BRel (memoryQ n x') true true)
    (hsupp : ∀ q, q ∈ t.support ↔ (q = carrierQ n k (bits n x') (bitFlavor c) ∨
        q = carrierQ n (k+1) (bits n x') 1 ∨ q = carrierQ n (k+1) (bits n x') 2 ∨ q = memoryQ n x'))
    (hd0 : layerDepth n k = n) (hd1 : layerDepth n (k+1) = n)
    (htouch : ∃ q' ∈ t.support, q' ∈ footprint n x) :
    TouchP (footprint n x) t.support t.operator := by
  set p := bits n x' with hp
  set C1 := carrierQ n (k+1) p (bitFlavor c) with hC1
  set C1' := carrierQ n (k+1) p (bitFlavor (!c)) with hC1'
  set C0 := carrierQ n k p (bitFlavor c) with hC0
  set m := memoryQ n x' with hm
  set ga : List (Qubit n × Bool × Bool) := [(C1, true, false), (C0, false, true), (m, false, false)]
    with hga
  set gb : List (Qubit n × Bool × Bool) := [(C1', true, false), (C0, false, true), (m, true, true)]
    with hgb
  have hl1 : ∀ s, BRlayer (carrierQ n (k+1) p s) = k + 1 := fun s => BR_layer_carrier (by omega) _ _
  have hl0 : BRlayer C0 = k := BR_layer_carrier (by omega) _ _
  have hk1 : ∀ s, BRkind (carrierQ n (k+1) p s) = 1 := fun s => BR_kind_carrier _ _
  have hk0 : BRkind C0 = 1 := BR_kind_carrier _ _
  have hkm : BRkind m = 3 := BR_kind_mem _
  have hne10 : ∀ s, carrierQ n (k+1) p s ≠ C0 := by
    intro s h; have := congrArg BRlayer h; rw [hl1, hl0] at this; omega
  have hne1m : ∀ s, carrierQ n (k+1) p s ≠ m := by
    intro s h; have := congrArg BRkind h; rw [hk1, hkm] at this; omega
  have hne0m : C0 ≠ m := by intro h; have := congrArg BRkind h; omega
  have hnda : (ga.map Prod.fst).Nodup := by simp [hga, hne10 (bitFlavor c), hne1m (bitFlavor c), hne0m, hC1]
  have hndb : (gb.map Prod.fst).Nodup := by simp [hgb, hne10 (bitFlavor (!c)), hne1m (bitFlavor (!c)), hne0m, hC1']
  have hop' : t.operator = BRgm ga + BRgm gb := by
    rw [hop]; simp [hga, hgb, BRgm, BR_raising, BR_lowering, mul_assoc]
  have hcf : ∀ j (s : Fin 3), j ≤ length n → layerDepth n j = n →
      (carrierQ n j p s ∈ footprint n x ↔ x' = x) := by
    intro j s hj hdj
    rw [BR_carrier_fp hj, hdj, hp, BR_bits_eq_iff]
  have hx : x' = x := by
    obtain ⟨q', hq', hF⟩ := htouch
    rw [hsupp] at hq'
    rcases hq' with rfl | rfl | rfl | rfl
    · exact (hcf k _ (by omega) hd0).1 hF
    · exact (hcf (k+1) _ (by omega) hd1).1 hF
    · exact (hcf (k+1) _ (by omega) hd1).1 hF
    · exact absurd hF (BR_mem_nfp x x')
  -- membership facts
  have mA : (m, false, false) ∈ ga := by simp [hga]
  have mB : (m, true, true) ∈ gb := by simp [hgb]
  have cA : (C0, false, true) ∈ ga := by simp [hga]
  have cB : (C0, false, true) ∈ gb := by simp [hgb]
  have rA : (C1, true, false) ∈ ga := by simp [hga]
  have rB : (C1', true, false) ∈ gb := by simp [hgb]
  set L : Finset (Qubit n) := {C0} with hL
  set R : Finset (Qubit n) := {carrierQ n (k+1) p 1, carrierQ n (k+1) p 2} with hR
  have hflav : ∀ b : Bool, carrierQ n (k+1) p (bitFlavor b) ∈ R := by
    intro b; cases b <;> simp [hR, bitFlavor]
  have hAB : ∀ y c c', BRcond ga y c → BRcond gb y c' → False := by
    intro y c c' h1 h2
    have e1 := (h1.2 _ mA).1; have e2 := (h2.2 _ mB).1
    rw [e1] at e2; exact Bool.false_ne_true e2
  have hAB' : ∀ y y' c, BRcond ga y c → BRcond gb y' c → False := by
    intro y y' c h1 h2
    have e1 := (h1.2 _ mA).2; have e2 := (h2.2 _ mB).2
    rw [e1] at e2; exact Bool.false_ne_true e2
  have hnz : ∀ y c, t.operator y c ≠ 0 → BRcond ga y c ∨ BRcond gb y c := by
    intro y c h
    rw [hop', Matrix.add_apply] at h
    by_cases ha : BRgm ga y c = 0
    · rw [ha, zero_add] at h; exact Or.inr ((gm_01 gb hndb y c).2 h)
    · exact Or.inl ((gm_01 ga hnda y c).2 ha)
  refine ⟨L, R, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro q hqL hqR
    simp only [hL, Finset.mem_singleton] at hqL
    simp only [hR, Finset.mem_insert, Finset.mem_singleton] at hqR
    subst hqL
    rcases hqR with h | h
    · exact hne10 1 h.symm
    · exact hne10 2 h.symm
  · intro q hq
    simp only [hL, Finset.mem_singleton] at hq
    subst hq
    exact Finset.mem_inter.2 ⟨(hsupp _).2 (Or.inl rfl), (hcf k _ (by omega) hd0).2 hx⟩
  · intro q hq
    simp only [hR, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact Finset.mem_inter.2 ⟨(hsupp _).2 (Or.inr (Or.inl rfl)), (hcf (k+1) _ (by omega) hd1).2 hx⟩
    · exact Finset.mem_inter.2 ⟨(hsupp _).2 (Or.inr (Or.inr (Or.inl rfl))),
        (hcf (k+1) _ (by omega) hd1).2 hx⟩
  · intro y c
    rw [hop', Matrix.add_apply]
    rcases (gm_01 ga hnda y c).1 with ha | ha <;> rcases (gm_01 gb hndb y c).1 with hb | hb
    · left; rw [ha, hb, add_zero]
    · right; rw [ha, hb, zero_add]
    · right; rw [ha, hb, add_zero]
    · exfalso
      exact hAB y c c ((gm_01 ga hnda y c).2 (by rw [ha]; exact one_ne_zero))
        ((gm_01 gb hndb y c).2 (by rw [hb]; exact one_ne_zero))
  · intro y c c' h h'
    rcases hnz y c h with h1 | h1 <;> rcases hnz y c' h' with h2 | h2
    · exact brcond_row ga h1 h2
    · exact (hAB y c c' h1 h2).elim
    · exact (hAB y c' c h2 h1).elim
    · exact brcond_row gb h1 h2
  · intro y y' c h h'
    rcases hnz y c h with h1 | h1 <;> rcases hnz y' c h' with h2 | h2
    · exact brcond_col ga h1 h2
    · exact (hAB' y y' c h1 h2).elim
    · exact (hAB' y' y c h2 h1).elim
    · exact brcond_col gb h1 h2
  · intro y z h
    rcases hnz y z h with h1 | h1
    · exact ⟨⟨C0, by simp [hL], (h1.2 _ cA).2⟩, ⟨C1, hflav c, (h1.2 _ rA).1⟩⟩
    · exact ⟨⟨C0, by simp [hL], (h1.2 _ cB).2⟩, ⟨C1', hflav (!c), (h1.2 _ rB).1⟩⟩

theorem trans_touch {k : ℕ} (hk : k < length n) (x : Address n) {t : Transition n}
    (ht : t ∈ transitions n k) (htouch : ∃ q ∈ t.support, q ∈ footprint n x) :
    TouchP (footprint n x) t.support t.operator := by
  rcases BR_mem_trans ht with ⟨r, d, v, c, q, hs, hq, rfl⟩ | ⟨r, d, v, c, q, hs, hq, rfl⟩ |
    ⟨d, down, bit, v, c, s, old, new, ch, hs, _, hch, hchd, ho, hnw, rfl⟩ | ⟨x', c, hs, hop, hsupp⟩
  · have hd0 : layerDepth n k = d := by rw [BR_layerDepth_src hs]; rfl
    have hd1 : layerDepth n (k+1) = d := by rw [BR_layerDepth_tgt hs]; rfl
    have hex := BR_exOK_schedule n _ (BR_get_mem hs)
    rcases BR_exchangeQ_kind hq with ⟨⟨pp, rfl⟩, hr⟩ | ⟨d', s', rfl, hsw⟩
    · exact exch_touch hk x _ _ _ _ false (Or.inl rfl) hd0 hd1
        (fun h => absurd h (BR_port_nfp x pp)) htouch
    · have h0 : d' = d := hex
      subst h0
      exact exch_touch hk x _ _ _ _ false (Or.inr (BR_kind_switch hsw)) hd0 hd1
        (fun h => (BR_switch_fp hsw x).1 h) htouch
  · have hd0 : layerDepth n k = d := by rw [BR_layerDepth_src hs]; rfl
    have hd1 : layerDepth n (k+1) = d := by rw [BR_layerDepth_tgt hs]; rfl
    have hex := BR_exOK_schedule n _ (BR_get_mem hs)
    rcases BR_exchangeQ_kind hq with ⟨⟨pp, rfl⟩, hr⟩ | ⟨d', s', rfl, hsw⟩
    · exact exch_touch hk x _ _ _ _ true (Or.inl rfl) hd0 hd1
        (fun h => absurd h (BR_port_nfp x pp)) htouch
    · have h0 : d' = d := hex
      subst h0
      exact exch_touch hk x _ _ _ _ true (Or.inr (BR_kind_switch hsw)) hd0 hd1
        (fun h => (BR_switch_fp hsw x).1 h) htouch
  · have hd0 := BR_layerDepth_src hs
    have hd1 := BR_layerDepth_tgt hs
    have hcf := BR_ch_fp ch (bits d v) c hch hchd x
    cases down
    · simp only [Bool.false_eq_true, if_false, ↓reduceIte] at htouch ⊢
      simp only [BRsrc, Bool.false_eq_true, if_false, ↓reduceIte] at hd0
      simp only [Operation.targetDepth, Bool.false_eq_true, if_false, ↓reduceIte] at hd1
      refine route_touch hk x (bits d v) _ _ c s old new ho hnw ?_ htouch
      rw [BR_carrier_fp (by omega), BR_carrier_fp (by omega), hd0, hd1, hcf]
      exact ⟨id, fun h => h.1⟩
    · simp only [if_true, ↓reduceIte] at htouch ⊢
      simp only [BRsrc, if_true, ↓reduceIte] at hd0
      simp only [Operation.targetDepth, if_true, ↓reduceIte] at hd1
      refine route_touch hk x (bits d v) _ _ c s old new ho hnw ?_ htouch
      rw [BR_carrier_fp (by omega), BR_carrier_fp (by omega), hd0, hd1, hcf]
      exact ⟨fun h => h.1, id⟩
  · have hd0 : layerDepth n k = n := by rw [BR_layerDepth_src hs]; rfl
    have hd1 : layerDepth n (k+1) = n := by rw [BR_layerDepth_tgt hs]; rfl
    exact read_touch hk x x' c t hop hsupp hd0 hd1 htouch

end Trans

end ENERGYT

end
end

section -- ENERGY_t4
open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
set_option linter.unusedSectionVars false
noncomputable section

namespace ENERGYT
open Matrix ScalablePassiveQRAM.Device ENERGYG ENERGYD

section Sector
variable {n : ℕ} [Fintype (PortBasis n)] [Fintype (AuxBasis n)] [DecidableEq (Sector n)]

/-- occupation indicator on the sector -/
def oc (D : Database n) : Qubit n → Sector n → Bool := fun q i => assemble n i.1 i.2 D q

theorem sm_ct (D : Database n) (A : Op (Basis n)) :
    sectorMatrix n D (A + Aᴴ) = sectorMatrix n D A + (sectorMatrix n D A)ᴴ := by
  ext i j; simp [sectorMatrix, Matrix.conjTranspose_apply]

theorem sector_touch (D : Database n) (F S : Finset (Qubit n)) (A : Op (Basis n))
    (hA : TouchP F S A) (v : Sector n → ℂ) :
    -(qf (sectorMatrix n D (A + Aᴴ)) v).re ≤ ∑ q ∈ S ∩ F, occ (oc D) q v := by
  obtain ⟨L, R, hdis, hL, hR, h01, hrow, hcol, hLR⟩ := hA
  rw [sm_ct]
  have inj : ∀ i j : Sector n, assemble n i.1 i.2 D = assemble n j.1 j.2 D → i = j :=
    fun i j h => assemble_inj D h
  have := touch_gen (sectorMatrix n D A) (fun i j => h01 _ _)
    (fun i j j' h h' => inj _ _ (hrow _ _ _ h h')) (fun i i' j h h' => inj _ _ (hcol _ _ _ h h'))
    (oc D) L R (fun i j h => (hLR _ _ h).1) (fun i j h => (hLR _ _ h).2) v
  refine this.trans ?_
  rw [← Finset.sum_union hdis]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hL hR)
    (fun q _ _ => occ_nonneg _ _ _)

theorem qf_number (D : Database n) (q : Qubit n) (v : Sector n → ℂ) :
    qf (sectorMatrix n D (number q)) v = (occ (oc D) q v : ℂ) := by
  unfold number
  rw [BR_onQubit_outer]
  unfold qf occ
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · by_cases h : assemble n i.1 i.2 D q = true
    · simp [sectorMatrix, BRel, oc, h]; exact (Complex.normSq_eq_conj_mul_self).symm
    · simp [sectorMatrix, BRel, oc, h]
  · intro j _ hji
    simp only [sectorMatrix, BRel]
    rw [if_neg]; · ring
    rintro ⟨h1, h2, h3⟩
    apply hji
    apply assemble_inj D
    funext r
    by_cases hr : r = q
    · subst hr; rw [h2, h3]
    · exact (h1 r hr).symm
  · simp

theorem re_list_sum (l : List ℂ) : l.sum.re = (l.map Complex.re).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem lsum_neg {α : Type} (l : List α) (f : α → ℝ) :
    (l.map fun t => -f t).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

theorem list_finset_comm {α Q : Type} (l : List α) (F : Finset Q) (g : α → Q → ℝ) :
    (l.map fun t => ∑ q ∈ F, g t q).sum = ∑ q ∈ F, (l.map fun t => g t q).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

theorem count_sum {α : Type} (l : List α) (p : α → Bool) (a : ℝ) :
    ((l.filter p).length : ℝ) * a = (l.map fun t => if p t = true then a else 0).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases h : p b = true
    · simp [h, ← ih]; ring
    · simp [List.filter_cons, h, ih]

theorem incident_eq (Ω : ℝ) (q : Qubit n) :
    incident n Ω q = ((List.range (length n)).map fun j =>
      ((transitions n j).map fun t => if q ∈ t.support then coupling n Ω j else 0).sum).sum := by
  unfold incident
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [count_sum]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  by_cases h : q ∈ t.support <;> simp [h]

theorem kappa_ge (Ω : ℝ) (a : Auxiliary n) : incident n Ω (Sum.inr (Sum.inl a)) ≤ kappa n Ω := by
  unfold kappa
  exact (foldl_max_ge _ 0).2 _ (List.mem_map.2 ⟨a, Finset.mem_toList.2 (Finset.mem_univ a), rfl⟩)

theorem kappa_nonneg (Ω : ℝ) : 0 ≤ kappa n Ω := by
  unfold kappa; exact (foldl_max_ge _ 0).1

theorem fp_aux (x : Address n) (q : Qubit n) (hq : q ∈ footprint n x) :
    ∃ a, q = Sum.inr (Sum.inl a) := by
  rcases q with p | a | m
  · exact absurd hq (BR_port_nfp x p)
  · exact ⟨a, rfl⟩
  · exact absurd hq (BR_mem_nfp x m)

theorem pw_ge_one (a : Auxiliary n) : 1 ≤ pinningWeight (Sum.inr (Sum.inl a) : Qubit n) := by
  rcases a with ⟨j, v, s⟩ | ⟨d, v, r, b⟩
  · simp only [pinningWeight]; split_ifs <;> norm_num
  · simp [pinningWeight]

/-- qf of the sector restriction as an additive map -/
def qfH (D : Database n) (v : Sector n → ℂ) : Op (Basis n) →+ ℂ where
  toFun A := qf (sectorMatrix n D A) v
  map_zero' := by simp [qf, sectorMatrix]
  map_add' A B := by
    rw [show sectorMatrix n D (A + B) = sectorMatrix n D A + sectorMatrix n D B from rfl, qf_add]

theorem qfH_apply (D : Database n) (v : Sector n → ℂ) (A : Op (Basis n)) :
    qfH D v A = qf (sectorMatrix n D A) v := rfl

theorem qfH_smul (D : Database n) (v : Sector n → ℂ) (c : ℂ) (A : Op (Basis n)) :
    qfH D v (c • A) = c * qfH D v A := by
  rw [qfH_apply, qfH_apply, show sectorMatrix n D (c • A) = c • sectorMatrix n D A from rfl, qf_smul]

/-- the touching part dominates `g N_x` -/
theorem touch_lower {Ω Δ : ℝ} (hΩ : 0 ≤ Ω) (hg : 0 ≤ Δ - kappa n Ω) (D : Database n) (x : Address n)
    (v : Sector n → ℂ) :
    (Δ - kappa n Ω) * ∑ q ∈ footprint n x, occ (oc D) q v ≤
      (qf (touchHamiltonian n Ω Δ D (footprint n x)) v).re := by
  set F := footprint n x with hF
  obtain ⟨p, hp, heq⟩ := touch_eq Ω Δ D F
  rw [heq, ← qfH_apply, map_add, map_list_sum, map_sum, List.map_map, Complex.add_re,
    Complex.re_sum]
  have hpin : ∀ q ∈ F, (qfH D v ((Δ * pinningWeight q : ℂ) • number q)).re =
      Δ * pinningWeight q * occ (oc D) q v := by
    intro q _
    rw [qfH_smul, qfH_apply, qf_number]
    have : (Δ * pinningWeight q : ℂ) = ((Δ * pinningWeight q : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Finset.sum_congr rfl hpin]
  have hΔ : 0 ≤ Δ := by linarith [kappa_nonneg (n := n) Ω]
  -- interaction part
  have hint : ∀ j ∈ List.range (length n), ∀ t ∈ (transitions n j).filter p,
      -(coupling n Ω j * ∑ q ∈ F, if q ∈ t.support then occ (oc D) q v else 0) ≤
        (qfH D v (interaction n Ω j t)).re := by
    intro j hj t ht
    rw [List.mem_filter] at ht
    have htouch : ∃ q ∈ t.support, q ∈ F := by
      have := (hp t).1 ht.2
      rw [Finset.not_disjoint_iff] at this
      exact this
    have hT := trans_touch (List.mem_range.1 hj) x ht.1 htouch
    have hb := sector_touch D F t.support t.operator hT v
    unfold interaction
    rw [qfH_smul, qfH_apply, Complex.re_ofReal_mul]
    have e : ∑ q ∈ F, (if q ∈ t.support then occ (oc D) q v else 0) = ∑ q ∈ t.support ∩ F, occ (oc D) q v := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
    rw [e]
    have hc := coupling_nonneg (n := n) hΩ j
    nlinarith
  -- sum over the interaction terms
  have hsum : -(∑ q ∈ F, incident n Ω q * occ (oc D) q v) ≤
      (((List.range (length n)).map fun j =>
        qfH D v ((((transitions n j).filter p).map (interaction n Ω j)).sum)).sum).re := by
    rw [re_list_sum, List.map_map]
    have step : ∀ j ∈ List.range (length n),
        -(((transitions n j).map fun t => coupling n Ω j *
            ∑ q ∈ F, if q ∈ t.support then occ (oc D) q v else 0).sum) ≤
        (Complex.re ∘ fun j => qfH D v ((((transitions n j).filter p).map (interaction n Ω j)).sum)) j := by
      intro j hj
      simp only [Function.comp, map_list_sum, List.map_map, re_list_sum]
      have h1 : (((transitions n j).filter p).map (fun t => -(coupling n Ω j *
            ∑ q ∈ F, if q ∈ t.support then occ (oc D) q v else 0))).sum ≤
          (((transitions n j).filter p).map (Complex.re ∘ qfH D v ∘ interaction n Ω j)).sum :=
        List.sum_le_sum (fun t ht => hint j hj t ht)
      have h2 : -(((transitions n j).map fun t => coupling n Ω j *
            ∑ q ∈ F, if q ∈ t.support then occ (oc D) q v else 0).sum) ≤
          (((transitions n j).filter p).map (fun t => -(coupling n Ω j *
            ∑ q ∈ F, if q ∈ t.support then occ (oc D) q v else 0))).sum := by
        rw [filter_split (transitions n j) p]
        have hnn : 0 ≤ (((transitions n j).filter (fun t => !p t)).map fun t => coupling n Ω j *
            ∑ q ∈ F, if q ∈ t.support then occ (oc D) q v else 0).sum := by
          refine List.sum_nonneg fun z hz => ?_
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hz
          exact mul_nonneg (coupling_nonneg hΩ j)
            (Finset.sum_nonneg fun q _ => by split_ifs; exact occ_nonneg _ _ _; rfl)
        rw [lsum_neg]
        linarith
      exact h2.trans h1
    have := List.sum_le_sum step
    refine le_trans (le_of_eq ?_) this
    rw [lsum_neg]
    congr 1
    simp only [Finset.mul_sum, list_finset_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [incident_eq, mul_comm, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    split_ifs <;> ring
  have hkap : ∑ q ∈ F, incident n Ω q * occ (oc D) q v ≤ kappa n Ω * ∑ q ∈ F, occ (oc D) q v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨a, rfl⟩ := fp_aux x q hq
    exact mul_le_mul_of_nonneg_right (kappa_ge Ω a) (occ_nonneg _ _ _)
  have hpw : Δ * ∑ q ∈ F, occ (oc D) q v ≤ ∑ q ∈ F, Δ * pinningWeight q * occ (oc D) q v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨a, rfl⟩ := fp_aux x q hq
    have h1 := pw_ge_one a
    have h2 := occ_nonneg (oc D) (Sum.inr (Sum.inl a)) v
    have := mul_nonneg (mul_nonneg hΔ h2) (sub_nonneg.2 h1)
    nlinarith
  have e : (List.map (⇑(qfH D v) ∘ fun j => (List.map (interaction n Ω j)
      (List.filter p (transitions n j))).sum) (List.range (length n))) =
      (List.range (length n)).map fun j => qfH D v ((((transitions n j).filter p).map
        (interaction n Ω j)).sum) := rfl
  rw [e]
  linarith

end Sector

end ENERGYT

end
end

section -- ENERGY_t5
open scoped BigOperators Matrix ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section

namespace ENERGYT
open Matrix

section Tensor
variable {ι α σ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype σ] [DecidableEq σ] (e : ι ≃ α × σ)

theorem sum_e {M : Type} [AddCommMonoid M] (f : ι → M) :
    ∑ l, f l = ∑ a, ∑ s, f (e.symm (a, s)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ (fun l => by simp)

/-- the block-diagonal lift `U ⊗ 1` -/
def Wt (U : Matrix α α ℂ) : Matrix ι ι ℂ := fun i j =>
  if (e i).2 = (e j).2 then U (e i).1 (e j).1 else 0

theorem Wt_conj (U : Matrix α α ℂ) (d : α → σ → ℂ) (i j : ι) :
    (Wt e U * diagonal (fun l => d (e l).1 (e l).2) * (Wt e U)ᴴ) i j =
      if (e i).2 = (e j).2 then ∑ a, U (e i).1 a * d a (e i).2 * star (U (e j).1 a) else 0 := by
  rw [Matrix.mul_apply, sum_e e]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Wt, Equiv.apply_symm_apply]
  have : ∀ a, ∑ s, (if (e i).2 = s then U (e i).1 a else 0) * d a s *
      star (if (e j).2 = s then U (e j).1 a else 0) =
      if (e i).2 = (e j).2 then U (e i).1 a * d a (e i).2 * star (U (e j).1 a) else 0 := by
    intro a
    rw [Finset.sum_eq_single (e i).2]
    · by_cases h : (e i).2 = (e j).2
      · simp [h]
      · simp [h, Ne.symm h]
    · intro s _ hs; simp [Ne.symm hs]
    · simp
  rw [Finset.sum_congr rfl fun a _ => this a]
  split_ifs <;> simp

theorem Wt_one (U : Matrix α α ℂ) (hU1 : U * Uᴴ = 1) : Wt e U * (Wt e U)ᴴ = 1 := by
  have h := Wt_conj e U (fun _ _ => 1)
  have hd : (diagonal (fun l : ι => (fun (_ : α) (_ : σ) => (1:ℂ)) (e l).1 (e l).2)) = 1 := rfl
  rw [hd, Matrix.mul_one] at h
  ext i j
  rw [h]
  have hU : ∀ r r', ∑ a, U r a * 1 * star (U r' a) = if r = r' then 1 else 0 := by
    intro r r'
    have := congrFun (congrFun hU1 r) r'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    simpa using this
  rw [hU, Matrix.one_apply]
  by_cases h2 : (e i).2 = (e j).2
  · rw [if_pos h2]
    by_cases h1 : (e i).1 = (e j).1
    · rw [if_pos h1, if_pos (e.injective (Prod.ext h1 h2))]
    · rw [if_neg h1, if_neg (fun h => h1 (by rw [h]))]
  · rw [if_neg h2, if_neg (fun h => h2 (by rw [h]))]

theorem Wt_one' (U : Matrix α α ℂ) (hU2 : Uᴴ * U = 1) : (Wt e U)ᴴ * Wt e U = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_e e]
  simp only [Matrix.conjTranspose_apply, Wt, Equiv.apply_symm_apply]
  have hU : ∀ r r', ∑ a, star (U a r) * U a r' = if r = r' then 1 else 0 := by
    intro r r'
    have := congrFun (congrFun hU2 r) r'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    exact this
  have : ∀ a, ∑ s, star (if s = (e i).2 then U a (e i).1 else 0) *
      (if s = (e j).2 then U a (e j).1 else 0) =
      if (e i).2 = (e j).2 then star (U a (e i).1) * U a (e j).1 else 0 := by
    intro a
    rw [Finset.sum_eq_single (e i).2]
    · by_cases h : (e i).2 = (e j).2
      · simp [h]
      · simp [h]
    · intro s _ hs; simp [hs]
    · simp
  rw [Finset.sum_congr rfl fun a _ => this a, Matrix.one_apply]
  by_cases h2 : (e i).2 = (e j).2
  · simp only [if_pos h2]
    rw [hU]
    by_cases h1 : (e i).1 = (e j).1
    · rw [if_pos h1, if_pos (e.injective (Prod.ext h1 h2))]
    · rw [if_neg h1, if_neg (fun h => h1 (by rw [h]))]
  · simp only [if_neg h2, Finset.sum_const_zero]
    rw [if_neg (fun h => h2 (by rw [h]))]

/-- sum of quadratic forms over the vacuum columns `U_a ⊗ |s₀⟩` -/
theorem col_sum (U : Matrix α α ℂ) (hU1 : U * Uᴴ = 1) (s0 : σ) (X : Matrix ι ι ℂ) :
    ∑ a, qf X (fun i => Wt e U i (e.symm (a, s0))) =
      ∑ i, if (e i).2 = s0 then X i i else 0 := by
  simp only [qf, Wt, Equiv.apply_symm_apply]
  have hU : ∀ r r', ∑ a, star (U r a) * U r' a = if r' = r then 1 else 0 := by
    intro r r'
    have := congrFun (congrFun hU1 r') r
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    rw [← this]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have : ∀ j, ∑ a, star (if (e i).2 = s0 then U (e i).1 a else 0) * X i j *
      (if (e j).2 = s0 then U (e j).1 a else 0) =
      if (e i).2 = s0 ∧ (e j).2 = s0 ∧ (e j).1 = (e i).1 then X i j else 0 := by
    intro j
    by_cases hi : (e i).2 = s0
    · by_cases hj : (e j).2 = s0
      · simp only [if_pos hi, if_pos hj]
        have := hU (e i).1 (e j).1
        rw [show ∑ a, star (U (e i).1 a) * X i j * U (e j).1 a =
            X i j * ∑ a, star (U (e i).1 a) * U (e j).1 a by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring, this]
        by_cases h1 : (e j).1 = (e i).1
        · simp [hi, hj, h1]
        · simp [h1]
      · simp [hj]
    · simp [hi]
  rw [Finset.sum_congr rfl fun j _ => this j]
  rw [Finset.sum_eq_single i]
  · by_cases hi : (e i).2 = s0 <;> simp [hi]
  · intro j _ hji
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hji (e.injective (Prod.ext h3 (h2.trans h1.symm)))
  · simp

theorem col_unit (U : Matrix α α ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (k : ι) :
    ∑ i, Complex.normSq (Wt e U i k) = 1 :=
  col_norm (Wt e U) (Wt_one e U hU1) (Wt_one' e U hU2) k

end Tensor

end ENERGYT

end
end

section -- ENERGY_t6
open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
set_option linter.unusedSectionVars false
noncomputable section

namespace ENERGYT
open Matrix ScalablePassiveQRAM.Device ENERGYG ENERGYD

section Vanish
variable {n : ℕ} [Fintype (PortBasis n)] [Fintype (AuxBasis n)] [DecidableEq (Sector n)]

theorem qf_zero_of {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) (v : ι → ℂ)
    (h : ∀ i j, X i j ≠ 0 → v i = 0 ∨ v j = 0) : qf X v = 0 := by
  unfold qf
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hX : X i j = 0
  · simp [hX]
  · rcases h i j hX with h | h <;> simp [h]

theorem touch_vanish {Ω Δ : ℝ} (D : Database n) (x : Address n) (v : Sector n → ℂ)
    (hv : ∀ i, (∃ q ∈ footprint n x, oc D q i = true) → v i = 0) :
    qf (touchHamiltonian n Ω Δ D (footprint n x)) v = 0 := by
  set F := footprint n x with hF
  obtain ⟨p, hp, heq⟩ := touch_eq Ω Δ D F
  rw [heq, ← qfH_apply, map_add, map_list_sum, map_sum]
  have h1 : ∀ q ∈ F, qfH D v ((Δ * pinningWeight q : ℂ) • number q) = 0 := by
    intro q hq
    rw [qfH_smul, qfH_apply, qf_number]
    have : occ (oc D) q v = 0 := by
      unfold occ
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h : oc D q i = true
      · rw [if_pos h, hv i ⟨q, hq, h⟩]; simp
      · rw [if_neg h]
    rw [this]; simp
  rw [Finset.sum_eq_zero h1, add_zero]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hz
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hA
  rw [map_list_sum]
  refine List.sum_eq_zero fun w hw => ?_
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hw
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hB
  rw [List.mem_filter] at ht
  have htouch : ∃ q ∈ t.support, q ∈ F := by
    have := (hp t).1 ht.2
    rw [Finset.not_disjoint_iff] at this
    exact this
  obtain ⟨L, R, -, hL, hR, -, -, -, hLR⟩ := trans_touch (List.mem_range.1 hj) x ht.1 htouch
  unfold interaction
  rw [qfH_smul, qfH_apply]
  have : qf (sectorMatrix n D (t.operator + t.operatorᴴ)) v = 0 := by
    apply qf_zero_of
    intro i j hij
    simp only [sectorMatrix, Matrix.add_apply, Matrix.conjTranspose_apply] at hij
    by_cases h1 : t.operator (assemble n i.1 i.2 D) (assemble n j.1 j.2 D) = 0
    · rw [h1, zero_add] at hij
      have h2 : t.operator (assemble n j.1 j.2 D) (assemble n i.1 i.2 D) ≠ 0 := by
        intro h; rw [h] at hij; simp at hij
      obtain ⟨q, hqL, hq⟩ := (hLR _ _ h2).1
      exact Or.inl (hv i ⟨q, (Finset.mem_inter.1 (hL hqL)).2, hq⟩)
    · obtain ⟨q, hqL, hq⟩ := (hLR _ _ h1).1
      exact Or.inr (hv j ⟨q, (Finset.mem_inter.1 (hL hqL)).2, hq⟩)
  rw [this, mul_zero]

theorem touch_herm (Ω Δ : ℝ) (D : Database n) (S : Finset (Qubit n)) :
    (touchHamiltonian n Ω Δ D S).IsHermitian := by
  obtain ⟨p, -, heq⟩ := touch_eq Ω Δ D S
  rw [heq]
  have hP : (((List.range (length n)).map fun j => (((transitions n j).filter p).map
      (interaction n Ω j)).sum).sum + ∑ q ∈ S, (Δ * pinningWeight q : ℂ) • number q).IsHermitian := by
    refine IsHermitian.add (herm_list_sum _ ?_) ?_
    · intro A hA
      rw [List.mem_map] at hA
      obtain ⟨j, _, rfl⟩ := hA
      refine herm_list_sum _ fun B hB => ?_
      rw [List.mem_map] at hB
      obtain ⟨t, _, rfl⟩ := hB
      exact interaction_herm Ω j t
    · refine Finset.sum_induction _ IsHermitian (fun _ _ h1 h2 => h1.add h2) isHermitian_zero ?_
      intro q _
      have : (Δ * pinningWeight q : ℂ) = ((Δ * pinningWeight q : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      exact herm_smul_real _ _ (number_herm q)
  exact hP.submatrix _

end Vanish

section Split
variable {n : ℕ} (x : Address n)

def PF (a : Auxiliary n) : Prop := (Sum.inr (Sum.inl a) : Qubit n) ∈ footprint n x

instance : DecidablePred (PF x) := fun a => by unfold PF; infer_instance

abbrev SfT := {a : Auxiliary n // PF x a} → Bool
abbrev RrT := PortBasis n × ({a : Auxiliary n // ¬ PF x a} → Bool)

def splitE : Sector n ≃ RrT x × SfT x where
  toFun i := ((i.1, fun a => i.2 a.1), fun a => i.2 a.1)
  invFun r := (r.1.1, fun a => if h : PF x a then r.2 ⟨a, h⟩ else r.1.2 ⟨a, h⟩)
  left_inv i := by
    refine Prod.ext rfl (funext fun a => ?_)
    by_cases h : PF x a <;> simp [h]
  right_inv r := by
    obtain ⟨⟨p, o⟩, s⟩ := r
    refine Prod.ext (Prod.ext rfl (funext fun a => ?_)) (funext fun a => ?_)
    · simp [a.2]
    · simp [a.2]

theorem splitE_fst_fst (i : Sector n) : ((splitE x) i).1.1 = i.1 := rfl
theorem splitE_snd (i : Sector n) (a : {a : Auxiliary n // PF x a}) : ((splitE x) i).2 a = i.2 a.1 := rfl
theorem splitE_fst_snd (i : Sector n) (a : {a : Auxiliary n // ¬ PF x a}) :
    ((splitE x) i).1.2 a = i.2 a.1 := rfl
theorem splitE_symm_fst (r : RrT x × SfT x) : ((splitE x).symm r).1 = r.1.1 := rfl
theorem splitE_symm_snd_in (r : RrT x × SfT x) (a : Auxiliary n) (h : PF x a) :
    ((splitE x).symm r).2 a = r.2 ⟨a, h⟩ := by
  show (if h : PF x a then r.2 ⟨a, h⟩ else r.1.2 ⟨a, h⟩) = _; rw [dif_pos h]
theorem splitE_symm_snd_out (r : RrT x × SfT x) (a : Auxiliary n) (h : ¬ PF x a) :
    ((splitE x).symm r).2 a = r.1.2 ⟨a, h⟩ := by
  show (if h : PF x a then r.2 ⟨a, h⟩ else r.1.2 ⟨a, h⟩) = _; rw [dif_neg h]

/-- sums over the footprint as sums over the footprint subtype -/
theorem fp_sum (f : Qubit n → ℝ) :
    ∑ q ∈ footprint n x, f q = ∑ a : {a : Auxiliary n // PF x a}, f (Sum.inr (Sum.inl a.1)) := by
  symm
  refine Finset.sum_bij (fun a _ => Sum.inr (Sum.inl a.1)) (fun a _ => a.2) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ h
    exact Subtype.ext (Sum.inl_injective (Sum.inr_injective h))
  · intro q hq
    obtain ⟨a, rfl⟩ := fp_aux x q hq
    exact ⟨⟨a, hq⟩, Finset.mem_univ _, rfl⟩

theorem fp_card : Fintype.card {a : Auxiliary n // PF x a} = (footprint n x).card := by
  have := fp_sum x (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at this
  exact_mod_cast this.symm

end Split

end ENERGYT

end
end

section -- ENERGY_t7
open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
set_option linter.unusedSectionVars false
noncomputable section

namespace ENERGYT
open Matrix ScalablePassiveQRAM.Device ENERGYG ENERGYD

section Key
variable {n : ℕ} [Fintype (PortBasis n)] [Fintype (AuxBasis n)] [DecidableEq (Sector n)]

theorem sum_bool_pow {α : Type} [Fintype α] [DecidableEq α] (t : ℝ) :
    ∑ s : α → Bool, Real.exp (-(t * ∑ a, if s a then (1:ℝ) else 0)) = (1 + Real.exp (-t)) ^ Fintype.card α := by
  have h1 : ∀ s : α → Bool, Real.exp (-(t * ∑ a, if s a then (1:ℝ) else 0)) =
      ∏ a, (fun (_ : α) (b : Bool) => if b then Real.exp (-t) else 1) a (s a) := by
    intro s
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun a _ => ?_
    by_cases h : s a <;> simp [h]
  rw [Finset.sum_congr rfl fun s _ => h1 s]
  refine (Fintype.prod_sum (fun (_ : α) (b : Bool) => if b then Real.exp (-t) else 1)).symm.trans ?_
  simp [Fintype.sum_bool, add_comm]

theorem key (Ω Δ β : ℝ) (hΩ : 0 ≤ Ω) (hg : 0 ≤ Δ - kappa n Ω) (hβ : 0 ≤ β) (D : Database n)
    (x : Address n) :
    (NormedSpace.exp (((-β:ℝ):ℂ) • sectorHamiltonian n Ω Δ D)).trace.re ≤
      (1 + Real.exp (-(β * (Δ - kappa n Ω)))) ^ (footprint n x).card *
      ∑ i : Sector n, if (splitE x i).2 = (fun _ => false) then
        (NormedSpace.exp (((-β:ℝ):ℂ) • sectorHamiltonian n Ω Δ D) i i).re else 0 := by
  set g := Δ - kappa n Ω with hgdef
  set F := footprint n x with hF
  obtain ⟨B, hKB, hBt⟩ := decomp Ω Δ D F
  set K := sectorHamiltonian n Ω Δ D with hKdef
  have hK : K.IsHermitian := K_herm Ω Δ D
  set T := touchHamiltonian n Ω Δ D F with hTdef
  set B' := sectorMatrix n D B with hB'def
  have hT : T.IsHermitian := touch_herm Ω Δ D F
  have hB' : B'.IsHermitian := by
    have : B' = K - T := by rw [hKB]; abel
    rw [this]; exact hK.sub hT
  set e := splitE x with he
  set s0 : SfT x := fun _ => false with hs0
  set A : Matrix (RrT x) (RrT x) ℂ := fun r r' => B' (e.symm (r, s0)) (e.symm (r', s0)) with hAdef
  have hA : A.IsHermitian := hB'.submatrix _
  have hR : ∀ q, q ∈ F ↔ ∃ c ∈ (Finset.univ.filter (PF x)), q = Sum.inr (Sum.inl c) := by
    intro q
    constructor
    · intro hq
      obtain ⟨c, rfl⟩ := fp_aux x q hq
      exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact (Finset.mem_filter.1 hc).2
  obtain ⟨sa1, sa2⟩ := sector_aux D (Finset.univ.filter (PF x)) F hR B hBt
  have hmem : ∀ s, s ∈ Finset.univ.filter (PF x) ↔ PF x s := fun s => by simp
  have hblock : ∀ i j, B' i j = if (e i).2 = (e j).2 then A (e i).1 (e j).1 else 0 := by
    intro i j
    by_cases h : (e i).2 = (e j).2
    · rw [if_pos h]
      refine sa2 (e.symm ((e i).1, s0)) (e.symm ((e j).1, s0)) i j ?_ ?_ ?_ rfl rfl
      · intro s hs
        rw [hmem] at hs
        rw [splitE_symm_snd_in _ _ _ hs, splitE_symm_snd_in _ _ _ hs]
      · intro s hs
        rw [hmem] at hs
        have := congrFun h ⟨s, hs⟩
        rwa [splitE_snd, splitE_snd] at this
      · intro s hs
        rw [hmem] at hs
        rw [splitE_symm_snd_out _ _ _ hs, splitE_symm_snd_out _ _ _ hs]
        exact ⟨rfl, rfl⟩
    · rw [if_neg h]
      apply sa1
      obtain ⟨⟨s, hs⟩, hne⟩ := Function.ne_iff.1 h
      exact ⟨s, (hmem s).2 hs, hne⟩
  -- diagonalisation of the comparison operator
  set U := EU hA with hUdef
  have hU1 : U * Uᴴ = 1 := EU1 hA
  have hU2 : Uᴴ * U = 1 := EU2 hA
  set lam := hA.eigenvalues with hlam
  set ν : SfT x → ℝ := fun s => g * ∑ a, if s a then (1:ℝ) else 0 with hν
  set W := Wt e U with hW
  have hW1 : W * Wᴴ = 1 := Wt_one e U hU1
  have hW2 : Wᴴ * W = 1 := Wt_one' e U hU2
  set μ : Sector n → ℝ := fun l => lam (e l).1 + ν (e l).2 with hμ
  set M := W * diagonal (fun l => (μ l : ℂ)) * Wᴴ with hM
  have hMh : M.IsHermitian := by
    refine isHermitian_mul_mul_conjTranspose W (isHermitian_diagonal_of_self_adjoint _ ?_)
    funext l; simp [Complex.conj_ofReal]
  have hAent : ∀ r r', A r r' = ∑ a, U r a * (lam a : ℂ) * star (U r' a) := by
    intro r r'
    rw [K_diag hA, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have hUU : ∀ r r', ∑ a, U r a * star (U r' a) = if r = r' then 1 else 0 := by
    intro r r'
    have := congrFun (congrFun hU1 r) r'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    exact this
  have hMeq : M = B' + diagonal (fun i => (ν (e i).2 : ℂ)) := by
    ext i j
    have h := Wt_conj e U (fun a s => ((lam a + ν s : ℝ) : ℂ)) i j
    rw [hM, h, Matrix.add_apply, hblock, Matrix.diagonal_apply]
    by_cases h2 : (e i).2 = (e j).2
    · rw [if_pos h2, if_pos h2, hAent]
      have : ∑ a, U (e i).1 a * ((lam a + ν (e i).2 : ℝ) : ℂ) * star (U (e j).1 a) =
          ∑ a, U (e i).1 a * (lam a : ℂ) * star (U (e j).1 a) +
            (ν (e i).2 : ℂ) * ∑ a, U (e i).1 a * star (U (e j).1 a) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        push_cast; ring
      rw [this, hUU]
      by_cases h1 : (e i).1 = (e j).1
      · rw [if_pos h1, if_pos (e.injective (Prod.ext h1 h2)), mul_one]
      · rw [if_neg h1, if_neg (fun h => h1 (by rw [h])), mul_zero]
    · rw [if_neg h2, if_neg h2, if_neg (fun h => h2 (by rw [h])), add_zero]
  -- the occupation number identity
  have hocc : ∀ v : Sector n → ℂ, ∑ i, Complex.normSq (v i) * ν (e i).2 =
      g * ∑ q ∈ F, occ (oc D) q v := by
    intro v
    have : ∀ i : Sector n, ∑ q ∈ F, (if oc D q i = true then (1:ℝ) else 0) =
        ∑ a : {a : Auxiliary n // PF x a}, if (e i).2 a then (1:ℝ) else 0 := by
      intro i
      rw [fp_sum x (fun q => if oc D q i = true then (1:ℝ) else 0)]
      rfl
    simp only [occ]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∑ q ∈ F, (if oc D q i = true then Complex.normSq (v i) else 0) =
        Complex.normSq (v i) * ∑ q ∈ F, (if oc D q i = true then (1:ℝ) else 0) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
    rw [h2, this i, hν]; ring
  have hqfM : ∀ v, qf M v = qf B' v + ((g * ∑ q ∈ F, occ (oc D) q v : ℝ) : ℂ) := by
    intro v
    rw [hMeq, qf_add, qf_diag, ← hocc]
    congr 1
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (star (v i)), mul_assoc, star_mul_self_eq]; ring
  have hqfK : ∀ v, qf K v = qf T v + qf B' v := by
    intro v; rw [hKB, qf_add]
  have hle : ∀ v, (qf M v).re ≤ (qf K v).re := by
    intro v
    rw [hqfM, hqfK, Complex.add_re, Complex.add_re, Complex.ofReal_re]
    have := touch_lower hΩ hg D x v
    linarith
  -- Peierls
  have hP := peierls hK hMh hle hβ
  have htrM : (NormedSpace.exp (((-β:ℝ):ℂ) • M)).trace.re =
      (∑ a, Real.exp (-β * lam a)) * (1 + Real.exp (-(β * g))) ^ (footprint n x).card := by
    rw [exp_of_diag M W hW1 hW2 μ rfl (-β), trace_conj W hW2]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Complex.re_sum, Complex.ofReal_re]
    rw [sum_e e]
    simp only [hμ, Equiv.apply_symm_apply]
    have hsplit : ∀ a s, Real.exp (-β * (lam a + ν s)) = Real.exp (-β * lam a) * Real.exp (-β * ν s) := by
      intro a s; rw [← Real.exp_add]; congr 1; ring
    have hs : ∑ s : SfT x, Real.exp (-β * ν s) = (1 + Real.exp (-(β * g))) ^ (footprint n x).card := by
      rw [← fp_card x, ← sum_bool_pow]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hν]; congr 1; ring
    calc ∑ a, ∑ s, Real.exp (-β * (lam a + ν s))
        = ∑ a, Real.exp (-β * lam a) * ∑ s : SfT x, Real.exp (-β * ν s) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => hsplit a s
      _ = _ := by rw [← Finset.sum_mul, hs]
  -- lower bound on the vacuum block
  have hlow : ∑ a, Real.exp (-β * lam a) ≤
      ∑ i : Sector n, if (e i).2 = s0 then
        (NormedSpace.exp (((-β:ℝ):ℂ) • K) i i).re else 0 := by
    have hcs := col_sum e U hU1 s0 (NormedSpace.exp (((-β:ℝ):ℂ) • K))
    have hre : (∑ i : Sector n, if (e i).2 = s0 then
        (NormedSpace.exp (((-β:ℝ):ℂ) • K) i i).re else 0) =
        (∑ i : Sector n, if (e i).2 = s0 then (NormedSpace.exp (((-β:ℝ):ℂ) • K) i i) else 0).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hre, ← hcs, Complex.re_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    set va : Sector n → ℂ := fun i => W i (e.symm (a, s0)) with hva
    have hvz : ∀ i, (∃ q ∈ F, oc D q i = true) → va i = 0 := by
      intro i ⟨q, hq, hoc⟩
      obtain ⟨c, rfl⟩ := fp_aux x q hq
      have hne : (e i).2 ≠ s0 := by
        intro h
        have := congrFun h ⟨c, hq⟩
        rw [splitE_snd] at this
        rw [show oc D (Sum.inr (Sum.inl c)) i = i.2 c from rfl, this] at hoc
        exact Bool.false_ne_true hoc
      simp only [hva, hW, Wt, Equiv.apply_symm_apply]
      rw [if_neg hne]
    have hT0 : qf T va = 0 := touch_vanish D x va hvz
    have hocc0 : ∑ q ∈ F, occ (oc D) q va = 0 := by
      refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun i _ => ?_
      by_cases h : oc D q i = true
      · rw [if_pos h, hvz i ⟨q, hq, h⟩]; simp
      · rw [if_neg h]
    have hMva : (qf M va).re = lam a := by
      rw [hM, qf_conj_real, Complex.ofReal_re]
      simp only [hva, cvec_col W hW2]
      simp [apply_ite Complex.normSq, hμ, hν, hs0]
    have hKva : (qf K va).re = lam a := by
      rw [hqfK, hT0, zero_add]
      have := hqfM va
      rw [hocc0, mul_zero, Complex.ofReal_zero, add_zero] at this
      rw [← this, hMva]
    have hj := jensen hK va (col_unit e U hU1 hU2 _) (-β)
    rw [hKva] at hj
    exact hj
  rw [htrM] at hP
  have hpow : 0 ≤ (1 + Real.exp (-(β * g))) ^ (footprint n x).card := by positivity
  calc _ ≤ _ := hP
    _ = (1 + Real.exp (-(β * g))) ^ (footprint n x).card * ∑ a, Real.exp (-β * lam a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hpow

end Key

end ENERGYT

end
end

section -- ENERGY_t8
open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
set_option linter.unusedSectionVars false
noncomputable section

namespace ENERGYT
open Matrix ScalablePassiveQRAM.Device ENERGYG ENERGYD

theorem bern (t : ℝ) (ht : 0 ≤ t) (m : ℕ) : 1 - m * t ≤ 1 / (1 + t) ^ m := by
  have hpos : 0 < (1 + t) ^ m := by positivity
  rw [le_div_iff₀ hpos]
  by_cases h : 1 ≤ m * t
  · have : 1 - m * t ≤ 0 := by linarith
    nlinarith
  · push Not at h
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
      have ht1 : t < 1 := by nlinarith
      have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -t by linarith) m
      have h2 : (1 - t) ^ m * (1 + t) ^ m ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (by nlinarith) (by nlinarith)
      have h3 : 1 - m * t ≤ (1 - t) ^ m := by
        have : (1:ℝ) + m * -t = 1 - m * t := by ring
        rw [← this]; simpa [sub_eq_add_neg] using hb
      nlinarith

theorem qf_single {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (i : ι) :
    qf X (fun j => if j = i then 1 else 0) = X i i := by
  simp [qf]

section Glue
variable {n : ℕ} [Fintype (PortBasis n)] [Fintype (AuxBasis n)] [DecidableEq (Sector n)]
  [DecidableEq (AuxBasis n)]

theorem glue (hn : 1 ≤ n) (Ω Δ β : ℝ) (hΩ : 0 < Ω) (hg : 0 < Δ - kappa n Ω) (D : Database n)
    (x : Address n) (π : AuxBasis n → ℂ)
    (hπ1 : ∀ a : AuxBasis n, (∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n x →
      a q = false) → π a = 1)
    (hπ0 : ∀ a : AuxBasis n, ¬ (∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n x →
      a q = false) → π a = 0) :
    1 - (footprintSize n : ℝ) * Real.exp (-β * (Δ - kappa n Ω)) ≤
      (Matrix.diagonal π * WildeQIT.partialTraceLeft
        ((NormedSpace.exp ((-β : ℂ) • sectorHamiltonian n Ω Δ D)).trace⁻¹ •
          NormedSpace.exp ((-β : ℂ) • sectorHamiltonian n Ω Δ D))).trace.re := by
  have hneg : (-(β : ℂ)) = ((-β : ℝ) : ℂ) := by push_cast; ring
  rw [hneg]
  set K := sectorHamiltonian n Ω Δ D with hKdef
  have hK : K.IsHermitian := K_herm Ω Δ D
  set E := NormedSpace.exp (((-β : ℝ) : ℂ) • K) with hE
  set Z := ∑ k, Real.exp (-β * hK.eigenvalues k) with hZ
  have htr : E.trace = (Z : ℂ) := trace_expK hK (-β)
  have hne : Nonempty (Sector n) := ⟨(fun _ => false, fun _ => false)⟩
  have hZpos : 0 < Z := Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
  -- the vacuum-weighted diagonal sum
  set S' := ∑ i : Sector n, if (splitE x i).2 = (fun _ => false) then (E i i).re else 0 with hS'
  have hvac : ∀ i : Sector n, (splitE x i).2 = (fun _ => false) ↔
      ∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n x → i.2 q = false := by
    intro i
    constructor
    · intro h q hq
      have := congrFun h ⟨q, hq⟩
      rwa [splitE_snd] at this
    · intro h
      funext a
      rw [splitE_snd]
      exact h a.1 a.2
  have hRHS : (Matrix.diagonal π * WildeQIT.partialTraceLeft (E.trace⁻¹ • E)).trace.re = Z⁻¹ * S' := by
    rw [htr]
    have h1 : (Matrix.diagonal π * WildeQIT.partialTraceLeft ((Z : ℂ)⁻¹ • E)).trace =
        ((Z⁻¹ : ℝ) : ℂ) * ∑ a : AuxBasis n, ∑ p : PortBasis n, π a * E (p, a) (p, a) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, WildeQIT.partialTraceLeft,
        Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Complex.ofReal_inv]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => by ring
    rw [h1, Complex.re_ofReal_mul]
    congr 1
    rw [hS', Complex.re_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : ∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n x → a q = false
    · rw [hπ1 a h, one_mul, if_pos ((hvac (p, a)).2 h)]
    · rw [hπ0 a h, zero_mul, if_neg (fun h' => h ((hvac (p, a)).1 h'))]; rfl
  rw [hRHS]
  have hcard : (footprint n x).card = footprintSize n := (parameter_bounds n hn).1 x
  by_cases hβ : 0 ≤ β
  · have hk := key Ω Δ β hΩ.le hg.le hβ D x
    rw [← hE, ← hS', htr, Complex.ofReal_re, hcard] at hk
    set t := Real.exp (-(β * (Δ - kappa n Ω))) with ht
    have ht0 : 0 ≤ t := (Real.exp_pos _).le
    have hb := bern t ht0 (footprintSize n)
    have hpos : 0 < (1 + t) ^ footprintSize n := by positivity
    have e1 : Real.exp (-β * (Δ - kappa n Ω)) = t := by rw [ht]; congr 1; ring
    rw [e1]
    have : 1 / (1 + t) ^ footprintSize n ≤ Z⁻¹ * S' := by
      rw [div_le_iff₀ hpos, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hZpos]
      linarith
    linarith
  · push Not at hβ
    have hS0 : 0 ≤ S' := by
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs
      · rw [← qf_single E i, hE, qf_expK hK, Complex.ofReal_re]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)
      · rfl
    have h1 : 1 ≤ Real.exp (-β * (Δ - kappa n Ω)) := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith)
    have h2 : (1:ℝ) ≤ footprintSize n := by unfold footprintSize; push_cast; nlinarith
    have : 0 ≤ Z⁻¹ * S' := mul_nonneg (inv_nonneg.2 hZpos.le) hS0
    nlinarith

end Glue

end ENERGYT

open ScalablePassiveQRAM.Device
local instance thGibbsVacDecidable' (p : Prop) : Decidable p := Classical.propDecidable p
local instance thGibbsVacDecidableEq' (a : Type) : DecidableEq a := Classical.decEq a

theorem solution (n : ℕ) (hn : 1 ≤ n) (Ω Δ β : ℝ) (hΩ : 0 < Ω)
    (hg : 0 < Δ - kappa n Ω) (D : Database n) (x : Address n) :
    1 - (footprintSize n : ℝ) * Real.exp (-β * (Δ - kappa n Ω)) ≤
      (Matrix.diagonal (fun a : AuxBasis n =>
          if ∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n x → a q = false
          then (1:ℂ) else 0) * thermalAux n Ω Δ β D).trace.re := by
  unfold thermalAux gibbs
  simp only
  exact ENERGYT.glue hn Ω Δ β hΩ hg D x _ (fun a h => if_pos h) (fun a h => if_neg h)

end
end
