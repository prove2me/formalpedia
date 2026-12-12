-- Prove2me | solution 1 for RandomOrderCRS.theorem_3_all_inputs
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T15:06:50.561471+00:00
-- url     : https://prove2.me/submissions/e2936c3b-9d88-4efb-b506-d69b0fca9729

import Mathlib
import Definitions.hex_f7.hex_91.Def_RandomOrderCRS_Policy
import Definitions.hex_52.hex_aa.Def_RandomOrderCRS_FractionalMatching
import Theorems.hex_55.hex_b2.Thm_RandomOrderCRS_minimum_after_7

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1600000
noncomputable section
open RandomOrderCRS Real Finset
open scoped Topology
namespace ROM

variable {E : Type} [DecidableEq E]

abbrev Hist (E : Type) := List (E × Bool)
abbrev Obs (E : Type) := Hist E → ℝ

def app (f : Obs E) (e : E) (b : Bool) : Obs E := fun l => f (l ++ [(e,b)])

def step (r : E → ℝ) (e : E) (t : ℝ) := r e * exp (-r e * t)

/- Integrate over all orders on s with all arrival times in [0,t], by conditioning on the last arrival. A marked edge i at time z makes a proposal with density rᵢ exp(−rᵢz). -/
def flow (r : E → ℝ) (s : Finset E) (t : ℝ) (f : Obs E) : ℝ :=
  if h : s = ∅ then f [] else
  ∑ i : s, ∫ z in (0:ℝ)..t,
    step r i z * flow r (s.erase i) z (app f i true) +
    (1 - step r i z) * flow r (s.erase i) z (app f i false)
termination_by s.card
decreasing_by all_goals exact Finset.card_erase_lt_of_mem (Subtype.property _)

variable {s : Finset E} {r : E → ℝ} {t : ℝ}

def fieldR (r : E → ℝ) (s : Finset E) (i : E) (f : Obs E) (t : ℝ) :=
  step r i t * flow r (s.erase i) t (app f i true) +
  (1 - step r i t) * flow r (s.erase i) t (app f i false)

lemma ftc {F : ℝ → ℝ} (h : Continuous F) (t : ℝ) :
    HasDerivAt (fun y => ∫ z in (0:ℝ)..y, F z) (F t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _) h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

lemma flowDer (r : E → ℝ) (s : Finset E) (f : Obs E) (t : ℝ) :
    HasDerivAt (fun y => flow r s y f) (∑ i ∈ s, fieldR r s i f t) t := by
  induction s using Finset.strongInductionOn generalizing t f with
  | _ s ih =>
    by_cases h : s = ∅
    · subst s
      have hf (z : ℝ) : flow r ∅ z f = f [] := by rw [flow,dif_pos rfl]
      simpa only [hf,sum_empty] using (hasDerivAt_const t (f []))
    have hF (i : s) : Continuous (fieldR r s i f) := by
      have hc (g : Obs E) : Continuous (fun z => flow r (s.erase i) z g) :=
        continuous_iff_continuousAt.mpr fun z => (ih _ (erase_ssubset i.property) g z).continuousAt
      unfold fieldR step
      exact ((by fun_prop : Continuous (fun z => r i * exp (-(r i)*z))).mul (hc _)).add
        ((by fun_prop : Continuous (fun z => 1 - r i * exp (-(r i)*z))).mul (hc _))
    have hq : (fun y => flow r s y f) = (fun y => ∑ i : s, ∫ z in (0:ℝ)..y, fieldR r s i f z) := by
      ext y; rw [flow, dif_neg h]; rfl
    rw [hq,← Finset.sum_attach s (fun i => fieldR r s i f t)]
    exact HasDerivAt.fun_sum (fun i _ => ftc (hF i) t)

lemma fc (r : E → ℝ) (s : Finset E) (f : Obs E) :
    Continuous (fun t => flow r s t f) :=
  continuous_iff_continuousAt.mpr fun _ => (flowDer _ _ _ _).continuousAt

lemma f0 (r : E → ℝ) (s : Finset E) (f : Obs E) :
    flow r s 0 f = if s = ∅ then f [] else 0 := by rw [flow]; split <;> simp_all


lemma same {F G H : ℝ → ℝ} (h₀ : F 0 = G 0)
    (hF : ∀ t, HasDerivAt F (H t) t) (hG : ∀ t, HasDerivAt G (H t) t) (t : ℝ) :
    F t = G t := by
  have hh (x : ℝ) : HasDerivAt (F-G) 0 x := by simpa using (hF x).sub (hG x)
  have := is_const_of_deriv_eq_zero (fun x => (hh x).differentiableAt) (fun x => (hh x).deriv) t 0
  simpa [Pi.sub_apply,h₀,sub_eq_zero] using this

lemma flow_congr {f g : Obs E} (r : E → ℝ) (s : Finset E) (t : ℝ)
    (h : ∀ l : Hist E, ∀ (_ : ∀ p ∈ l, p.1 ∈ s), f l = g l) :
    flow r s t f = flow r s t g := by
  induction s using Finset.strongInductionOn generalizing f g t with
  | _ s ih =>
    refine same (F := fun y => flow r s y f) (G := fun y => flow r s y g)
      (by simp [f0,h []]) (flowDer _ _ _) (fun y => ?_) t
    convert flowDer r s g y using 1 <;> try rfl
    apply Finset.sum_congr rfl
    intro i hi
    have he (b : Bool) : flow r (s.erase i) y (app f i b) = flow r (s.erase i) y (app g i b) := by
      apply ih _ (erase_ssubset hi)
      intro l hl
      apply h
      intro p hp
      rcases List.mem_append.mp hp with hm|hm
      · exact mem_of_mem_erase (hl p hm)
      obtain rfl := List.mem_singleton.mp hm
      exact hi
    rw [fieldR,fieldR,he,he]

lemma flow_sub (r : E → ℝ) (s : Finset E) (f g : Obs E) (t : ℝ) :
    flow r s t (f-g) = flow r s t f - flow r s t g := by
  induction s using Finset.strongInductionOn generalizing f g t with
  | _ s ih =>
    refine same (F := fun y => flow r s y (f-g)) (G := fun y => flow r s y f - flow r s y g)
      (by simp [f0]; split <;> simp) (flowDer _ _ _) (fun y => ?_) t
    convert (flowDer r s f y).sub (flowDer r s g y) using 1 <;> try rfl
    rw [← sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hh (b) : app (f-g) i b = app f i b - app g i b := rfl
    simp only [fieldR,hh,ih _ (erase_ssubset hi)]
    ring

lemma flow_zero (r : E → ℝ) (s : Finset E) (t : ℝ) : flow r s t 0 = 0 := by
  simpa using flow_sub r s 0 0 t

def good (r : E → ℝ) := ∀ i, r i ∈ Set.Icc (0:ℝ) 1

lemma step_ok (hr : good r) (i) (ht : 0 ≤ t) : step r i t ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h,h'⟩ := hr i
  exact ⟨mul_nonneg h (exp_pos _).le,
    mul_le_one₀ h' (exp_pos _).le (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) ht))⟩

lemma flow_nonneg (hr : good r) (s : Finset E) (ht : 0 ≤ t) (f : Obs E) (hf : 0 ≤ f) :
    0 ≤ flow r s t f := by
  induction s using Finset.strongInductionOn generalizing f t with
  | _ s ih =>
    rw [flow]
    split
    · exact hf []
    apply sum_nonneg
    intro i _
    apply intervalIntegral.integral_nonneg ht
    intro y hy
    exact add_nonneg
      (mul_nonneg (step_ok hr i hy.1).1 (ih _ (erase_ssubset i.property) hy.1 _ (fun l => hf (l ++ [(i.val,true)]))))
      (mul_nonneg (sub_nonneg.mpr (step_ok hr i hy.1).2) (ih _ (erase_ssubset i.property) hy.1 _ (fun l => hf (l ++ [(i.val,false)]))))

/- The prefix has an arbitrary set a of arrived edges. Each remaining edge contributes the mass 1−t. -/
def pref (r : E → ℝ) (s : Finset E) (t : ℝ) (f : Obs E) :=
  ∑ a ∈ s.powerset, (1-t)^(s.card-a.card) * flow r a t f

lemma p0 (r : E → ℝ) (s : Finset E) (f : Obs E) :
    pref r s 0 f = f [] := by simp [pref,f0]

lemma p1 (r : E → ℝ) (s : Finset E) (f : Obs E) :
    pref r s 1 f = flow r s 1 f := by
  unfold pref
  rw [sum_eq_single_of_mem s (mem_powerset.mpr (Subset.refl _))]
  · simp
  intro a ha hn
  have h := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ha,hn⟩)
  simp [zero_pow (Nat.sub_pos_of_lt h).ne']

lemma psub (r : E → ℝ) (s : Finset E) (f g : Obs E) (t : ℝ) :
    pref r s t (f-g) = pref r s t f - pref r s t g := by
  simp [pref,flow_sub,mul_sub,sum_sub_distrib]
lemma pzero (r : E → ℝ) (s : Finset E) (t : ℝ) : pref r s t 0 = 0 := by simp [pref,flow_zero]

lemma pmono (hr : good r) (s : Finset E) (ht : t ∈ Set.Icc (0:ℝ) 1) {f g : Obs E} (hf : f ≤ g) :
    pref r s t f ≤ pref r s t g := by
  rw [← sub_nonneg,← psub]
  exact sum_nonneg fun a _ => mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)
    (flow_nonneg hr a ht.1 _ (sub_nonneg.mpr hf))

lemma sumTwo (s : Finset E) (f g : Finset E → E → ℝ) :
    (∑ a ∈ s.powerset, ((∑ i ∈ a, f a i) - ∑ i ∈ s \ a, g a i)) =
    ∑ i ∈ s, ∑ a ∈ (s.erase i).powerset, (f (insert i a) i - g a i) := by
  rw [sum_sub_distrib]
  simp only [sum_sub_distrib]
  congr 1
  · rw [sum_sigma',sum_sigma']
    refine sum_bij' (fun p _ => ⟨p.2,p.1.erase p.2⟩) (fun p _ => ⟨insert p.1 p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a,i⟩ hp
      simp only [mem_sigma,mem_powerset] at hp ⊢
      exact ⟨hp.1 hp.2,erase_subset_erase _ hp.1⟩
    · rintro ⟨i,a⟩ hp
      simp only [mem_sigma,mem_powerset] at hp ⊢
      exact ⟨insert_subset hp.1 (hp.2.trans (erase_subset _ _)), mem_insert_self ..⟩
    · rintro ⟨a,i⟩ hp
      simp only [mem_sigma] at hp
      simp [insert_erase hp.2]
    · rintro ⟨i,a⟩ hp
      have hi : i ∉ a := fun h => notMem_erase _ _ (mem_powerset.mp (mem_sigma.mp hp).2 h)
      simp [hi]
    rintro ⟨a,i⟩ hp
    simp [insert_erase (mem_sigma.mp hp).2]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2,p.1⟩) (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ (by intros; rfl) (by intros; rfl) (by intros; rfl)
  · rintro ⟨a,i⟩ hp
    simp only [mem_sigma,mem_powerset,mem_sdiff] at hp ⊢
    exact ⟨hp.2.1,subset_erase.mpr ⟨hp.1,hp.2.2⟩⟩
  rintro ⟨i,a⟩ hp
  simp only [mem_sigma,mem_powerset,mem_sdiff] at hp ⊢
  exact ⟨hp.2.trans (erase_subset _ _),hp.1,fun h => notMem_erase _ _ (hp.2 h)⟩

def delta (f : Obs E) (i : E) : Obs E := app f i true - f

def skip (f : Obs E) := ∀ (l k : Hist E) (i : E), f (l ++ (i,false)::k) = f (l ++ k)
lemma skip_app {f : Obs E} (hf : skip f) (i : E) (b : Bool) : skip (app f i b) := by
  intro l k j
  simpa [app,List.append_assoc] using hf l (k ++ [(i,b)]) j
lemma skip_delta {f : Obs E} (hf : skip f) (i : E) : skip (delta f i) := by
  intro l k j
  simp [delta,skip_app hf i true l k j,hf l k j]

lemma prefDer (r : E → ℝ) (s : Finset E) {f : Obs E} (hf : skip f) (t : ℝ) :
    HasDerivAt (fun y => pref r s y f) (∑ i ∈ s, step r i t * pref r (s.erase i) t (delta f i)) t := by
  let F := fun a : Finset E => fun i => (1-t)^(s.card-a.card)*fieldR r a i f t
  let G := fun a : Finset E => fun _ : E => (1-t)^(s.card-a.card-1)*flow r a t f
  suffices h : HasDerivAt (fun y => pref r s y f)
      (∑ a ∈ s.powerset, ((∑ i ∈ a, F a i) - ∑ i ∈ s \ a, G a i)) t by
    rw [sumTwo] at h
    convert h using 1 <;> try rfl
    refine sum_congr rfl fun i hi => ?_
    rw [pref,mul_sum]
    apply sum_congr rfl
    intro a ha
    have hn := (subset_erase.mp (mem_powerset.mp ha)).2
    have he : app f i false = f := by ext l; simpa [app] using hf l [] i
    simp only [F,G,card_insert_of_notMem hn,card_erase_of_mem hi,fieldR,erase_insert hn,
      he,delta,flow_sub,Nat.sub_sub]
    rw [show 1+a.card=a.card+1 by omega]
    ring
  apply HasDerivAt.fun_sum
  intro a ha
  have hq := (((hasDerivAt_id' t).const_sub 1).pow (s.card-a.card)).mul (flowDer r a f t)
  convert hq using 1 <;> try rfl
  simp only [F,G,Pi.pow_apply,← mul_sum,sum_const,card_sdiff_of_subset (mem_powerset.mp ha),nsmul_eq_mul]
  ring

def kills (f : Obs E) (i : E) := ∀ l, (i,true) ∈ l → f l = 0

lemma kill_delta {f : Obs E} {i : E} (hf : kills f i) (j : E) : kills (delta f j) i := by
  intro l hl
  simp [delta,app,hf l hl,hf _ (List.mem_append_left _ hl)]

/- If an observable ignores failed proposals and vanishes whenever i proposes, removing i simply extracts its no-proposal probability. -/
lemma isolate (r : E → ℝ) (s : Finset E) {i : E} (hi : i ∈ s)
    {f : Obs E} (hf : skip f) (hk : kills f i) (t : ℝ) :
    pref r s t f = exp (-r i * t) * pref r (s.erase i) t f := by
  induction s using Finset.strongInductionOn generalizing f t with
  | _ s ih =>
    refine same (F := fun y => pref r s y f) (G := fun y => exp (-r i * y) * pref r (s.erase i) y f)
      (by simp [p0]) (prefDer r s hf) (fun y => ?_) t
    convert (((hasDerivAt_id' y).const_mul (-r i)).exp).mul (prefDer r (s.erase i) hf y) using 1 <;> try rfl
    have hi0 : app f i true = 0 := funext fun l => hk _ (by simp)
    rw [← add_sum_erase _ _ hi]
    congr 1
    · simp only [delta,hi0,psub,pzero,step]
      ring
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    rw [ih _ (erase_ssubset hj') (mem_erase.mpr ⟨hne.symm,hi⟩) (skip_delta hf j) (kill_delta hk j),
      show (s.erase j).erase i = (s.erase i).erase j by ext; simp; tauto]
    ring

variable {V : Type} [DecidableEq V] {d : E → Finset V}
def free (d : E → Finset V) (M : Finset E) (U : Finset V) : Prop :=
  ∀ i ∈ M, Disjoint (d i) U

open Classical in
def upd (d : E → Finset V) (M : Finset E) (a : E × Bool) :=
  if a.2 = true ∧ free d M (d a.1) then insert a.1 M else M

def greedy (d : E → Finset V) (l : Hist E) : Finset E := l.foldl (upd d) ∅
open Classical in
def av (d : E → Finset V) (U : Finset V) : Obs E :=
  fun l => if free d (greedy d l) U then 1 else 0
def pick (d : E → Finset V) (i : E) : Obs E :=
  fun l => if i ∈ greedy d l then 1 else 0

lemma skip_g (d : E → Finset V) (l k : Hist E) (i : E) :
    greedy d (l ++ (i,false)::k) = greedy d (l ++ k) := by
  simp [greedy,List.foldl_append,upd]
lemma skip_a (d : E → Finset V) (U : Finset V) : skip (av d U) := by
  intro l k i; unfold av; rw [skip_g]
lemma skip_p (d : E → Finset V) (i : E) : skip (pick d i) := by
  intro l k j; simp [pick,skip_g]
lemma ne_inter {U W : Finset V} (h : U.Nonempty) (hs : U ⊆ W) : ¬ Disjoint U W := by
  obtain ⟨i,hi⟩ := h
  exact fun hh => disjoint_left.mp hh hi (hs hi)

lemma kills_a {i : E} {U : Finset V} (h : (d i).Nonempty) (hU : d i ⊆ U) :
    kills (av d U) i := by
  classical
  intro l hl
  have hh (k : Hist E) (M : Finset E) : M ⊆ k.foldl (upd d) M := by
    induction k generalizing M with
    | nil => exact Subset.rfl
    | cons a k ih =>
      apply Subset.trans _ (ih _)
      unfold upd
      split
      · exact subset_insert _ _
      exact Subset.rfl
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hl
  unfold av
  apply if_neg
  simp only [greedy,List.foldl_append,List.foldl_cons]
  intro hf
  let M := s.foldl (upd d) ∅
  have hM : free d (upd d M (i,true)) U := fun j hj => hf j (hh _ _ hj)
  by_cases he : free d M (d i)
  · exact ne_inter h hU (hM i (by simp [upd,he]))
  apply he
  intro j hj
  exact Disjoint.mono_right hU (hM j (by simpa [upd,he] using hj))

lemma free_union {M : Finset E} {U W : Finset V} :
    free d M (U ∪ W) ↔ free d M U ∧ free d M W := by
  simp [free,disjoint_union_right,forall_and]

lemma da (d : E → Finset V) (U : Finset V) (i : E) :
    delta (av d U) i = if Disjoint (d i) U then 0 else 0 - av d (U ∪ d i) := by
  classical
  ext l
  simp only [delta,app,Pi.sub_apply,av,
    show greedy d (l ++ [(i,true)]) = upd d (greedy d l) (i,true) by simp [greedy],
    upd, true_and,free_union]
  have hk : free d (insert i (greedy d l)) U ↔ Disjoint (d i) U ∧ free d (greedy d l) U := by
    simp [free]
  split_ifs <;> simp_all [av,free_union] <;> tauto

lemma dp {i : E} (h : (d i).Nonempty) (j : E) :
    delta (pick d i) j = if j = i then av d (d i) else 0 := by
  classical
  ext l
  simp only [delta,app,Pi.sub_apply,pick,av,
    show greedy d (l ++ [(j,true)]) = upd d (greedy d l) (j,true) by simp [greedy],
    upd,true_and]
  by_cases he : j = i
  · subst j
    by_cases hf : free d (greedy d l) (d i)
    · have hh : i ∉ greedy d l := fun hi => ne_inter h (Subset.refl _) (hf i hi)
      simp [hf,hh,av]
    simp [hf,av]
  by_cases hf : free d (greedy d l) (d j) <;> simp [he,hf,Ne.symm he]

def F (r : E → ℝ) (d : E → Finset V) (s : Finset E) (U : Finset V) (t : ℝ) :=
  pref r s t (av d U)

def touch (d : E → Finset V) (s : Finset E) (U : Finset V) :=
  s.filter (fun i => ¬ Disjoint (d i) U)

/- The hazard for leaving the event that U is free is the sum over edges meeting U. A proposal can match only when the enlarged set is free. -/
lemma Dfree (r : E → ℝ) (hd : ∀ i, (d i).Nonempty) (s : Finset E) (U : Finset V) (t : ℝ) :
    HasDerivAt (F r d s U) (-(∑ i ∈ touch d s U, r i * F r d s (U ∪ d i) t)) t := by
  convert prefDer r s (skip_a d U) t using 1 <;> try rfl
  rw [touch,sum_filter,← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases he : Disjoint (d i) U
  · simp [he,da,pzero]
  rw [if_pos he,da,if_neg he,psub,pzero,F,
      isolate r s hi (skip_a d _) (kills_a (hd i) subset_union_right)]
  unfold step; ring

lemma Dpick (r : E → ℝ) {i : E} (hd : (d i).Nonempty) (hs : i ∈ s) (t : ℝ) :
    HasDerivAt (fun y => pref r s y (pick d i)) (r i * F r d s (d i) t) t := by
  convert prefDer r s (skip_p d i) t using 1 <;> try rfl
  rw [sum_eq_single_of_mem i hs]
  · rw [dp hd,if_pos rfl,F,isolate r s hs (skip_a d _) (kills_a hd (Subset.refl _))]
    unfold step; ring
  intro j _ hj; simp [dp hd,hj,pzero]

def R (r : E → ℝ) (d : E → Finset V) (s : Finset E) (U : Finset V) := ∑ i ∈ touch d s U, r i
def loss (r : E → ℝ) (d : E → Finset V) (s : Finset E) (U : Finset V) (t : ℝ) :=
  ∑ i ∈ touch d s U, r i * F r d s (U ∪ d i) t
def gap (r : E → ℝ) (d : E → Finset V) (s : Finset E) (U W : Finset V) (t : ℝ) :=
  exp (R r d s U * t) * (F r d s U t - F r d s W t)

lemma cF (r : E → ℝ) (hd : ∀ i, (d i).Nonempty) (s : Finset E) (U : Finset V) :
    Continuous (F r d s U) :=
  continuous_iff_continuousAt.mpr fun y => (Dfree r hd s U y).continuousAt

lemma cL (r : E → ℝ) (hd : ∀ i, (d i).Nonempty) (s : Finset E) (U : Finset V) :
    Continuous (loss r d s U) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (cF r hd s _)

lemma F_zero (r : E → ℝ) (d : E → Finset V) (s : Finset E) (U : Finset V) :
    F r d s U 0 = 1 := by simp [F,p0,av,greedy,free]

lemma Fanti (hr : good r) (d : E → Finset V) (s : Finset E) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Antitone (fun U => F r d s U t) := by
  intro U W h
  apply pmono hr s ht
  intro l
  have hh : free d (greedy d l) W → free d (greedy d l) U :=
    fun a i hi => Disjoint.mono_right h (a i hi)
  unfold av
  split_ifs <;> first | norm_num; done | tauto

lemma gapNonneg (hr : good r) (s : Finset E) {U W : Finset V}
    (h : U ⊆ W) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ gap r d s U W t :=
  mul_nonneg (exp_pos _).le (sub_nonneg.mpr (Fanti hr d s ht h))

open intervalIntegral
lemma fundamental {f g : ℝ → ℝ} (t : ℝ) (h : ∀ y, HasDerivAt f (g y) y) (hc : Continuous g) :
    (∫ y in (0:ℝ)..t, g y) = f t - f 0 :=
  integral_eq_sub_of_hasDerivAt (fun y _ => h y) (hc.intervalIntegrable _ _)

/- Integrating factor identity. The gain over the naive exponential survival estimate is a sum of nonnegative contributions from blocked neighboring edges. -/
lemma F_gain (r : E → ℝ) (hd : ∀ i, (d i).Nonempty) (s : Finset E) (U : Finset V) (t : ℝ) :
    exp (R r d s U * t) * F r d s U t - 1 =
    ∑ i ∈ touch d s U, r i * ∫ y in (0:ℝ)..t, gap r d s U (U ∪ d i) y := by
  have hc (i : E) : Continuous (fun y => r i * gap r d s U (U ∪ d i) y) :=
    continuous_const.mul ((by fun_prop : Continuous fun y => exp (R r d s U * y)).mul
      ((cF r hd s U).sub (cF r hd s _)))
  have h (y) : HasDerivAt (fun z => exp (R r d s U * z) * F r d s U z)
      (∑ i ∈ touch d s U, r i * gap r d s U (U ∪ d i) y) y := by
    convert (((hasDerivAt_id' y).const_mul (R r d s U)).exp).mul (Dfree r hd s U y) using 1 <;> try rfl
    simp only [gap,mul_left_comm (r _),mul_sub,← mul_sum,sum_sub_distrib,← sum_mul,R]
    ring
  have he := fundamental t h (continuous_finsetSum _ fun i _ => hc i)
  rw [integral_finsetSum (fun i _ => (hc i).intervalIntegrable _ _)] at he
  simpa [F_zero,integral_const_mul] using he.symm

lemma F_lower (hr : good r) (hd : ∀ i, (d i).Nonempty) (s : Finset E)
    (U : Finset V) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    exp (-(R r d s U * t)) ≤ F r d s U t := by
  rw [exp_neg,inv_eq_one_div,div_le_iff₀' (exp_pos _),← sub_nonneg,F_gain r hd]
  apply sum_nonneg
  intro i _
  exact mul_nonneg (hr i).1 (integral_nonneg ht.1 fun y hy =>
    gapNonneg hr s subset_union_left ⟨hy.1,hy.2.trans ht.2⟩)

lemma touch_sub (d : E → Finset V) (s : Finset E) {U W : Finset V} (h : U ⊆ W) :
    touch d s U ⊆ touch d s W :=
  fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, fun hh =>
    (mem_filter.mp hi).2 (Disjoint.mono_right h hh)⟩

/- Bound the derivative after discounting by the hazard of U. An edge meeting U can destroy the gap at rate at most its own hazard times the gap, while edges meeting W but avoiding U create fresh contributions. -/
lemma gapRate (hr : good r) (s : Finset E) {U W : Finset V}
    (h : U ⊆ W) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∑ i ∈ touch d s W \ touch d s U, r i * F r d s (W ∪ d i) t ≤
    R r d s U * (F r d s U t - F r d s W t) - loss r d s U t + loss r d s W t := by
  unfold R loss
  rw [← sum_sdiff (touch_sub d s h) (f := fun i => r i * F r d s (W ∪ d i) t),sum_mul]
  suffices hq : ∑ i ∈ touch d s U, r i * (F r d s (U ∪ d i) t - F r d s (W ∪ d i) t) ≤
      ∑ i ∈ touch d s U, r i * (F r d s U t - F r d s W t) by
    simp only [mul_sub,sum_sub_distrib] at hq
    simp only [mul_sub,sum_sub_distrib]
    linarith
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hr i).1
  unfold F
  rw [← psub,← psub]
  apply pmono hr s ht
  intro l
  have hh : free d (greedy d l) W → free d (greedy d l) U :=
    fun a j hj => Disjoint.mono_right h (a j hj)
  simp only [Pi.sub_apply,av,free_union]
  have hu := free_union (d := d) (M := greedy d l) (U := U) (W := d i)
  have hw := free_union (d := d) (M := greedy d l) (U := W) (W := d i)
  split_ifs <;> first | norm_num; done | tauto

lemma intGap (r : E → ℝ) (hd : ∀ i, (d i).Nonempty) (s : Finset E)
    (U W : Finset V) (t : ℝ) :
    (∫ y in (0:ℝ)..t, gap r d s U W y) =
    ∫ y in (0:ℝ)..t, (t-y)*exp (R r d s U*y)*
      (R r d s U*(F r d s U y - F r d s W y) - loss r d s U y + loss r d s W y) := by
  let der := fun y => (t-y)*exp (R r d s U*y)*
      (R r d s U*(F r d s U y - F r d s W y) - loss r d s U y + loss r d s W y)
  have hc : Continuous der :=
    (by fun_prop : Continuous (fun y => (t-y)*exp (R r d s U*y))).mul
      (((continuous_const.mul ((cF r hd s U).sub (cF r hd s W))).sub (cL r hd s U)).add (cL r hd s W))
  have hg : Continuous (gap r d s U W) :=
    (by fun_prop : Continuous fun y => exp (R r d s U*y)).mul ((cF r hd s U).sub (cF r hd s W))
  have h (y) : HasDerivAt (fun z => (t-z)*gap r d s U W z) (der y - gap r d s U W y) y := by
    convert ((hasDerivAt_id' y).const_sub t).mul ((((hasDerivAt_id' y).const_mul
      (R r d s U)).exp).mul ((Dfree r hd s U y).sub (Dfree r hd s W y))) using 1 <;> try rfl
    simp only [der,gap,loss,Pi.sub_apply,Pi.mul_apply]
    ring
  have hh := fundamental t h (hc.sub hg)
  rw [integral_sub (hc.intervalIntegrable _ _) (hg.intervalIntegrable _ _)] at hh
  have h0 : gap r d s U W 0 = 0 := by simp [gap,F_zero]
  have he : (∫ y in (0:ℝ)..t, der y) = ∫ y in (0:ℝ)..t, gap r d s U W y := by simpa [h0,sub_eq_zero] using hh
  exact he.symm

def atten (x : ℝ) := 1 - 3/10*x
def burden (w : ℝ) := 2*(1-w) + w*atten w
def kernel (w : ℝ) (t y : ℝ) := (t-y) * (atten w * exp (-(burden w*y)))

lemma gapBound (hr : good r) (hd : ∀ i, (d i).Nonempty) (s : Finset E)
    {U W : Finset V} (h : U ⊆ W) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (x w : E → ℝ) (hx : ∀ i, 0 ≤ x i) (he : ∀ i, r i = x i * atten (w i))
    (hR : ∀ i ∈ touch d s W \ touch d s U, R r d s (W ∪ d i) ≤ R r d s U + burden (w i)) :
    (∑ i ∈ touch d s W \ touch d s U, x i * ∫ y in (0:ℝ)..t, kernel (w i) t y) ≤
      ∫ y in (0:ℝ)..t, gap r d s U W y := by
  rw [intGap r hd]
  simp only [← integral_const_mul]
  have hc (i : E) : Continuous (fun y => x i * kernel (w i) t y) := by unfold kernel; fun_prop
  rw [← integral_finsetSum (fun i _ => (hc i).intervalIntegrable _ _)]
  apply integral_mono_on ht.1 ((continuous_finsetSum _ (fun i _ => hc i)).intervalIntegrable _ _)
    (((by fun_prop : Continuous (fun y => (t-y)*exp (R r d s U*y))).mul
      (((continuous_const.mul ((cF r hd s U).sub (cF r hd s W))).sub (cL r hd s U)).add
        (cL r hd s W))).intervalIntegrable _ _)
  intro y hy
  have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1,hy.2.trans ht.2⟩
  have hty := sub_nonneg.mpr hy.2
  apply le_trans _ (mul_le_mul_of_nonneg_left (gapRate hr s h hy') (mul_nonneg hty (exp_pos _).le))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hh := F_lower hr hd s (W ∪ d i) hy'
  have hhh : exp (-(burden (w i)*y)) ≤ exp (R r d s U*y)*F r d s (W ∪ d i) y := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right (hR i hi) hy.1]
  unfold kernel
  convert mul_le_mul_of_nonneg_left hhh (mul_nonneg hty (hr i).1) using 1 <;> try rfl
  · rw [he];ring
  ring

def moment (k : ℕ) := ∫ t in (0:ℝ)..1, t^k * exp (-2*t)

lemma mom0 : 2*moment 0 = 1-exp (-2) := by
  have h (t : ℝ) : HasDerivAt (fun y => -exp (-2*y)) (2* (t^0*exp (-2*t))) t := by
    convert (((hasDerivAt_id' t).const_mul (-2)).exp).neg using 1 <;> try rfl
    ring
  have hh := fundamental 1 h (by fun_prop)
  rw [integral_const_mul] at hh
  unfold moment
  simpa [sub_eq_add_neg,add_comm] using hh

lemma momS (k : ℕ) : 2 * moment (k+1) = (k+1:ℝ)*moment k - exp (-2) := by
  have h (t : ℝ) : HasDerivAt (fun y => y^(k+1)*exp (-2*y))
      ((k+1:ℝ)*(t^k*exp (-2*t))-2*(t^(k+1)*exp (-2*t))) t := by
    convert ((hasDerivAt_id' t).pow (k+1)).mul ((hasDerivAt_id' t).const_mul (-2)).exp using 1 <;> try rfl
    simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring
  have hh := fundamental 1 h (by fun_prop)
  rw [integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _),integral_const_mul,integral_const_mul] at hh
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),mul_one,zero_mul,mul_zero,sub_zero] at hh
  unfold moment at *
  linarith

lemma e2 : (0.135335:ℝ) ≤ exp (-2) ∧ exp (-2) ≤ 0.135336 := by
  rw [exp_neg,show exp 2 = exp 1 ^ 2 by rw [sq,← exp_add];norm_num]
  have hp := exp_one_gt_d9
  have hq := exp_one_lt_d9
  rw [← one_div,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> nlinarith

lemma mom :
    (0.4323:ℝ) ≤ moment 0 ∧ moment 0 ≤ 0.4324 ∧
    0.1484 ≤ moment 1 ∧ moment 1 ≤ 0.1485 ∧
    0.0808 ≤ moment 2 ∧ moment 2 ≤ 0.0809 ∧ 0.0535 ≤ moment 3 := by
  have h := momS 0; have j := momS 1; have k := momS 2
  norm_num at h j k
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith [mom0,e2.1,e2.2]

lemma cstar_hi : cStar ≤ 0.4741 := by
  have h := exp_one_gt_d9
  have k := exp_one_lt_d9
  have b2 := pow_le_pow_left₀ (by positivity) h.le 2
  have b3 := pow_le_pow_left₀ (by positivity) h.le 3
  have c2 := pow_le_pow_left₀ (by positivity) k.le 2
  have c4 := pow_le_pow_left₀ (by positivity) k.le 4
  unfold cStar
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma atten_ok {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    atten u ∈ Set.Icc (0:ℝ) 1 := by
  unfold atten; constructor <;> linarith [hu.1,hu.2]

/- Uniform integrated improvement. Scaling the integration variable by t reduces the calculation to four discounted moments. Expand around the maximum possible hazard 2. -/
lemma blocker {w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0.277*t^2 ≤ ∫ y in (0:ℝ)..t, kernel w t y := by
  rcases ht.1.eq_or_lt with hh|hp
  · subst t; simp
  have h0 := hw.1
  have h1 := hw.2
  let d := w + 0.3*w^2
  have hd : 0 ≤ d := by unfold d; positivity
  let c := fun (n : ℕ) (y : ℝ) => y^n * exp (-2*y) - y^(n+1)*exp (-2*y)
  let b := fun y => c 0 y + d*c 1 y + d^2/2*c 2 y + d^3/6*c 3 y
  have hi : (∫ y in (0:ℝ)..1,b y) = moment 0 - moment 1 + d*(moment 1 - moment 2) +
      d^2/2*(moment 2-moment 3) + d^3/6*(moment 3-moment 4) := by
    have hI (n) : (∫ y in (0:ℝ)..1,c n y) = moment n - moment (n+1) := by
      unfold c moment
      rw [integral_sub] <;> exact Continuous.intervalIntegrable (by fun_prop) _ _
    unfold b
    rw [integral_add,integral_add,integral_add,integral_const_mul,integral_const_mul,integral_const_mul]
      <;> first | simp [hI] ; done | exact Continuous.intervalIntegrable (by unfold c; fun_prop) _ _
  have hj : 0.277 ≤ atten w * ∫ y in (0:ℝ)..1,b y := by
    rw [hi]
    have h := momS 0; have j := momS 1; have k := momS 2; have l := momS 3
    norm_num at h j k l
    have hA : 0.2838 ≤ moment 0 - moment 1 := by linarith [mom0,e2.1,e2.2]
    have hB : 0.0676 ≤ moment 1 - moment 2 := by linarith [mom0,e2.1,e2.2]
    have hC : 0.0272 ≤ moment 2 - moment 3 := by linarith [mom0,e2.1,e2.2]
    have hD : 0.0138 ≤ moment 3 - moment 4 := by linarith [mom0,e2.1,e2.2]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hA
      (mul_le_mul_of_nonneg_left hB hd)) (mul_le_mul_of_nonneg_left hC
        (show 0 ≤ d^2/2 by positivity))) (mul_le_mul_of_nonneg_left hD
        (show 0 ≤ d^3/6 by positivity))) (atten_ok hw).1)
    have he (n : ℕ) : w^(n+1) ≤ w^n := by rw [pow_succ];exact mul_le_of_le_one_right (pow_nonneg h0 _) h1
    unfold atten d
    have a2 := he 2; have a3 := he 3; have a4 := he 4; have a5 := he 5; have a6 := he 6
    norm_num at a2 a3 a4 a5 a6
    linarith only [sq_nonneg (w-0.65),sq_nonneg w,a2,a3,a4,a5,a6]
  have he (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      t*atten w*b x ≤ kernel w t (t*x) := by
    have hq : exp (-2*x)* (1+d*x+(d*x)^2/2+(d*x)^3/6) ≤ exp (-(burden w*(t*x))) := by
      have hs := Real.sum_le_exp_of_nonneg (mul_nonneg hd hx.1) 4
      norm_num [Finset.sum_range_succ,Nat.factorial] at hs
      apply (mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans
      rw [← exp_add,exp_le_exp]
      have hb : 0 ≤ burden w := add_nonneg (by linarith) (mul_nonneg h0 (atten_ok hw).1)
      have hh := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr ht.2)) hx.1
      unfold burden atten at *
      unfold d
      linarith
    unfold b c kernel
    convert mul_le_mul_of_nonneg_left hq (mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hx.2)) (atten_ok hw).1) using 1 <;> first | rfl | ring
  have hc : Continuous (fun y => kernel w t (t*y)) := by unfold kernel; fun_prop
  have hh := integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    (Continuous.intervalIntegrable (by unfold b c; fun_prop) _ _) (hc.intervalIntegrable _ _) he (μ := MeasureTheory.volume)
  rw [integral_const_mul,integral_comp_mul_left (kernel w t) hp.ne'] at hh
  simp only [mul_zero,mul_one,smul_eq_mul,← div_eq_inv_mul] at hh
  linarith [(le_div_iff₀ hp).mp hh,mul_le_mul_of_nonneg_right hj (sq_nonneg t)]

def dm (u z : ℝ) := u + 0.3*u^2 + 0.3*(1-u)*z
def bm (u z : ℝ) := 0.554*(1-u)*(0.976-1.03*z)
def target (d b : ℝ) :=
  (0.4323 + d*0.1484 + d^2*0.0404 + d^3*0.0089) + b*(0.0808 + d*0.0535)

/- A cubic lower approximation has its minimum in z at an endpoint by concavity. The endpoint inequalities use quadratic certificates on [0,1]. -/
lemma numeric (u z : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    0.4741 ≤ atten u * target (dm u z) (bm u z) := by
  obtain ⟨hu,hu'⟩ := hu
  obtain ⟨hz,hz'⟩ := hz
  have h43 : 0 ≤ u^3 := by positivity
  have h34 : u^4 ≤ u^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu') h43]
  have h45 : u^5 ≤ u^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu') (pow_nonneg hu 4)]
  have h56 : u^6 ≤ u^5 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu') (pow_nonneg hu 5)]
  have h67 : u^7 ≤ u^6 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu') (pow_nonneg hu 6)]
  have h0 : 0.4741 ≤ atten u * target (dm u 0) (bm u 0) := by
    unfold atten target dm bm
    linarith [sq_nonneg (u - 0.2),sq_nonneg u,sq_nonneg (u^2)]
  have h1 : 0.4741 ≤ atten u * target (dm u 1) (bm u 1) := by
    unfold atten target dm bm
    linarith [sq_nonneg (u - 0.25),sq_nonneg u,sq_nonneg (u^2)]
  have he : target (dm u z) (bm u z) =
      (1-z)*target (dm u 0) (bm u 0) + z*target (dm u 1) (bm u 1) +
      z*(1-z)*(0.3*(1-u))^2*(0.554*1.03/0.3*0.0535-0.0404-
        0.0089*(dm u 0 + dm u 1 + dm u z)) := by
    unfold dm bm target
    ring
  have hb : 0 ≤ 0.554*1.03/0.3*0.0535-0.0404-0.0089*(dm u 0 + dm u 1 + dm u z) := by
    unfold dm
    nlinarith
  rw [he,mul_add,mul_add]
  have hA := (atten_ok ⟨hu,hu'⟩).1
  have hh := sub_nonneg.mpr hz'
  apply le_add_of_le_of_nonneg
  · linarith [mul_le_mul_of_nonneg_left h0 hh,mul_le_mul_of_nonneg_left h1 hz]
  positivity

lemma integral_goal (u z a b : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (ha : a ≤ 2-dm u z) (hb : bm u z ≤ b) (hb' : 0 ≤ b) :
    cStar ≤ atten u * ∫ t in (0:ℝ)..1, exp (-(a*t))*(1+b*t^2) := by
  let v := dm u z
  have hv : 0 ≤ v := by
    have := sub_nonneg.mpr hu.2; have := hz.1; have := hu.1
    unfold v dm; positivity
  let k := fun (n : ℕ) (t : ℝ) => t^n*exp (-2*t)
  let f := fun t => (k 0 t + v*k 1 t + (v^2/2)*k 2 t + (v^3/6)*k 3 t) + b*(k 2 t+v*k 3 t)
  have hf : Continuous f := by unfold f k; fun_prop
  have he : (∫ t in (0:ℝ)..1, f t) =
      (moment 0 + v*moment 1 + v^2/2*moment 2 + v^3/6*moment 3) + b*(moment 2+v*moment 3) := by
    unfold f
    rw [integral_add,integral_add,integral_add,integral_add,integral_const_mul,
      integral_const_mul,integral_const_mul,integral_const_mul,integral_add,integral_const_mul]
      <;> first | rfl | exact Continuous.intervalIntegrable (by unfold k; fun_prop) _ _
  apply cstar_hi.trans
  apply (numeric u z hu hz).trans
  apply mul_le_mul_of_nonneg_left _ (atten_ok hu).1
  apply le_trans _ (integral_mono_on zero_le_one (hf.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) _)
  · rw [he]
    obtain ⟨h₀,_,h₁,_,h₂,_,h₃⟩ := mom
    change target v (bm u z) ≤ _
    unfold target
    apply add_le_add
    · refine add_le_add (add_le_add (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ hv)) ?_) ?_
      · linarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg v)]
      linarith [mul_le_mul_of_nonneg_left h₃ (pow_nonneg hv 3),pow_nonneg hv 3]
    exact mul_le_mul hb (add_le_add h₂ (mul_le_mul_of_nonneg_left h₃ hv)) (by positivity) hb'
  intro y hy
  have hy0 := hy.1
  have hvy := mul_nonneg hv hy0
  have hq := Real.sum_le_exp_of_nonneg hvy 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at hq
  have hxy : exp (-2*y) * exp (v*y) ≤ exp (-(a*y)) := by
    rw [← exp_add,exp_le_exp]
    change a ≤ 2-v at ha
    linarith [mul_le_mul_of_nonneg_right ha hy0]
  rw [mul_add,mul_one]
  unfold f k
  apply add_le_add
  · apply le_trans _ hxy
    linarith [mul_le_mul_of_nonneg_left hq (exp_pos (-2*y)).le]
  apply le_trans _ (mul_le_mul_of_nonneg_right hxy (by positivity))
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v*y))
    (show 0 ≤ exp (-2*y)*b*y^2 by positivity)]

def residual (x : E → ℝ) (d : E → Finset V) (s : Finset E) (U : Finset V) (i : E) :=
  ∑ j ∈ touch d s (U ∪ d i) \ touch d s U, x j

def bonus (r x : E → ℝ) (d : E → Finset V) (s : Finset E) (U : Finset V) :=
  ∑ i ∈ touch d s U, r i * residual x d s U i

lemma F_est (hr : good r) (hd : ∀ i, (d i).Nonempty) (s : Finset E) (U : Finset V)
    (x w : E → ℝ) (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ i, r i = x i * atten (w i))
    (hR : ∀ i ∈ touch d s U, ∀ j ∈ touch d s (U ∪ d i) \ touch d s U,
      R r d s (U ∪ d i ∪ d j) ≤ R r d s U + burden (w j))
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    exp (-(R r d s U*t))*(1+0.277*bonus r x d s U*t^2) ≤ F r d s U t := by
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),add_comm,← le_sub_iff_add_le,F_gain r hd]
  unfold bonus
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [show 0.277*(r i*residual x d s U i)*t^2 = r i*(residual x d s U i*(0.277*t^2)) by ring]
  apply mul_le_mul_of_nonneg_left _ (hr i).1
  apply le_trans _ (gapBound hr hd s subset_union_left ht x w hx he (hR i hi))
  rw [residual,sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (blocker (hw j) ht) (hx j)

lemma enough (hr : good r) (hd : ∀ i, (d i).Nonempty) (s : Finset E) (i : E) (hi : i ∈ s)
    (x w : E → ℝ) (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ i, r i = x i * atten (w i))
    (hR : ∀ j ∈ touch d s (d i), ∀ k ∈ touch d s (d i ∪ d j) \ touch d s (d i),
      R r d s (d i ∪ d j ∪ d k) ≤ R r d s (d i) + burden (w k))
    (hs : ∃ z ∈ Set.Icc (0:ℝ) 1, R r d s (d i) ≤ 2-dm (w i) z ∧
      bm (w i) z ≤ 0.277*bonus r x d s (d i)) :
    cStar*x i ≤ flow r s 1 (pick d i) := by
  obtain ⟨z,hz,ha,hb⟩ := hs
  have hn : 0 ≤ 0.277*bonus r x d s (d i) :=
    mul_nonneg (by norm_num) (sum_nonneg fun j _ => mul_nonneg (hr j).1 (sum_nonneg fun k _ => hx k))
  have hh := fundamental 1 (Dpick r (hd i) hi) (continuous_const.mul (cF r hd s (d i)))
  have hz' : pref r s 0 (pick d i) = 0 := by simp [p0,pick,greedy]
  rw [p1,hz',sub_zero,integral_const_mul] at hh
  rw [← hh,he,mul_comm cStar,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hx i)
  apply (integral_goal _ _ _ _ (hw i) hz ha hb hn).trans
  apply mul_le_mul_of_nonneg_left _ (atten_ok (hw i)).1
  exact integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((cF r hd s _).intervalIntegrable _ _) (fun _ => F_est hr hd s (d i) x w hx hw he hR)

lemma scale (a b u x : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (hx : x ≤ u)
    (ha : a ≤ 2*(1-u)) (hb : 0 ≤ b)
    (h : 0.976*(2*(1-u)) - 1.03/0.15*(2*(1-u)-a) ≤ b) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, x*atten u+a ≤ 2-dm u z ∧ bm u z ≤ 0.277*b := by
  have hh := mul_le_mul_of_nonneg_right hx (atten_ok hu).1
  unfold atten at *
  by_cases hk : 0.15*(2*(1-u)) ≤ 2*(1-u)-a
  · refine ⟨1,⟨by norm_num,le_rfl⟩,?_,?_⟩
    · unfold dm; linarith
    unfold bm; linarith [hu.2]
  have hhi : 0 < 0.15*(2*(1-u)) := by linarith
  let z := (2*(1-u)-a)/(0.15*(2*(1-u)))
  have hz : z*(0.15*(2*(1-u))) = 2*(1-u)-a := div_mul_cancel₀ _ hhi.ne'
  refine ⟨z,⟨div_nonneg (by linarith) hhi.le,(div_le_iff₀ hhi).mpr (by linarith)⟩,?_,?_⟩
  · unfold dm; linarith
  unfold bm; linarith

section
variable [Fintype E] [Fintype V] {x : E → ℝ}
def inc (d : E → Finset V) (u : V) := Finset.univ.filter (fun i => u ∈ d i)
def deg (d : E → Finset V) (x : E → ℝ) (u : V) := ∑ i ∈ inc d u, x i
def nb (d : E → Finset V) (i : E) := (touch d univ (d i)).erase i
/- Effective size of an edge, equal to its fractional value plus half the total unused capacity at the two endpoints. -/
def wt (d : E → Finset V) (x : E → ℝ) (i : E) := 1 - (∑ j ∈ nb d i, x j)/2
def rate (d : E → Finset V) (x : E → ℝ) (i : E) := x i * atten (wt d x i)
def fiber (d : E → Finset V) (i : E) (u : V) := inc d u ∩ touch d univ (d i)

structure graphOK (d : E → Finset V) (x : E → ℝ) : Prop where
  card : ∀ i, (d i).card = 2
  inj : Function.Injective d
  nonneg : ∀ i, 0 ≤ x i
  cap : ∀ u, deg d x u ≤ 1

namespace graphOK

lemma ne (g : graphOK d x) (i) : (d i).Nonempty := card_pos.mp (by rw [g.card];norm_num)
lemma self (g : graphOK d x) (i) : i ∈ touch d univ (d i) :=
  mem_filter.mpr ⟨mem_univ _,ne_inter (g.ne _) (Subset.refl _)⟩
lemma mt (i j : E) : j ∈ touch d univ (d i) ↔ ¬Disjoint (d j) (d i) := by simp [touch]
lemma mi (u : V) (i : E) : i ∈ inc d u ↔ u ∈ d i := by simp [inc]
lemma mf (i j : E) (u : V) : j ∈ fiber d i u ↔ u ∈ d j ∧ ¬Disjoint (d j) (d i) := by
  simp [fiber,mi,mt]
lemma pair (g : graphOK d x) {i j : E} {a b : V} (h : a ≠ b) (hai : a ∈ d i) (hbi : b ∈ d i)
    (haj : a ∈ d j) (hbj : b ∈ d j) : i = j := by
  apply g.inj
  have hh (k) (ha : a ∈ d k) (hb : b ∈ d k) : ({a,b} : Finset V) = d k :=
    eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [h,g.card])
  rw [← hh i hai hbi,← hh j haj hbj]

lemma wt_eq (g : graphOK d x) {i : E} {a b : V} (h : a ≠ b) (hi : d i = {a,b}) :
    wt d x i = x i + (1-deg d x a)/2 + (1-deg d x b)/2 := by
  have he : inc d a ∩ inc d b = {i} := by
    ext j
    rw [mem_inter,mi,mi,mem_singleton]
    exact ⟨fun hh => g.pair h hh.1 hh.2 (by simp [hi]) (by simp [hi]),by rintro rfl;simp [hi]⟩
  have hh : inc d a ∪ inc d b = touch d univ (d i) := by
    ext j; simp [mi,touch,hi];tauto
  have hs := sum_union_inter (s₁ := inc d a) (s₂ := inc d b) (f := x)
  rw [he,hh,sum_singleton,← add_sum_erase _ _ (g.self i)] at hs
  unfold wt nb deg
  linarith

lemma wt_lo (g : graphOK d x) {i : E} {a : V} (ha : a ∈ d i) :
    x i + (1-deg d x a)/2 ≤ wt d x i := by
  obtain ⟨u,v,h,he⟩ := card_eq_two.mp (g.card i)
  rw [g.wt_eq h he]
  rw [he,mem_insert,mem_singleton] at ha
  rcases ha with ha|ha <;> subst a <;> linarith [g.cap u,g.cap v]
lemma wt_low (g : graphOK d x) (i : E) : x i ≤ wt d x i := by
  obtain ⟨a,ha⟩ := g.ne i
  linarith [g.wt_lo ha,g.cap a]
lemma wt_ok (g : graphOK d x) (i : E) : wt d x i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(g.nonneg i).trans (g.wt_low i),sub_le_self _ (div_nonneg
    (sum_nonneg fun j _ => g.nonneg j) (by norm_num))⟩

lemma rate_le (g : graphOK d x) (i : E) : rate d x i ≤ x i :=
  mul_le_of_le_one_right (g.nonneg i) (atten_ok (g.wt_ok i)).2
lemma goodR (g : graphOK d x) : good (rate d x) :=
  fun i => ⟨mul_nonneg (g.nonneg i) (atten_ok (g.wt_ok i)).1,
    (g.rate_le i).trans ((g.wt_low i).trans (g.wt_ok i).2)⟩

lemma fibers (g : graphOK d x) (i : E) (f : E → ℝ) :
    ∑ u ∈ univ \ d i, ∑ j ∈ fiber d i u, f j = ∑ j ∈ nb d i, f j := by
  let s := univ \ d i
  have hh (u : V) (hu : u ∈ s) : fiber d i u = (nb d i).filter fun j => u ∈ d j := by
    have hn := (mem_sdiff.mp hu).2
    ext j; rw [mf,mem_filter,nb,mem_erase,mt]
    exact ⟨fun h => ⟨⟨by rintro rfl;exact hn h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  calc
    _ = ∑ u ∈ s, ∑ j ∈ nb d i, if u ∈ d j then f j else 0 := by
      exact sum_congr rfl fun u hu => by rw [hh u hu,sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      obtain ⟨hn,ht⟩ := mem_erase.mp hj
      obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp ((mt i j).mp ht)
      have h1 : (d j ∩ d i).card = 1 := by
        have he : d j ∩ d i = {a} := by
          ext b
          rw [mem_inter,mem_singleton]
          refine ⟨fun h => by by_contra hh; exact hn (g.pair hh h.1 ha h.2 ha'),?_⟩
          rintro rfl; exact ⟨ha,ha'⟩
        simp [he]
      have h2 := Finset.card_sdiff_add_card_inter (d j) (d i)
      rw [g.card,h1] at h2
      have h3 : s.filter (fun u => u ∈ d j) = d j \ d i := by ext u; simp [s,and_comm]
      rw [← sum_filter,h3,sum_const,show (d j \ d i).card = 1 by omega,one_smul]

lemma two_fiber (g : graphOK d x) (i : E) (u : V) (hu : u ∉ d i) :
    (fiber d i u).card ≤ 2 := by
  have h (j : E) (hj : j ∈ fiber d i u) : ∃ v, v ∈ d j ∧ v ∈ d i :=
    not_disjoint_iff.mp ((mf i j u).mp hj).2
  letI : Nonempty V := ⟨u⟩
  choose! f hf using h
  rw [← g.card i]
  apply card_le_card_of_injOn f
  · exact fun j hj => (hf j hj).2
  intro j hj k hk he
  exact g.pair (show u ≠ f j from fun h' => hu (h'.symm ▸ (hf j hj).2))
    ((mf _ _ _).mp hj).1 (hf j hj).1 ((mf _ _ _).mp hk).1 (by rw [he];exact (hf k hk).1)

lemma other (g : graphOK d x) {i j : E} {u : V} (hu : u ∉ d i) (hj : j ∈ fiber d i u) :
    d i ∪ d j = insert u (d i) := by
  obtain ⟨ha,hb⟩ := (mf _ _ _).mp hj
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hb
  have h : u ≠ v := fun he => hu (he.symm ▸ hv')
  have he : ({u,v} : Finset V) = d j :=
    eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hv)) (by simp [h,g.card])
  rw [← he]; ext w; simp; grind

lemma outside (g : graphOK d x) {i j : E} {u : V} (hu : u ∉ d i) (hj : j ∈ fiber d i u) :
    residual x d univ (d i) j = deg d x u - ∑ k ∈ fiber d i u, x k := by
  have hh : touch d univ (d i ∪ d j) \ touch d univ (d i) = inc d u \ fiber d i u := by
    rw [g.other hu hj]
    ext l; simp [inc,fiber,touch]; tauto
  rw [residual,hh,deg]
  exact eq_sub_of_add_eq (sum_sdiff inter_subset_left)

/- Group all edges neighboring i by their outside vertex u. There are at most two in each group. Use Cauchy–Schwarz on this group and a quadratic tangent at q=0.4. -/
lemma capacity (g : graphOK d x) (i : E) (u : V) (hu : u ∉ d i) :
    let Q := ∑ j ∈ fiber d i u, x j
    let A := ∑ j ∈ fiber d i u, rate d x j
    0.976*Q - 1.03/0.15*(Q-A) ≤
      ∑ j ∈ fiber d i u, rate d x j * residual x d univ (d i) j := by
  intro Q A
  let q := Q + (1 - deg d x u)
  have hQ : 0 ≤ Q := sum_nonneg (fun j _ => g.nonneg j)
  have hq : 0 ≤ q := add_nonneg hQ (sub_nonneg.mpr (g.cap u))
  have hh : Q^2 ≤ 2* ∑ j ∈ fiber d i u, x j^2 :=
    sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast g.two_fiber i u hu) (sum_nonneg fun j _ => sq_nonneg _))
  have hm : 0.15*Q*q ≤ Q-A := by
    have hl : ∑ j ∈ fiber d i u, (x j^2 + x j*((1-deg d x u)/2)) ≤
        ∑ j ∈ fiber d i u, x j * wt d x j := by
      apply sum_le_sum
      intro j hj
      linarith [mul_le_mul_of_nonneg_left (g.wt_lo ((mf i j u).mp hj).1) (g.nonneg j)]
    rw [sum_add_distrib,← sum_mul] at hl
    unfold A rate atten
    simp only [mul_sub,mul_one,sum_sub_distrib,mul_left_comm (x _) (3/10),← mul_sum]
    unfold q Q at *
    linarith
  have he : (∑ j ∈ fiber d i u, rate d x j * residual x d univ (d i) j) = A*(1-q) := by
    unfold A
    rw [sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [g.outside hu hj]
    unfold q Q; ring
  rw [he]
  linarith [mul_le_mul_of_nonneg_right hm hq,mul_nonneg hQ (sq_nonneg (q-0.4))]

lemma supportBound (g : graphOK d x) (i : E) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, R (rate d x) d univ (d i) ≤ 2-dm (wt d x i) z ∧
      bm (wt d x i) z ≤ 0.277*bonus (rate d x) x d univ (d i) := by
  let A := ∑ j ∈ nb d i, rate d x j
  have he : R (rate d x) d univ (d i) = x i*atten (wt d x i)+A :=
    (add_sum_erase _ _ (g.self i)).symm
  rw [he]
  apply scale A _ _ _ (g.wt_ok i) (g.wt_low i)
  · unfold wt
    linarith [show A ≤ ∑ j ∈ nb d i, x j from sum_le_sum fun j _ => g.rate_le j]
  · exact sum_nonneg fun j _ => mul_nonneg (g.goodR j).1 (sum_nonneg fun k _ => g.nonneg k)
  have h := sum_le_sum (s := univ \ d i) (fun u hu => g.capacity i u (mem_sdiff.mp hu).2)
  simp only [sum_sub_distrib,← mul_sum,g.fibers] at h
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset i (touch d univ (d i)))
      (f := fun j => rate d x j * residual x d univ (d i) j)
      (fun j _ _ => mul_nonneg (g.goodR j).1 (sum_nonneg fun k _ => g.nonneg k)))
  rw [show 2*(1-wt d x i) = ∑ j ∈ nb d i, x j by unfold wt;ring]
  exact h

lemma rateBound (g : graphOK d x) (i : E) (j) (hj : j ∈ touch d univ (d i))
    (k) (hk : k ∈ touch d univ (d i ∪ d j) \ touch d univ (d i)) :
    R (rate d x) d univ (d i ∪ d j ∪ d k) ≤ R (rate d x) d univ (d i) + burden (wt d x k) := by
  obtain ⟨hk1,hk2⟩ := mem_sdiff.mp hk
  have hn : Disjoint (d k) (d i) := by
    by_contra h; exact hk2 ((mt _ _).mpr h)
  obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp (show ¬ Disjoint (d k) (d j) from
    fun he => (mem_filter.mp hk1).2 (disjoint_union_right.mpr ⟨hn,he⟩))
  have hv := disjoint_left.mp hn hu
  have hm : j ∈ fiber d i u := (mf _ _ _).mpr ⟨hu',(mt _ _).mp hj⟩
  have hsub : touch d univ (d i ∪ d j ∪ d k) \ touch d univ (d i) ⊆ touch d univ (d k) := by
    intro l hl
    obtain ⟨hl1,hl2⟩ := mem_sdiff.mp hl
    apply (mt _ _).mpr
    have hlk : Disjoint (d l) (d i) := by by_contra h;exact hl2 ((mt _ _).mpr h)
    intro he
    apply (mem_filter.mp hl1).2
    rw [g.other hv hm]
    exact disjoint_union_right.mpr ⟨disjoint_insert_right.mpr
      ⟨fun hf => disjoint_left.mp he hf hu,hlk⟩,he⟩
  unfold R
  rw [← sum_sdiff (touch_sub d univ (show d i ⊆ d i ∪ d j ∪ d k from
      subset_union_left.trans subset_union_left)),add_comm]
  apply add_le_add_right
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => (g.goodR l).1)).trans
  rw [← add_sum_erase _ _ (g.self k),add_comm,burden,
    show 2*(1-wt d x k) = ∑ j ∈ nb d k, x j by unfold wt;ring]
  exact add_le_add (sum_le_sum fun l _ => g.rate_le l)
    (mul_le_mul_of_nonneg_right (g.wt_low k) (atten_ok (g.wt_ok k)).1)

end graphOK
end

section Seeds
variable [Fintype E]


def coin (x : ℝ) (b : Bool) := if b then x else 1-x
def coins (x : E → ℝ) (X : E → Bool) := ∏ i, coin (x i) (X i)

lemma coins_sum (x : E → ℝ) : ∑ X, coins x X = 1 := by
  unfold coins
  rw [← Fintype.prod_sum (fun i b => coin (x i) b)]
  simp [coin]
lemma coins_nonneg (x : E → ℝ) (hx : good x) (X : E → Bool) : 0 ≤ coins x X := by
  apply prod_nonneg
  intro i _
  unfold coin
  split
  · exact (hx i).1
  exact sub_nonneg.mpr (hx i).2

lemma coins_rest (x : E → ℝ) (i : E) (X : E → Bool) :
    coins x X = coin (x i) (X i) *
      coins (fun j : {j // j ≠ i} => x j) (fun j => X j) := by
  unfold coins
  rw [← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  exact prod_subtype _ (fun j => by simp) _

lemma coin_id (x : E → ℝ) (i : E) (h : (E → Bool) → ℝ)
    (hi : ∀ X Y : E → Bool, (∀ j, j ≠ i → X j = Y j) → h X = h Y) :
    (∑ X, coins x X * if X i then h X else 0) = x i * ∑ X, coins x X * h X := by
  let e := (Equiv.piSplitAt i (fun _ => Bool)).symm
  rw [← e.sum_comp,← e.sum_comp (fun X => coins x X * h X)]
  rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type_right,mul_sum]
  apply sum_congr rfl
  intro z _
  have he (b : Bool) : coins x (e (b,z)) =
      coin (x i) b * coins (fun j : {j // j ≠ i} => x j) z := by
    rw [coins_rest x i]
    simp [e,Equiv.piSplitAt_symm_apply]
    left;congr 1;ext j;simp [j.property]
  have hh : h (e (false,z)) = h (e (true,z)) := by
    apply hi
    intro j hj
    simp [e,Equiv.piSplitAt_symm_apply,hj]
  simp only [Fintype.sum_bool,he,hh]
  simp [coin,e,Equiv.piSplitAt_symm_apply]
  ring

abbrev Seed (E : Type) [Fintype E] := Fin (Fintype.card E + 1) → E → Bool
def slot (E : Type) [Fintype E] (k : ℕ) : Fin (Fintype.card E + 1) :=
  ⟨k%(Fintype.card E + 1), Nat.mod_lt _ (by omega)⟩
def setB (ω : Seed E) (k : ℕ) (b : E → Bool) : Seed E :=
  Function.update ω (slot E k) b

def record (l : List E) (X : E → Bool) (ω : Seed E) : Hist E :=
  l.zipIdx.map fun p => (p.1, X p.1 && ω (slot E p.2) p.1)

lemma record_app (l : List E) (i : E) (X : E → Bool) (ω : Seed E) :
    record (l ++ [i]) X ω = record l X ω ++ [(i,X i && ω (slot E l.length) i)] := by
  simp [record,List.zipIdx_append]

lemma record_ne {l : List E} {i : E} (hi : i ∉ l) (X Y : E → Bool)
    (he : ∀ j, j ≠ i → X j = Y j) (ω : Seed E) : record l X ω = record l Y ω := by
  apply List.map_congr_left
  rintro ⟨j,k⟩ hj
  have hn : j ≠ i := by
    rintro rfl
    apply hi
    rw [← List.zipIdx_map_fst 0 l]
    exact List.mem_map_of_mem hj
  simp [he j hn]

lemma record_up {l : List E} (hl : l.length ≤ Fintype.card E) (X : E → Bool)
    (ω : Seed E) (b : E → Bool) : record l X (setB ω l.length b) = record l X ω := by
  apply List.map_congr_left
  rintro ⟨j,k⟩ hj
  have hk := (List.mem_zipIdx hj).2.1
  have h : slot E k ≠ slot E l.length := by
    intro h
    have he := congrArg Fin.val h
    simp [slot,Nat.mod_eq_of_lt (show k < Fintype.card E + 1 by omega),
      Nat.mod_eq_of_lt (show l.length < Fintype.card E + 1 by omega)] at he
    omega
  simp [setB,h]

def flip (x a : E → ℝ) (t : ℝ) (i : E) := a i * exp (-(x i*a i)*t)

/- Unnormalized probabilities of bit tables for the first k ordered slots. Each slot stores independent private bits for every possible arriving edge, so the table does not depend on the future order. -/
def wave (x a : E → ℝ) : ℕ → ℝ → Seed E → ℝ
| 0, _, ω => if ω = (fun _ _ => false) then 1 else 0
| k+1, t, ω => ∫ y in (0:ℝ)..t, ∑ b : E → Bool, ∑ η : Seed E,
    coins (flip x a y) b * wave x a k y η * if ω = setB η k b then 1 else 0

def mix (x a : E → ℝ) (k : ℕ) (t : ℝ) (h : Seed E → ℝ) :=
  ∑ ω, wave x a k t ω * h ω

lemma waveC (x a : E → ℝ) (k : ℕ) (ω : Seed E) : Continuous fun t => wave x a k t ω := by
  induction k generalizing ω with
  | zero => simp [wave] <;> exact continuous_const
  | succ k ih =>
    simp only [wave]
    apply continuous_iff_continuousAt.mpr
    intro t
    apply HasDerivAt.continuousAt (ftc _ t)
    apply continuous_finsetSum
    intro b _
    apply continuous_finsetSum
    intro η _
    refine Continuous.mul (Continuous.mul ?_ (ih η)) continuous_const
    apply continuous_finsetProd
    intro i _
    unfold coin flip
    split <;> fun_prop

lemma waveD (x a : E → ℝ) (k : ℕ) (t : ℝ) (ω : Seed E) :
    HasDerivAt (fun y => wave x a (k+1) y ω)
      (∑ b : E → Bool, ∑ η : Seed E, coins (flip x a t) b * wave x a k t η *
        if ω = setB η k b then 1 else 0) t := by
  simp only [wave]
  apply ftc
  apply continuous_finsetSum
  intro b _
  apply continuous_finsetSum
  intro η _
  refine Continuous.mul (Continuous.mul ?_ (waveC _ _ _ _)) continuous_const
  apply continuous_finsetProd
  intro i _
  unfold coin flip
  split <;> fun_prop

lemma wavePos {x a : E → ℝ} (hx : good x) (ha : good a)
    (k : ℕ) (ht : 0 ≤ t) (ω : Seed E) : 0 ≤ wave x a k t ω := by
  induction k generalizing ω t with
  | zero => simp [wave];split <;> norm_num
  | succ k ih =>
    rw [wave]
    apply integral_nonneg ht
    intro y hy
    have hf : good (flip x a y) := by
      intro i
      exact ⟨mul_nonneg (ha i).1 (exp_pos _).le,mul_le_one₀ (ha i).2 (exp_pos _).le
        (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (mul_nonneg (hx i).1 (ha i).1)) hy.1))⟩
    exact sum_nonneg fun b _ => sum_nonneg fun η _ =>
      mul_nonneg (mul_nonneg (coins_nonneg _ hf _) (ih hy.1 η)) (by split <;> norm_num)

lemma mixD (x a : E → ℝ) (k : ℕ) (h : Seed E → ℝ) (t : ℝ) :
    HasDerivAt (fun y => mix x a (k+1) y h)
      (∑ η : Seed E, wave x a k t η * ∑ b, coins (flip x a t) b * h (setB η k b)) t := by
  have hd (ω : Seed E) := (waveD x a k t ω).mul_const (h ω)
  convert HasDerivAt.fun_sum (u := univ) (fun ω _ => hd ω) using 1 <;> try rfl
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  conv_rhs => rw [sum_comm]
  simp
  apply sum_congr rfl; intros; ring

lemma waveSum (x a : E → ℝ) (k : ℕ) (t : ℝ) :
    (∑ ω, wave x a k t ω) = t^k / k.factorial := by
  induction k generalizing t with
  | zero => simp [wave] <;> exact continuous_const
  | succ k ih =>
    have hd (y : ℝ) : HasDerivAt (fun z => ∑ ω, wave x a (k+1) z ω)
        (y^k / (k.factorial:ℝ)) y := by
      simpa [mix,coins_sum,ih] using mixD x a k (fun _ => 1) y
    refine same (G := fun y => y^(k+1)/((k+1).factorial:ℝ)) (by simp [wave]) hd (fun y => ?_) t
    convert ((hasDerivAt_id' y).pow (k+1)).div_const ((k+1).factorial:ℝ) using 1 <;> try rfl
    simp [Nat.factorial_succ]
    field_simp

def expected (x : E → ℝ) (l : List E) (f : Obs E) (ω : Seed E) :=
  ∑ X, coins x X * f (record l X ω)

lemma expectedLast (x : E → ℝ) {l : List E} (hl : l.length ≤ Fintype.card E) {i : E} (hi : i ∉ l)
    (f : Obs E) (ω : Seed E) (b : E → Bool) :
    expected x (l ++ [i]) f (setB ω l.length b) =
      expected x l (app f i false) ω +
        if b i then x i * (expected x l (app f i true) ω - expected x l (app f i false) ω) else 0 := by
  let h := fun X => app f i true (record l X ω) - app f i false (record l X ω)
  have hh := coin_id x i h (fun X Y he => by unfold h;rw [record_ne hi X Y he])
  unfold expected
  by_cases hb : b i = true
  · rw [if_pos hb,← sum_sub_distrib]
    simp only [← mul_sub]
    change _ = _ + x i * ∑ X, coins x X * h X
    rw [← hh,← sum_add_distrib]
    apply sum_congr rfl
    intro X _
    rw [record_app,record_up hl]
    simp [h,app,setB,hb]
    cases X i <;> simp <;> ring
  rw [if_neg hb,add_zero]
  apply sum_congr rfl
  intro X _
  rw [record_app,record_up hl]
  simp [app,setB,hb]

lemma expectedSlot (x a : E → ℝ) {l : List E} (hl : l.length ≤ Fintype.card E)
    {i : E} (hi : i ∉ l) (f : Obs E) (ω : Seed E) (t : ℝ) :
    ∑ b, coins (flip x a t) b * expected x (l ++ [i]) f (setB ω l.length b) =
      step (fun e => x e*a e) i t * expected x l (app f i true) ω +
      (1-step (fun e => x e*a e) i t) * expected x l (app f i false) ω := by
  simp only [expectedLast x hl hi,mul_add,sum_add_distrib,← sum_mul,coins_sum]
  have he (q : ℝ) : (∑ b, coins (flip x a t) b * if b i then q else 0) = flip x a t i * q := by
    rw [coin_id (flip x a t) i (fun _ => q) (by intros;rfl)]
    simp [← sum_mul,coins_sum]
  rw [he]
  unfold step flip
  ring

def r0 (x a : E → ℝ) := fun i => x i*a i

lemma lastD (x a : E → ℝ) {l : List E} (hl : l.length ≤ Fintype.card E)
    {i : E} (hi : i ∉ l) (f : Obs E) (t : ℝ) :
    HasDerivAt (fun y => mix x a (l.length+1) y (expected x (l ++ [i]) f))
      (step (r0 x a) i t * mix x a l.length t (expected x l (app f i true)) +
       (1-step (r0 x a) i t) * mix x a l.length t (expected x l (app f i false))) t := by
  convert mixD x a l.length (expected x (l ++ [i]) f) t using 1 <;> try rfl
  simp only [expectedSlot x a hl hi,mix,mul_sum,← sum_add_distrib,r0]
  apply sum_congr rfl
  intro ω _;unfold r0;ring

def lists (s : Finset E) : Finset (List E) :=
  (univ.image fun f : Fin s.card → E => List.ofFn f).filter (fun l => l.Nodup ∧ l.toFinset=s)

lemma lists_mem {s : Finset E} {l : List E} :
    l ∈ lists s ↔ l.Nodup ∧ l.toFinset=s := by
  rw [lists,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have hs := List.toFinset_card_of_nodup h.1
  rw [h.2] at hs
  refine mem_image.mpr ?_
  generalize s.card = m at *
  subst m
  exact ⟨l.get,mem_univ _,List.ofFn_get l⟩


lemma lists_sum (s : Finset E) (h : s ≠ ∅) (f : List E → ℝ) :
    (∑ i ∈ s, ∑ l ∈ lists (s.erase i), f (l ++ [i])) = ∑ l ∈ lists s, f l := by
  rw [sum_sigma']
  refine sum_bij (fun p _ => p.2 ++ [p.1]) ?_ ?_ ?_ (by intros;rfl)
  · rintro ⟨i,l⟩ hp
    simp only [mem_sigma,lists_mem] at hp ⊢
    have hi : i ∉ l := by rw [← List.mem_toFinset,hp.2.2]; simp
    simp [List.nodup_append,hp.2.1,hp.2.2,hi,insert_erase hp.1]; grind
  · rintro ⟨i,l⟩ _ ⟨j,k⟩ _ he
    change l ++ [i] = k ++ [j] at he
    obtain ⟨h1,h2⟩ := List.append_inj he (by simpa using congrArg List.length he)
    simp at h2
    subst k; subst j; rfl
  intro l hl
  obtain ⟨hn,hs⟩ := lists_mem.mp hl
  rcases List.eq_nil_or_concat l with rfl|⟨l,i,he⟩
  · simp at hs; exact (h hs.symm).elim
  rw [List.concat_eq_append] at he
  subst he
  have hh := List.nodup_append.mp hn
  have hi : i ∉ l := fun a => hh.2.2 i a i (by simp) rfl
  refine ⟨⟨i,l⟩,?_,rfl⟩
  rw [mem_sigma,lists_mem,← hs]
  simp [hh.1,hi]

lemma lists_len {s : Finset E} {l : List E} (h : l ∈ lists s) : l.length = s.card := by
  obtain ⟨hn,hs⟩ := lists_mem.mp h
  rw [← hs,List.toFinset_card_of_nodup hn]

/- Averaging the private tables over edge orders recovers the continuous proposal process exactly. The simplex volume contributes the reciprocal factorial. -/
lemma realize (x a : E → ℝ) (s : Finset E) (f : Obs E) (t : ℝ) :
    flow (r0 x a) s t f = ∑ l ∈ lists s, mix x a s.card t (expected x l f) := by
  induction s using Finset.strongInductionOn generalizing f t with
  | _ s ih =>
    by_cases hs : s = ∅
    · subst s
      have he : lists (∅ : Finset E) = {[]} := by ext;simp [lists_mem];rintro rfl;simp
      rw [flow,dif_pos rfl,he,sum_singleton,card_empty]
      simp [mix,wave,expected,record,← sum_mul,coins_sum]
    have hD : ∀ y, HasDerivAt (fun z => ∑ l ∈ lists s, mix x a s.card z (expected x l f))
        (∑ i ∈ s, fieldR (r0 x a) s i f y) y := by
      intro y
      have he : (fun z => ∑ l ∈ lists s, mix x a s.card z (expected x l f)) =
          fun z => ∑ i ∈ s, ∑ l ∈ lists (s.erase i), mix x a s.card z (expected x (l++[i]) f) :=
        funext fun _ => (lists_sum s hs _).symm
      rw [he]
      apply HasDerivAt.fun_sum
      intro i hi
      rw [fieldR,ih _ (erase_ssubset hi),ih _ (erase_ssubset hi),mul_sum,mul_sum,← sum_add_distrib]
      apply HasDerivAt.fun_sum
      intro l hl
      have hn : i ∉ l := by rw [← List.mem_toFinset,(lists_mem.mp hl).2]; simp
      have hh : l.length ≤ Fintype.card E := by rw [lists_len hl];exact card_le_univ _
      have hd := lastD x a hh hn f y
      rw [lists_len hl,card_erase_add_one hi] at hd
      exact hd
    refine same ?_ (flowDer _ _ _) hD t
    rw [f0,if_neg hs]
    have hq : s.card = s.card-1+1 := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr hs);omega
    rw [hq]
    simp [mix,wave]

lemma allOrders (f : List E → ℝ) :
    (∑ σ : Fin (Fintype.card E) ≃ E, f (List.ofFn σ)) = ∑ l ∈ lists univ, f l := by
  refine sum_bij (fun σ _ => List.ofFn σ) ?_ ?_ ?_ (by intros;rfl)
  · intro σ _
    exact lists_mem.mpr ⟨List.nodup_ofFn.mpr σ.injective,
      by ext i; simp [List.mem_ofFn,σ.surjective i]⟩
  · intro σ _ τ _ he
    exact Equiv.ext (fun i => congrFun (List.ofFn_injective he) i)
  intro l hl
  obtain ⟨f,hf,rfl⟩ := mem_image.mp (mem_filter.mp hl).1
  have hh := (lists_mem.mp hl).1
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨List.nodup_ofFn.mp hh,by rw [Fintype.card_fin,card_univ]⟩
  exact ⟨Equiv.ofBijective f hbij,mem_univ _,rfl⟩

end Seeds
section Scheme
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
/- The online policy consults only the current edge and its slot in the arrival order. Multiplying by the factorial normalizes the finite private seed law. -/
def policy (x a : G.edgeSet → ℝ) (hx : good x) (ha : good a) : Policy G where
  Seed := Seed G.edgeSet
  seedWeight ω := (Fintype.card G.edgeSet).factorial * wave x a (Fintype.card G.edgeSet) 1 ω
  seedWeight_nonneg ω := mul_nonneg (Nat.cast_nonneg _) (wavePos hx ha _ zero_le_one _)
  seedWeight_sum := by
    rw [← mul_sum,waveSum,one_pow]
    field_simp
  decide ω l i _ := ω (slot G.edgeSet l.length) i

def ends (i : G.edgeSet) := i.val.toFinset

lemma avoid (M : Finset G.edgeSet) (i : G.edgeSet) :
    ¬ Blocked G M i ↔ free (ends G) M (ends G i) := by
  simp [Blocked,free,disjoint_left,ends]

lemma execute (x a : G.edgeSet → ℝ) (hx : good x) (ha : good a)
    (l : List G.edgeSet) (X : G.edgeSet → Bool) (ω : Seed G.edgeSet) :
    let st := l.foldl (runStep G (policy G x a hx ha) X ω) ⟨∅,[]⟩
    st.selected = greedy (ends G) (record l X ω) ∧ st.history.length = l.length := by
  induction l using List.reverseRec with
  | nil => exact ⟨rfl,rfl⟩
  | append_singleton l i ih =>
    dsimp only at ih ⊢
    rw [record_app]
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,runStep,List.length_append,
      List.length_singleton,ih.1,ih.2]
    refine ⟨?_,True.intro⟩
    have he : (policy G x a hx ha).decide ω
        (l.foldl (runStep G (policy G x a hx ha) X ω) ⟨∅,[]⟩).history i (X i) = ω (slot G.edgeSet l.length) i :=
      congrArg (fun n => ω (slot G.edgeSet n) i) ih.2
    rw [he,show greedy (ends G) (record l X ω ++ [(i,X i && ω (slot G.edgeSet l.length) i)]) =
      upd (ends G) (greedy (ends G) (record l X ω)) (i,X i && ω (slot G.edgeSet l.length) i)
      by simp [greedy]]
    simp [avoid,upd,and_assoc]
    split_ifs with h k k <;> first | rfl | simp [ih.1,avoid,and_assoc] at *;tauto

lemma policyFlow (x : Sym2 V → ℝ) (a : G.edgeSet → ℝ) (hx : good (fun i : G.edgeSet => x i))
    (ha : good a) (i : G.edgeSet) :
    ((Fintype.card G.edgeSet).factorial : ℝ)⁻¹ *
        ∑ σ : ArrivalOrder G, selProb G (policy G (fun i => x i) a hx ha) x σ i =
      flow (r0 (fun i : G.edgeSet => x i) a) univ 1 (pick (ends G) i) := by
  rw [realize,card_univ,← allOrders (fun l => mix (fun i : G.edgeSet => x i) a (Fintype.card G.edgeSet) 1 (expected (fun i : G.edgeSet => x i) l (pick (ends G) i))),mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [selProb,mul_sum,mix]
  apply sum_congr rfl
  intro ω _
  let y := fun j : G.edgeSet => x j
  change _ * (((Fintype.card G.edgeSet).factorial:ℝ) * wave y a _ 1 ω * _) = _
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  congr 1
  apply sum_congr rfl
  intro X _
  have he : run G (policy G y a hx ha) σ X ω = greedy (ends G) (record (List.ofFn σ) X ω) := by
    unfold run runPrefix
    rw [List.take_of_length_le (by simp)]
    exact (execute G y a hx ha (List.ofFn σ) X ω).1
  rw [he]
  rfl

lemma data_ok (x : Sym2 V → ℝ) (hx : IsFractionalMatching G x) :
    graphOK (ends G) (fun i => x i) := by
  refine ⟨fun i => Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet i.property),?_,
    fun i => (hx.1 i).1,?_⟩
  · intro i j h
    apply Subtype.ext
    apply Sym2.ext
    intro u
    rw [← Sym2.mem_toFinset,← Sym2.mem_toFinset]
    change u ∈ ends G i ↔ u ∈ ends G j
    rw [h]
  intro u
  apply le_trans _ (hx.2.2 u)
  apply le_of_eq
  unfold deg fracDegree
  refine sum_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (by intros;rfl)
  · intro i hi
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨i.property,Sym2.mem_toFinset.mp ((graphOK.mi u i).mp hi)⟩
  intro i hi
  rw [SimpleGraph.mem_incidenceFinset] at hi
  exact ⟨⟨i,hi.1⟩,(graphOK.mi _ _).mpr (Sym2.mem_toFinset.mpr hi.2),rfl⟩

lemma scheme (x : Sym2 V → ℝ) (hx : IsFractionalMatching G x) :
    ∃ p : Policy G, IsRCRSelectable G p x cStar := by
  let y : G.edgeSet → ℝ := fun i => x i
  let d := ends G
  have g : graphOK d y := data_ok G x hx
  let a := fun i => atten (wt d y i)
  have hy : good y := fun i => hx.1 i
  have ha : good a := fun i => atten_ok (g.wt_ok i)
  refine ⟨policy G y a hy ha,?_⟩
  intro i
  rw [policyFlow G x a hy ha i]
  exact enough g.goodR g.ne univ i (mem_univ _) y (wt d y) g.nonneg g.wt_ok (fun _ => rfl)
    (g.rateBound i) (g.supportBound i)
end Scheme
end ROM

theorem solution :
    (0.474035 : ℝ) ≤ cStar ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (x : Sym2 V → ℝ), IsFractionalMatching G x →
      ∃ p : Policy G, IsRCRSelectable G p x cStar := by
  exact ⟨minimum_after_7.2.2, fun G _ x hx => ROM.scheme G x hx⟩
