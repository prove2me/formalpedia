-- Prove2me | Definitions.hex_cc.hex_88.Def_CollatzR49RunCutsCompilerProbe
-- name    : CollatzR49RunCutsCompilerProbe
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-30T15:46:12.642877+00:00
-- url     : https://prove2.me/theorems/cc88c858-e844-535d-b965-7cd01d68ae14
-- title:
--   Literal cyclic run decomposition and marked native cuts
-- statement:
--   A mixed native cycle gives a literal cyclic rotation into maximal alternating positive runs. The consecutive valley and peak paths use the same orbit, and their count equals the cyclic count of ascents followed by descents.
-- source:
--   https://github.com/xiangyazi24/ask-gpt-git/blob/0355babc1/drops/Q17023-44a5e5e6.md

import Mathlib.Data.List.Basic
import Mathlib.Data.List.Rotate
import Definitions.hex_f2.hex_20.Def_CollatzR49PhaseOneCompilerProbeR2

namespace CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

theorem cyclicRep_iff_isRotated {w v : List Gap} :
    CyclicRep w v ↔ List.IsRotated w v := by
  constructor
  · rintro ⟨l, t, rfl, rfl⟩
    exact List.isRotated_append
  · rintro ⟨k, hk⟩
    refine ⟨w.take (k % w.length), w.drop (k % w.length),
      (List.take_append_drop _ _).symm, ?_⟩
    calc
      v = w.rotate k := hk.symm
      _ = w.drop (k % w.length) ++ w.take (k % w.length) :=
        List.rotate_eq_drop_append_take_mod

theorem cyclicRep_trans {w v u : List Gap}
    (h₁ : CyclicRep w v) (h₂ : CyclicRep v u) : CyclicRep w u :=
  cyclicRep_iff_isRotated.mpr
    (List.IsRotated.trans
      (cyclicRep_iff_isRotated.mp h₁)
      (cyclicRep_iff_isRotated.mp h₂))

theorem cyclicRep_mem {w v : List Gap} {g : Gap}
    (h : CyclicRep w v) : g ∈ v ↔ g ∈ w :=
  (cyclicRep_iff_isRotated.mp h).mem_iff.symm

theorem all_gap_of_not_mem {g h : Gap} (hgh : g ≠ h)
    {w : List Gap} (hn : h ∉ w) :
    ∀ a ∈ w, a = g := by
  intro a ha
  have hor : a = g ∨ a = h := by
    cases g <;> cases h <;> cases a <;> simp_all
  rcases hor with he | he
  · exact he
  · exact (hn (he ▸ ha)).elim

theorem mixed_has_valley_cut {w : List Gap}
    (h₁ : Gap.one ∈ w) (h₂ : Gap.two ∈ w) :
    ∃ v : List Gap, CyclicRep w v ∧
      v.head? = some Gap.one ∧ v.getLast? = some Gap.two := by
  obtain ⟨l, t, hw⟩ := List.append_of_mem h₂
  let q : List Gap := Gap.two :: (t ++ l)
  have hrot : CyclicRep w q :=
    ⟨l, Gap.two :: t, hw, rfl⟩
  have hq₁ : Gap.one ∈ q := (cyclicRep_mem hrot).mpr h₁
  obtain ⟨p, s, hq, hnot⟩ := List.eq_append_cons_of_mem hq₁
  have hp : p ≠ [] := by
    intro hp0
    subst p
    simp [q] at hq
  have hpa : ∀ a ∈ p, a = Gap.two :=
    all_gap_of_not_mem (by decide : Gap.two ≠ Gap.one) hnot
  have hrep : p = List.replicate p.length Gap.two :=
    List.eq_replicate_length.mpr hpa
  have hplen : p.length ≠ 0 :=
    Nat.ne_of_gt (List.length_pos_iff.mpr hp)
  have hlast : p.getLast? = some Gap.two := by
    calc
      p.getLast? = (List.replicate p.length Gap.two).getLast? :=
        congrArg List.getLast? hrep
      _ = some Gap.two := by
        simp [List.getLast?_replicate, hplen]
  let v : List Gap := Gap.one :: (s ++ p)
  have hrot₂ : CyclicRep q v :=
    ⟨p, Gap.one :: s, hq, rfl⟩
  refine ⟨v, cyclicRep_trans hrot hrot₂, rfl, ?_⟩
  change ((Gap.one :: s) ++ p).getLast? = some Gap.two
  obtain ⟨p', hp'⟩ := List.getLast?_eq_some_iff.mp hlast
  exact List.getLast?_eq_some_iff.mpr ⟨(Gap.one :: s) ++ p',
    by rw [hp', List.append_assoc]⟩

theorem peel_positive_run (g h : Gap) (hgh : g ≠ h)
    (w : List Gap) (hw : w.head? = some g) :
    ∃ n : ℕ, ∃ t : List Gap, 0 < n ∧
      w = List.replicate n g ++ t ∧
      (t = [] ∨ t.head? = some h) := by
  by_cases hm : h ∈ w
  · obtain ⟨p, s, he, hn⟩ := List.eq_append_cons_of_mem hm
    have hp : p ≠ [] := by
      intro hz
      subst p
      have h' : some h = some g := by simpa [he] using hw
      exact hgh (Option.some.inj h').symm
    have hpa : ∀ a ∈ p, a = g :=
      all_gap_of_not_mem hgh hn
    have hrep : p = List.replicate p.length g :=
      List.eq_replicate_length.mpr hpa
    refine ⟨p.length, h :: s, List.length_pos_iff.mpr hp, ?_, Or.inr rfl⟩
    calc
      w = p ++ h :: s := he
      _ = List.replicate p.length g ++ h :: s :=
        congrArg (fun u : List Gap => u ++ h :: s) hrep
  · have hne : w ≠ [] := by
      intro hz
      simp [hz] at hw
    have hpa : ∀ a ∈ w, a = g :=
      all_gap_of_not_mem hgh hm
    have hrep : w = List.replicate w.length g :=
      List.eq_replicate_length.mpr hpa
    exact ⟨w.length, [], List.length_pos_iff.mpr hne,
      by simpa using hrep, Or.inl rfl⟩

structure PositiveRunPair where
  a : ℕ
  c : ℕ
  a_pos : 0 < a
  c_pos : 0 < c

def PositiveRunPair.word (p : PositiveRunPair) : List Gap :=
  runBlock p.a p.c

def pairedWord (ps : List PositiveRunPair) : List Gap :=
  ps.flatMap PositiveRunPair.word

theorem pairedWord_cons (p : PositiveRunPair) (ps : List PositiveRunPair) :
    pairedWord (p :: ps) = p.word ++ pairedWord ps := by
  simp only [pairedWord, List.flatMap_cons]

theorem runBlock_head_one (a c : ℕ) (ha : 0 < a) :
    (runBlock a c).head? = some Gap.one := by
  simp [runBlock, List.head?_replicate, Nat.ne_of_gt ha]

theorem pairedWord_cons_head (p : PositiveRunPair) (ps : List PositiveRunPair) :
    (pairedWord (p :: ps)).head? = some Gap.one := by
  rw [pairedWord_cons, List.head?_append]
  change (runBlock p.a p.c).head?.or (pairedWord ps).head? = some Gap.one
  rw [runBlock_head_one _ _ p.a_pos] <;> rfl

theorem paired_decompose_fuel (n : ℕ) (w : List Gap)
    (hlen : w.length ≤ n)
    (hshape : w = [] ∨
      (w.head? = some Gap.one ∧ w.getLast? = some Gap.two)) :
    ∃ ps : List PositiveRunPair, w = pairedWord ps := by
  induction n generalizing w with
  | zero =>
    have hz : w.length = 0 := by omega
    have hw : w = [] := List.length_eq_zero_iff.mp hz
    exact ⟨[], by simp [hw, pairedWord]⟩
  | succ n ih =>
    rcases hshape with hw | ⟨hhead, hlast⟩
    · exact ⟨[], by simp [hw, pairedWord]⟩
    obtain ⟨a, u, ha, he, hu⟩ :=
      peel_positive_run Gap.one Gap.two (by decide) w hhead
    have htwo : u.head? = some Gap.two := by
      rcases hu with hu0 | hu1
      · subst u
        simp [he, List.getLast?_replicate, Nat.ne_of_gt ha] at hlast
      · exact hu1
    obtain ⟨c, v, hc, he', hv⟩ :=
      peel_positive_run Gap.two Gap.one (by decide) u htwo
    have hw : w = runBlock a c ++ v := by
      rw [he, he', runBlock, List.append_assoc]
    have hvshape : v = [] ∨
        (v.head? = some Gap.one ∧ v.getLast? = some Gap.two) := by
      rcases hv with hv0 | hv1
      · exact Or.inl hv0
      · right
        refine ⟨hv1, ?_⟩
        have hvne : v ≠ [] := by
          intro hz
          simp [hz] at hv1
        cases hget : v.getLast? with
        | none =>
          exact (hvne (List.getLast?_eq_none_iff.mp hget)).elim
        | some g =>
          have hg : g = Gap.two := by
            simpa [hw, List.getLast?_append, hget] using hlast
          simpa [hg] using hget
    have hsize : w.length = a + c + v.length := by
      rw [hw]
      simp only [runBlock, List.length_append, List.length_replicate]
    have hsmall : v.length ≤ n := by omega
    obtain ⟨ps, hps⟩ := ih v hsmall hvshape
    let p : PositiveRunPair := ⟨a, c, ha, hc⟩
    refine ⟨p :: ps, ?_⟩
    calc
      w = runBlock a c ++ v := hw
      _ = p.word ++ pairedWord ps :=
        congrArg (fun t : List Gap => runBlock a c ++ t) hps
      _ = pairedWord (p :: ps) := (pairedWord_cons p ps).symm

theorem paired_decompose (w : List Gap)
    (hhead : w.head? = some Gap.one)
    (hlast : w.getLast? = some Gap.two) :
    ∃ ps : List PositiveRunPair, w = pairedWord ps :=
  paired_decompose_fuel w.length w le_rfl (Or.inr ⟨hhead, hlast⟩)

theorem cyclicSucc_eq_rotate_one (w : List Gap) :
    w.drop 1 ++ w.take 1 = w.rotate 1 := by
  cases w with
  | nil => simp
  | cons g t => simp

theorem runPairCount_cyclicRep {w v : List Gap} (h : CyclicRep w v) :
    runPairCount w = runPairCount v := by
  obtain ⟨k, rfl⟩ := cyclicRep_iff_isRotated.mp h
  simp only [runPairCount, cyclicSucc_eq_rotate_one, List.zip]
  have he : (w.rotate k).rotate 1 = (w.rotate 1).rotate k := by
    rw [List.rotate_rotate, List.rotate_rotate, Nat.add_comm k 1]
  rw [he, ← List.zipWith_rotate_distrib Prod.mk w (w.rotate 1) k
    (by rw [List.length_rotate])]
  exact ((List.rotate_perm (List.zipWith Prod.mk w (w.rotate 1)) k).countP_eq _).symm

def risePair (p : Gap × Gap) : Bool :=
  decide (p.1 = Gap.one ∧ p.2 = Gap.two)

def riseCount (g : Gap) : List Gap → ℕ
  | [] => 0
  | h :: t => riseCount h t + if risePair (g, h) then 1 else 0

theorem riseCount_zip (g z : Gap) (w : List Gap) :
    ((g :: w).zip (w ++ [z])).countP risePair =
      riseCount g (w ++ [z]) := by
  induction w generalizing g with
  | nil => simp [riseCount, List.countP_cons]
  | cons h w ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.countP_cons, riseCount]
    rw [ih]

theorem runPairCount_cons_eq (g : Gap) (w : List Gap) :
    runPairCount (g :: w) = riseCount g (w ++ [g]) := by
  change ((g :: w).zip (w ++ [g])).countP risePair = _
  exact riseCount_zip g g w

theorem riseCount_append_one (g : Gap) (w : List Gap) :
    riseCount g (w ++ [Gap.one]) = riseCount g w := by
  induction w generalizing g with
  | nil => cases g <;> simp [riseCount, risePair]
  | cons h w ih => simp [riseCount, ih]

theorem riseCount_same_prefix (g : Gap) (n : ℕ) (w : List Gap) :
    riseCount g (List.replicate n g ++ w) = riseCount g w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, riseCount, ih]
    cases g <;> simp [risePair]

theorem riseCount_block (a c : ℕ) (ha : 0 < a) (hc : 0 < c)
    (w : List Gap) :
    riseCount Gap.two (runBlock a c ++ w) =
      riseCount Gap.two w + 1 := by
  cases a with
  | zero => omega
  | succ a =>
    cases c with
    | zero => omega
    | succ c =>
      have he :
          riseCount Gap.two (runBlock (a+1) (c+1) ++ w) =
            riseCount Gap.one (List.replicate (c+1) Gap.two ++ w) := by
        unfold runBlock
        rw [List.append_assoc, List.replicate_succ, List.cons_append]
        simp only [riseCount, riseCount_same_prefix]
        simp [risePair]
      have he' :
          riseCount Gap.one (List.replicate (c+1) Gap.two ++ w) =
            riseCount Gap.two w + 1 := by
        rw [List.replicate_succ, List.cons_append]
        simp only [riseCount, riseCount_same_prefix]
        simp [risePair]
      exact he.trans he'

theorem riseCount_pairedWord (ps : List PositiveRunPair) :
    riseCount Gap.two (pairedWord ps) = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [pairedWord_cons]
    change riseCount Gap.two (runBlock p.a p.c ++ pairedWord ps) = _
    rw [riseCount_block _ _ p.a_pos p.c_pos, ih] <;> rfl

theorem runPairCount_pairedWord (ps : List PositiveRunPair) :
    runPairCount (pairedWord ps) = ps.length := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨t, ht⟩ :=
      List.head?_eq_some_iff.mp (pairedWord_cons_head p ps)
    calc
      runPairCount (pairedWord (p :: ps)) =
          riseCount Gap.two (pairedWord (p :: ps)) := by
        rw [ht, runPairCount_cons_eq, riseCount_append_one]
        simp [riseCount, risePair]
      _ = (p :: ps).length := riseCount_pairedWord _

def runsOfPairs (ps : List PositiveRunPair) : Runs ps.length where
  a i := (ps[i.val]'(i.isLt)).a
  c i := (ps[i.val]'(i.isLt)).c
  a_pos i := (ps[i.val]'(i.isLt)).a_pos
  c_pos i := (ps[i.val]'(i.isLt)).c_pos

theorem runsOfPairs_word (ps : List PositiveRunPair) :
    (runsOfPairs ps).word = pairedWord ps := by
  have he :
      (List.finRange ps.length).map
        (fun i : Fin ps.length => ps[i.val]'(i.isLt)) = ps := by
    simpa only [List.finRange, List.map_ofFn, Function.comp_def] using
      (List.ofFn_getElem (xs := ps))
  calc
    (runsOfPairs ps).word =
        ((List.finRange ps.length).map
          (fun i : Fin ps.length => ps[i.val]'(i.isLt))).flatMap
            PositiveRunPair.word := by
      rw [List.flatMap_map] <;> rfl
    _ = pairedWord ps := by rw [he] <;> rfl

theorem cycle_exists_runs {w : List Gap} (h : NativeCycle w) :
    ∃ (r : ℕ) (b : Runs r), 0 < r ∧ CyclicRep w b.word ∧
      runPairCount w = r := by
  obtain ⟨h₁, h₂⟩ := cycle_has_both h
  obtain ⟨v, hrot, hhead, hlast⟩ := mixed_has_valley_cut h₁ h₂
  obtain ⟨ps, he⟩ := paired_decompose v hhead hlast
  have hne : ps ≠ [] := by
    intro hz
    have hv : v = [] := by simpa [hz, pairedWord] using he
    simp [hv] at hhead
  let b := runsOfPairs ps
  have hb : b.word = v := (runsOfPairs_word ps).trans he.symm
  refine ⟨ps.length, b, List.length_pos_iff.mpr hne, ?_, ?_⟩
  · rw [hb]
    exact hrot
  · calc
      runPairCount w = runPairCount v := runPairCount_cyclicRep hrot
      _ = ps.length := by rw [he, runPairCount_pairedWord]

theorem native_block_vertices (r : ℕ) (f : Fin r → List Gap)
    {x y : ℤ}
    (h : NativePath ((List.finRange r).flatMap f) x y) :
    ∃ V : ℕ → ℤ, V 0 = x ∧ V r = y ∧
      ∀ i : Fin r, NativePath (f i) (V i.val) (V (i.val+1)) := by
  induction r generalizing x with
  | zero =>
    have hnil : NativePath [] x y := by simpa using h
    have hxy : x = y := by cases hnil; rfl
    refine ⟨fun _ => x, rfl, hxy, ?_⟩
    intro i
    exact Fin.elim0 i
  | succ r ih =>
    have he : (List.finRange (r+1)).flatMap f =
        f 0 ++ (List.finRange r).flatMap (fun i => f i.succ) := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    rw [he] at h
    obtain ⟨z, hfirst, htail⟩ := NativePath.split h
    obtain ⟨V, hV0, hVr, hV⟩ :=
      ih (fun i => f i.succ) htail
    let W : ℕ → ℤ := fun k =>
      match k with
      | 0 => x
      | j+1 => V j
    refine ⟨W, rfl, hVr, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change NativePath (f 0) x (V 0)
      rw [hV0]
      exact hfirst
    · change NativePath (f j.succ) (V j.val) (V (j.val+1))
      exact hV j

theorem cycle_cuts_at {r : ℕ} (hr : 0 < r) (b : Runs r)
    {x : ℤ} (h : NativePath b.word x x) :
    ∃ z : CycleCuts b, z.valley ⟨0, hr⟩ = x := by
  change NativePath ((List.finRange r).flatMap
    (fun i => runBlock (b.a i) (b.c i))) x x at h
  obtain ⟨V, h0, hR, hpath⟩ :=
    native_block_vertices r (fun i => runBlock (b.a i) (b.c i)) h
  have hnext (i : Fin r) : V (next i).val = V (i.val+1) := by
    change V ((i.val+1) % r) = V (i.val+1)
    by_cases hi : i.val+1 < r
    · rw [Nat.mod_eq_of_lt hi]
    · have he : i.val+1 = r := by
        have hb := i.isLt
        omega
      rw [he, Nat.mod_self, h0, hR]
  have hp (i : Fin r) :
      ∃ p : ℤ,
        NativePath (List.replicate (b.a i) Gap.one) (V i.val) p ∧
        NativePath (List.replicate (b.c i) Gap.two) p (V (next i).val) := by
    have hh := hpath i
    change NativePath (List.replicate (b.a i) Gap.one ++
      List.replicate (b.c i) Gap.two) (V i.val) (V (i.val+1)) at hh
    obtain ⟨p, hu, hd⟩ := NativePath.split hh
    refine ⟨p, hu, ?_⟩
    rw [hnext i]
    exact hd
  let z : CycleCuts b :=
    { valley := fun i => V i.val
      peak := fun i => Classical.choose (hp i)
      up := fun i => (Classical.choose_spec (hp i)).1
      down := fun i => (Classical.choose_spec (hp i)).2 }
  exact ⟨z, h0⟩

theorem cycle_cuts {r : ℕ} (hr : 0 < r) (b : Runs r)
    (h : NativeCycle b.word) : Nonempty (CycleCuts b) := by
  obtain ⟨_, x, hx⟩ := h
  obtain ⟨z, _⟩ := cycle_cuts_at hr b hx
  exact ⟨z⟩

theorem cycle_runs_cuts_on_path {w : List Gap} {x : ℤ}
    (hw : w ≠ []) (hx : NativePath w x x) :
    ∃ (r : ℕ) (b : Runs r) (hr : 0 < r)
      (l t : List Gap) (y : ℤ) (z : CycleCuts b),
      w = l ++ t ∧ b.word = t ++ l ∧
      runPairCount w = r ∧
      NativePath l x y ∧ NativePath t y x ∧
      z.valley ⟨0, hr⟩ = y := by
  obtain ⟨r, b, hr, hrot, hc⟩ := cycle_exists_runs ⟨hw, x, hx⟩
  obtain ⟨l, t, he, hb⟩ := hrot
  have hsplit : NativePath (l ++ t) x x := by
    rw [← he]
    exact hx
  obtain ⟨y, hl, ht⟩ := NativePath.split hsplit
  have hclosed : NativePath b.word y y := by
    rw [hb]
    exact ht.append hl
  obtain ⟨z, hz⟩ := cycle_cuts_at hr b hclosed
  exact ⟨r, b, hr, l, t, y, z, he, hb, hc, hl, ht, hz⟩

end CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.cycle_exists_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.cycle_exists_runs

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.cycle_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.cycle_cuts

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.cycle_runs_cuts_on_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.cycle_runs_cuts_on_path


