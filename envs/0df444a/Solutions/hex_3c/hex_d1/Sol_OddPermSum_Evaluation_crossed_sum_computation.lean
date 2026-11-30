-- Prove2me | solution 1 for OddPermSum.Evaluation.crossed_sum_computation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:23:23.78847+00:00
-- url     : https://prove2.me/submissions/1b815427-6311-4265-85db-099393536e8d

import Definitions.hex_b9.hex_df.Def_OPS716_Cross

section
set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

section
variable {F : Type*}

def seqs : List (AlgebraicProgram F) → AlgebraicProgram F
  | [] => .skip
  | [p] => p
  | p :: ps => .sequence p (seqs ps)

def Lt (v : ℕ) : IndexExpr := .literal v
def rI (κ : ℕ) : IndexExpr := IE.ri (.literal κ) (.literal 0)
def sI (κ : ℕ) (e : IndexExpr) : AlgebraicProgram F := .setIndex (IE.ia (.literal κ) (.literal 0)) e

@[simp] theorem eval_Lt (n : ℕ) (r : ℕ → ℕ) (v : ℕ) : (Lt v).eval n r = v := rfl
@[simp] theorem eval_rI (n : ℕ) (r : ℕ → ℕ) (κ : ℕ) : (rI κ).eval n r = r (iaddr κ 0) := by
  simp [rI, IndexExpr.eval]
end

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem Runs.seqs_cons (p : AlgebraicProgram F) (ps : List (AlgebraicProgram F)) (hps : ps ≠ [])
    {s t u : MachineState F} (h1 : Runs n inp p s t) (h2 : Runs n inp (seqs ps) t u) :
    Runs n inp (seqs (p :: ps)) s u := by
  cases ps with
  | nil => exact absurd rfl hps
  | cons q qs => exact Runs.seq h1 h2

theorem runs_sI (κ : ℕ) (e : IndexExpr) (s : MachineState F) :
    Runs n inp (sI κ e) s (setArr s κ 0 (e.eval n s.indices)) := by
  have := runs_setI (n := n) (inp := inp) (.literal κ) (.literal 0) e s
  simp only [IndexExpr.eval] at this; exact this

theorem stab_rI {K : ℕ → Prop} {r0 : ℕ → ℕ} (κ : ℕ) (h : ¬ K κ) : Stab K n r0 (rI κ) :=
  Stab.ri h (Stab.lit 0)

def compl (krows kcr kcnt kfnd : ℕ) (rE NE : IndexExpr) (w : ℕ) : AlgebraicProgram F :=
  seqs [sI kcnt (Lt 0),
    forLoop w NE (seqs [sI kfnd (Lt 0),
      forLoop (w+1) rE (.branch (.equal (IE.ri (.literal krows) (ci (w+1))) (ci w)) (sI kfnd (Lt 1)) .skip),
      .branch (.equal (rI kfnd) (Lt 0))
        (seqs [.setIndex (IE.ia (.literal kcr) (rI kcnt)) (ci w), sI kcnt (.add (rI kcnt) (Lt 1))])
        .skip])]

theorem eval_ci (w : ℕ) (r : ℕ → ℕ) : (ci w).eval n r = r (iaddr w 0) := by
  simp [ci, IndexExpr.eval]

def Unm (rows : ℕ → ℕ) (R i : ℕ) : Prop := ∀ a < R, rows a ≠ i

open Classical in
theorem compl_spec (krows kcr kcnt kfnd : ℕ) (rE NE : IndexExpr) (w : ℕ) (s : MachineState F)
    (hkeys : [krows, kcr, kcnt, kfnd, w, w+1].Nodup) (hctr : KCTR ∉ [kcr, kcnt, kfnd, w, w+1])
    (hR : Stab (fun κ => κ = kcr ∨ κ = kcnt ∨ κ = kfnd ∨ κ = w ∨ κ = w+1) n s.indices rE)
    (hN : Stab (fun κ => κ = kcr ∨ κ = kcnt ∨ κ = kfnd ∨ κ = w ∨ κ = w+1) n s.indices NE) :
    ∃ t, Runs n inp (compl krows kcr kcnt kfnd rE NE w) s t ∧
      arr t kcnt 0 = ((range (NE.eval n s.indices)).filter
        (Unm (arr s krows) (rE.eval n s.indices))).card ∧
      (∀ b < arr t kcnt 0, arr t kcr b < NE.eval n s.indices ∧
        Unm (arr s krows) (rE.eval n s.indices) (arr t kcr b)) ∧
      (∀ b b', b < b' → b' < arr t kcnt 0 → arr t kcr b < arr t kcr b') ∧
      (∀ i < NE.eval n s.indices, Unm (arr s krows) (rE.eval n s.indices) i →
        ∃ b < arr t kcnt 0, arr t kcr b = i) ∧
      t.registers = s.registers ∧
      AgreeI (fun κ => κ = kcr ∨ κ = kcnt ∨ κ = kfnd ∨ κ = w ∨ κ = w+1) t.indices s.indices ∧
      t.outputs = s.outputs ∧ t.cost = s.cost := by
  classical
  set K : ℕ → Prop := fun κ => κ = kcr ∨ κ = kcnt ∨ κ = kfnd ∨ κ = w ∨ κ = w+1 with hK
  set R := rE.eval n s.indices
  set N := NE.eval n s.indices
  set rows := arr s krows
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hkeys
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15, -⟩ := hkeys
  have hkr : ¬ K krows := by simp only [hK]; omega

  have r1 := runs_sI (n := n) (inp := inp) kcnt (Lt 0) s
  set s1 := setArr s kcnt 0 0
  have hs1 : AgreeI K s1.indices s.indices := agreeI_setArr _ _ _ _ K (by simp [hK])
  let Inv : ℕ → MachineState F → Prop := fun i u =>
    u.registers = s.registers ∧ u.outputs = s.outputs ∧ u.cost = s.cost ∧
    AgreeI K u.indices s.indices ∧
    arr u kcnt 0 = ((range i).filter (Unm rows R)).card ∧
    (∀ b < arr u kcnt 0, arr u kcr b < i ∧ Unm rows R (arr u kcr b)) ∧
    (∀ b b', b < b' → b' < arr u kcnt 0 → arr u kcr b < arr u kcr b') ∧
    (∀ i' < i, Unm rows R i' → ∃ b < arr u kcnt 0, arr u kcr b = i')
  have hstable : ∀ k u x v, Inv k u → Inv k (setArr u w x v) := by
    intro k u x v ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩
    have e1 : ∀ i, arr (setArr u w x v) kcnt i = arr u kcnt i := by
      intro i; simp [arr_setArr]; intro h; omega
    have e2 : ∀ i, arr (setArr u w x v) kcr i = arr u kcr i := by
      intro i; simp [arr_setArr]; intro h; omega
    refine ⟨q1, q2, by simpa using q3, (agreeI_setArr _ _ _ _ K (by simp [hK])).trans q4 (fun _ h => h),
      ?_, ?_, ?_, ?_⟩ <;> simp only [e1, e2] <;> assumption
  have h0 : Inv 0 s1 := by
    refine ⟨rfl, rfl, rfl, hs1, by simp [s1], ?_, ?_, ?_⟩
    · intro b hb; simp [s1] at hb
    · intro b b' _ hb'; simp [s1] at hb'
    · intro i' hi'; omega
  have hNs1 : NE.eval n s1.indices = N := hN _ hs1
  obtain ⟨t, ht, hInv⟩ := for1_gen (n := n) (inp := inp) w NE
    (seqs [sI kfnd (Lt 0), forLoop (w+1) rE (.branch (.equal (IE.ri (.literal krows) (ci (w+1))) (ci w)) (sI kfnd (Lt 1)) .skip),
      .branch (.equal (rI kfnd) (Lt 0))
        (seqs [.setIndex (IE.ia (.literal kcr) (rI kcnt)) (ci w), sI kcnt (.add (rI kcnt) (Lt 1))])
        .skip]) s1 Inv hstable h0 (by
    intro i hi u hu hu0 hu1
    rw [hNs1] at hi hu1
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hu

    have ra := runs_sI (n := n) (inp := inp) kfnd (Lt 0) u
    set u1 := setArr u kfnd 0 0
    have hu1A : AgreeI K u1.indices s.indices :=
      (agreeI_setArr _ _ _ _ K (by simp [hK])).trans q4 (fun _ h => h)
    have hRu1 : rE.eval n u1.indices = R := hR _ hu1A

    let J : ℕ → MachineState F → Prop := fun a v =>
      v.registers = s.registers ∧ v.outputs = s.outputs ∧ v.cost = s.cost ∧
      AgreeI (fun κ => κ = kfnd ∨ κ = w+1) v.indices u.indices ∧
      arr v kfnd 0 = (if ∃ a' < a, rows a' = i then 1 else 0)
    have hJs : ∀ k v x y, J k v → J k (setArr v (w+1) x y) := by
      intro k v x y ⟨p1, p2, p3, p4, p5⟩
      refine ⟨p1, p2, by simpa using p3, (agreeI_setArr _ _ _ _ _ (Or.inr rfl)).trans p4 (fun _ h => h), ?_⟩
      simp [arr_setArr, show kfnd ≠ w + 1 by omega]; exact p5
    have hJ0 : J 0 u1 := ⟨q1, q2, by rw [show u1.cost = u.cost from rfl]; exact q3, agreeI_setArr _ _ _ _ _ (Or.inl rfl), by simp [u1]⟩
    obtain ⟨v, hv, hJ⟩ := for1_gen (n := n) (inp := inp) (w+1) rE (.branch (.equal (IE.ri (.literal krows) (ci (w+1))) (ci w)) (sI kfnd (Lt 1)) .skip) u1 J hJs hJ0 (by
      intro a ha x hx hx0 hx1
      rw [hRu1] at ha
      obtain ⟨p1, p2, p3, p4, p5⟩ := hx
      have hxr : arr x krows a = rows a := by
        rw [show arr x krows a = arr u krows a from p4.arr krows (by omega) a]
        exact q4.arr krows hkr a
      have hxw : arr x w 0 = i := by
        rw [p4.arr w (by omega) 0]; exact hu0
      by_cases hra : rows a = i
      · have rr : Runs n inp (sI kfnd (Lt 1)) x (setArr x kfnd 0 1) := by
          have := runs_sI (n := n) (inp := inp) kfnd (Lt 1) x; simpa using this
        refine ⟨setArr x kfnd 0 1, Runs.branch_pos ?_ rr, ⟨p1, p2, by simpa using p3, ?_, ?_⟩,
          by simp [arr_setArr, show w + 1 ≠ kfnd by omega]; exact hx0,
          by simp [arr_setArr, show w + 1 ≠ kfnd by omega]; exact hx1⟩
        · simp only [IndexExpr.eval, IE.eval_ri, eval_ci]
          unfold arr at hxr hx0 hxw; rw [hx0, hxr, hxw]; simp [hra]
        · exact (agreeI_setArr _ _ _ _ _ (Or.inl rfl)).trans p4 (fun _ h => h)
        · simp [arr_setArr]
          exact ⟨a, le_refl _, hra⟩
      · refine ⟨x, Runs.branch_neg ?_ (Runs.skip _), ⟨p1, p2, p3, p4, ?_⟩, hx0, hx1⟩
        · simp only [IndexExpr.eval, IE.eval_ri, eval_ci]
          unfold arr at hxr hx0 hxw; rw [hx0, hxr, hxw]; simp [hra]
        · rw [p5]
          congr 1
          apply propext
          constructor
          · rintro ⟨a', ha', h'⟩; exact ⟨a', by omega, h'⟩
          · rintro ⟨a', ha', h'⟩
            refine ⟨a', ?_, h'⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp ha' with h | h
            · exact h
            · subst h; exact absurd h' hra)
    rw [hRu1] at hJ
    obtain ⟨p1, p2, p3, p4, p5⟩ := hJ
    have hvcnt : arr v kcnt 0 = arr u kcnt 0 := p4.arr kcnt (by omega) 0
    have hvcr : ∀ b, arr v kcr b = arr u kcr b := fun b => p4.arr kcr (by omega) b
    have hvw0 : arr v w 0 = i := by rw [p4.arr w (by omega) 0]; exact hu0
    have hvw1 : arr v w 1 = N := by rw [p4.arr w (by omega) 1]; exact hu1
    have hvA : AgreeI K v.indices s.indices := p4.trans q4 (fun κ h => by
      rcases h with h | h <;> simp [hK, h])
    by_cases hunm : Unm rows R i
    ·
      have hnf : ¬ ∃ a' < R, rows a' = i := fun ⟨a', ha', h'⟩ => hunm a' ha' h'
      rw [if_neg hnf] at p5
      set c := arr v kcnt 0
      have rb1 := runs_setI (n := n) (inp := inp) (.literal kcr) (rI kcnt) (ci w) v
      simp only [IndexExpr.eval, eval_rI, eval_ci] at rb1
      have e1 : v.indices (iaddr kcnt 0) = c := rfl
      have e2 : v.indices (iaddr w 0) = i := hvw0
      rw [e1, e2] at rb1
      set v1 := setArr v kcr c i
      have rb2 := runs_sI (n := n) (inp := inp) kcnt (.add (rI kcnt) (Lt 1)) v1
      have e3 : (IndexExpr.add (rI kcnt) (Lt 1)).eval n v1.indices = c + 1 := by
        simp only [IndexExpr.eval, eval_rI, eval_Lt, v1, setArr_indices_eval]
        rw [Function.update_of_ne (by rw [Ne, iaddr_inj]; omega)]; rfl
      rw [e3] at rb2
      set v2 := setArr v1 kcnt 0 (c + 1)
      have hv2c : arr v2 kcnt 0 = c + 1 := by simp [v2]
      have hv2cr : ∀ b, arr v2 kcr b = if b = c then i else arr u kcr b := by
        intro b
        simp only [v2, v1, arr_setArr, show ¬ (kcr = kcnt) by omega, false_and, if_false, true_and]
        by_cases hb : b = c
        · simp [hb]
        · simp only [hb, if_false]; exact hvcr b
      refine ⟨v2, Runs.seq ra (Runs.seq hv (Runs.branch_pos ?_ (Runs.seq rb1 rb2))),
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp only [IndexExpr.eval, eval_rI, eval_Lt]; unfold arr at p5; rw [p5]; simp
      · show v.registers = s.registers; exact p1
      · show v.outputs = s.outputs; exact p2
      · show v.cost = s.cost; exact p3
      · exact (agreeI_setArr _ _ _ _ K (by simp [hK])).trans
          ((agreeI_setArr _ _ _ _ K (by simp [hK])).trans hvA (fun _ h => h)) (fun _ h => h)
      · rw [hv2c, Finset.range_add_one, Finset.filter_insert, if_pos hunm, Finset.card_insert_of_notMem]
        · rw [hvcnt, q5]
        · simp
      · intro b hb
        rw [hv2c] at hb
        rw [hv2cr b]
        by_cases hbc : b = c
        · simp [hbc]; exact hunm
        · simp only [hbc, if_false]
          have := q6 b (by rw [← hvcnt]; omega)
          exact ⟨by omega, this.2⟩
      · intro b b' hbb hb'
        rw [hv2c] at hb'
        rw [hv2cr b, hv2cr b']
        have hbc : b ≠ c := by omega
        simp only [hbc, if_false]
        by_cases hb'c : b' = c
        · simp only [hb'c, if_true]; exact (q6 b (by rw [← hvcnt]; omega)).1
        · simp only [hb'c, if_false]; exact q7 b b' hbb (by rw [← hvcnt]; omega)
      · intro i' hi' hu'
        rw [hv2c]
        by_cases hii : i' = i
        · exact ⟨c, by omega, by rw [hv2cr c]; simp [hii]⟩
        · obtain ⟨b, hb, hbe⟩ := q8 i' (by omega) hu'
          refine ⟨b, by rw [← hvcnt] at hb; omega, ?_⟩
          rw [hv2cr b]; have : b ≠ c := by rw [← hvcnt] at hb; omega
          simp [this, hbe]
      · simp only [v2, v1, arr_setArr, show ¬ (w = kcnt) by omega, show ¬ (w = kcr) by omega,
          false_and, if_false]; exact hvw0
      · simp only [v2, v1, arr_setArr, show ¬ (w = kcnt) by omega, show ¬ (w = kcr) by omega,
          false_and, if_false]; exact hvw1.trans hNs1.symm
    · have hf : ∃ a' < R, rows a' = i := by
        by_contra hc; exact hunm (fun a ha h => hc ⟨a, ha, h⟩)
      rw [if_pos hf] at p5
      refine ⟨v, Runs.seq ra (Runs.seq hv (Runs.branch_neg ?_ (Runs.skip _))),
        ⟨p1, p2, p3, hvA, ?_, ?_, ?_, ?_⟩, hvw0, hvw1.trans hNs1.symm⟩
      · simp only [IndexExpr.eval, eval_rI, eval_Lt]; unfold arr at p5; rw [p5]; simp
      · rw [hvcnt, q5, Finset.range_add_one, Finset.filter_insert, if_neg hunm]
      · intro b hb; rw [hvcr]; rw [hvcnt] at hb; exact ⟨by have := (q6 b hb).1; omega, (q6 b hb).2⟩
      · intro b b' hbb hb'; rw [hvcr, hvcr]; rw [hvcnt] at hb'; exact q7 b b' hbb hb'
      · intro i' hi' hu'
        have hne : i' ≠ i := fun h => hunm (h ▸ hu')
        obtain ⟨b, hb, hbe⟩ := q8 i' (by omega) hu'
        exact ⟨b, by rw [hvcnt]; exact hb, by rw [hvcr]; exact hbe⟩)
  rw [hNs1] at hInv
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hInv
  exact ⟨t, Runs.seqs_cons _ _ (by simp) r1 ht, q5, q6, q7, q8, q1, q4, q2, q3⟩

end
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

def KH : ℕ := 20
def KP2 : ℕ := 21
def KR : ℕ := 22
def KROWS : ℕ := 23
def KCOLS : ℕ := 24
def KK : ℕ := 25
def KCR : ℕ := 26
def KCC : ℕ := 27
def KCNT : ℕ := 28
def KFND : ℕ := 29
def KPK : ℕ := 30
def KNK : ℕ := 31
def KPA : ℕ := 32
def KCNT2 : ℕ := 33

def KA : ℕ := 20
def KM : ℕ := 22
def KPHI : ℕ := 23
def KG : ℕ := 24
def KACC : ℕ := 25
def KGACC : ℕ := 26
def KINV : ℕ := 27
def KDET : ℕ := 28
def KTMP : ℕ := 29
def KZ0 : ℕ := 30

def WE : ℕ := 62
def WB : ℕ := 82

section
variable {F : Type*} [Field F]

def bbody : AlgebraicProgram F := seqs [
  .constant (IE.fa (Lt KM) (IE.ri (Lt KCR) (ci WB)) (.add .dimension (ci WB))) 1,
  .constant (IE.fa (Lt KM) (.add .dimension (ci WB)) (IE.ri (Lt KCC) (ci WB))) 1,
  .branch (.mod (.div (ci WE) (rI KPA)) (Lt 2))
    (.constant (IE.fa (Lt KM) (.add .dimension (ci WB)) (.add .dimension (ci WB))) 1)
    (.constant (IE.fa (Lt KM) (.add .dimension (ci WB)) (.add .dimension (ci WB))) 0),
  sI KPA (.mul (rI KPA) (Lt 2))]

def buildBorder : AlgebraicProgram F := seqs [
  mfill 74 (Lt KM) (rI KNK) (rI KNK) 0,
  mcopy 78 (Lt KM) (Lt KA) .dimension .dimension (Lt 0) (Lt 0) (Lt 0) (Lt 0),
  sI KPA (Lt 1),
  forLoop WB (rI KK) bbody]
end

def borderN {F : Type*} [Zero F] [One F] (n : ℕ) (A : ℕ → ℕ → F) (cr cc : ℕ → ℕ) (bit : ℕ → F)
    (a p q : ℕ) : F :=
  if p < n then (if q < n then A p q else if q - n < a ∧ p = cr (q - n) then 1 else 0)
  else (if q < n then (if p - n < a ∧ q = cc (p - n) then 1 else 0)
    else if p - n < a ∧ p = q then bit (p - n) else 0)

def bitF {F : Type*} [Zero F] [One F] (e b : ℕ) : F := if e.testBit b then 1 else 0

theorem testBit_iff_mod (e b : ℕ) : e.testBit b = true ↔ e / 2 ^ b % 2 ≠ 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_true_eq]; omega

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

def bstep (u : MachineState F) (n : ℕ) : MachineState F :=
  let a := arr u WB 0
  setArr (setMat (setMat (setMat u KM (arr u KCR a) (n + a) 1) KM (n + a) (arr u KCC a) 1)
    KM (n + a) (n + a) (bitF (arr u WE 0) a)) KPA 0 (arr u KPA 0 * 2)

theorem bbody_runs (u : MachineState F) (hpa : arr u KPA 0 = 2 ^ arr u WB 0) :
    Runs n inp bbody u (bstep u n) := by
  have r1 := runs_const (n := n) (inp := inp) (Lt KM) (IE.ri (Lt KCR) (ci WB)) (.add .dimension (ci WB)) 1 u
  simp only [eval_Lt, IE.eval_ri, IndexExpr.eval, eval_ci] at r1
  set u1 := setMat u KM (u.indices (iaddr KCR (u.indices (iaddr WB 0)))) (n + u.indices (iaddr WB 0)) 1
  have r2 := runs_const (n := n) (inp := inp) (Lt KM) (.add .dimension (ci WB)) (IE.ri (Lt KCC) (ci WB)) 1 u1
  simp only [eval_Lt, IE.eval_ri, IndexExpr.eval, eval_ci] at r2
  set u2 := setMat u1 KM (n + u1.indices (iaddr WB 0)) (u1.indices (iaddr KCC (u1.indices (iaddr WB 0)))) 1
  have hb : ∀ v : F, Runs n inp (.constant (IE.fa (Lt KM) (.add .dimension (ci WB)) (.add .dimension (ci WB))) v) u2
      (setMat u2 KM (n + u.indices (iaddr WB 0)) (n + u.indices (iaddr WB 0)) v) := by
    intro v
    have := runs_const (n := n) (inp := inp) (Lt KM) (.add .dimension (ci WB)) (.add .dimension (ci WB)) v u2
    simp only [eval_Lt, IndexExpr.eval, eval_ci] at this; exact this
  set u3 := setMat u2 KM (n + u.indices (iaddr WB 0)) (n + u.indices (iaddr WB 0)) (bitF (arr u WE 0) (arr u WB 0) : F)
  have r3 : Runs n inp (.branch (.mod (.div (ci WE) (rI KPA)) (Lt 2))
      (.constant (IE.fa (Lt KM) (.add .dimension (ci WB)) (.add .dimension (ci WB))) 1)
      (.constant (IE.fa (Lt KM) (.add .dimension (ci WB)) (.add .dimension (ci WB))) 0)) u2 u3 := by
    have hc : (IndexExpr.mod (.div (ci WE) (rI KPA)) (Lt 2)).eval n u2.indices =
        arr u WE 0 / 2 ^ arr u WB 0 % 2 := by
      simp only [IndexExpr.eval, eval_ci, eval_rI, eval_Lt]
      rw [← hpa]; rfl
    by_cases hbit : (arr u WE 0).testBit (arr u WB 0) = true
    · have : (bitF (arr u WE 0) (arr u WB 0) : F) = 1 := by simp [bitF, hbit]
      rw [show u3 = setMat u2 KM (n + u.indices (iaddr WB 0)) (n + u.indices (iaddr WB 0)) 1 by
        simp only [u3, this]]
      refine Runs.branch_pos ?_ (hb 1)
      rw [hc]; exact (testBit_iff_mod _ _).1 hbit
    · have : (bitF (arr u WE 0) (arr u WB 0) : F) = 0 := by simp [bitF, hbit]
      rw [show u3 = setMat u2 KM (n + u.indices (iaddr WB 0)) (n + u.indices (iaddr WB 0)) 0 by
        simp only [u3, this]]
      refine Runs.branch_neg ?_ (hb 0)
      rw [hc]; by_contra h; exact hbit ((testBit_iff_mod _ _).2 h)
  have r4 := runs_sI (n := n) (inp := inp) KPA (.mul (rI KPA) (Lt 2)) u3
  have e : bstep u n = setArr u3 KPA 0 ((IndexExpr.mul (rI KPA) (Lt 2)).eval n u3.indices) := by
    simp only [bstep, u3, u2, u1, IndexExpr.eval, eval_rI, eval_Lt]
    rfl
  rw [e]
  exact Runs.seq r1 (Runs.seq r2 (Runs.seq r3 r4))

theorem borderN_succ {F : Type*} [Zero F] [One F] (n a : ℕ) (A : ℕ → ℕ → F) (cr cc : ℕ → ℕ) (bit : ℕ → F)
    (hcr : cr a < n) (hcc : cc a < n) (p q : ℕ) :
    (if p = n + a ∧ q = n + a then bit a else if p = n + a ∧ q = cc a then 1 else
      if p = cr a ∧ q = n + a then 1 else borderN n A cr cc bit a p q) =
    borderN n A cr cc bit (a + 1) p q := by
  by_cases hp : p = n + a
  · subst hp
    by_cases hq : q = n + a
    · subst hq; simp [borderN]
    · simp only [hq, and_false, if_false, true_and]
      by_cases hq2 : q = cc a
      · subst hq2; simp [borderN, hcc]
      · simp only [hq2, if_false, borderN, show ¬ n + a < n by omega, if_false, show n + a - n = a by omega]
        split_ifs <;> first | rfl | omega | simp_all
  · simp only [hp, false_and, if_false]
    by_cases hq : q = n + a
    · subst hq
      by_cases hp2 : p = cr a
      · subst hp2; simp [borderN, hcr]
      · simp only [hp2, false_and, if_false, borderN, show ¬ n + a < n by omega, show n + a - n = a by omega]
        split_ifs <;> first | rfl | omega | simp_all
    · simp only [hq, and_false, if_false, borderN]
      split_ifs <;> first | rfl | omega

omit [DecidableEq F] in
theorem bstep_eff (u : MachineState F) : Eff (· = KM) (· = KPA) u (bstep u n) := by
  unfold bstep
  refine Eff.mono ((((Eff.setMat _ _ _ _ _).trans (Eff.setMat _ _ _ _ _)).trans (Eff.setMat _ _ _ _ _)).trans
    (Eff.setArr _ _ _ _ (by decide))) ?_ ?_
  · intro κ h; rcases h with ((h|h)|h)|h <;> first | exact h | exact h.elim
  · intro κ h; rcases h with ((h|h)|h)|h <;> first | exact h | exact h.elim

def KIB (κ : ℕ) : Prop := κ = KPA ∨ κ = WB ∨ Kw 74 κ ∨ Kw 78 κ

theorem buildBorder_spec (s : MachineState F) (k : ℕ)
    (hNK : arr s KNK 0 = n + k) (hK : arr s KK 0 = k)
    (hcr : ∀ b < k, arr s KCR b < n) (hcc : ∀ b < k, arr s KCC b < n) :
    ∃ t, Runs n inp buildBorder s t ∧
      (∀ p q, p < n + k → q < n + k →
        mat t KM p q = borderN n (mat s KA) (arr s KCR) (arr s KCC) (bitF (arr s WE 0)) k p q) ∧
      Eff (· = KM) KIB s t ∧ t.cost = s.cost := by
  set A := mat s KA
  set cr := arr s KCR
  set cc := arr s KCC
  set bit : ℕ → F := bitF (arr s WE 0)

  obtain ⟨s1, r1, hm1, e1, c1⟩ := mfill_spec (n := n) (inp := inp) 74 (Lt KM) (rI KNK) (rI KNK) (0 : F) s
    (by norm_num) (by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl
      · exact Stab.lit _
      all_goals exact stab_rI _ (by simp [Kw, KNK]))
  simp only [eval_Lt, eval_rI] at hm1 e1

  obtain ⟨s2, r2, hm2, e2, c2⟩ := mcopy_spec (n := n) (inp := inp) 78 (Lt KM) (Lt KA) .dimension .dimension
    (Lt 0) (Lt 0) (Lt 0) (Lt 0) s1 (by norm_num) (by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact Stab.lit _ | exact Stab.dim)
    (by simp [KM, KA])
  simp only [eval_Lt, IndexExpr.eval] at hm2 e2
  have r3 := runs_sI (n := n) (inp := inp) (F := F) KPA (Lt 1) s2
  set s3 := setArr s2 KPA 0 ((Lt 1).eval n s2.indices)
  have e3 : Eff (fun _ => False) (· = KPA) s2 s3 := Eff.setArr _ _ _ _ (by decide)
  have e123 : Eff (· = KM) KIB s s3 := by
    refine Eff.mono ((e1.trans e2).trans e3) ?_ ?_
    · intro κ h; rcases h with (h|h)|h <;> first | exact h | exact h.elim
    · intro κ h; unfold KIB; rcases h with (h|h)|h <;> tauto
  have hKA1 : mat s1 KA = A := by funext i j; exact e1.frF KA (by simp [KA, KM]) i j
  let Inv : ℕ → MachineState F → Prop := fun a u =>
    Eff (· = KM) KIB s u ∧ u.cost = s.cost ∧ arr u KPA 0 = 2 ^ a ∧
      ∀ p q, p < n + k → q < n + k → mat u KM p q = borderN n A cr cc bit a p q
  have hstable : ∀ a u x v, Inv a u → Inv a (setArr u WB x v) := by
    rintro a u x v ⟨q1, q2, q3, q4⟩
    refine ⟨Eff.mono (q1.trans (Eff.setArr _ _ _ _ (by decide))) (fun κ h => by rcases h with h|h <;> first | exact h | exact h.elim)
      (fun κ h => by unfold KIB at *; rcases h with h|h <;> [exact h; exact Or.inr (Or.inl h)]), by simpa using q2,
      by simp [arr_setArr, KPA, WB]; exact q3, fun p q hp hq => by simpa using q4 p q hp hq⟩
  have h0 : Inv 0 s3 := by
    refine ⟨e123, by simp [s3, c2, c1], by simp [s3], ?_⟩
    intro p q hp hq
    simp only [s3, mat_setArr, hm2, hm1, hKA1]
    unfold borderN
    have hNK' : s.indices (iaddr KNK 0) = n + k := hNK
    by_cases hpn : p < n <;> by_cases hqn : q < n <;> simp [hpn, hqn, hp, hq, hNK']
  have hk3 : (rI KK).eval n s3.indices = k := by
    rw [eval_rI]; show arr s3 KK 0 = k
    rw [e123.frI KK (by simp [KIB, Kw, KK, KPA, WB]) 0]; exact hK
  obtain ⟨t, r4, hInv⟩ := for1_gen (n := n) (inp := inp) WB (rI KK) bbody s3 Inv hstable h0 (by
    intro a ha u hu hu0 hu1
    rw [hk3] at ha hu1
    obtain ⟨q1, q2, q3, q4⟩ := hu
    have hcru : arr u KCR = cr := funext fun i => q1.frI KCR (by simp [KIB, Kw, KCR, KPA, WB]) i
    have hccu : arr u KCC = cc := funext fun i => q1.frI KCC (by simp [KIB, Kw, KCC, KPA, WB]) i
    have hweu : arr u WE 0 = arr s WE 0 := q1.frI WE (by simp [KIB, Kw, WE, KPA, WB]) 0
    refine ⟨bstep u n, bbody_runs u (by rw [hu0]; exact q3), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact Eff.mono (q1.trans (bstep_eff u)) (fun κ h => by rcases h with h|h <;> exact h)
        (fun κ h => by unfold KIB at *; rcases h with h|h <;> [exact h; exact Or.inl h])
    · simp [bstep, q2]
    · simp [bstep, q3, pow_succ]
    · intro p q hp hq
      simp only [bstep, mat_setArr, mat_setMat, true_and, hu0, hcru, hccu, hweu]
      rw [← borderN_succ n a A cr cc bit (hcr a ha) (hcc a ha) p q, q4 p q hp hq]
    · simp [bstep, arr_setArr, KPA]; exact hu0
    · simp [bstep, arr_setArr, KPA]; rw [hu1, ← hk3, eval_rI])
  rw [hk3] at hInv
  obtain ⟨q1, q2, -, q4⟩ := hInv
  refine ⟨t, ?_, q4, q1, q2⟩
  exact Runs.seq r1 (Runs.seq r2 (Runs.seq r3 r4))

end
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

def WH : ℕ := 40

section
variable {F : Type*}
def computeH : AlgebraicProgram F := seqs [sI KH (Lt 0), sI KP2 (Lt 1),
  forLoop WH .dimension (.branch (.less (rI KP2) .dimension)
    (seqs [sI KP2 (.mul (rI KP2) (Lt 2)), sI KH (.add (rI KH) (Lt 1))]) .skip)]
end

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem computeH_spec (s : MachineState F) :
    ∃ t, Runs n inp computeH s t ∧ n ≤ 2 ^ arr t KH 0 ∧ (1 ≤ n → 2 ^ arr t KH 0 ≤ 2 * n) ∧
      arr t KP2 0 = 2 ^ arr t KH 0 ∧ (0 < arr t KH 0 → 2 ^ (arr t KH 0 - 1) < n) ∧
      t.registers = s.registers ∧ t.outputs = s.outputs ∧ t.cost = s.cost ∧
      AgreeI (fun κ => κ = KH ∨ κ = KP2 ∨ κ = WH) t.indices s.indices := by
  set K : ℕ → Prop := fun κ => κ = KH ∨ κ = KP2 ∨ κ = WH with hK
  have r1 := runs_sI (n := n) (inp := inp) (F := F) KH (Lt 0) s
  set s1 := setArr s KH 0 0
  have r2 := runs_sI (n := n) (inp := inp) (F := F) KP2 (Lt 1) s1
  set s2 := setArr s1 KP2 0 1
  have hs2 : AgreeI K s2.indices s.indices :=
    (agreeI_setArr _ _ _ _ K (by simp [hK])).trans (agreeI_setArr _ _ _ _ K (by simp [hK])) (fun _ h => h)
  let Inv : ℕ → MachineState F → Prop := fun i u =>
    u.registers = s.registers ∧ u.outputs = s.outputs ∧ u.cost = s.cost ∧ AgreeI K u.indices s.indices ∧
    arr u KP2 0 = 2 ^ arr u KH 0 ∧ arr u KH 0 ≤ i ∧ (arr u KH 0 < i → n ≤ 2 ^ arr u KH 0) ∧
    (0 < arr u KH 0 → 2 ^ (arr u KH 0 - 1) < n)
  have hstable : ∀ k u x v, Inv k u → Inv k (setArr u WH x v) := by
    rintro k u x v ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩
    have e1 : arr (setArr u WH x v) KP2 0 = arr u KP2 0 := by simp [arr_setArr, WH, KP2]
    have e2 : arr (setArr u WH x v) KH 0 = arr u KH 0 := by simp [arr_setArr, WH, KH]
    refine ⟨q1, q2, by simpa using q3, (agreeI_setArr _ _ _ _ K (by simp [hK])).trans q4 (fun _ h => h), ?_⟩
    rw [e1, e2]; exact ⟨q5, q6, q7, q8⟩
  have h0 : Inv 0 s2 := by
    refine ⟨rfl, rfl, rfl, hs2, ?_, ?_, ?_, ?_⟩ <;> simp [s2, s1, arr_setArr, KP2, KH]
  obtain ⟨t, rt, hInv⟩ := for1_gen (n := n) (inp := inp) WH .dimension (.branch (.less (rI KP2) .dimension)
    (seqs [sI KP2 (.mul (rI KP2) (Lt 2)), sI KH (.add (rI KH) (Lt 1))]) .skip) s2 Inv hstable h0 (by
    intro i hi u hu hu0 hu1
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hu
    simp only [IndexExpr.eval] at hi hu1
    set H := arr u KH 0
    by_cases hlt : 2 ^ H < n
    · have ra := runs_sI (n := n) (inp := inp) KP2 (.mul (rI KP2) (Lt 2)) u
      set u1 := setArr u KP2 0 ((IndexExpr.mul (rI KP2) (Lt 2)).eval n u.indices)
      have rb := runs_sI (n := n) (inp := inp) KH (.add (rI KH) (Lt 1)) u1
      set u2 := setArr u1 KH 0 ((IndexExpr.add (rI KH) (Lt 1)).eval n u1.indices)
      have hc : (IndexExpr.less (rI KP2) .dimension).eval n u.indices ≠ 0 := by
        simp only [IndexExpr.eval, eval_rI]; show (if arr u KP2 0 < n then 1 else 0) ≠ 0
        rw [q5]; simp [hlt]
      have hH2 : arr u2 KH 0 = H + 1 := by
        simp only [u2, u1, arr_setArr, IndexExpr.eval, eval_rI, eval_Lt, setArr_indices_eval]
        simp [KH, KP2]; rw [Function.update_of_ne (by rw [Ne, iaddr_inj]; simp [KH, KP2])]; rfl
      have hP2 : arr u2 KP2 0 = 2 ^ (H + 1) := by
        simp only [u2, u1, arr_setArr, IndexExpr.eval, eval_rI, eval_Lt]
        simp [KH, KP2]; show arr u KP2 0 * 2 = _; rw [q5, pow_succ]
      refine ⟨u2, Runs.branch_pos hc (Runs.seq ra rb), ⟨q1, q2, by simpa [u2, u1] using q3,
        (agreeI_setArr _ _ _ _ K (by simp [hK])).trans ((agreeI_setArr _ _ _ _ K (by simp [hK])).trans q4
          (fun _ h => h)) (fun _ h => h), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [hP2, hH2]
      · rw [hH2]; omega
      · rw [hH2]; intro h; omega
      · rw [hH2]; intro _; simpa using hlt
      · simp [u2, u1, arr_setArr, WH, KH, KP2]; exact hu0
      · simp [u2, u1, arr_setArr, WH, KH, KP2]; exact hu1
    · have hc : (IndexExpr.less (rI KP2) .dimension).eval n u.indices = 0 := by
        simp only [IndexExpr.eval, eval_rI]; show (if arr u KP2 0 < n then 1 else 0) = 0
        rw [q5]; simp [hlt]
      refine ⟨u, Runs.branch_neg hc (Runs.skip _), ⟨q1, q2, q3, q4, q5, by omega, fun _ => Nat.le_of_not_lt hlt, q8⟩,
        hu0, hu1⟩)
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hInv
  simp only [IndexExpr.eval] at q6 q7
  have hnle : n ≤ 2 ^ arr t KH 0 := by
    rcases Nat.lt_or_ge (arr t KH 0) n with h | h
    · exact q7 h
    · have := Nat.lt_two_pow_self (n := n)
      have h' : arr t KH 0 = n := by omega
      rw [h']; omega
  refine ⟨t, Runs.seq r1 (Runs.seq r2 rt), hnle, fun hn => ?_, q5, q8, q1, q2, q3, q4⟩
  rcases Nat.eq_zero_or_pos (arr t KH 0) with h | h
  · rw [h]; omega
  · have := q8 h
    have e : 2 ^ arr t KH 0 = 2 * 2 ^ (arr t KH 0 - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

theorem eq_clog (n H : ℕ) (h1 : n ≤ 2 ^ H) (h2 : 0 < H → 2 ^ (H - 1) < n) : H = Nat.clog 2 n := by
  have a := Nat.clog_le_of_le_pow h1
  rcases Nat.eq_zero_or_pos H with h | h
  · omega
  · have b : ¬ Nat.clog 2 n ≤ H - 1 := fun hc =>
      absurd ((Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).1 hc) (by have := h2 h; omega)
    omega

open Classical in

theorem card_unm (rows : ℕ → ℕ) (r N : ℕ) (hlt : ∀ a < r, rows a < N)
    (hinj : ∀ a < r, ∀ b < r, rows a = rows b → a = b) :
    ((range N).filter (Unm rows r)).card = N - r := by
  classical
  have himg : (range N).filter (fun i => ¬ Unm rows r i) = (range r).image rows := by
    ext i
    simp only [mem_filter, mem_range, Unm, not_forall, mem_image]
    constructor
    · rintro ⟨-, a, ha, h⟩; exact ⟨a, ha, by simpa using h⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨hlt a ha, a, ha, by simp⟩
  have hc : ((range r).image rows).card = r := by
    rw [card_image_of_injOn]; · simp
    intro a ha b hb h; exact hinj a (by simpa using ha) b (by simpa using hb) h
  have := card_filter_add_card_filter_not (s := range N) (p := Unm rows r)
  rw [himg, hc, card_range] at this
  omega

end
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

section
variable {F : Type*} [Field F] [DecidableEq F]

def minputOff (w : ℕ) (κZ a off : IndexExpr) : AlgebraicProgram F :=
  loop2 w a a (.input (IE.fa κZ (ci w) (cj w)) (.add off (.add (.mul (ci w) a) (cj w))))

def KB3 : ℕ := 21
def KAP : ℕ := 32
def KBP : ℕ := 33
def KT3 : ℕ := 34
def WS3 : ℕ := 1000

noncomputable def m33Prog (M : AlgebraicProgram F) (nₘ : ℕ) : AlgebraicProgram F := seqs [
  minput 50 (Lt KA) .dimension, minputOff 50 (Lt KB3) .dimension (.mul .dimension .dimension), computeH,
  mdiag 54 (Lt KAP) (rI KP2), mcopy 58 (Lt KAP) (Lt KA) .dimension .dimension (Lt 0) (Lt 0) (Lt 0) (Lt 0),
  mdiag 54 (Lt KBP) (rI KP2), mcopy 58 (Lt KBP) (Lt KB3) .dimension .dimension (Lt 0) (Lt 0) (Lt 0) (Lt 0),
  crossT M nₘ WS3 WS3 (Lt KAP) (Lt KBP) (rI KH) KT3,
  .output (IE.fa (Lt KT3) (Lt 0) (Lt 0))]
end

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem minputOff_spec (w : ℕ) (κZ a off : IndexExpr) (s : MachineState F) (hw : 10 ≤ w)
    (hs : ∀ e ∈ [κZ, a, off], Stab (Kw w) n s.indices e) :
    ∃ t, Runs n inp (minputOff w κZ a off) s t ∧
      (∀ p q, mat t (κZ.eval n s.indices) p q =
        if p < a.eval n s.indices ∧ q < a.eval n s.indices
        then inp.getD (off.eval n s.indices + (p * a.eval n s.indices + q)) 0
        else mat s (κZ.eval n s.indices) p q) ∧
      Eff (· = κZ.eval n s.indices) (Kw w) s t ∧ t.cost = s.cost := by
  obtain ⟨t, ht, hZ, hE, hc⟩ := MAC.loop2_one (inp := inp) w hw a a
    (.input (IE.fa κZ (ci w) (cj w)) (.add off (.add (.mul (ci w) a) (cj w))))
    s (κZ.eval n s.indices) 0 0
    (fun i j => inp.getD (off.eval n s.indices + (i * a.eval n s.indices + j)) 0) 0
    (hs a (by simp)) (hs a (by simp)) (by
      intro i hi j hj u hI hR h0 h1
      unfold arr at h0 h1
      have := runs_input (n := n) (inp := inp) κZ (ci w) (cj w) (.add off (.add (.mul (ci w) a) (cj w))) u
      simp only [IndexExpr.eval, MAC.eval_ci, MAC.eval_cj, h0, h1,
        MAC.stab_eq (hs κZ (by simp)) hI, MAC.stab_eq (hs a (by simp)) hI,
        MAC.stab_eq (hs off (by simp)) hI] at this
      simpa only [Nat.add_zero, MAC.charge_zero] using this)
  refine ⟨t, ht, fun p q => by rw [hZ p q]; simp, hE, by simp [hc]⟩

theorem pad_mem (A : Matrix (Fin n) (Fin n) F) (X : ℕ → ℕ → F)
    (hX : ∀ p q, X p q = if p < n ∧ q < n then nat2 A p q else
      if p < paddingSize n ∧ q < paddingSize n then (if p = q then 1 else 0) else 0) :
    X = nat2 (dyadicPadding A) := by
  have hP : n ≤ paddingSize n := Nat.le_pow_clog (by norm_num) n
  funext p q
  rw [hX]
  unfold nat2 dyadicPadding
  by_cases hp : p < n <;> by_cases hq : q < n
  · simp [hp, hq, show p < paddingSize n by omega, show q < paddingSize n by omega]
  · by_cases hqP : q < paddingSize n <;> simp [hp, hq, hqP, show p < paddingSize n by omega] <;> omega
  · by_cases hpP : p < paddingSize n <;> simp [hp, hq, hpP, show q < paddingSize n by omega] <;> omega
  · by_cases hpP : p < paddingSize n <;> by_cases hqP : q < paddingSize n <;>
      simp [hp, hq, hpP, hqP, Fin.ext_iff]

theorem pn_div3 (p q n : ℕ) (hq : q < n) : (p * n + q) / n = p ∧ (p * n + q) % n = q := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

omit [DecidableEq F] in
theorem menc_getD (A : Matrix (Fin n) (Fin n) F) (p q : ℕ) (hp : p < n) (hq : q < n) :
    (matrixEncoding A).getD (p * n + q) 0 = A ⟨p, hp⟩ ⟨q, hq⟩ := by
  rw [MK.matrixEncoding_getD]
  have hlt : p * n + q < n * n := by nlinarith
  rw [dif_pos hlt]
  obtain ⟨d1, d2⟩ := pn_div3 p q n hq
  simp only [d1, d2]

def s03 : MachineState F := ⟨fun _ => 0, fun _ => 0, [], 0, 0⟩

omit [DecidableEq F] in
theorem fresh_s03 : Fresh (s03 : MachineState F) := fun _ _ _ => ⟨rfl, rfl⟩

theorem m33_spec (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (A B : Matrix (Fin n) (Fin n) F) (hinp : inp = matrixEncoding A ++ matrixEncoding B) :
    ∃ t, Runs n inp (m33Prog M nₘ) s03 t ∧ t.outputs = [crossedSum A B] ∧
      (t.cost : ℝ) ≤ ctK ω Cₘ nₘ * ((2 ^ Nat.clog 2 n : ℕ) : ℝ) ^ ω := by
  have hlen : (matrixEncoding A).length = n * n := MK.matrixEncoding_length A

  obtain ⟨t1, r1, hm1, e1, c1⟩ := minput_spec (n := n) (inp := inp) 50 (Lt KA) .dimension (s03 : MachineState F)
    (by decide) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl <;> first | exact Stab.lit _ | exact Stab.dim)
  simp only [eval_Lt, IndexExpr.eval] at hm1 e1
  obtain ⟨t2, r2, hm2, e2, c2⟩ := minputOff_spec (n := n) (inp := inp) 50 (Lt KB3) .dimension
    (.mul .dimension .dimension) t1 (by decide) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl
      · exact Stab.lit _
      · exact Stab.dim
      · exact Stab.mul Stab.dim Stab.dim)
  simp only [eval_Lt, IndexExpr.eval] at hm2 e2

  obtain ⟨t3, r3, hH1, -, hP3, hHmin, c3reg, c3out, c3cost, c3I⟩ := computeH_spec (n := n) (inp := inp) t2
  have hHc : arr t3 KH 0 = Nat.clog 2 n := eq_clog n _ hH1 hHmin
  have e3 : Eff (fun _ => False) (fun κ => κ = KH ∨ κ = KP2 ∨ κ = WH) t2 t3 :=
    Eff.of_agree (fun a _ => by rw [c3reg]) c3I c3out (by simp [KCTR, KH, KP2, WH])
  have hP : arr t3 KP2 0 = paddingSize n := by rw [hP3, hHc]; rfl

  obtain ⟨t4, r4, hm4, e4, c4⟩ := mdiag_spec (n := n) (inp := inp) 54 (Lt KAP) (rI KP2) t3 (by decide) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl
      · exact Stab.lit _
      · exact stab_rI _ (by simp [Kw, KP2]))
  simp only [eval_Lt, eval_rI] at hm4 e4
  obtain ⟨t5, r5, hm5, e5, c5⟩ := mcopy_spec (n := n) (inp := inp) 58 (Lt KAP) (Lt KA) .dimension .dimension
    (Lt 0) (Lt 0) (Lt 0) (Lt 0) t4 (by decide) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact Stab.lit _ | exact Stab.dim)
    (by simp [KAP, KA])
  simp only [eval_Lt, IndexExpr.eval, zero_le, true_and, zero_add, Nat.sub_zero, add_zero] at hm5 e5

  have hP4 : t4.indices (iaddr KP2 0) = paddingSize n := by
    show arr t4 KP2 0 = _; rw [e4.frI KP2 (by simp [Kw, KP2])]; exact hP
  obtain ⟨t6, r6, hm6, e6, c6⟩ := mdiag_spec (n := n) (inp := inp) 54 (Lt KBP) (rI KP2) t5 (by decide) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl
      · exact Stab.lit _
      · exact stab_rI _ (by simp [Kw, KP2]))
  simp only [eval_Lt, eval_rI] at hm6 e6
  have hP5 : t5.indices (iaddr KP2 0) = paddingSize n := by
    show arr t5 KP2 0 = _; rw [e5.frI KP2 (by simp [Kw, KP2])]; exact hP4
  obtain ⟨t7, r7, hm7, e7, c7⟩ := mcopy_spec (n := n) (inp := inp) 58 (Lt KBP) (Lt KB3) .dimension .dimension
    (Lt 0) (Lt 0) (Lt 0) (Lt 0) t6 (by decide) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact Stab.lit _ | exact Stab.dim)
    (by simp [KBP, KB3])
  simp only [eval_Lt, IndexExpr.eval, zero_le, true_and, zero_add, Nat.sub_zero, add_zero] at hm7 e7
  rw [show t3.indices (iaddr KP2 0) = paddingSize n from hP] at hm4
  rw [hP5] at hm6

  have hKA4 : ∀ p q, p < n → q < n → mat t4 KA p q = nat2 A p q := by
    intro p q hp hq
    rw [e4.frF KA (by simp [KA, KAP]), show mat t3 KA p q = mat t2 KA p q by unfold mat; rw [c3reg],
      e2.frF KA (by simp [KA, KB3]), hm1]
    simp only [hp, hq, and_self, ite_true]
    rw [hinp, List.getD_append _ _ _ _ (by rw [hlen]; nlinarith), menc_getD A p q hp hq]
    simp [nat2, hp, hq]
  have hKB6 : ∀ p q, p < n → q < n → mat t6 KB3 p q = nat2 B p q := by
    intro p q hp hq
    rw [e6.frF KB3 (by simp [KB3, KBP]), e5.frF KB3 (by simp [KB3, KAP]), e4.frF KB3 (by simp [KB3, KAP]),
      show mat t3 KB3 p q = mat t2 KB3 p q by unfold mat; rw [c3reg], hm2]
    simp only [hp, hq, and_self, ite_true]
    rw [hinp, List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left,
      menc_getD B p q hp hq]
    simp [nat2, hp, hq]
  have z3 : ∀ κ, κ ≠ KA → κ ≠ KB3 → ∀ p q, mat t3 κ p q = 0 := by
    intro κ h1 h2 p q
    rw [show mat t3 κ p q = mat t2 κ p q by unfold mat; rw [c3reg], e2.frF κ h2, e1.frF κ h1]; rfl
  have hAP : mat t7 KAP = nat2 (dyadicPadding A) := by
    apply pad_mem
    intro p q
    rw [e7.frF KAP (by simp [KAP, KBP]), e6.frF KAP (by simp [KAP, KBP]), hm5, hm4,
      z3 KAP (by simp [KAP, KA]) (by simp [KAP, KB3])]
    by_cases h : p < n ∧ q < n
    · simp only [h.1, h.2, and_self, ite_true]; exact hKA4 p q h.1 h.2
    · simp only [h, ite_false]
  have hBP : mat t7 KBP = nat2 (dyadicPadding B) := by
    apply pad_mem
    intro p q
    rw [hm7, hm6, e5.frF KBP (by simp [KAP, KBP]), e4.frF KBP (by simp [KAP, KBP]),
      z3 KBP (by simp [KBP, KA]) (by simp [KBP, KB3])]
    by_cases h : p < n ∧ q < n
    · simp only [h.1, h.2, and_self, ite_true]; exact hKB6 p q h.1 h.2
    · simp only [h, ite_false]

  have e17 := (((((e1.trans e2).trans e3).trans e4).trans e5).trans e6).trans e7
  have hfr7 : Fresh t7 := e17.fresh fresh_s03
  obtain ⟨t8, r8, hT8, e8, c8⟩ := crossT_spec (n := n) (inp := inp) M hM hω hω3 WS3 WS3 (Lt KAP) (Lt KBP)
    (rI KH) KT3 t7 (by decide) (by decide) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl
      · exact Stab.lit _
      · exact Stab.lit _
      · exact stab_rI _ (by simp [KH, WS3]))
    (by simp [KT3, KAP, KBP, WS3]) (by simp [KT3, KAP, KBP]) hfr7
  simp only [eval_Lt, eval_rI] at hT8 c8
  have hH7 : t7.indices (iaddr KH 0) = Nat.clog 2 n := by
    show arr t7 KH 0 = _
    rw [e7.frI KH (by simp [Kw, KH]), e6.frI KH (by simp [Kw, KH]), e5.frI KH (by simp [Kw, KH]),
      e4.frI KH (by simp [Kw, KH])]; exact hHc
  rw [hH7, hAP, hBP] at hT8
  rw [hH7] at c8
  have hT : mat t8 KT3 0 0 = crossedSum A B := by
    rw [hT8, ← crossedSum_dyadicPadding A B]
    exact (crossedSum_eq_levels (Nat.clog 2 n) (dyadicPadding A) (dyadicPadding B)).symm
  have r9 := runs_output (n := n) (inp := inp) (Lt KT3) (Lt 0) (Lt 0) t8
  simp only [eval_Lt] at r9
  refine ⟨_, Runs.seq r1 (Runs.seq r2 (Runs.seq r3 (Runs.seq r4 (Runs.seq r5 (Runs.seq r6 (Runs.seq r7
    (Runs.seq r8 r9))))))), ?_, ?_⟩
  · show t8.outputs ++ [mat t8 KT3 0 0] = _
    rw [e8.out, e17.out, hT]; rfl
  · show (t8.cost : ℝ) ≤ _
    have h7 : t7.cost = 0 := by
      rw [c7, c6, c5, c4, c3cost, c2, c1]; rfl
    rw [h7] at c8; simpa using c8

end
end OPS

namespace OPS

theorem clog_bound (n : ℕ) (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    rw [Nat.pred_eq_sub_one] at this
    have hc : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h
    have e : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  · have : n = 1 := by omega
    subst this; simp

theorem cost33 (ω : ℝ) (hω : 2 < ω) (hω3 : ω ≤ 3) (n : ℕ) (hn : 1 ≤ n) (c : ℝ) :
    c * ((2 ^ Nat.clog 2 n : ℕ) : ℝ) ^ ω ≤ (8 * |c| + 1) * (n : ℝ) ^ ω := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : ((2 ^ Nat.clog 2 n : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast clog_bound n hn
  have a1 : ((2 ^ Nat.clog 2 n : ℕ) : ℝ) ^ ω ≤ (2 * n : ℝ) ^ ω := Real.rpow_le_rpow (by positivity) h2 (by linarith)
  have a3 : (2 * n : ℝ) ^ ω = (2 : ℝ) ^ ω * (n : ℝ) ^ ω := Real.mul_rpow (by norm_num) hn0.le
  have a4 : (2 : ℝ) ^ ω ≤ 8 := by
    calc (2 : ℝ) ^ ω ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hω3
      _ = 8 := by norm_num
  have hnw : (0 : ℝ) ≤ (n : ℝ) ^ ω := by positivity
  have hX : (0 : ℝ) ≤ ((2 ^ Nat.clog 2 n : ℕ) : ℝ) ^ ω := by positivity
  calc c * ((2 ^ Nat.clog 2 n : ℕ) : ℝ) ^ ω ≤ |c| * ((2 ^ Nat.clog 2 n : ℕ) : ℝ) ^ ω :=
        mul_le_mul_of_nonneg_right (le_abs_self c) hX
    _ ≤ |c| * (8 * (n : ℝ) ^ ω) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg c); rw [a3] at a1; nlinarith
    _ ≤ (8 * |c| + 1) * (n : ℝ) ^ ω := by nlinarith [abs_nonneg c]

end OPS

namespace OddPermSum.Evaluation

theorem solution_test33 {F : Type*} [Field F] [CharP F 2]
    (ω : ℝ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (M : AlgebraicProgram F) (Cₘ : ℝ) (nₘ : ℕ)
    (hM : MultipliesWithin M ω Cₘ nₘ) :
    ∃ (E : AlgebraicProgram F) (C : ℝ) (n₀ : ℕ), 0 < C ∧
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F), IsUnit A.det →
        ∃ (fuel : ℕ) (s : MachineState F),
          run E n (matrixEncoding A ++ matrixEncoding A⁻¹) fuel = some s ∧
          s.outputs = [crossedSum A A⁻¹] ∧
          (max 1 n₀ ≤ n → (s.cost : ℝ) ≤ C * (n : ℝ)^ω) := by
  letI : DecidableEq F := Classical.decEq F
  refine ⟨OPS.m33Prog M nₘ, 8 * |OPS.ctK ω Cₘ nₘ| + 1, 1, by positivity, ?_⟩
  intro n A _
  obtain ⟨t, ⟨f, hf⟩, hout, hcost⟩ := OPS.m33_spec (n := n) (inp := matrixEncoding A ++ matrixEncoding A⁻¹)
    M hM hω hω3 A A⁻¹ rfl
  exact ⟨f, t, hf, hout, fun h => hcost.trans (OPS.cost33 ω hω hω3 n (by omega) _)⟩

end OddPermSum.Evaluation
end

open OddPermSum.Evaluation

theorem solution {F : Type*} [Field F] [CharP F 2]
    (ω : ℝ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (M : AlgebraicProgram F) (Cₘ : ℝ) (nₘ : ℕ)
    (hM : MultipliesWithin M ω Cₘ nₘ) :
    ∃ (E : AlgebraicProgram F) (C : ℝ) (n₀ : ℕ), 0 < C ∧
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F), IsUnit A.det →
        ∃ (fuel : ℕ) (s : MachineState F),
          run E n (matrixEncoding A ++ matrixEncoding A⁻¹) fuel = some s ∧
          s.outputs = [crossedSum A A⁻¹] ∧
          (max 1 n₀ ≤ n → (s.cost : ℝ) ≤ C * (n : ℝ)^ω) :=
  OddPermSum.Evaluation.solution_test33 ω hω hω3 M Cₘ nₘ hM
