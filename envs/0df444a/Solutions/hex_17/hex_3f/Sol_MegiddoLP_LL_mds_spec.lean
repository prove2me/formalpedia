-- Prove2me | solution 1 for MegiddoLP.LL.mds_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:42:42.99926+00:00
-- url     : https://prove2.me/submissions/b61c3190-9f2c-4688-89a8-d6d2aabf8d5f

import Theorems.hex_f7.hex_80.Thm_MegiddoLP_LL_sel_spec


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

def exNR (K : ℕ → Prop) : Ex → Prop
  | .c _ => True
  | .v s => ¬ K s
  | .col _ => True
  | .col2 _ => True
  | .add a b => exNR K a ∧ exNR K b
  | .sub a b => exNR K a ∧ exNR K b
  | .mul a b => exNR K a ∧ exNR K b
  | .div a b => exNR K a ∧ exNR K b

theorem exNR_eval {K : ℕ → Prop} {sc sc' : ℕ → ℝ} (hs : ∀ s, ¬ K s → sc s = sc' s)
    (r r2 : Row) : ∀ e : Ex, exNR K e → e.eval sc r r2 = e.eval sc' r r2
  | .c _, _ => rfl
  | .v s, h => by simpa [Ex.eval] using hs s h
  | .col _, _ => rfl
  | .col2 _, _ => rfl
  | .add a b, h => by
      simp only [Ex.eval]; rw [exNR_eval hs r r2 a h.1, exNR_eval hs r r2 b h.2]
  | .sub a b, h => by
      simp only [Ex.eval]; rw [exNR_eval hs r r2 a h.1, exNR_eval hs r r2 b h.2]
  | .mul a b, h => by
      simp only [Ex.eval]; rw [exNR_eval hs r r2 a h.1, exNR_eval hs r r2 b h.2]
  | .div a b, h => by
      simp only [Ex.eval]; rw [exNR_eval hs r r2 a h.1, exNR_eval hs r r2 b h.2]

def rsGood (K : ℕ → Prop) : RS → Prop
  | .skip => True
  | .seq a b => rsGood K a ∧ rsGood K b
  | .set s e => K s ∧ e = .add (.v s) (.c 1)
  | .ite e a b => exNR K e ∧ rsGood K a ∧ rsGood K b
  | .emit _ es => ∀ e ∈ es, exNR K e
  | .next _ _ => False

noncomputable def rsEm (sc : ℕ → ℝ) (r r2 : Row) : RS → ℕ → List Row
  | .skip, _ => []
  | .seq a b, L => rsEm sc r r2 a L ++ rsEm sc r r2 b L
  | .set _ _, _ => []
  | .ite e a b, L => if e.eval sc r r2 ≤ 0 then rsEm sc r r2 a L else rsEm sc r r2 b L
  | .emit L' es, L => if L = L' then [mkRow (es.map (Ex.eval sc r r2))] else []
  | .next _ _, _ => []

noncomputable def rsInc (sc : ℕ → ℝ) (r r2 : Row) : RS → ℕ → ℕ
  | .skip, _ => 0
  | .seq a b, s => rsInc sc r r2 a s + rsInc sc r r2 b s
  | .set t _, s => if s = t then 1 else 0
  | .ite e a b, s => if e.eval sc r r2 ≤ 0 then rsInc sc r r2 a s else rsInc sc r r2 b s
  | .emit _ _, _ => 0
  | .next _ _, _ => 0

theorem rs_congr {K : ℕ → Prop} : ∀ (body : RS), rsGood K body → ∀ {sc sc' : ℕ → ℝ},
    (∀ s, ¬ K s → sc s = sc' s) → ∀ (r r2 : Row),
    rsEm sc r r2 body = rsEm sc' r r2 body ∧ rsInc sc r r2 body = rsInc sc' r r2 body
  | .skip, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | .seq a b, hg, _, _, hs, r, r2 => by
      obtain ⟨h1, h2⟩ := rs_congr a hg.1 hs r r2
      obtain ⟨h3, h4⟩ := rs_congr b hg.2 hs r r2
      refine ⟨funext fun L => ?_, funext fun s => ?_⟩
      · simp only [rsEm, h1, h3]
      · simp only [rsInc, h2, h4]
  | .set _ _, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | .ite e a b, hg, _, _, hs, r, r2 => by
      obtain ⟨h1, h2⟩ := rs_congr a hg.2.1 hs r r2
      obtain ⟨h3, h4⟩ := rs_congr b hg.2.2 hs r r2
      have he := exNR_eval hs r r2 e hg.1
      refine ⟨funext fun L => ?_, funext fun s => ?_⟩
      · simp only [rsEm, h1, h3, he]
      · simp only [rsInc, h2, h4, he]
  | .emit L es, hg, _, _, hs, r, r2 => by
      refine ⟨funext fun L' => ?_, rfl⟩
      have : es.map (Ex.eval _ r r2) = es.map (Ex.eval _ r r2) :=
        List.map_congr_left (fun e he => exNR_eval hs r r2 e (hg e he))
      simp only [rsEm, this]
  | .next _ _, hg, _, _, _, _, _ => absurd hg id

theorem rsInc_K {K : ℕ → Prop} : ∀ (body : RS), rsGood K body → ∀ (sc : ℕ → ℝ) (r r2 : Row) (s : ℕ),
    rsInc sc r r2 body s ≠ 0 → K s
  | .skip, _, _, _, _, _, h => absurd rfl h
  | .seq a b, hg, sc, r, r2, s, h => by
      simp only [rsInc] at h
      by_cases ha : rsInc sc r r2 a s = 0
      · exact rsInc_K b hg.2 sc r r2 s (by omega)
      · exact rsInc_K a hg.1 sc r r2 s ha
  | .set t _, hg, _, _, _, s, h => by
      simp only [rsInc] at h; split_ifs at h with h'; · exact h' ▸ hg.1
      · exact absurd rfl h
  | .ite e a b, hg, sc, r, r2, s, h => by
      simp only [rsInc] at h
      split_ifs at h
      · exact rsInc_K a hg.2.1 sc r r2 s h
      · exact rsInc_K b hg.2.2 sc r r2 s h
  | .emit _ _, _, _, _, _, _, h => absurd rfl h
  | .next _ _, hg, _, _, _, _, _ => absurd hg id

theorem run_good {K : ℕ → Prop} : ∀ (body : RS), rsGood K body → ∀ (r : Row) (st : RSt),
    body.run r st = ⟨fun s => st.sc s + (rsInc st.sc r st.r2 body s : ℝ),
      fun L => st.out L ++ rsEm st.sc r st.r2 body L, st.cur, st.r2⟩
  | .skip, _, r, st => by cases st; simp [RS.run, rsInc, rsEm]
  | .seq a b, hg, r, st => by
      simp only [RS.run]
      rw [run_good a hg.1 r st, run_good b hg.2 r _]
      have hs : ∀ s, ¬ K s → (fun s => st.sc s + (rsInc st.sc r st.r2 a s : ℝ)) s = st.sc s := by
        intro s hs
        have : rsInc st.sc r st.r2 a s = 0 := by
          by_contra h; exact hs (rsInc_K a hg.1 st.sc r st.r2 s h)
        simp [this]
      obtain ⟨h1, h2⟩ := rs_congr b hg.2 hs r st.r2
      simp only [h1, h2, rsInc, rsEm, List.append_assoc, Nat.cast_add, add_assoc]
  | .set t e, hg, r, st => by
      obtain ⟨_, rfl⟩ := hg
      cases st with
      | mk sc out cur r2 =>
        simp only [RS.run, rsInc, rsEm, List.append_nil, Ex.eval]
        congr 1
        funext s
        by_cases h : s = t
        · subst h; simp
        · simp [h]
  | .ite e a b, hg, r, st => by
      simp only [RS.run, rsInc, rsEm]
      split_ifs
      · exact run_good a hg.2.1 r st
      · exact run_good b hg.2.2 r st
  | .emit L es, _, r, st => by
      cases st with
      | mk sc out cur r2 =>
        simp only [RS.run, rsInc, rsEm, Nat.cast_zero, add_zero]
        congr 1
        funext L'
        by_cases h : L' = L
        · subst h; simp
        · simp [h]
  | .next _ _, hg, _, _ => absurd hg id

theorem fold_good {K : ℕ → Prop} (body : RS) (hg : rsGood K body) :
    ∀ (rows : List Row) (st : RSt), rows.foldl (fun st r => body.run r st) st =
      ⟨fun s => st.sc s + (((rows.map fun r => rsInc st.sc r st.r2 body s).sum : ℕ) : ℝ),
        fun L => st.out L ++ rows.flatMap (fun r => rsEm st.sc r st.r2 body L), st.cur, st.r2⟩
  | [], st => by cases st; simp
  | r :: rows, st => by
      rw [List.foldl_cons, fold_good body hg rows, run_good body hg r st]
      have hs : ∀ s, ¬ K s → (fun s => st.sc s + (rsInc st.sc r st.r2 body s : ℝ)) s = st.sc s := by
        intro s hs
        have : rsInc st.sc r st.r2 body s = 0 := by
          by_contra h; exact hs (rsInc_K body hg st.sc r st.r2 s h)
        simp [this]
      have hc : ∀ r', rsEm (fun s => st.sc s + (rsInc st.sc r st.r2 body s : ℝ)) r' st.r2 body =
          rsEm st.sc r' st.r2 body ∧ rsInc (fun s => st.sc s + (rsInc st.sc r st.r2 body s : ℝ)) r'
            st.r2 body = rsInc st.sc r' st.r2 body := fun r' => rs_congr body hg hs r' st.r2
      simp only [fun r' => (hc r').1, fun r' => (hc r').2, List.map_cons, List.sum_cons,
        List.flatMap_cons, List.append_assoc, Nat.cast_add, add_assoc]

theorem scanEnv_good {K : ℕ → Prop} (body : RS) (hg : rsGood K body) (E : Env) (rows : List Row) :
    scanEnv E none body rows =
      ⟨fun s => E.sc s + (((rows.map fun r => rsInc E.sc r (fun _ => 0) body s).sum : ℕ) : ℝ),
        fun L => E.ls L ++ rows.flatMap (fun r => rsEm E.sc r (fun _ => 0) body L)⟩ := by
  simp only [scanEnv]
  rw [fold_good body hg]

theorem fold_next (a b : RS) (ha : rsGood (fun _ => False) a) (hb : rsGood (fun _ => False) b)
    (hb2 : ∀ (sc : ℕ → ℝ) (r h h' : Row) (L : ℕ), rsEm sc r h b L = rsEm sc r h' b L) :
    ∀ (rows : List Row) (st : RSt),
      (rows.foldl (fun st r => (RS.next a b).run r st) st).sc = st.sc ∧
      ∀ L, (rows.foldl (fun st r => (RS.next a b).run r st) st).out L =
        st.out L ++ ((rows.zip st.cur).flatMap fun pr => rsEm st.sc pr.1 pr.2 a L) ++
          ((rows.drop st.cur.length).flatMap fun r => rsEm st.sc r (fun _ => 0) b L)
  | [], st => by simp
  | r :: rows, st => by
      rw [List.foldl_cons]
      cases st with
      | mk sc out cur r2 =>
        cases cur with
        | nil =>
          have e0 : (RS.next a b).run r ⟨sc, out, [], r2⟩ = b.run r ⟨sc, out, [], r2⟩ := rfl
          rw [e0, run_good b hb r]
          obtain ⟨h1, h2⟩ := fold_next a b ha hb hb2 rows _
          have hz : ∀ s, (rsInc sc r r2 b s) = 0 := fun s => by
            by_contra h; exact rsInc_K b hb sc r r2 s h
          refine ⟨by rw [h1]; funext s; simp [hz], fun L => ?_⟩
          rw [h2]
          have hz' : (fun s => sc s + (rsInc sc r r2 b s : ℝ)) = sc := by funext s; simp [hz]
          simp only [hz', List.zip_nil_right, List.flatMap_nil, List.append_nil, List.length_nil,
            List.drop_zero, List.flatMap_cons, List.append_assoc, hb2 sc r r2 (fun _ => 0)]
        | cons h t =>
          have e0 : (RS.next a b).run r ⟨sc, out, h :: t, r2⟩ = a.run r ⟨sc, out, t, h⟩ := rfl
          rw [e0, run_good a ha r]
          obtain ⟨h1, h2⟩ := fold_next a b ha hb hb2 rows _
          have hz : ∀ s, (rsInc sc r h a s) = 0 := fun s => by
            by_contra h'; exact rsInc_K a ha sc r h s h'
          have hz' : (fun s => sc s + (rsInc sc r h a s : ℝ)) = sc := by funext s; simp [hz]
          refine ⟨by rw [h1, hz'], fun L => ?_⟩
          rw [h2]
          simp only [hz', List.zip_cons_cons, List.flatMap_cons, List.length_cons,
            List.drop_succ_cons, List.append_assoc]

theorem scanEnv_next (a b : RS) (ha : rsGood (fun _ => False) a) (hb : rsGood (fun _ => False) b)
    (hb2 : ∀ (sc : ℕ → ℝ) (r h h' : Row) (L : ℕ), rsEm sc r h b L = rsEm sc r h' b L)
    (E : Env) (z : ℕ) (rows : List Row) :
    (scanEnv E (some z) (RS.next a b) rows).sc = E.sc ∧
    ∀ L, (scanEnv E (some z) (RS.next a b) rows).ls L =
      E.ls L ++ ((rows.zip (E.ls z)).flatMap fun pr => rsEm E.sc pr.1 pr.2 a L) ++
        ((rows.drop (E.ls z).length).flatMap fun r => rsEm E.sc r (fun _ => 0) b L) := by
  simp only [scanEnv]
  exact fold_next a b ha hb hb2 rows _

def rsTg : RS → List ℕ
  | .skip => []
  | .seq a b => rsTg a ++ rsTg b
  | .set _ _ => []
  | .ite _ a b => rsTg a ++ rsTg b
  | .emit L _ => [L]
  | .next a b => rsTg a ++ rsTg b

def rsW (W : ℕ) : RS → Prop
  | .skip => True
  | .seq a b => rsW W a ∧ rsW W b
  | .set _ e => e.colLt W
  | .ite e a b => e.colLt W ∧ rsW W a ∧ rsW W b
  | .emit _ es => es.length ≤ W ∧ ∀ e ∈ es, e.colLt W
  | .next a b => rsW W a ∧ rsW W b

theorem rs_wf {W V Y : ℕ} {Z : Option ℕ} : ∀ (body : RS), rsW W body →
    (∀ L ∈ rsTg body, L < V ∧ L ≠ Y ∧ Z ≠ some L) → body.wf W V Y Z
  | .skip, _, _ => trivial
  | .seq a b, h, hT => ⟨rs_wf a h.1 (fun L hL => hT L (by simp [rsTg, hL])),
      rs_wf b h.2 (fun L hL => hT L (by simp [rsTg, hL]))⟩
  | .set _ _, h, _ => h
  | .ite _ a b, h, hT => ⟨h.1, rs_wf a h.2.1 (fun L hL => hT L (by simp [rsTg, hL])),
      rs_wf b h.2.2 (fun L hL => hT L (by simp [rsTg, hL]))⟩
  | .emit L _, h, hT => by
      obtain ⟨h1, h2, h3⟩ := hT L (by simp [rsTg])
      exact ⟨h1, h2, h3, h.1, h.2⟩
  | .next a b, h, hT => ⟨rs_wf a h.1 (fun L hL => hT L (by simp [rsTg, hL])),
      rs_wf b h.2 (fun L hL => hT L (by simp [rsTg, hL]))⟩

def sscan (Y : ℕ) (Z : Option ℕ) (body : RS) : OS :=
  if Y ∉ rsTg body ∧ (∀ z ∈ Z.toList, z ∉ rsTg body) then .scan Y Z body else .skip

theorem sscan_wf {W V Y : ℕ} {Z : Option ℕ} {body : RS} (hY : Y < V) (hZ : ∀ z ∈ Z.toList, z < V)
    (hW : rsW W body) (hT : ∀ L ∈ rsTg body, L < V) : (sscan Y Z body).wf W V := by
  unfold sscan
  split_ifs with h
  · refine ⟨hY, fun z hz => hZ z (by simp [hz]), rs_wf body hW fun L hL => ⟨hT L hL, ?_, ?_⟩⟩
    · rintro rfl; exact h.1 hL
    · rintro rfl; exact h.2 L (by simp) hL
  · trivial

theorem sscan_eq {Y : ℕ} {Z : Option ℕ} {body : RS} (h1 : Y ∉ rsTg body)
    (h2 : ∀ z ∈ Z.toList, z ∉ rsTg body) : sscan Y Z body = .scan Y Z body := by
  unfold sscan; rw [if_pos ⟨h1, h2⟩]

theorem sscan_writes {Y : ℕ} {Z : Option ℕ} {body : RS} {s : ℕ} (h : (sscan Y Z body).writes s) :
    body.writes s := by
  unfold sscan at h; split_ifs at h
  · exact h
  · exact h.elim

def oseqs : List OS → OS
  | [] => .skip
  | a :: l => .seq a (oseqs l)

theorem oseqs_wf {W V : ℕ} : ∀ l : List OS, (∀ a ∈ l, a.wf W V) → (oseqs l).wf W V
  | [], _ => trivial
  | a :: l, h => ⟨h a (by simp), oseqs_wf l fun x hx => h x (by simp [hx])⟩

theorem oseqs_writes : ∀ (l : List OS) (s : ℕ), (oseqs l).writes s → ∃ a ∈ l, a.writes s
  | [], _, h => h.elim
  | a :: l, s, h => by
      rcases h with h | h
      · exact ⟨a, by simp, h⟩
      · obtain ⟨x, hx, h'⟩ := oseqs_writes l s h
        exact ⟨x, by simp [hx], h'⟩

def halfUp (k m : ℕ) : OS :=
  .seq (.set k (.c 0)) (.loop (.sub (.v m) (.mul (.c 2) (.v k))) (.set k (.add (.v k) (.c 1))))

theorem halfUp_loop (inp : ℤ → ℝ) {k m : ℕ} (hkm : k ≠ m) (sc : ℕ → ℝ) (ls : ℕ → List Row) (M : ℕ)
    (hM : sc m = M) : ∀ i j : ℕ, j + i = (M + 1) / 2 → ∃ c,
      LExec inp (.loop (.sub (.v m) (.mul (.c 2) (.v k))) (.set k (.add (.v k) (.c 1))))
        ⟨Function.update sc k (j : ℝ), ls⟩ ⟨Function.update sc k (((M + 1) / 2 : ℕ) : ℝ), ls⟩ c ∧
        c ≤ 2 * i + 1
  | 0, j, h => by
      refine ⟨1, ?_, by omega⟩
      have hj : j = (M + 1) / 2 := by omega
      subst hj
      apply LExec.loopExit
      simp only [Ex.evalO, Ex.eval, Function.update_apply, if_neg (Ne.symm hkm), if_true, hM]
      have : M ≤ 2 * ((M + 1) / 2) := by omega
      have : (M : ℝ) ≤ 2 * (((M + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
  | i + 1, j, h => by
      obtain ⟨c, hc, hcb⟩ := halfUp_loop inp hkm sc ls M hM i (j + 1) (by omega)
      refine ⟨1 + c + 1, ?_, by omega⟩
      refine LExec.loopStep ?_ LExec.set ?_
      · simp only [Ex.evalO, Ex.eval, Function.update_apply, if_neg (Ne.symm hkm), if_true, hM]
        have : 2 * j < M := by omega
        have : 2 * (j : ℝ) < M := by exact_mod_cast this
        linarith
      · convert hc using 2
        simp only [Ex.evalO, Ex.eval, Function.update_apply, if_true, Function.update_idem]
        push_cast; ring_nf

theorem halfUp_run (inp : ℤ → ℝ) {k m : ℕ} (hkm : k ≠ m) (E : Env) (M : ℕ) (hM : E.sc m = M) :
    ∃ c, LExec inp (halfUp k m) E ⟨Function.update E.sc k (((M + 1) / 2 : ℕ) : ℝ), E.ls⟩ c ∧
      c ≤ M + 3 := by
  obtain ⟨c, hc, hcb⟩ := halfUp_loop inp hkm E.sc E.ls M hM ((M + 1) / 2) 0 (by omega)
  refine ⟨1 + c, LExec.seq LExec.set ?_, by omega⟩
  simpa [Ex.evalO, Ex.eval] using hc

theorem halfUp_wf {W V : ℕ} (k m : ℕ) : (halfUp k m).wf W V := by
  simp [halfUp, OS.wf, Ex.noCol]

theorem halfUp_writes {k m s : ℕ} (h : (halfUp k m).writes s) : s = k := by
  simpa [halfUp, OS.writes] using h

noncomputable def selG : ℕ → ℕ → ℕ → ℕ → OS := Classical.choose sel_spec
noncomputable def szS : ℕ := Classical.choose (Classical.choose_spec sel_spec)
noncomputable def wS : ℕ := Classical.choose (Classical.choose_spec (Classical.choose_spec sel_spec))
noncomputable def CS : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec sel_spec)))
theorem selOK : SelOK selG szS wS CS :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec sel_spec)))

end MegiddoLP.LL.MDS


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

theorem liftAll_cons (pr : ℕ × ℕ) (ctx : List (ℕ × ℕ)) (sc : ℕ → ℝ) (α : ℕ → ℝ) :
    liftAll (pr :: ctx) sc α = liftAll ctx sc (lift1 (sc pr.1) (sc pr.2) α) := rfl

theorem lift1_lin (l1 l2 a b : ℝ) (u v : ℕ → ℝ) :
    lift1 l1 l2 (fun j => a * u j + b * v j) = fun j => a * lift1 l1 l2 u j + b * lift1 l1 l2 v j := by
  funext j; simp only [lift1]; split_ifs <;> ring

theorem liftAll_lin (sc : ℕ → ℝ) : ∀ (ctx : List (ℕ × ℕ)) (a b : ℝ) (u v : ℕ → ℝ),
    liftAll ctx sc (fun j => a * u j + b * v j) =
      fun j => a * liftAll ctx sc u j + b * liftAll ctx sc v j
  | [], _, _, _, _ => rfl
  | pr :: ctx, a, b, u, v => by
      rw [liftAll_cons, lift1_lin, liftAll_lin sc ctx]; rfl

theorem dotN_lin (D : ℕ) (a b : ℝ) (u v x : ℕ → ℝ) :
    dotN D (fun j => a * u j + b * v j) x = a * dotN D u x + b * dotN D v x := by
  simp only [dotN, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

noncomputable def Fv (D : ℕ) (ctx : List (ℕ × ℕ)) (sc : ℕ → ℝ) (x : ℕ → ℝ) (α : ℕ → ℝ) : ℝ :=
  dotN D (liftAll ctx sc α) x

theorem Fv_lin (D : ℕ) (ctx : List (ℕ × ℕ)) (sc x : ℕ → ℝ) (a b : ℝ) (u v : ℕ → ℝ) :
    Fv D ctx sc x (fun j => a * u j + b * v j) = a * Fv D ctx sc x u + b * Fv D ctx sc x v := by
  simp only [Fv, liftAll_lin, dotN_lin]

theorem Fv_smul (D : ℕ) (ctx : List (ℕ × ℕ)) (sc x : ℕ → ℝ) (a : ℝ) (u : ℕ → ℝ) :
    Fv D ctx sc x (fun j => a * u j) = a * Fv D ctx sc x u := by
  have := Fv_lin D ctx sc x a 0 u u
  simp only [zero_mul, add_zero] at this
  exact this

theorem Fv_cons (D : ℕ) (pr : ℕ × ℕ) (ctx : List (ℕ × ℕ)) (sc x α : ℕ → ℝ) :
    Fv D (pr :: ctx) sc x α = Fv D ctx sc x (lift1 (sc pr.1) (sc pr.2) α) := rfl

theorem lift1_congr {n : ℕ} (l1 l2 : ℝ) {u u' : ℕ → ℝ} (h : ∀ i < n, u i = u' i) :
    ∀ j < n, lift1 l1 l2 u j = lift1 l1 l2 u' j := by
  intro j hj
  simp only [lift1]
  split_ifs with h0 h1
  · rw [h 0 (by omega)]
  · rw [h 0 (by omega)]
  · rw [h (j - 1) (by omega)]

theorem liftAll_congr_lt {n : ℕ} (sc : ℕ → ℝ) : ∀ (ctx : List (ℕ × ℕ)) {u u' : ℕ → ℝ},
    (∀ i < n, u i = u' i) → ∀ j < n, liftAll ctx sc u j = liftAll ctx sc u' j
  | [], _, _, h => h
  | pr :: ctx, u, u', h => by
      simp only [liftAll_cons]
      exact liftAll_congr_lt sc ctx (lift1_congr _ _ h)

theorem liftAll_congr_sc {sc sc' : ℕ → ℝ} : ∀ (ctx : List (ℕ × ℕ)),
    (∀ pr ∈ ctx, sc pr.1 = sc' pr.1 ∧ sc pr.2 = sc' pr.2) → liftAll ctx sc = liftAll ctx sc'
  | [], _ => rfl
  | pr :: ctx, h => by
      funext α
      simp only [liftAll_cons]
      rw [(h pr (by simp)).1, (h pr (by simp)).2,
        liftAll_congr_sc ctx fun q hq => h q (by simp [hq])]

theorem liftAll_ne {sc : ℕ → ℝ} : ∀ (ctx : List (ℕ × ℕ)), (∀ pr ∈ ctx, sc pr.1 ≠ 0 ∨ sc pr.2 ≠ 0) →
    ∀ {D : ℕ} {u : ℕ → ℝ}, (∃ j < D, u j ≠ 0) → ∃ j < D + ctx.length, liftAll ctx sc u j ≠ 0
  | [], _, _, _, h => by simpa [liftAll] using h
  | pr :: ctx, hc, D, u, ⟨j, hj, hu⟩ => by
      simp only [liftAll_cons, List.length_cons]
      have : ∃ j < D + 1, lift1 (sc pr.1) (sc pr.2) u j ≠ 0 := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          rcases hc pr (by simp) with h | h
          · exact ⟨0, by omega, by simp [lift1, h, hu]⟩
          · exact ⟨1, by omega, by simp [lift1, h, hu]⟩
        · refine ⟨j + 1, by omega, ?_⟩
          simp only [lift1]; rw [if_neg (by omega), if_neg (by omega)]; simpa using hu
      obtain ⟨j', hj', h'⟩ := liftAll_ne ctx (fun q hq => hc q (by simp [hq])) this
      exact ⟨j', by omega, h'⟩

theorem SignIs_one {t : ℝ} (h : 0 < t) : SignIs t 1 := Or.inl ⟨rfl, h⟩
theorem SignIs_neg {t : ℝ} (h : t < 0) : SignIs t (-1) := Or.inr ⟨rfl, h⟩

theorem SignIs_pos {t s : ℝ} (h : SignIs t s) (hs : s = 1) : 0 < t := by
  rcases h with ⟨_, h⟩ | ⟨h1, _⟩
  · exact h
  · rw [hs] at h1; norm_num at h1

theorem SignIs_negv {t s : ℝ} (h : SignIs t s) (hs : s = -1) : t < 0 := by
  rcases h with ⟨h1, _⟩ | ⟨_, h⟩
  · rw [hs] at h1; norm_num at h1
  · exact h

theorem SignIs_mul {t s : ℝ} (h : SignIs t s) : 0 < s * t := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> linarith

theorem SignIs_of_mul {t s : ℝ} (hs : s = 1 ∨ s = -1) (h : 0 < s * t) : SignIs t s := by
  rcases hs with rfl | rfl
  · exact Or.inl ⟨rfl, by linarith⟩
  · exact Or.inr ⟨rfl, by linarith⟩

def liftEx (qv l1 l2 : ℕ) : ℕ → Ex
  | 0 => .mul (.v l1) (.v qv)
  | 1 => .mul (.v l2) (.v qv)
  | j + 2 => .v (qv + j + 1)

def liftSets (qv l1 l2 : ℕ) : ℕ → RS
  | 0 => .skip
  | j + 1 => .seq (.set (qv + j) (liftEx qv l1 l2 j)) (liftSets qv l1 l2 j)

def initSets (qv : ℕ) : ℕ → RS
  | 0 => .skip
  | j + 1 => .seq (.set (qv + j) (.c (if j = 0 then 1 else 0))) (initSets qv j)

def rsSeqs : List RS → RS
  | [] => .skip
  | a :: l => .seq a (rsSeqs l)

def qBody (qv D : ℕ) (ctx : List (ℕ × ℕ)) : RS :=
  .seq (initSets qv D) (rsSeqs (ctx.map fun pr => liftSets qv pr.1 pr.2 D))

def e0 : ℕ → ℝ := fun j => if j = 0 then 1 else 0

def win (qv n : ℕ) (f : ℕ → ℝ) (sc : ℕ → ℝ) : ℕ → ℝ :=
  fun s => if qv ≤ s ∧ s < qv + n then f (s - qv) else sc s

theorem initSets_run (qv : ℕ) (r : Row) : ∀ (n : ℕ) (st : RSt),
    (initSets qv n).run r st = ⟨win qv n e0 st.sc, st.out, st.cur, st.r2⟩
  | 0, st => by
      cases st; simp only [initSets, RS.run]; congr 1; funext s; simp only [win]; rw [if_neg (by omega)]
  | n + 1, st => by
      simp only [initSets, RS.run]
      rw [initSets_run qv r n]
      congr 1
      funext s
      simp only [win, Function.update_apply, Ex.eval]
      by_cases h1 : qv ≤ s ∧ s < qv + n
      · rw [if_pos h1, if_pos ⟨h1.1, by omega⟩]
      · rw [if_neg h1]
        by_cases h2 : s = qv + n
        · subst h2; simp [e0]
        · rw [if_neg h2, if_neg (by omega)]

theorem liftSets_run (qv l1 l2 : ℕ) (r : Row) : ∀ (n : ℕ), (∀ j < n, l1 ≠ qv + j ∧ l2 ≠ qv + j) →
    ∀ (st : RSt), (liftSets qv l1 l2 n).run r st =
      ⟨win qv n (lift1 (st.sc l1) (st.sc l2) (fun j => st.sc (qv + j))) st.sc, st.out, st.cur, st.r2⟩
  | 0, _, st => by
      cases st; simp only [liftSets, RS.run]; congr 1; funext s; simp only [win]; rw [if_neg (by omega)]
  | n + 1, hl, st => by
      simp only [liftSets, RS.run]
      rw [liftSets_run qv l1 l2 r n (fun j hj => hl j (by omega))]
      congr 1
      have e1 : Function.update st.sc (qv + n) ((liftEx qv l1 l2 n).eval st.sc r st.r2) l1 = st.sc l1 := by
        rw [Function.update_apply, if_neg (hl n (by omega)).1]
      have e2 : Function.update st.sc (qv + n) ((liftEx qv l1 l2 n).eval st.sc r st.r2) l2 = st.sc l2 := by
        rw [Function.update_apply, if_neg (hl n (by omega)).2]
      simp only [e1, e2]
      funext s
      simp only [win]
      by_cases h1 : qv ≤ s ∧ s < qv + n
      · rw [if_pos h1, if_pos ⟨h1.1, by omega⟩]
        apply lift1_congr (n := n) _ _ _ _ (by omega)
        intro i hi
        rw [Function.update_apply, if_neg (by omega)]
      · rw [if_neg h1]
        by_cases h2 : s = qv + n
        · subst h2
          rw [Function.update_apply, if_pos rfl, if_pos ⟨by omega, by omega⟩]
          simp only [Nat.add_sub_cancel_left]
          rcases n with _ | _ | j
          · simp [liftEx, Ex.eval, lift1]
          · simp [liftEx, Ex.eval, lift1]
          · simp [liftEx, Ex.eval, lift1]
            ring_nf
        · rw [Function.update_apply, if_neg h2, if_neg (by omega)]

theorem lifts_run (qv n : ℕ) (r : Row) : ∀ (ctx : List (ℕ × ℕ)),
    (∀ pr ∈ ctx, ∀ j < n, pr.1 ≠ qv + j ∧ pr.2 ≠ qv + j) → ∀ (st : RSt),
    (rsSeqs (ctx.map fun pr => liftSets qv pr.1 pr.2 n)).run r st =
      ⟨win qv n (liftAll ctx st.sc (fun j => st.sc (qv + j))) st.sc, st.out, st.cur, st.r2⟩
  | [], _, st => by
      cases st with
      | mk sc out cur r2 =>
        simp only [List.map_nil, rsSeqs, RS.run]
        congr 1
        funext s; simp only [win]; split_ifs with h
        · simp only [liftAll, List.foldl_nil]; congr 1; omega
        · rfl
  | pr :: ctx, hc, st => by
      simp only [List.map_cons, rsSeqs, RS.run]
      rw [liftSets_run qv pr.1 pr.2 r n (hc pr (by simp)) st]
      rw [lifts_run qv n r ctx (fun q hq => hc q (by simp [hq]))]
      congr 1
      simp only
      have hsc : ∀ q ∈ ctx, win qv n (lift1 (st.sc pr.1) (st.sc pr.2) fun j => st.sc (qv + j)) st.sc q.1
          = st.sc q.1 ∧ win qv n (lift1 (st.sc pr.1) (st.sc pr.2) fun j => st.sc (qv + j)) st.sc q.2
          = st.sc q.2 := by
        intro q hq
        constructor
        · simp only [win]; rw [if_neg]; rintro ⟨h1, h2⟩
          exact (hc q (by simp [hq]) (q.1 - qv) (by omega)).1 (by omega)
        · simp only [win]; rw [if_neg]; rintro ⟨h1, h2⟩
          exact (hc q (by simp [hq]) (q.2 - qv) (by omega)).2 (by omega)
      rw [liftAll_congr_sc ctx hsc]
      funext s
      simp only [win]
      split_ifs with h
      · rw [liftAll_cons]
        apply liftAll_congr_lt (n := n) _ _ _ _ (by omega)
        intro i hi
        rw [if_pos ⟨by omega, by omega⟩]
        congr 1; omega
      · rfl

theorem qBody_run (qv n : ℕ) (ctx : List (ℕ × ℕ)) (r : Row)
    (hc : ∀ pr ∈ ctx, ∀ j < n, pr.1 ≠ qv + j ∧ pr.2 ≠ qv + j) (st : RSt) :
    (qBody qv n ctx).run r st = ⟨win qv n (liftAll ctx st.sc e0) st.sc, st.out, st.cur, st.r2⟩ := by
  simp only [qBody, RS.run]
  rw [initSets_run, lifts_run qv n r ctx hc]
  congr 1
  simp only
  have hsc : ∀ q ∈ ctx, win qv n e0 st.sc q.1 = st.sc q.1 ∧ win qv n e0 st.sc q.2 = st.sc q.2 := by
    intro q hq
    constructor
    · simp only [win]; rw [if_neg]; rintro ⟨h1, h2⟩
      exact (hc q hq (q.1 - qv) (by omega)).1 (by omega)
    · simp only [win]; rw [if_neg]; rintro ⟨h1, h2⟩
      exact (hc q hq (q.2 - qv) (by omega)).2 (by omega)
  rw [liftAll_congr_sc ctx hsc]
  funext s
  simp only [win]
  split_ifs with h
  · apply liftAll_congr_lt (n := n) _ _ _ _ (by omega)
    intro i hi
    rw [if_pos ⟨by omega, by omega⟩]
    congr 1; omega
  · rfl

theorem qBody_wf (W V Y : ℕ) (qv n : ℕ) (ctx : List (ℕ × ℕ)) : (qBody qv n ctx).wf W V Y none := by
  have h1 : ∀ m, (initSets qv m).wf W V Y none := by
    intro m; induction m with
    | zero => trivial
    | succ m ih => exact ⟨trivial, ih⟩
  have h2 : ∀ l1 l2 m, (liftSets qv l1 l2 m).wf W V Y none := by
    intro l1 l2 m; induction m with
    | zero => trivial
    | succ m ih =>
      refine ⟨?_, ih⟩
      rcases m with _ | _ | j <;> simp [RS.wf, liftEx, Ex.colLt]
  have h3 : ∀ l : List (ℕ × ℕ), (rsSeqs (l.map fun pr => liftSets qv pr.1 pr.2 n)).wf W V Y none := by
    intro l; induction l with
    | nil => trivial
    | cons a l ih => exact ⟨h2 _ _ _, ih⟩
  exact ⟨h1 n, h3 ctx⟩

theorem qBody_writes (qv n : ℕ) (ctx : List (ℕ × ℕ)) (s : ℕ) (h : (qBody qv n ctx).writes s) :
    qv ≤ s ∧ s < qv + n := by
  have h1 : ∀ m, (initSets qv m).writes s → qv ≤ s ∧ s < qv + m := by
    intro m; induction m with
    | zero => intro h; exact h.elim
    | succ m ih =>
      intro h; rcases h with h | h
      · simp only [RS.writes] at h; omega
      · have := ih h; omega
  have h2 : ∀ l1 l2 m, (liftSets qv l1 l2 m).writes s → qv ≤ s ∧ s < qv + m := by
    intro l1 l2 m; induction m with
    | zero => intro h; exact h.elim
    | succ m ih =>
      intro h; rcases h with h | h
      · simp only [RS.writes] at h; omega
      · have := ih h; omega
  have h3 : ∀ l : List (ℕ × ℕ), (rsSeqs (l.map fun pr => liftSets qv pr.1 pr.2 n)).writes s →
      qv ≤ s ∧ s < qv + n := by
    intro l; induction l with
    | nil => intro h; exact h.elim
    | cons a l ih =>
      intro h; rcases h with h | h
      · exact h2 _ _ _ h
      · exact ih h
  rcases h with h | h
  · exact h1 n h
  · exact h3 ctx h

end MegiddoLP.LL.MDS


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

abbrev Gen := ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → OS → ℕ → ℕ → ℕ → ℕ → ℕ → OS

structure Hyp (d S p b inV outV : ℕ) (ctx : List (ℕ × ℕ)) (orc : OS) (qv σv doneV θv Dtop : ℕ)
    (inp : ℤ → ℝ) (Inv : Env → Prop) (X : ℝ → Set (ℕ → ℝ)) (Ko : ℕ) : Prop where
  hD : ctx.length + d = Dtop
  hin : inV < b
  hout : outV < b
  hq : qv + Dtop < b
  hσ : σv < b
  hdone : doneV < b
  hθ : θv < b
  hctx : ∀ pr ∈ ctx, pr.1 < b ∧ pr.2 < b
  hio : inV ≠ outV
  hqd : ∀ s, (qv ≤ s ∧ s ≤ qv + Dtop) → s ≠ inV ∧ s ≠ outV ∧ s ≠ σv ∧ s ≠ doneV ∧ s ≠ θv ∧
      ∀ pr ∈ ctx, s ≠ pr.1 ∧ s ≠ pr.2
  hoσ : outV ≠ σv
  hod : outV ≠ doneV
  hoθ : outV ≠ θv
  hoc : ∀ pr ∈ ctx, outV ≠ pr.1 ∧ outV ≠ pr.2
  horc : ∀ s, orc.writes s → ¬ (b ≤ s ∧ s < b + S) ∧ s ≠ inV ∧ s ≠ outV ∧
      (∀ pr ∈ ctx, s ≠ pr.1 ∧ s ≠ pr.2) ∧ ¬ (qv ≤ s ∧ s ≤ qv + Dtop)
  hO : OracleOK inp orc Dtop qv σv doneV θv Inv X Ko
  hInv : ∀ E E', Inv E → (∀ s, ¬ ((b ≤ s ∧ s < b + S) ∨ s = outV ∨ (qv ≤ s ∧ s ≤ qv + Dtop)) →
      E'.sc s = E.sc s ∧ E'.ls s = E.ls s) → Inv E'

def Concl (d p : ℕ) (P : OS) (inp : ℤ → ℝ) (Inv : Env → Prop) (X : ℝ → Set (ℕ → ℝ))
    (inV outV doneV θv Dtop : ℕ) (ctx : List (ℕ × ℕ)) (Cp Ap Ko : ℕ) (E : Env) : Prop :=
  ∃ E' c, LExec inp P E E' c ∧ c ≤ Cp * ((E.ls inV).length + 1) + Ap * Ko ∧ Inv E' ∧
    ((E'.ls outV).map (trunc (d + 1 + p))).Perm ((E.ls inV).map (trunc (d + 1 + p))) ∧
    (E.sc doneV ≠ 0 → E'.sc doneV ≠ 0) ∧
    (E'.sc doneV = 0 → E'.sc θv ≤ E.sc θv ∧ ((X (E.sc θv)).Nonempty → (X (E'.sc θv)).Nonempty) ∧
      MDSOut d p Dtop (liftAll ctx E.sc) (X (E'.sc θv)) (E.ls inV) (E'.ls outV))

structure LvOK (d : ℕ) (g : Gen) (sz w C A : ℕ → ℕ) : Prop where
  wf : ∀ p b inV outV ctx orc qv σv doneV θv Dtop W V, w p ≤ W → b + sz p ≤ V →
    inV < V → outV < V → orc.wf W V → (g p b inV outV ctx orc qv σv doneV θv Dtop).wf W V
  writes : ∀ p b inV outV ctx orc qv σv doneV θv Dtop s,
    (g p b inV outV ctx orc qv σv doneV θv Dtop).writes s →
      (b ≤ s ∧ s < b + sz p) ∨ s = outV ∨ (qv ≤ s ∧ s ≤ qv + Dtop) ∨ orc.writes s
  spec : ∀ p b inV outV ctx orc qv σv doneV θv Dtop inp Inv X Ko,
    Hyp d (sz p) p b inV outV ctx orc qv σv doneV θv Dtop inp Inv X Ko →
    ∀ E, Inv E → (∀ r ∈ E.ls inV, ∃ j < d, r j ≠ 0) → (∀ pr ∈ ctx, E.sc pr.1 ≠ 0 ∨ E.sc pr.2 ≠ 0) →
    Concl d p (g p b inV outV ctx orc qv σv doneV θv Dtop) inp Inv X inV outV doneV θv Dtop ctx
      (C p) (A p) Ko E

def cols (a k : ℕ) : List Ex := (List.range k).map fun j => .col (a + j)

def cols2 (a k : ℕ) : List Ex := (List.range k).map fun j => .col2 (a + j)

theorem mkRow_append (l1 l2 : List ℝ) (j : ℕ) :
    mkRow (l1 ++ l2) j = if j < l1.length then mkRow l1 j else mkRow l2 (j - l1.length) := by
  simp only [mkRow]
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : l1.length ≤ j)]

theorem mkRow_range (k : ℕ) (f : ℕ → ℝ) (j : ℕ) :
    mkRow ((List.range k).map f) j = if j < k then f j else 0 := by
  simp only [mkRow]
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, show k ≤ j by omega]

theorem mkRow_single (x : ℝ) (j : ℕ) : mkRow [x] j = if j = 0 then x else 0 := by
  rcases j with _ | j <;> simp [mkRow]

theorem cols_eval (sc : ℕ → ℝ) (r r2 : Row) (a k : ℕ) :
    (cols a k).map (Ex.eval sc r r2) = (List.range k).map fun j => r (a + j) := by
  simp [cols, Ex.eval]

theorem cols2_eval (sc : ℕ → ℝ) (r r2 : Row) (a k : ℕ) :
    (cols2 a k).map (Ex.eval sc r r2) = (List.range k).map fun j => r2 (a + j) := by
  simp [cols2, Ex.eval]

@[simp] theorem cols_length (a k : ℕ) : (cols a k).length = k := by simp [cols]
@[simp] theorem cols2_length (a k : ℕ) : (cols2 a k).length = k := by simp [cols2]

noncomputable def ext (n : ℕ) (r : Row) (s : ℝ) : Row := fun j => if j < n then r j else if j = n then s else 0

theorem mkRow_ext (sc : ℕ → ℝ) (r r2 : Row) (n : ℕ) (s : ℝ) :
    mkRow ((cols 0 n ++ [Ex.c s]).map (Ex.eval sc r r2)) = ext n r s := by
  funext j
  rw [List.map_append, mkRow_append, cols_eval]
  simp only [List.length_map, List.length_range, mkRow_range, zero_add, ext, List.map_cons,
    List.map_nil, mkRow_single, Ex.eval]
  split_ifs <;> first | rfl | omega

theorem trunc_ext (n : ℕ) (r : Row) (s : ℝ) : trunc n (ext n r s) = trunc n r := by
  funext j; simp only [trunc, ext]; split_ifs <;> rfl

theorem trunc_ext_le {m n : ℕ} (h : m ≤ n) (r : Row) (s : ℝ) : trunc m (ext n r s) = trunc m r := by
  funext j; simp only [trunc, ext]; split_ifs <;> first | rfl | omega

theorem ext_at (n : ℕ) (r : Row) (s : ℝ) : ext n r s n = s := by simp [ext]

theorem ext_lt {n j : ℕ} (h : j < n) (r : Row) (s : ℝ) : ext n r s j = r j := by simp [ext, h]

noncomputable def nset (n : ℕ) (l : List Row) : ℕ := (l.filter fun o => decide (o n ≠ 0)).length

theorem nset_append (n : ℕ) (l l' : List Row) : nset n (l ++ l') = nset n l + nset n l' := by
  simp [nset, List.filter_append]

theorem nset_le (n : ℕ) (l : List Row) : nset n l ≤ l.length := List.length_filter_le _ _

theorem trunc_trunc {m n : ℕ} (h : m ≤ n) (r : Row) : trunc m (trunc n r) = trunc m r := by
  funext j; simp only [trunc]; split_ifs <;> first | rfl | omega

def Ag (S : ℕ → Prop) (E E' : Env) : Prop := ∀ s, ¬ S s → E'.sc s = E.sc s ∧ E'.ls s = E.ls s

theorem Ag.refl (S : ℕ → Prop) (E : Env) : Ag S E E := fun _ _ => ⟨rfl, rfl⟩

theorem Ag.trans {S : ℕ → Prop} {E1 E2 E3 : Env} (h1 : Ag S E1 E2) (h2 : Ag S E2 E3) : Ag S E1 E3 :=
  fun s hs => ⟨(h2 s hs).1.trans (h1 s hs).1, (h2 s hs).2.trans (h1 s hs).2⟩

theorem Ag.mono {S S' : ℕ → Prop} {E E' : Env} (hS : ∀ s, S s → S' s) (h : Ag S E E') : Ag S' E E' :=
  fun s hs => h s fun h' => hs (hS s h')

theorem ag_exec {inp : ℤ → ℝ} {P : OS} {E E' : Env} {c : ℕ} (h : LExec inp P E E' c) :
    Ag P.writes E E' := fun s hs => LExec.frame h s hs

theorem ex_clear (inp : ℤ → ℝ) (E : Env) (L : ℕ) : ∃ E', LExec inp (.clear L) E E' 1 ∧
    E'.sc = E.sc ∧ E'.ls L = [] ∧ ∀ L', L' ≠ L → E'.ls L' = E.ls L' :=
  ⟨_, LExec.clear, rfl, by simp, fun L' h => by simp [h]⟩

theorem ex_set (inp : ℤ → ℝ) (E : Env) (s : ℕ) (e : Ex) : ∃ E', LExec inp (.set s e) E E' 1 ∧
    E'.sc s = e.evalO E.sc ∧ (∀ t, t ≠ s → E'.sc t = E.sc t) ∧ E'.ls = E.ls :=
  ⟨_, LExec.set, by simp, fun t h => by simp [h], rfl⟩

theorem ex_scan (inp : ℤ → ℝ) {K : ℕ → Prop} (body : RS) (hg : rsGood K body) (E : Env) (Y : ℕ) :
    ∃ E', LExec inp (.scan Y none body) E E' ((E.ls Y).length + 1) ∧
      (∀ s, E'.sc s = E.sc s + ((((E.ls Y).map fun r => rsInc E.sc r (fun _ => 0) body s).sum : ℕ) : ℝ)) ∧
      ∀ L, E'.ls L = E.ls L ++ (E.ls Y).flatMap (fun r => rsEm E.sc r (fun _ => 0) body L) := by
  refine ⟨_, LExec.scan, ?_, ?_⟩
  · intro s; rw [scanEnv_good body hg]
  · intro L; rw [scanEnv_good body hg]

theorem ex_sscan (inp : ℤ → ℝ) {K : ℕ → Prop} (body : RS) (hg : rsGood K body) (E : Env) (Y : ℕ)
    (hY : Y ∉ rsTg body) :
    ∃ E', LExec inp (sscan Y none body) E E' ((E.ls Y).length + 1) ∧
      (∀ s, E'.sc s = E.sc s + ((((E.ls Y).map fun r => rsInc E.sc r (fun _ => 0) body s).sum : ℕ) : ℝ)) ∧
      ∀ L, E'.ls L = E.ls L ++ (E.ls Y).flatMap (fun r => rsEm E.sc r (fun _ => 0) body L) := by
  rw [sscan_eq hY (by simp)]
  exact ex_scan inp body hg E Y

theorem rsEm_nil {sc : ℕ → ℝ} {r r2 : Row} : ∀ (body : RS) (L : ℕ), L ∉ rsTg body → rsEm sc r r2 body L = []
  | .skip, _, _ => rfl
  | .seq a b, L, h => by
      simp only [rsTg, List.mem_append, not_or] at h
      simp [rsEm, rsEm_nil a L h.1, rsEm_nil b L h.2]
  | .set _ _, _, _ => rfl
  | .ite _ a b, L, h => by
      simp only [rsTg, List.mem_append, not_or] at h
      simp [rsEm, rsEm_nil a L h.1, rsEm_nil b L h.2]
  | .emit L' _, L, h => by
      simp only [rsTg, List.mem_singleton] at h
      simp [rsEm, h]
  | .next _ _, _, _ => rfl

theorem rsInc_zero {K : ℕ → Prop} (body : RS) (hg : rsGood K body) (sc : ℕ → ℝ) (r r2 : Row) (s : ℕ)
    (hs : ¬ K s) : rsInc sc r r2 body s = 0 := by
  by_contra h; exact hs (rsInc_K body hg sc r r2 s h)

theorem sum_zero_of {l : List Row} {f : Row → ℕ} (h : ∀ r, f r = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a, ih]

theorem flatMap_nil_of {l : List Row} {f : Row → List Row} (h : ∀ r, f r = []) : l.flatMap f = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a, ih]

end MegiddoLP.LL.MDS


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

theorem Bc_pos : ∀ d, 0 < Bc d
  | 0 => by simp [Bc]
  | 1 => by simp [Bc]
  | d + 2 => by
      have := Bc_pos (d + 1)
      simp only [Bc]; positivity

theorem exists_of_nset {n : ℕ} {l : List Row} (h : 0 < nset n l) : ∃ o ∈ l, o n ≠ 0 := by
  unfold nset at h
  obtain ⟨o, ho⟩ := List.exists_mem_of_length_pos h
  rw [List.mem_filter] at ho
  exact ⟨o, ho.1, by simpa using ho.2⟩

theorem last_of_ex {d : ℕ} {ins outs : List Row} {n : ℕ}
    (h : Bc d * (ins.length : ℝ) ≤ (nset n outs : ℝ)) : ins ≠ [] → ∃ o ∈ outs, o n ≠ 0 := by
  intro hne
  apply exists_of_nset
  have h1 : (0 : ℝ) < ins.length := by
    have := List.length_pos_of_ne_nil hne; exact_mod_cast this
  have h2 := mul_pos (Bc_pos d) h1
  have : (0 : ℝ) < nset n outs := lt_of_lt_of_le h2 h
  exact_mod_cast this

def emitS (L n : ℕ) (s : ℝ) : RS := .emit L (cols 0 n ++ [.c s])

def signBody1 (n outV σv t : ℕ) : RS :=
  .ite (.v σv)
    (.ite (.sub (.v t) (.div (.col 1) (.col 0)))
      (.ite (.col 0) (emitS outV n 1) (emitS outV n (-1))) (emitS outV n 0))
    (.ite (.sub (.div (.col 1) (.col 0)) (.v t))
      (.ite (.col 0) (emitS outV n (-1)) (emitS outV n 1)) (emitS outV n 0))

noncomputable def sv1' (σ t r0 r1 : ℝ) : ℝ :=
  if σ ≤ 0 then (if t - r1 / r0 ≤ 0 then (if r0 ≤ 0 then 1 else -1) else 0)
  else (if r1 / r0 - t ≤ 0 then (if r0 ≤ 0 then -1 else 1) else 0)

theorem em_signBody1 (n outV σv t : ℕ) (sc : ℕ → ℝ) (r r2 : Row) :
    rsEm sc r r2 (signBody1 n outV σv t) outV = [ext n r (sv1' (sc σv) (sc t) (r 0) (r 1))] := by
  simp only [signBody1, rsEm, emitS, if_true, mkRow_ext, sv1', Ex.eval]
  split_ifs <;> rfl

theorem exNR_false : ∀ e : Ex, exNR (fun _ => False) e
  | .c _ => trivial
  | .v _ => id
  | .col _ => trivial
  | .col2 _ => trivial
  | .add a b => ⟨exNR_false a, exNR_false b⟩
  | .sub a b => ⟨exNR_false a, exNR_false b⟩
  | .mul a b => ⟨exNR_false a, exNR_false b⟩
  | .div a b => ⟨exNR_false a, exNR_false b⟩

theorem good_signBody1 (n outV σv t : ℕ) : rsGood (fun _ => False) (signBody1 n outV σv t) := by
  simp [signBody1, rsGood, emitS, exNR_false]

theorem emitS_W {W L n : ℕ} {s : ℝ} (h : n + 1 ≤ W) : rsW W (emitS L n s) := by
  refine ⟨by simp; omega, ?_⟩
  intro e he
  simp only [cols, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at he
  rcases he with ⟨j, hj, rfl⟩ | rfl
  · show 0 + j < W; omega
  · trivial

theorem sv1'_vals (σ t r0 r1 : ℝ) : sv1' σ t r0 r1 = 0 ∨ sv1' σ t r0 r1 = 1 ∨ sv1' σ t r0 r1 = -1 := by
  unfold sv1'; split_ifs <;> simp

theorem sv1'_sign {σ t r0 r1 F : ℝ} (h0 : r0 ≠ 0) (hσ : σ = 1 ∨ σ = -1) (hS : SignIs (F - t) σ)
    (hne : sv1' σ t r0 r1 ≠ 0) : SignIs (r0 * F - r1) (sv1' σ t r0 r1) := by
  have e : r0 * F - r1 = r0 * (F - r1 / r0) := by field_simp
  rw [e]
  unfold sv1' at hne ⊢
  rcases hσ with rfl | rfl
  · have hF := SignIs_pos hS rfl
    rw [if_neg (by norm_num)] at hne ⊢
    split_ifs at hne ⊢ with h1 h2
    · apply SignIs_neg
      have : r0 < 0 := lt_of_le_of_ne h2 h0
      have : 0 < F - r1 / r0 := by linarith
      nlinarith
    · apply SignIs_one
      have : 0 < r0 := lt_of_not_ge h2
      have : 0 < F - r1 / r0 := by linarith
      positivity
    · exact absurd rfl hne
  · have hF := SignIs_negv hS rfl
    rw [if_pos (by norm_num)] at hne ⊢
    split_ifs at hne ⊢ with h1 h2
    · apply SignIs_one
      have : r0 < 0 := lt_of_le_of_ne h2 h0
      have : F - r1 / r0 < 0 := by linarith
      nlinarith
    · apply SignIs_neg
      have : 0 < r0 := lt_of_not_ge h2
      have : F - r1 / r0 < 0 := by linarith
      nlinarith
    · exact absurd rfl hne

def cntBody (T b : ℕ) : RS := .seq (.emit T [.div (.col 1) (.col 0)]) (.set b (.add (.v b) (.c 1)))

noncomputable def leaf : Gen := fun p b inV outV ctx orc qv σv _doneV _θv Dtop =>
  oseqs [.clear outV, .clear (b + 4), .set b (.c 0), sscan inV none (cntBody (b + 4) b),
    .ite (.v b) .skip (oseqs [halfUp (b + 1) b, selG (b + 5) (b + 4) (b + 1) (b + 2),
      .set (b + 3) (.c 1), .scanLast inV (b + 3) none (qBody qv Dtop ctx),
      .set (qv + Dtop) (.v (b + 2)), orc, sscan inV none (signBody1 (1 + 1 + p) outV σv (b + 2))])]

noncomputable def szL (_p : ℕ) : ℕ := szS + 5
noncomputable def wL (p : ℕ) : ℕ := wS + p + 3
noncomputable def CL (_p : ℕ) : ℕ := CS + 20
def AL (_p : ℕ) : ℕ := 1

theorem leaf_wf : ∀ p b inV outV ctx orc qv σv doneV θv Dtop W V, wL p ≤ W → b + szL p ≤ V →
    inV < V → outV < V → orc.wf W V → (leaf p b inV outV ctx orc qv σv doneV θv Dtop).wf W V := by
  intro p b inV outV ctx orc qv σv doneV θv Dtop W V hW hV hi ho horc
  simp only [wL, szL] at hW hV
  apply oseqs_wf
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨ho, show b + 4 < V by omega, trivial, ?_, trivial, trivial, ?_⟩
  · apply sscan_wf hi (by simp)
    · simp [cntBody, rsW, Ex.colLt]; omega
    · simp [cntBody, rsTg]; omega
  · apply oseqs_wf
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨halfUp_wf _ _, selOK.wf W V (b + 5) (b + 4) (b + 1) (b + 2) (by omega) (by omega)
      (by omega), trivial, ⟨hi, by simp, qBody_wf W V inV qv Dtop ctx⟩, trivial, horc, ?_⟩
    apply sscan_wf hi (by simp)
    · have := fun s : ℝ => emitS_W (W := W) (L := outV) (n := 1 + 1 + p) (s := s)
      simp only [signBody1, rsW, Ex.colLt]
      refine ⟨trivial, ⟨⟨trivial, by omega, by omega⟩, ⟨by omega, ?_, ?_⟩, ?_⟩,
        ⟨⟨⟨by omega, by omega⟩, trivial⟩, ⟨by omega, ?_, ?_⟩, ?_⟩⟩ <;> exact this _ (by omega)
    · simp [signBody1, emitS, rsTg]; exact ho

theorem leaf_writes : ∀ p b inV outV ctx orc qv σv doneV θv Dtop s,
    (leaf p b inV outV ctx orc qv σv doneV θv Dtop).writes s →
      (b ≤ s ∧ s < b + szL p) ∨ s = outV ∨ (qv ≤ s ∧ s ≤ qv + Dtop) ∨ orc.writes s := by
  intro p b inV outV ctx orc qv σv doneV θv Dtop s h
  simp only [szL]
  obtain ⟨a, ha, hs⟩ := oseqs_writes _ s h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl hs)
  · left; simp only [OS.writes] at hs; omega
  · left; simp only [OS.writes] at hs; omega
  · have := sscan_writes hs
    simp only [cntBody, RS.writes] at this; left; omega
  · rcases hs with hs | hs
    · exact hs.elim
    obtain ⟨a', ha', hs'⟩ := oseqs_writes _ s hs
    clear hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := halfUp_writes hs'; left; omega
    · have := selOK.writes _ _ _ _ s hs'; left; omega
    · left; simp only [OS.writes] at hs'; omega
    · have := qBody_writes qv Dtop ctx s hs'; right; right; left; omega
    · right; right; left; simp only [OS.writes] at hs'; omega
    · exact Or.inr (Or.inr (Or.inr hs'))
    · have := sscan_writes hs'
      simp only [signBody1, emitS, RS.writes] at this
      right; left; tauto

end MegiddoLP.LL.MDS


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

theorem nset_map (n : ℕ) (rows : List Row) (f : Row → Row) :
    nset n (rows.map f) = (rows.filter fun r => decide (f r n ≠ 0)).length := by
  simp only [nset, List.filter_map, List.length_map]; rfl

theorem trunc1_eq (r : Row) : trunc 1 r = fun j => r 0 * e0 j := by
  funext j; rcases j with _ | j <;> simp [trunc, e0]

theorem sv1'_pos_ne (t r0 r1 : ℝ) : sv1' 1 t r0 r1 ≠ 0 ↔ r1 / r0 ≤ t := by
  unfold sv1'; rw [if_neg (by norm_num)]
  by_cases h1 : r1 / r0 - t ≤ 0
  · rw [if_pos h1]; constructor
    · intro; linarith
    · intro; split_ifs <;> norm_num
  · rw [if_neg h1]; constructor
    · intro h; exact absurd rfl h
    · intro; linarith

theorem sv1'_neg_ne (t r0 r1 : ℝ) : sv1' (-1) t r0 r1 ≠ 0 ↔ t ≤ r1 / r0 := by
  unfold sv1'; rw [if_pos (by norm_num)]
  by_cases h1 : t - r1 / r0 ≤ 0
  · rw [if_pos h1]; constructor
    · intro; linarith
    · intro; split_ifs <;> norm_num
  · rw [if_neg h1]; constructor
    · intro h; exact absurd rfl h
    · intro; linarith

theorem leaf_out (p Dtop : ℕ) (Λ : (ℕ → ℝ) → (ℕ → ℝ)) (Xs : Set (ℕ → ℝ)) (rows : List Row)
    (σ t : ℝ) (hr0 : ∀ r ∈ rows, r 0 ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    (hS : ∀ x ∈ Xs, SignIs (dotN Dtop (Λ e0) x - t) σ)
    (hlin : ∀ (x : ℕ → ℝ) (r : Row), dotN Dtop (Λ (trunc 1 r)) x = r 0 * dotN Dtop (Λ e0) x)
    (hK : IsKth (rows.map fun r => r 1 / r 0) ((rows.length + 1) / 2) t) :
    MDSOut 1 p Dtop Λ Xs rows (rows.map fun r => ext (1 + 1 + p) r (sv1' σ t (r 0) (r 1))) := by
  have H3 : Bc 1 * (rows.length : ℝ) ≤
      (nset (1 + 1 + p) (rows.map fun r => ext (1 + 1 + p) r (sv1' σ t (r 0) (r 1))) : ℝ) := by
    rw [nset_map]
    simp only [ext_at]
    obtain ⟨_, hlt, hle⟩ := hK
    simp only [List.filter_map, List.length_map] at hlt hle
    set N := rows.length
    have hsplit := List.length_eq_length_filter_add (l := rows)
      (fun r => decide (r 1 / r 0 < t))
    rcases hσ with rfl | rfl
    · have : rows.filter (fun r => decide (sv1' 1 t (r 0) (r 1) ≠ 0)) =
          rows.filter ((fun y => decide (y ≤ t)) ∘ fun r => r 1 / r 0) := by
        apply List.filter_congr
        intro r _
        simp only [Function.comp]
        exact decide_eq_decide.mpr (sv1'_pos_ne _ _ _)
      rw [this]
      have h2 : (N : ℝ) ≤ 2 * ((N + 1) / 2 : ℕ) := by exact_mod_cast (by omega : N ≤ 2 * ((N + 1) / 2))
      have h3 : (((N + 1) / 2 : ℕ) : ℝ) ≤
          ((rows.filter ((fun y => decide (y ≤ t)) ∘ fun r => r 1 / r 0)).length : ℝ) := by
        exact_mod_cast hle
      simp only [Bc]; linarith
    · have : rows.filter (fun r => decide (sv1' (-1) t (r 0) (r 1) ≠ 0)) =
          rows.filter (fun r => !decide (r 1 / r 0 < t)) := by
        apply List.filter_congr
        intro r _
        by_cases h : r 1 / r 0 < t
        · simp only [h, decide_true, Bool.not_true, decide_eq_false_iff_not, not_not]
          by_contra h'; have := (sv1'_neg_ne t (r 0) (r 1)).mp h'; linarith
        · simp only [h, decide_false, Bool.not_false, decide_eq_true_eq]
          exact (sv1'_neg_ne t (r 0) (r 1)).mpr (by linarith)
      rw [this]
      have hlt' : (rows.filter (fun r => decide (r 1 / r 0 < t))).length < (N + 1) / 2 := hlt
      have h4 : N ≤ 2 * (rows.filter (fun r => !decide (r 1 / r 0 < t))).length := by omega
      have h5 : (N : ℝ) ≤ 2 * ((rows.filter (fun r => !decide (r 1 / r 0 < t))).length : ℝ) := by
        exact_mod_cast h4
      simp only [Bc]; linarith
  refine ⟨?_, ?_, H3, last_of_ex H3⟩
  · rw [List.map_map]
    have : (trunc (1 + 1 + p) ∘ fun r => ext (1 + 1 + p) r (sv1' σ t (r 0) (r 1))) = trunc (1 + 1 + p) := by
      funext r; simp [trunc_ext]
    rw [this]
  · intro o ho hne
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ho
    rw [ext_at] at hne ⊢
    refine ⟨by rcases sv1'_vals σ t (r 0) (r 1) with h | h | h <;> simp_all, fun x hx => ?_⟩
    rw [trunc_ext_le (by omega), ext_lt (by omega), hlin]
    exact sv1'_sign (hr0 r hr) hσ (hS x hx) hne

theorem scanEnv_single (E : Env) (body : RS) (r : Row) :
    scanEnv E none body [r] = ⟨(body.run r ⟨E.sc, E.ls, [], fun _ => 0⟩).sc,
      (body.run r ⟨E.sc, E.ls, [], fun _ => 0⟩).out⟩ := rfl

theorem leaf_spec : ∀ p b inV outV ctx orc qv σv doneV θv Dtop inp Inv X Ko,
    Hyp 1 (szL p) p b inV outV ctx orc qv σv doneV θv Dtop inp Inv X Ko →
    ∀ E, Inv E → (∀ r ∈ E.ls inV, ∃ j < 1, r j ≠ 0) → (∀ pr ∈ ctx, E.sc pr.1 ≠ 0 ∨ E.sc pr.2 ≠ 0) →
    Concl 1 p (leaf p b inV outV ctx orc qv σv doneV θv Dtop) inp Inv X inV outV doneV θv Dtop ctx
      (CL p) (AL p) Ko E := by
  intro p b inV outV ctx orc qv σv doneV θv Dtop inp Inv X Ko H E hI0 hnz hctx
  have hszL : szL p = szS + 5 := rfl
  have hin := H.hin; have hout := H.hout; have hq := H.hq; have hσ := H.hσ
  have hdone := H.hdone; have hθ := H.hθ; have hio := H.hio
  have hr0 : ∀ r ∈ E.ls inV, r 0 ≠ 0 := fun r hr => by
    obtain ⟨j, hj, h⟩ := hnz r hr
    obtain rfl : j = 0 := by omega
    exact h

  let S : ℕ → Prop := fun s => (b ≤ s ∧ s < b + szL p) ∨ s = outV ∨ (qv ≤ s ∧ s ≤ qv + Dtop)
  have nSin : ¬ S inV := by
    rintro (h | h | h)
    · omega
    · exact hio h
    · exact (H.hqd inV h).1 rfl
  have nSdone : ¬ S doneV := by
    rintro (h | h | h)
    · omega
    · exact H.hod h.symm
    · exact (H.hqd doneV h).2.2.2.1 rfl
  have nSθ : ¬ S θv := by
    rintro (h | h | h)
    · omega
    · exact H.hoθ h.symm
    · exact (H.hqd θv h).2.2.2.2.1 rfl
  have nSσ : ¬ S σv := by
    rintro (h | h | h)
    · omega
    · exact H.hoσ h.symm
    · exact (H.hqd σv h).2.2.1 rfl
  have nSc : ∀ pr ∈ ctx, ¬ S pr.1 ∧ ¬ S pr.2 := by
    intro pr hpr
    have h1 := H.hctx pr hpr
    have h2 := H.hoc pr hpr
    constructor
    · rintro (h | h | h)
      · omega
      · exact h2.1 h.symm
      · exact ((H.hqd _ h).2.2.2.2.2 pr hpr).1 rfl
    · rintro (h | h | h)
      · omega
      · exact h2.2 h.symm
      · exact ((H.hqd _ h).2.2.2.2.2 pr hpr).2 rfl

  obtain ⟨E1, h1, h1sc, h1o, h1l⟩ := ex_clear inp E outV
  obtain ⟨E2, h2, h2sc, h2T, h2l⟩ := ex_clear inp E1 (b + 4)
  obtain ⟨E3, h3, h3b, h3o, h3l⟩ := ex_set inp E2 b (.c 0)
  have hg1 : rsGood (fun s => s = b) (cntBody (b + 4) b) := by simp [cntBody, rsGood, exNR]
  obtain ⟨E4, h4, h4sc, h4ls⟩ := ex_sscan inp _ hg1 E3 inV (by simp [cntBody, rsTg]; omega)
  have hE3in : E3.ls inV = E.ls inV := by rw [h3l, h2l _ (by omega), h1l _ hio]
  set rows := E.ls inV with hrows
  obtain ⟨N, hN⟩ : ∃ N, N = rows.length := ⟨_, rfl⟩
  have inc1 : ∀ sc r r2 s, rsInc sc r r2 (cntBody (b + 4) b) s = if s = b then 1 else 0 := by
    intro sc r r2 s; simp [cntBody, rsInc]
  have em1 : ∀ sc r r2 L, rsEm sc r r2 (cntBody (b + 4) b) L =
      if L = b + 4 then [mkRow [r 1 / r 0]] else [] := by
    intro sc r r2 L; simp [cntBody, rsEm, Ex.eval]
  have e4b : E4.sc b = N := by
    rw [h4sc, h3b, hE3in, hN]; simp [inc1, Ex.evalO, Ex.eval]
  have e4s : ∀ s, s ≠ b → E4.sc s = E.sc s := by
    intro s hs; rw [h4sc, h3o s hs, h2sc, h1sc]; simp [inc1, hs]
  have e4T : E4.ls (b + 4) = rows.map fun r => mkRow [r 1 / r 0] := by
    rw [h4ls, hE3in, h3l, h2T]; simp [em1, List.map_eq_flatMap]
  have e4l : ∀ L, L ≠ b + 4 → E4.ls L = E3.ls L := by
    intro L hL; rw [h4ls]; simp [em1, hL]
  have e4o : E4.ls outV = [] := by
    rw [e4l _ (by omega), h3l, h2l _ (by omega), h1o]
  have ag4 : Ag S E E4 := by
    intro s hs
    have hb : s ≠ b := fun h => hs (Or.inl (by omega))
    have hT : s ≠ b + 4 := fun h => hs (Or.inl (by omega))
    have ho : s ≠ outV := fun h => hs (Or.inr (Or.inl h))
    exact ⟨e4s s hb, by rw [e4l s hT, h3l, h2l s hT, h1l s ho]⟩
  have hc1 : CL p = CS + 20 := rfl
  have ha1 : AL p = 1 := rfl
  unfold Concl
  by_cases hN0 : N = 0
  ·
    have hrows0 : rows = [] := List.eq_nil_of_length_eq_zero (hN ▸ hN0)
    refine ⟨E4, _, LExec.seq h1 (LExec.seq h2 (LExec.seq h3 (LExec.seq h4
      (LExec.seq (LExec.iteT ?_ LExec.skip) LExec.skip)))), ?_, H.hInv E E4 hI0 ag4, ?_, ?_, ?_⟩
    · simp [Ex.evalO, Ex.eval, e4b, hN0]
    · rw [hE3in, hc1, ha1, ← hN, hN0]; omega
    · rw [e4o, ← hrows, hrows0]
    · intro h; rwa [(ag4 doneV nSdone).1]
    · intro _
      rw [(ag4 θv nSθ).1]
      refine ⟨le_rfl, id, ?_⟩
      rw [e4o, ← hrows, hrows0]
      refine ⟨by simp, by simp, by simp, by simp⟩

  have hpos : 0 < N := Nat.pos_of_ne_zero hN0
  obtain ⟨c5, h5, hc5⟩ := halfUp_run inp (k := b + 1) (m := b) (by omega) E4 N e4b
  set E5 : Env := ⟨Function.update E4.sc (b + 1) (((N + 1) / 2 : ℕ) : ℝ), E4.ls⟩ with hE5
  have e5T : (E5.ls (b + 4)).length = N := by simp [hE5, e4T, hN]
  obtain ⟨E6, c6, h6, hc6, hK⟩ := selOK.spec inp E5 (b + 5) (b + 4) (b + 1) (b + 2) ((N + 1) / 2)
    (by omega) (by omega) (by omega) (by simp [hE5]) (by omega) (by rw [e5T]; omega)
  rw [e5T] at hc6
  have ag6 : Ag (fun s => (b + 5 ≤ s ∧ s < b + 5 + szS) ∨ s = b + 2) E5 E6 :=
    (ag_exec h6).mono fun s hs => selOK.writes _ _ _ _ s hs
  obtain ⟨E7, h7, h7a, h7s, h7l⟩ := ex_set inp E6 (b + 3) (.c 1)
  have hE7in : E7.ls inV = rows := by
    rw [h7l, (ag6 inV (by omega)).2]; simp [hE5]; rw [e4l _ (by omega), hE3in]
  obtain ⟨r, hr⟩ : ∃ r, rows.drop (N - 1) = [r] :=
    List.length_eq_one_iff.mp (by simp; omega)
  have hqc : ∀ pr ∈ ctx, ∀ j < Dtop, pr.1 ≠ qv + j ∧ pr.2 ≠ qv + j := by
    intro pr hpr j hj
    have := (H.hqd (qv + j) ⟨by omega, by omega⟩).2.2.2.2.2 pr hpr
    exact ⟨this.1.symm, this.2.symm⟩
  have h8 : LExec inp (.scanLast inV (b + 3) none (qBody qv Dtop ctx)) E7
      (scanEnv E7 none (qBody qv Dtop ctx) [r]) (1 + 1) := by
    have := LExec.scanLast (inp := inp) (Y := inV) (m := b + 3) (Z := none)
      (body := qBody qv Dtop ctx) (E := E7) 1 (by rw [h7a]; simp [Ex.evalO, Ex.eval])
      (by rw [hE7in]; omega)
    rwa [hE7in, ← hN, hr] at this
  set E8 := scanEnv E7 none (qBody qv Dtop ctx) [r] with hE8
  have e8sc : E8.sc = win qv Dtop (liftAll ctx E7.sc e0) E7.sc := by
    rw [hE8, scanEnv_single, qBody_run qv Dtop ctx r hqc]
  have e8ls : E8.ls = E7.ls := by
    rw [hE8, scanEnv_single, qBody_run qv Dtop ctx r hqc]
  obtain ⟨E9, h9, h9q, h9s, h9l⟩ := ex_set inp E8 (qv + Dtop) (.v (b + 2))

  have ag9 : Ag S E E9 := by
    refine ag4.trans (Ag.trans (E2 := E5) ?_ (Ag.trans (E2 := E6) ?_ (Ag.trans (E2 := E7) ?_
      (Ag.trans (E2 := E8) ?_ ?_))))
    · intro s hs
      have : s ≠ b + 1 := fun h => hs (Or.inl (by omega))
      simp [hE5, Function.update_apply, this]
    · exact ag6.mono fun s hs => by rcases hs with hs | hs <;> (left; omega)
    · intro s hs
      have : s ≠ b + 3 := fun h => hs (Or.inl (by omega))
      exact ⟨h7s s this, by rw [h7l]⟩
    · intro s hs
      refine ⟨?_, by rw [e8ls]⟩
      rw [e8sc]; simp only [win]; rw [if_neg]
      rintro ⟨h1, h2⟩; exact hs (Or.inr (Or.inr ⟨h1, by omega⟩))
    · intro s hs
      have : s ≠ qv + Dtop := fun h => hs (Or.inr (Or.inr ⟨by omega, by omega⟩))
      exact ⟨h9s s this, by rw [h9l]⟩
  have hI9 : Inv E9 := H.hInv E E9 hI0 ag9
  obtain ⟨E10, c10, h10, hc10, hI10, hd10, hcond10⟩ := H.hO.run E9 hI9
  have ag10 : Ag orc.writes E9 E10 := ag_exec h10
  have nOin : ¬ orc.writes inV := fun h => (H.horc inV h).2.1 rfl
  have nOout : ¬ orc.writes outV := fun h => (H.horc outV h).2.2.1 rfl
  have nOb2 : ¬ orc.writes (b + 2) := fun h => (H.horc _ h).1 ⟨by omega, by omega⟩
  have hE10in : E10.ls inV = rows := by
    rw [(ag10 inV nOin).2]; exact ((ag9 inV nSin).2).trans rfl
  have hE10out : E10.ls outV = [] := by
    rw [(ag10 outV nOout).2, h9l, e8ls, h7l, (ag6 outV (by omega)).2]; exact e4o
  obtain ⟨E11, h11, h11sc, h11ls⟩ := ex_sscan inp _ (good_signBody1 (1 + 1 + p) outV σv (b + 2))
    E10 inV (by simp [signBody1, emitS, rsTg]; exact hio)
  have e11sc : E11.sc = E10.sc := by
    funext s; rw [h11sc]
    simp [rsInc_zero _ (good_signBody1 (1 + 1 + p) outV σv (b + 2)) _ _ _ s id]
  have e11o : E11.ls outV = rows.map fun r =>
      ext (1 + 1 + p) r (sv1' (E10.sc σv) (E10.sc (b + 2)) (r 0) (r 1)) := by
    rw [h11ls, hE10out, hE10in]; simp [em_signBody1, List.map_eq_flatMap]
  have ag11 : Ag (fun s => s = outV) E10 E11 := by
    intro s hs
    refine ⟨by rw [e11sc], ?_⟩
    rw [h11ls, flatMap_nil_of (fun r => rsEm_nil _ s (by simp [signBody1, emitS, rsTg]; exact hs)),
      List.append_nil]
  have hI11 : Inv E11 := H.hInv E10 E11 hI10 (ag11.mono fun s hs => Or.inr (Or.inl hs))
  refine ⟨E11, _, LExec.seq h1 (LExec.seq h2 (LExec.seq h3 (LExec.seq h4
    (LExec.seq (LExec.iteF ?_ (LExec.seq h5 (LExec.seq h6 (LExec.seq h7 (LExec.seq h8
      (LExec.seq h9 (LExec.seq h10 (LExec.seq h11 LExec.skip)))))))) LExec.skip)))), ?_, hI11,
      ?_, ?_, ?_⟩
  · simp only [Ex.evalO, Ex.eval, e4b, not_le]; exact_mod_cast hpos
  · rw [hc1, ha1, hE3in, hE10in, ← hN]
    nlinarith
  · rw [e11o, List.map_map]
    have : (trunc (1 + 1 + p) ∘ fun r => ext (1 + 1 + p) r
        (sv1' (E10.sc σv) (E10.sc (b + 2)) (r 0) (r 1))) = trunc (1 + 1 + p) := by
      funext r; simp [trunc_ext]
    rw [this]
  · intro h
    rw [e11sc]; apply hd10; rwa [(ag9 doneV nSdone).1]
  · intro h0
    rw [e11sc] at h0 ⊢
    obtain ⟨hθ10, hne10, hσ10, hS10⟩ := hcond10 h0
    rw [(ag9 θv nSθ).1] at hθ10 hne10
    refine ⟨hθ10, hne10, ?_⟩
    rw [e11o]

    have hctx7 : ∀ pr ∈ ctx, E7.sc pr.1 = E.sc pr.1 ∧ E7.sc pr.2 = E.sc pr.2 := by
      intro pr hpr
      have h1 := (nSc pr hpr).1; have h2 := (nSc pr hpr).2
      have a9 := ag9

      refine ⟨?_, ?_⟩
      · have e9 : E9.sc pr.1 = E7.sc pr.1 := by
          rw [h9s _ (fun h => h1 (Or.inr (Or.inr ⟨by omega, by omega⟩))), e8sc]
          simp only [win]; rw [if_neg]
          rintro ⟨_, _⟩; exact h1 (Or.inr (Or.inr ⟨by omega, by omega⟩))
        rw [← e9]; exact (a9 _ h1).1
      · have e9 : E9.sc pr.2 = E7.sc pr.2 := by
          rw [h9s _ (fun h => h2 (Or.inr (Or.inr ⟨by omega, by omega⟩))), e8sc]
          simp only [win]; rw [if_neg]
          rintro ⟨_, _⟩; exact h2 (Or.inr (Or.inr ⟨by omega, by omega⟩))
        rw [← e9]; exact (a9 _ h2).1
    have hL7 : liftAll ctx E7.sc = liftAll ctx E.sc := liftAll_congr_sc ctx hctx7
    have hq9 : ∀ j < Dtop, E9.sc (qv + j) = liftAll ctx E.sc e0 j := by
      intro j hj
      rw [h9s _ (by omega), e8sc]; simp only [win]
      rw [if_pos ⟨by omega, by omega⟩, hL7]; congr 1; omega
    have hqD : E9.sc (qv + Dtop) = E10.sc (b + 2) := by
      rw [h9q, (ag10 _ nOb2).1, h9s _ (by omega)]; rfl
    have hdot : dotN Dtop (fun j => E9.sc (qv + j)) = dotN Dtop (liftAll ctx E.sc e0) := by
      funext x; simp only [dotN]
      exact Finset.sum_congr rfl fun j hj => by rw [hq9 j (Finset.mem_range.mp hj)]
    have hnz0 : ∃ j < Dtop, E9.sc (qv + j) ≠ 0 := by
      have hD := H.hD
      obtain ⟨j, hj, h⟩ := liftAll_ne ctx hctx (D := 1) (u := e0) ⟨0, by omega, by simp [e0]⟩
      exact ⟨j, by omega, by rw [hq9 j (by omega)]; exact h⟩
    have hS : ∀ x ∈ X (E10.sc θv), SignIs (dotN Dtop (liftAll ctx E.sc e0) x - E10.sc (b + 2))
        (E10.sc σv) := by
      intro x hx
      have := hS10 hnz0 x hx
      rwa [hdot, hqD] at this
    have hK' : IsKth (rows.map fun r => r 1 / r 0) ((rows.length + 1) / 2) (E10.sc (b + 2)) := by
      have e : (E5.ls (b + 4)).map (fun row => row 0) = rows.map fun r => r 1 / r 0 := by
        simp [hE5, e4T, mkRow_single]
      have e92 : E9.sc (b + 2) = E6.sc (b + 2) := by
        rw [h9s _ (by omega), e8sc]; simp only [win]; rw [if_neg (by omega), h7s _ (by omega)]
      rw [← e, (ag10 _ nOb2).1, e92, ← hN]
      exact hK
    exact leaf_out p Dtop (liftAll ctx E.sc) _ rows _ _ hr0 hσ10 hS
      (fun x r => by rw [trunc1_eq]; exact Fv_smul Dtop ctx E.sc x (r 0) e0) hK'

end MegiddoLP.LL.MDS

namespace MegiddoLP.LL.MDS
theorem leaf_ok : LvOK 1 leaf szL wL CL AL := ⟨leaf_wf, leaf_writes, leaf_spec⟩
end MegiddoLP.LL.MDS


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

structure Prm where
  p : ℕ
  b : ℕ
  inV : ℕ
  outV : ℕ
  ctx : List (ℕ × ℕ)
  orc : OS
  qv : ℕ
  σv : ℕ
  doneV : ℕ
  θv : ℕ
  Dtop : ℕ

def eneg (e : Ex) : Ex := .sub (.c 0) e

def zt (e : Ex) (a b : RS) : RS := .ite e (.ite (eneg e) a b) b
def incr (s : ℕ) : RS := .set s (.add (.v s) (.c 1))

def cmu (μ : ℕ) (X : ℕ → Ex) : Ex := .sub (.div (X 1) (X 0)) (.v μ)
def rX (X : ℕ → Ex) (j : ℕ) : Ex := .div (X j) (X 0)

def lowAEs (D n : ℕ) : List Ex := cols 1 (D - 1) ++ [.col D] ++ cols 0 n
def lowBEs (D n : ℕ) : List Ex := [.col 0] ++ cols 2 (D - 2) ++ [.col D] ++ cols 0 n

def g1Es (D n μ : ℕ) (P Q : ℕ → Ex) : List Ex :=
  [.sub (cmu μ P) (cmu μ Q)] ++ (List.range (D - 2)).map (fun j => .sub (rX P (j + 2)) (rX Q (j + 2)))
    ++ [.sub (rX P D) (rX Q D)] ++ (List.range n).map P ++ (List.range n).map Q

def g2Es (D n μ : ℕ) : List Ex :=
  [.sub (cmu μ fun j => .col (D + n + j)) (cmu μ fun j => .col (D + j))] ++
    (List.range (D - 2)).map (fun j => .sub
      (.mul (cmu μ fun j => .col (D + n + j)) (rX (fun j => .col (D + j)) (j + 2)))
      (.mul (cmu μ fun j => .col (D + j)) (rX (fun j => .col (D + n + j)) (j + 2)))) ++
    [.sub (.mul (cmu μ fun j => .col (D + n + j)) (rX (fun j => .col (D + j)) D))
      (.mul (cmu μ fun j => .col (D + j)) (rX (fun j => .col (D + n + j)) D))] ++
    cols D (2 * n) ++ [.col (D + 2 * n + 1)]

def body1 (b : ℕ) : RS :=
  .seq (incr b) (zt (.col 0) (incr (b + 1)) (.seq (incr (b + 2)) (.emit (b + 12) [.div (.col 1) (.col 0)])))
def bodyA (D n Lin : ℕ) : RS := zt (.col 0) (.emit Lin (lowAEs D n)) .skip
def bodyMB (D n outV : ℕ) : RS := .emit outV (cols D n ++ [.col (D + 2 * n + 1)])
def bodyA2 (n outV : ℕ) : RS := zt (.col 0) .skip (emitS outV n 0)
def bodyB (D n b : ℕ) : RS :=
  zt (.col 0) .skip (zt (cmu (b + 4) Ex.col) (.seq (incr (b + 5)) (.emit (b + 10) (lowBEs D n))) .skip)
def bodyB2 (n outV b : ℕ) : RS :=
  zt (.col 0) (emitS outV n 0) (zt (cmu (b + 4) Ex.col) .skip (emitS outV n 0))
def bodySplit (n outV b : ℕ) : RS :=
  zt (.col 0) (emitS outV n 0)
    (.ite (cmu (b + 4) Ex.col)
      (zt (cmu (b + 4) Ex.col) (.emit (b + 15) (cols 0 n)) (.seq (incr (b + 7)) (.emit (b + 14) (cols 0 n))))
      (.seq (incr (b + 6)) (.emit (b + 13) (cols 0 n))))

def bodyPair1 (D n b outV : ℕ) : RS := .next (.emit (b + 10) (g1Es D n (b + 4) Ex.col2 Ex.col)) (emitS outV n 0)

def bodyPair2 (D n b outV : ℕ) : RS := .next (.emit (b + 10) (g1Es D n (b + 4) Ex.col Ex.col2)) (emitS outV n 0)
def bodyR1 (D n b outV : ℕ) : RS :=
  zt (.col (D + 2 * n + 1))
    (.seq (.emit outV (cols D n ++ [.c 0])) (.emit outV (cols (D + n) n ++ [.c 0])))
    (.emit (b + 10) (g2Es D n (b + 4)))
def bodyFin (D n outV : ℕ) : RS :=
  zt (.col (D + 2 * n + 1))
    (.seq (.emit outV (cols D n ++ [.c 0])) (.emit outV (cols (D + n) n ++ [.c 0])))
    (zt (.sub (.col (D + 2 * n)) (.col (D + 2 * n + 1)))
      (.seq (.emit outV (cols D n ++ [.c 0]))
        (.ite (.col (D + n)) (.emit outV (cols (D + n) n ++ [.col (D + 2 * n)]))
          (.emit outV (cols (D + n) n ++ [eneg (.col (D + 2 * n))]))))
      (.seq (.ite (.col D) (.emit outV (cols D n ++ [eneg (.col (D + 2 * n))]))
          (.emit outV (cols D n ++ [.col (D + 2 * n)])))
        (.emit outV (cols (D + n) n ++ [.c 0]))))

def subC (m : Gen) (D : ℕ) (P : Prm) (lin lout : ℕ) (c : List (ℕ × ℕ)) : OS :=
  m (2 * (D + 1 + P.p) + 1) (P.b + 16) lin lout c P.orc P.qv P.σv P.doneV P.θv P.Dtop

def caseA (m : Gen) (D : ℕ) (P : Prm) : OS :=
  oseqs [.clear (P.b + 10), sscan P.inV none (bodyA D (D + 1 + P.p) (P.b + 10)),
    subC m D P (P.b + 10) (P.b + 11) ((P.b + 8, P.b + 9) :: P.ctx),
    sscan (P.b + 11) none (bodyMB D (D + 1 + P.p) P.outV),
    sscan P.inV none (bodyA2 (D + 1 + P.p) P.outV)]

def caseB (m : Gen) (D : ℕ) (P : Prm) : OS :=
  oseqs [subC m D P (P.b + 10) (P.b + 11) ((P.b + 9, P.b + 4) :: P.ctx),
    sscan (P.b + 11) none (bodyMB D (D + 1 + P.p) P.outV),
    sscan P.inV none (bodyB2 (D + 1 + P.p) P.outV P.b)]

def pairing (D : ℕ) (P : Prm) : OS :=
  .ite (.sub (.v (P.b + 7)) (.v (P.b + 6)))
    (oseqs [sscan (P.b + 15) none (.emit (P.b + 14) (cols 0 (D + 1 + P.p))), .clear (P.b + 10),
      sscan (P.b + 14) (some (P.b + 13)) (bodyPair1 D (D + 1 + P.p) P.b P.outV)])
    (oseqs [sscan (P.b + 15) none (.emit (P.b + 13) (cols 0 (D + 1 + P.p))), .clear (P.b + 10),
      sscan (P.b + 13) (some (P.b + 14)) (bodyPair2 D (D + 1 + P.p) P.b P.outV)])

def caseC (m : Gen) (D : ℕ) (P : Prm) : OS :=
  oseqs [.clear (P.b + 13), .clear (P.b + 14), .clear (P.b + 15), .set (P.b + 6) (.c 0),
    .set (P.b + 7) (.c 0), sscan P.inV none (bodySplit (D + 1 + P.p) P.outV P.b),
    pairing D P,
    subC m D P (P.b + 10) (P.b + 11) ((P.b + 8, P.b + 9) :: P.ctx),
    .clear (P.b + 10),
    sscan (P.b + 11) none (bodyR1 D (D + 1 + P.p) P.b P.outV),
    subC m D P (P.b + 10) (P.b + 11) ((P.b + 9, P.b + 4) :: P.ctx),
    sscan (P.b + 11) none (bodyFin D (D + 1 + P.p) P.outV)]

noncomputable def caseBC (m : Gen) (D : ℕ) (P : Prm) : OS :=
  oseqs [halfUp (P.b + 3) (P.b + 2), selG (P.b + 16) (P.b + 12) (P.b + 3) (P.b + 4),
    .clear (P.b + 10), .set (P.b + 5) (.c 0), sscan P.inV none (bodyB D (D + 1 + P.p) P.b),
    .ite (.sub (.v P.b) (.mul (.c 3) (.v (P.b + 5)))) (caseB m D P) (caseC m D P)]

noncomputable def stepP (m : Gen) (D : ℕ) (P : Prm) : OS :=
  oseqs [.clear P.outV, .clear (P.b + 12), .set P.b (.c 0), .set (P.b + 1) (.c 0),
    .set (P.b + 2) (.c 0), .set (P.b + 8) (.c 0), .set (P.b + 9) (.c 1),
    sscan P.inV none (body1 P.b),
    .ite (.sub (.v P.b) (.mul (.c 3) (.v (P.b + 1)))) (caseA m D P) (caseBC m D P)]

noncomputable def stepG (m : Gen) (D : ℕ) : Gen := fun p b inV outV ctx orc qv σv doneV θv Dtop =>
  stepP m D ⟨p, b, inV, outV, ctx, orc, qv, σv, doneV, θv, Dtop⟩

noncomputable def szStep (szm : ℕ → ℕ) (D : ℕ) : ℕ → ℕ := fun p => 16 + szS + szm (2 * (D + 1 + p) + 1)
noncomputable def wStep (wm : ℕ → ℕ) (D : ℕ) : ℕ → ℕ := fun p => wS + wm (2 * (D + 1 + p) + 1) + D + 2 * (D + 1 + p) + 2

end MegiddoLP.LL.MDS


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

def Own (S : ℕ) (P : Prm) (s : ℕ) : Prop :=
  (P.b ≤ s ∧ s < P.b + S) ∨ s = P.outV ∨ (P.qv ≤ s ∧ s ≤ P.qv + P.Dtop)

abbrev HypP (d S : ℕ) (P : Prm) (inp : ℤ → ℝ) (Inv : Env → Prop) (X : ℝ → Set (ℕ → ℝ)) (Ko : ℕ) :
    Prop :=
  Hyp d S P.p P.b P.inV P.outV P.ctx P.orc P.qv P.σv P.doneV P.θv P.Dtop inp Inv X Ko

def CAt (D : ℕ) (prog : OS) (inp : ℤ → ℝ) (Inv : Env → Prop) (X : ℝ → Set (ℕ → ℝ)) (P : Prm)
    (K A Ko : ℕ) (E Es : Env) : Prop :=
  ∃ E' c, LExec inp prog Es E' c ∧ c ≤ K * ((E.ls P.inV).length + 1) + A * Ko ∧ Inv E' ∧
    ((E'.ls P.outV).map (trunc (D + 1 + P.p))).Perm ((E.ls P.inV).map (trunc (D + 1 + P.p))) ∧
    (E.sc P.doneV ≠ 0 → E'.sc P.doneV ≠ 0) ∧
    (E'.sc P.doneV = 0 → E'.sc P.θv ≤ E.sc P.θv ∧
      ((X (E.sc P.θv)).Nonempty → (X (E'.sc P.θv)).Nonempty) ∧
      MDSOut D P.p P.Dtop (liftAll P.ctx E.sc) (X (E'.sc P.θv)) (E.ls P.inV) (E'.ls P.outV))

def pL (D p : ℕ) : ℕ := 2 * (D + 1 + p) + 1

noncomputable def CStep (Cm : ℕ → ℕ) (D : ℕ) : ℕ → ℕ := fun p => CS + 2 * Cm (pL D p) + 80
def AStep (Am : ℕ → ℕ) (D : ℕ) : ℕ → ℕ := fun p => 2 * Am (pL D p)

noncomputable def rowsZ (rows : List Row) : List Row := rows.filter fun r => decide (r 0 = 0)
noncomputable def rowsNZ (rows : List Row) : List Row := rows.filter fun r => decide (r 0 ≠ 0)
noncomputable def cR (μ : ℝ) (r : Row) : ℝ := r 1 / r 0 - μ

noncomputable def rowsE (μ : ℝ) (rows : List Row) : List Row :=
  rows.filter fun r => decide (r 0 ≠ 0 ∧ cR μ r = 0)

noncomputable def lowA (D n : ℕ) (r : Row) : Row :=
  mkRow ((lowAEs D n).map (Ex.eval (fun _ => 0) r (fun _ => 0)))
noncomputable def lowB (D n : ℕ) (r : Row) : Row :=
  mkRow ((lowBEs D n).map (Ex.eval (fun _ => 0) r (fun _ => 0)))

theorem lowA_eq (D n : ℕ) (sc : ℕ → ℝ) (r r2 : Row) :
    mkRow ((lowAEs D n).map (Ex.eval sc r r2)) = lowA D n r := by
  simp only [lowA, lowAEs, List.map_append, cols_eval, List.map_cons, List.map_nil, Ex.eval]

theorem lowB_eq (D n : ℕ) (sc : ℕ → ℝ) (r r2 : Row) :
    mkRow ((lowBEs D n).map (Ex.eval sc r r2)) = lowB D n r := by
  simp only [lowB, lowBEs, List.map_append, cols_eval, List.map_cons, List.map_nil, Ex.eval]

structure Pre (S : ℕ) (P : Prm) (E E8 : Env) : Prop where
  ag : Ag (Own S P) E E8
  out : E8.ls P.outV = []
  cN : E8.sc P.b = ((E.ls P.inV).length : ℝ)
  cZ : E8.sc (P.b + 1) = ((rowsZ (E.ls P.inV)).length : ℝ)
  cM : E8.sc (P.b + 2) = ((rowsNZ (E.ls P.inV)).length : ℝ)
  l0 : E8.sc (P.b + 8) = 0
  l1 : E8.sc (P.b + 9) = 1
  rat : E8.ls (P.b + 12) = (rowsNZ (E.ls P.inV)).map fun r => mkRow [r 1 / r 0]

structure PreBC (D S : ℕ) (P : Prm) (E E13 : Env) : Prop where
  ag : Ag (Own S P) E E13
  out : E13.ls P.outV = []
  cN : E13.sc P.b = ((E.ls P.inV).length : ℝ)
  cZ : E13.sc (P.b + 1) = ((rowsZ (E.ls P.inV)).length : ℝ)
  l0 : E13.sc (P.b + 8) = 0
  l1 : E13.sc (P.b + 9) = 1
  med : IsKth ((rowsNZ (E.ls P.inV)).map fun r => r 1 / r 0)
    (((rowsNZ (E.ls P.inV)).length + 1) / 2) (E13.sc (P.b + 4))
  cE : E13.sc (P.b + 5) = ((rowsE (E13.sc (P.b + 4)) (E.ls P.inV)).length : ℝ)
  lin : E13.ls (P.b + 10) = (rowsE (E13.sc (P.b + 4)) (E.ls P.inV)).map (lowB D (D + 1 + P.p))

section
variable {d S : ℕ} {P : Prm} {inp : ℤ → ℝ} {Inv : Env → Prop} {X : ℝ → Set (ℕ → ℝ)} {Ko : ℕ}

theorem HypP.nOwn_in (H : HypP d S P inp Inv X Ko) : ¬ Own S P P.inV := by
  rintro (h | h | h)
  · have := H.hin; omega
  · exact H.hio h
  · exact (H.hqd _ h).1 rfl

theorem HypP.nOwn_done (H : HypP d S P inp Inv X Ko) : ¬ Own S P P.doneV := by
  rintro (h | h | h)
  · have := H.hdone; omega
  · exact H.hod h.symm
  · exact (H.hqd _ h).2.2.2.1 rfl

theorem HypP.nOwn_θ (H : HypP d S P inp Inv X Ko) : ¬ Own S P P.θv := by
  rintro (h | h | h)
  · have := H.hθ; omega
  · exact H.hoθ h.symm
  · exact (H.hqd _ h).2.2.2.2.1 rfl

theorem HypP.nOwn_σ (H : HypP d S P inp Inv X Ko) : ¬ Own S P P.σv := by
  rintro (h | h | h)
  · have := H.hσ; omega
  · exact H.hoσ h.symm
  · exact (H.hqd _ h).2.2.1 rfl

theorem HypP.nOwn_ctx (H : HypP d S P inp Inv X Ko) : ∀ pr ∈ P.ctx, ¬ Own S P pr.1 ∧ ¬ Own S P pr.2 := by
  intro pr hpr
  have h1 := H.hctx pr hpr
  have h2 := H.hoc pr hpr
  constructor
  · rintro (h | h | h)
    · omega
    · exact h2.1 h.symm
    · exact ((H.hqd _ h).2.2.2.2.2 pr hpr).1 rfl
  · rintro (h | h | h)
    · omega
    · exact h2.2 h.symm
    · exact ((H.hqd _ h).2.2.2.2.2 pr hpr).2 rfl

theorem HypP.inv (H : HypP d S P inp Inv X Ko) {E E' : Env} (hI : Inv E) (h : Ag (Own S P) E E') :
    Inv E' := H.hInv E E' hI h

theorem HypP.lift_eq (H : HypP d S P inp Inv X Ko) {E E' : Env} (h : Ag (Own S P) E E') :
    liftAll P.ctx E'.sc = liftAll P.ctx E.sc :=
  liftAll_congr_sc P.ctx fun pr hpr =>
    ⟨(h _ (H.nOwn_ctx pr hpr).1).1, (h _ (H.nOwn_ctx pr hpr).2).1⟩

end

theorem subHyp {d : ℕ} {szm : ℕ → ℕ} {P : Prm} {inp : ℤ → ℝ} {Inv : Env → Prop}
    {X : ℝ → Set (ℕ → ℝ)} {Ko : ℕ} (H : HypP (d + 1) (szStep szm (d + 1) P.p) P inp Inv X Ko)
    (l1 l2 : ℕ) (hl1 : P.b ≤ l1 ∧ l1 < P.b + 10) (hl2 : P.b ≤ l2 ∧ l2 < P.b + 10) :
    Hyp d (szm (pL (d + 1) P.p)) (pL (d + 1) P.p) (P.b + 16) (P.b + 10) (P.b + 11) ((l1, l2) :: P.ctx)
      P.orc P.qv P.σv P.doneV P.θv P.Dtop inp Inv X Ko := by
  have hS : szStep szm (d + 1) P.p = 16 + szS + szm (pL (d + 1) P.p) := rfl
  have hq := H.hq
  refine ⟨?_, by omega, by omega, by omega, by have := H.hσ; omega, by have := H.hdone; omega,
    by have := H.hθ; omega, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, H.hO, ?_⟩
  · simp only [List.length_cons]; have := H.hD; omega
  · intro pr hpr
    simp only [List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · simp; omega
    · have := H.hctx pr hpr; omega
  · intro s hs
    have := H.hqd s hs
    refine ⟨by omega, by omega, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, ?_⟩
    intro pr hpr
    simp only [List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · simp; omega
    · exact this.2.2.2.2.2 pr hpr
  · have := H.hσ; omega
  · have := H.hdone; omega
  · have := H.hθ; omega
  · intro pr hpr
    simp only [List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · simp; omega
    · have := H.hctx pr hpr; omega
  · intro s hs
    have := H.horc s hs
    refine ⟨fun h => this.1 ⟨by omega, by omega⟩, fun h => this.1 ⟨by omega, by omega⟩,
      fun h => this.1 ⟨by omega, by omega⟩, ?_, this.2.2.2.2⟩
    intro pr hpr
    simp only [List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · exact ⟨fun h => this.1 ⟨by simp at h; omega, by simp at h; omega⟩,
        fun h => this.1 ⟨by simp at h; omega, by simp at h; omega⟩⟩
    · exact this.2.2.2.1 pr hpr
  · intro E E' hI hag
    apply H.hInv E E' hI
    intro s hs
    apply hag s
    rintro (h | h | h)
    · exact hs (Or.inl ⟨by omega, by omega⟩)
    · exact hs (Or.inl ⟨by omega, by omega⟩)
    · exact hs (Or.inr (Or.inr h))

theorem sub_ag {d : ℕ} {m : Gen} {szm wm Cm Am : ℕ → ℕ} (hm : LvOK d m szm wm Cm Am) (D : ℕ) (P : Prm)
    (lin lout : ℕ) (c : List (ℕ × ℕ)) {inp : ℤ → ℝ} {Es E' : Env} {k : ℕ}
    (h : LExec inp (subC m D P lin lout c) Es E' k) :
    Ag (fun s => (P.b + 16 ≤ s ∧ s < P.b + 16 + szm (pL D P.p)) ∨ s = lout ∨
      (P.qv ≤ s ∧ s ≤ P.qv + P.Dtop) ∨ P.orc.writes s) Es E' :=
  (ag_exec h).mono fun s hs => hm.writes _ _ _ _ _ _ _ _ _ _ _ s hs

theorem perm_map_trunc {n' : ℕ} {A B : List Row} {β : Type} (h : (A.map (trunc n')).Perm (B.map (trunc n')))
    (f : Row → β) (hf : ∀ o, f (trunc n' o) = f o) : (A.map f).Perm (B.map f) := by
  have e1 : A.map f = (A.map (trunc n')).map f := by rw [List.map_map]; congr 1; funext o; simp [hf]
  have e2 : B.map f = (B.map (trunc n')).map f := by rw [List.map_map]; congr 1; funext o; simp [hf]
  rw [e1, e2]; exact h.map f

theorem perm_flatMap_trunc {n' : ℕ} {A B : List Row} {β : Type}
    (h : (A.map (trunc n')).Perm (B.map (trunc n'))) (f : Row → List β)
    (hf : ∀ o, f (trunc n' o) = f o) : (A.flatMap f).Perm (B.flatMap f) := by
  have e1 : A.flatMap f = (A.map (trunc n')).flatMap f := by rw [List.flatMap_map]; simp [hf]
  have e2 : B.flatMap f = (B.map (trunc n')).flatMap f := by rw [List.flatMap_map]; simp [hf]
  rw [e1, e2]; exact h.flatMap_right f

theorem mem_trunc {n' : ℕ} {A B : List Row} (h : (A.map (trunc n')).Perm (B.map (trunc n')))
    {o : Row} (ho : o ∈ A) : ∃ ℓ ∈ B, trunc n' o = trunc n' ℓ := by
  have : trunc n' o ∈ B.map (trunc n') := h.mem_iff.mp (List.mem_map_of_mem ho)
  obtain ⟨ℓ, hℓ, e⟩ := List.mem_map.mp this
  exact ⟨ℓ, hℓ, e.symm⟩

theorem trunc_eq_at {n' j : ℕ} {o ℓ : Row} (h : trunc n' o = trunc n' ℓ) (hj : j < n') : o j = ℓ j := by
  have := congrFun h j; simpa [trunc, hj] using this

theorem trunc_eq_trunc {n' k : ℕ} {o ℓ : Row} (h : trunc n' o = trunc n' ℓ) (hk : k ≤ n') :
    trunc k o = trunc k ℓ := by
  funext j; simp only [trunc]; split_ifs with hj
  · exact trunc_eq_at h (by omega)
  · rfl

theorem mkRow_extA (sc : ℕ → ℝ) (r r2 : Row) (a n : ℕ) (e : Ex) :
    mkRow ((cols a n ++ [e]).map (Ex.eval sc r r2)) = ext n (fun j => r (a + j)) (e.eval sc r r2) := by
  funext j
  rw [List.map_append, mkRow_append, cols_eval]
  simp only [List.length_map, List.length_range, mkRow_range, ext, List.map_cons,
    List.map_nil, mkRow_single]
  split_ifs <;> first | rfl | omega

theorem nset_map_ext (n : ℕ) (A : List Row) (f : Row → Row) (g : Row → ℝ) :
    nset n (A.map fun o => ext n (f o) (g o)) = (A.filter fun o => decide (g o ≠ 0)).length := by
  rw [nset_map]; simp [ext_at]

theorem Bc_le_half : ∀ d, Bc d ≤ 1 / 2
  | 0 => by simp [Bc]
  | 1 => by simp [Bc]
  | d + 2 => by
      have h1 := Bc_le_half (d + 1)
      have h0 := Bc_pos (d + 1)
      simp only [Bc]; nlinarith

theorem Bc_succ (d : ℕ) (hd : 1 ≤ d) : Bc (d + 1) = Bc d ^ 2 / 6 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rfl

theorem count_third {d : ℕ} (hd : 1 ≤ d) {N K s : ℕ} (hK : N ≤ 3 * K)
    (hs : Bc d * (K : ℝ) ≤ s) : Bc (d + 1) * (N : ℝ) ≤ s := by
  rw [Bc_succ d hd]
  have h0 := Bc_pos d
  have h1 := Bc_le_half d
  have hK' : (N : ℝ) ≤ 3 * K := by exact_mod_cast hK
  have : Bc d ^ 2 / 6 * (N : ℝ) ≤ Bc d * K := by
    have : Bc d ^ 2 / 6 ≤ Bc d / 3 := by nlinarith
    calc Bc d ^ 2 / 6 * (N : ℝ) ≤ Bc d / 3 * N := by
          apply mul_le_mul_of_nonneg_right this; positivity
      _ ≤ Bc d / 3 * (3 * K) := by apply mul_le_mul_of_nonneg_left hK'; positivity
      _ = Bc d * K := by ring
  linarith

def CaseAOK (d : ℕ) (m : Gen) (szm Cm Am : ℕ → ℕ) : Prop :=
  ∀ (P : Prm) (inp : ℤ → ℝ) (Inv : Env → Prop) (X : ℝ → Set (ℕ → ℝ)) (Ko : ℕ),
    HypP (d + 1) (szStep szm (d + 1) P.p) P inp Inv X Ko → ∀ E E8 : Env, Inv E →
    (∀ r ∈ E.ls P.inV, ∃ j < d + 1, r j ≠ 0) → (∀ pr ∈ P.ctx, E.sc pr.1 ≠ 0 ∨ E.sc pr.2 ≠ 0) →
    Pre (szStep szm (d + 1) P.p) P E E8 →
    (E.ls P.inV).length ≤ 3 * (rowsZ (E.ls P.inV)).length →
    CAt (d + 1) (caseA m (d + 1) P) inp Inv X P (Cm (pL (d + 1) P.p) + 10) (Am (pL (d + 1) P.p)) Ko E E8

def CaseBOK (d : ℕ) (m : Gen) (szm Cm Am : ℕ → ℕ) : Prop :=
  ∀ (P : Prm) (inp : ℤ → ℝ) (Inv : Env → Prop) (X : ℝ → Set (ℕ → ℝ)) (Ko : ℕ),
    HypP (d + 1) (szStep szm (d + 1) P.p) P inp Inv X Ko → ∀ E E13 : Env, Inv E →
    (∀ r ∈ E.ls P.inV, ∃ j < d + 1, r j ≠ 0) → (∀ pr ∈ P.ctx, E.sc pr.1 ≠ 0 ∨ E.sc pr.2 ≠ 0) →
    PreBC (d + 1) (szStep szm (d + 1) P.p) P E E13 →
    (E.ls P.inV).length ≤ 3 * (rowsE (E13.sc (P.b + 4)) (E.ls P.inV)).length →
    CAt (d + 1) (caseB m (d + 1) P) inp Inv X P (Cm (pL (d + 1) P.p) + 10) (Am (pL (d + 1) P.p)) Ko E E13

def CaseCOK (d : ℕ) (m : Gen) (szm Cm Am : ℕ → ℕ) : Prop :=
  ∀ (P : Prm) (inp : ℤ → ℝ) (Inv : Env → Prop) (X : ℝ → Set (ℕ → ℝ)) (Ko : ℕ),
    HypP (d + 1) (szStep szm (d + 1) P.p) P inp Inv X Ko → ∀ E E13 : Env, Inv E →
    (∀ r ∈ E.ls P.inV, ∃ j < d + 1, r j ≠ 0) → (∀ pr ∈ P.ctx, E.sc pr.1 ≠ 0 ∨ E.sc pr.2 ≠ 0) →
    PreBC (d + 1) (szStep szm (d + 1) P.p) P E E13 →
    3 * (rowsZ (E.ls P.inV)).length < (E.ls P.inV).length →
    3 * (rowsE (E13.sc (P.b + 4)) (E.ls P.inV)).length < (E.ls P.inV).length →
    CAt (d + 1) (caseC m (d + 1) P) inp Inv X P (2 * Cm (pL (d + 1) P.p) + 30)
      (2 * Am (pL (d + 1) P.p)) Ko E E13

end MegiddoLP.LL.MDS


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

noncomputable def g1Row (D n : ℕ) (μ : ℝ) (P Q : Row) : Row :=
  mkRow ([cR μ P - cR μ Q] ++ (List.range (D - 2)).map (fun j => P (j + 2) / P 0 - Q (j + 2) / Q 0) ++
    [P D / P 0 - Q D / Q 0] ++ (List.range n).map P ++ (List.range n).map Q)

def shP (D : ℕ) (o : Row) : Row := fun j => o (D + j)
def shQ (D n : ℕ) (o : Row) : Row := fun j => o (D + n + j)

noncomputable def g2Row (D n : ℕ) (μ : ℝ) (o : Row) : Row :=
  mkRow ([cR μ (shQ D n o) - cR μ (shP D o)] ++
    (List.range (D - 2)).map (fun j => cR μ (shQ D n o) * (shP D o (j + 2) / shP D o 0) -
      cR μ (shP D o) * (shQ D n o (j + 2) / shQ D n o 0)) ++
    [cR μ (shQ D n o) * (shP D o D / shP D o 0) - cR μ (shP D o) * (shQ D n o D / shQ D n o 0)] ++
    (List.range (2 * n)).map (fun j => o (D + j)) ++ [o (D + 2 * n + 1)])

theorem g1_eval (D n μv : ℕ) (X Y : ℕ → Ex) (sc : ℕ → ℝ) (r r2 P Q : Row)
    (hX : ∀ j, (X j).eval sc r r2 = P j) (hY : ∀ j, (Y j).eval sc r r2 = Q j) :
    mkRow ((g1Es D n μv X Y).map (Ex.eval sc r r2)) = g1Row D n (sc μv) P Q := by
  simp [g1Es, g1Row, cmu, rX, Ex.eval, hX, hY, cR, Function.comp_def]

theorem g2_eval (D n μv : ℕ) (sc : ℕ → ℝ) (r r2 : Row) :
    mkRow ((g2Es D n μv).map (Ex.eval sc r r2)) = g2Row D n (sc μv) r := by
  simp only [g2Es, g2Row, cmu, rX, Ex.eval, cR, shP, shQ, List.map_append, List.map_cons,
    List.map_nil, List.map_map, cols_eval]
  rfl

section idx
variable (d n : ℕ) (μ : ℝ) (P Q o : Row) (hd : 1 ≤ d)
include hd

theorem g1Row_0 : g1Row (d + 1) n μ P Q 0 = cR μ P - cR μ Q := by
  simp only [g1Row, mkRow_append, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil, mkRow_range, mkRow_single]
  split_ifs <;> first | omega | rfl | (congr 1 <;> omega) | (congr 3 <;> omega) | (congr 4 <;> omega)

theorem g1Row_mid {j : ℕ} (h1 : 1 ≤ j) (h2 : j < d) :
    g1Row (d + 1) n μ P Q j = P (j + 1) / P 0 - Q (j + 1) / Q 0 := by
  simp only [g1Row, mkRow_append, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil, mkRow_range, mkRow_single]
  split_ifs <;> first | omega | rfl | (congr 1 <;> omega) | (congr 3 <;> omega) | (congr 4 <;> omega)

theorem g1Row_d : g1Row (d + 1) n μ P Q d = P (d + 1) / P 0 - Q (d + 1) / Q 0 := by
  simp only [g1Row, mkRow_append, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil, mkRow_range, mkRow_single]
  split_ifs <;> first | omega | rfl | (congr 1 <;> omega) | (congr 3 <;> omega) | (congr 4 <;> omega)

theorem g1Row_P {j : ℕ} (hj : j < n) : g1Row (d + 1) n μ P Q (d + 1 + j) = P j := by
  simp only [g1Row, mkRow_append, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil, mkRow_range, mkRow_single]
  split_ifs <;> first | omega | rfl | (congr 1 <;> omega) | (congr 3 <;> omega) | (congr 4 <;> omega)

theorem g1Row_Q {j : ℕ} (hj : j < n) : g1Row (d + 1) n μ P Q (d + 1 + n + j) = Q j := by
  simp only [g1Row, mkRow_append, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil, mkRow_range, mkRow_single]
  split_ifs <;> first | omega | rfl | (congr 1 <;> omega) | (congr 3 <;> omega) | (congr 4 <;> omega)

theorem g1Row_s : g1Row (d + 1) n μ P Q (d + 1 + 2 * n) = 0 := by
  simp only [g1Row, mkRow_append, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil, mkRow_range, mkRow_single]
  split_ifs <;> first | omega | rfl | (congr 1 <;> omega) | (congr 3 <;> omega) | (congr 4 <;> omega)

theorem g2Row_0 : g2Row (d + 1) n μ o 0 = cR μ (shQ (d + 1) n o) - cR μ (shP (d + 1) o) := by
  simp only [g2Row, mkRow_append, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil, mkRow_range, mkRow_single]
  split_ifs <;> first | omega | rfl | (congr 1 <;> omega) | (congr 3 <;> omega) | (congr 4 <;> omega)

theorem g2Row_mid {j : ℕ} (h1 : 1 ≤ j) (h2 : j < d) :
    g2Row (d + 1) n μ o j = cR μ (shQ (d + 1) n o) * (shP (d + 1) o (j + 1) / shP (d + 1) o 0) -
      cR μ (shP (d + 1) o) * (shQ (d + 1) n o (j + 1) / shQ (d + 1) n o 0) := by
  simp only [g2Row, mkRow_append, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil, mkRow_range, mkRow_single]
  split_ifs <;> first | omega | rfl | (congr 1 <;> omega) | (congr 3 <;> omega) | (congr 4 <;> omega)

theorem g2Row_d : g2Row (d + 1) n μ o d =
    cR μ (shQ (d + 1) n o) * (shP (d + 1) o (d + 1) / shP (d + 1) o 0) -
      cR μ (shP (d + 1) o) * (shQ (d + 1) n o (d + 1) / shQ (d + 1) n o 0) := by
  simp only [g2Row, mkRow_append, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil, mkRow_range, mkRow_single]
  split_ifs <;> first | omega | rfl | (congr 1 <;> omega) | (congr 3 <;> omega) | (congr 4 <;> omega)

theorem g2Row_pay {j : ℕ} (hj : j < 2 * n) : g2Row (d + 1) n μ o (d + 1 + j) = o (d + 1 + j) := by
  simp only [g2Row, mkRow_append, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil, mkRow_range, mkRow_single]
  split_ifs <;> first | omega | rfl | (congr 1 <;> omega) | (congr 3 <;> omega) | (congr 4 <;> omega)

theorem g2Row_s : g2Row (d + 1) n μ o (d + 1 + 2 * n) = o (d + 1 + 2 * n + 1) := by
  simp only [g2Row, mkRow_append, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil, mkRow_range, mkRow_single]
  split_ifs <;> first | omega | rfl | (congr 1 <;> omega) | (congr 3 <;> omega) | (congr 4 <;> omega)

end idx

theorem lift_g1 {d n : ℕ} (hd : 1 ≤ d) (μ : ℝ) (P Q : Row) (hP : P 0 ≠ 0) (hQ : Q 0 ≠ 0) :
    lift1 0 1 (trunc d (g1Row (d + 1) n μ P Q)) =
      fun j => (P 0)⁻¹ * trunc (d + 1) P j + (-(Q 0)⁻¹) * trunc (d + 1) Q j := by
  funext j
  rcases Nat.lt_trichotomy j 1 with h | rfl | h
  · obtain rfl : j = 0 := by omega
    simp only [lift1, trunc, if_true, if_pos (show 0 < d by omega), if_pos (show 0 < d + 1 by omega)]
    rw [inv_mul_cancel₀ hP, neg_mul, inv_mul_cancel₀ hQ]; ring
  · simp only [lift1, trunc, one_ne_zero, if_false, if_true, if_pos (show 0 < d by omega),
      if_pos (show 1 < d + 1 by omega), g1Row_0 d n μ P Q hd, cR, div_eq_inv_mul]
    ring
  · have h1 : j ≠ 0 := by omega
    have h2 : j ≠ 1 := by omega
    simp only [lift1, trunc, h1, h2, if_false]
    by_cases hjd : j < d + 1
    · rw [if_pos (show j - 1 < d by omega), if_pos hjd, if_pos hjd,
        g1Row_mid d n μ P Q hd (by omega) (by omega), show j - 1 + 1 = j by omega]
      simp only [div_eq_inv_mul]; ring
    · rw [if_neg (show ¬ j - 1 < d by omega), if_neg hjd, if_neg hjd]; ring

theorem lift_g2 {d n : ℕ} (hd : 1 ≤ d) (μ : ℝ) (o : Row) (hP : shP (d + 1) o 0 ≠ 0)
    (hQ : shQ (d + 1) n o 0 ≠ 0) :
    lift1 1 μ (trunc d (g2Row (d + 1) n μ o)) =
      fun j => (cR μ (shQ (d + 1) n o) * (shP (d + 1) o 0)⁻¹) * trunc (d + 1) (shP (d + 1) o) j +
        (-(cR μ (shP (d + 1) o) * (shQ (d + 1) n o 0)⁻¹)) * trunc (d + 1) (shQ (d + 1) n o) j := by
  funext j
  rcases Nat.lt_trichotomy j 1 with h | rfl | h
  · obtain rfl : j = 0 := by omega
    simp only [lift1, trunc, if_true, if_pos (show 0 < d by omega), if_pos (show 0 < d + 1 by omega),
      g2Row_0 d n μ o hd]
    rw [mul_assoc, inv_mul_cancel₀ hP, neg_mul, mul_assoc, inv_mul_cancel₀ hQ]; ring
  · simp only [lift1, trunc, one_ne_zero, if_false, if_true, if_pos (show 0 < d by omega),
      if_pos (show 1 < d + 1 by omega), g2Row_0 d n μ o hd, cR, div_eq_inv_mul]
    ring
  · have h1 : j ≠ 0 := by omega
    have h2 : j ≠ 1 := by omega
    simp only [lift1, trunc, h1, h2, if_false]
    by_cases hjd : j < d + 1
    · rw [if_pos (show j - 1 < d by omega), if_pos hjd, if_pos hjd,
        g2Row_mid d n μ o hd (by omega) (by omega), show j - 1 + 1 = j by omega]
      simp only [div_eq_inv_mul]; ring
    · rw [if_neg (show ¬ j - 1 < d by omega), if_neg hjd, if_neg hjd]; ring

theorem pair_sign {a b cP cQ s1 s2 : ℝ} (hcP : 0 ≤ cP) (hcQ : cQ ≤ 0) (hΔ : cQ < cP)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (h1 : SignIs (a - b) s1) (h2 : SignIs (cQ * a - cP * b) s2) :
    (s1 ≠ s2 → SignIs a s1) ∧ (s1 = s2 → SignIs b (-s1)) := by
  have e1 : (cP - cQ) * a = cP * (a - b) - (cQ * a - cP * b) := by ring
  have e2 : (cP - cQ) * b = cQ * (a - b) - (cQ * a - cP * b) := by ring
  have hΔ' : 0 < cP - cQ := by linarith
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
  · refine ⟨fun h => absurd rfl h, fun _ => SignIs_neg ?_⟩
    have := SignIs_pos h1 rfl; have := SignIs_pos h2 rfl
    by_contra hb; push Not at hb; nlinarith
  · refine ⟨fun _ => SignIs_one ?_, fun h => by norm_num at h⟩
    have := SignIs_pos h1 rfl; have := SignIs_negv h2 rfl
    by_contra ha; push Not at ha; nlinarith
  · refine ⟨fun _ => SignIs_neg ?_, fun h => by norm_num at h⟩
    have := SignIs_negv h1 rfl; have := SignIs_pos h2 rfl
    by_contra ha; push Not at ha; nlinarith
  · refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
    have := SignIs_negv h1 rfl; have := SignIs_negv h2 rfl
    norm_num; apply SignIs_one
    by_contra hb; push Not at hb; nlinarith

theorem sign_scale {h a0 s : ℝ} (ha0 : a0 ≠ 0) (hs : SignIs (a0⁻¹ * h) s) :
    SignIs h (if a0 ≤ 0 then -s else s) := by
  split_ifs with h0
  · have : a0 < 0 := lt_of_le_of_ne h0 ha0
    rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hn⟩
    · apply SignIs_neg
      have : a0⁻¹ < 0 := inv_lt_zero.mpr this
      by_contra hh; push Not at hh; nlinarith
    · simp only [neg_neg]; apply SignIs_one
      have : a0⁻¹ < 0 := inv_lt_zero.mpr this
      by_contra hh; push Not at hh; nlinarith
  · have : 0 < a0 := lt_of_not_ge h0
    rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hn⟩
    · apply SignIs_one
      have : 0 < a0⁻¹ := inv_pos.mpr this
      by_contra hh; push Not at hh; nlinarith
    · apply SignIs_neg
      have : 0 < a0⁻¹ := inv_pos.mpr this
      by_contra hh; push Not at hh; nlinarith

noncomputable def rowsG (μ : ℝ) (rows : List Row) : List Row :=
  rows.filter fun r => decide (r 0 ≠ 0 ∧ 0 < cR μ r)
noncomputable def rowsL (μ : ℝ) (rows : List Row) : List Row :=
  rows.filter fun r => decide (r 0 ≠ 0 ∧ cR μ r < 0)

theorem len_split (μ : ℝ) : ∀ rows : List Row,
    (rowsZ rows).length + (rowsG μ rows).length + (rowsL μ rows).length + (rowsE μ rows).length =
      rows.length
  | [] => rfl
  | r :: rows => by
      have ih := len_split μ rows
      simp only [rowsZ, rowsG, rowsL, rowsE, List.filter_cons] at ih ⊢
      by_cases h0 : r 0 = 0
      · simp [h0] at ih ⊢; omega
      · rcases lt_trichotomy (cR μ r) 0 with h | h | h
        · simp [h0, h, h.ne, not_lt.mpr h.le] at ih ⊢; omega
        · simp [h0, h] at ih ⊢; omega
        · simp [h0, h, h.ne', not_lt.mpr h.le] at ih ⊢; omega

theorem len_NZ (μ : ℝ) : ∀ rows : List Row,
    (rowsG μ rows).length + (rowsL μ rows).length + (rowsE μ rows).length = (rowsNZ rows).length
  | [] => rfl
  | r :: rows => by
      have ih := len_NZ μ rows
      simp only [rowsNZ, rowsG, rowsL, rowsE, List.filter_cons] at ih ⊢
      by_cases h0 : r 0 = 0
      · simp [h0] at ih ⊢; omega
      · rcases lt_trichotomy (cR μ r) 0 with h | h | h
        · simp [h0, h, h.ne, not_lt.mpr h.le] at ih ⊢; omega
        · simp [h0, h] at ih ⊢; omega
        · simp [h0, h, h.ne', not_lt.mpr h.le] at ih ⊢; omega

theorem len_lt_med (μ : ℝ) : ∀ rows : List Row,
    (((rowsNZ rows).map fun r => r 1 / r 0).filter fun y => decide (y < μ)).length =
      (rowsL μ rows).length
  | [] => rfl
  | r :: rows => by
      have ih := len_lt_med μ rows
      simp only [rowsNZ, rowsL, List.filter_cons] at ih ⊢
      by_cases h0 : r 0 = 0
      · simpa [h0] using ih
      · have : (r 1 / r 0 < μ) ↔ cR μ r < 0 := by simp only [cR]; constructor <;> intro <;> linarith
        by_cases h1 : r 1 / r 0 < μ
        · simpa [h0, h1, this.mp h1] using ih
        · simpa [h0, h1, mt this.mpr h1] using ih

theorem len_le_med (μ : ℝ) : ∀ rows : List Row,
    (((rowsNZ rows).map fun r => r 1 / r 0).filter fun y => decide (y ≤ μ)).length =
      (rowsL μ rows).length + (rowsE μ rows).length
  | [] => rfl
  | r :: rows => by
      have ih := len_le_med μ rows
      simp only [rowsNZ, rowsL, rowsE, List.filter_cons] at ih ⊢
      by_cases h0 : r 0 = 0
      · simpa [h0] using ih
      · rcases lt_trichotomy (cR μ r) 0 with h | h | h
        · have h1 : r 1 / r 0 ≤ μ := by simp only [cR] at h; linarith
          simp [h0, h, h.ne, h1] at ih ⊢; omega
        · have h1 : r 1 / r 0 ≤ μ := by simp only [cR] at h; linarith
          simp [h0, h, h1] at ih ⊢; omega
        · have h1 : ¬ r 1 / r 0 ≤ μ := by simp only [cR] at h; push Not; linarith
          simp [h0, h, h.ne', h1, not_lt.mpr h.le] at ih ⊢; omega

theorem med_small (μ : ℝ) (rows : List Row)
    (hK : IsKth ((rowsNZ rows).map fun r => r 1 / r 0) (((rowsNZ rows).length + 1) / 2) μ) :
    ((rowsL μ rows).length ≤ (rowsG μ rows).length →
      (rowsG μ rows).length ≤ (rowsL μ rows).length + (rowsE μ rows).length) ∧
    ((rowsG μ rows).length < (rowsL μ rows).length →
      (rowsL μ rows).length ≤ (rowsG μ rows).length + (rowsE μ rows).length) := by
  obtain ⟨_, hlt, hle⟩ := hK
  rw [len_lt_med] at hlt
  rw [len_le_med] at hle
  have := len_NZ μ rows
  constructor <;> intro <;> omega

theorem big_many (μ : ℝ) (rows : List Row) (hZ : 3 * (rowsZ rows).length < rows.length)
    (hE : 3 * (rowsE μ rows).length < rows.length) :
    rows.length < 6 * max (rowsG μ rows).length (rowsL μ rows).length := by
  have := len_split μ rows
  have h1 := le_max_left (rowsG μ rows).length (rowsL μ rows).length
  have h2 := le_max_right (rowsG μ rows).length (rowsL μ rows).length
  omega

end MegiddoLP.LL.MDS


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

theorem sum_ite_count (l : List Row) (p : Row → Prop) [DecidablePred p] :
    ((l.map fun r => if p r then 1 else 0).sum : ℕ) = (l.filter fun r => decide (p r)).length := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih, List.filter_cons, add_comm]

theorem flatMap_ite (l : List Row) (p : Row → Prop) [DecidablePred p] (f : Row → Row) :
    l.flatMap (fun r => if p r then [f r] else []) = (l.filter fun r => decide (p r)).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih, List.filter_cons]

theorem rsEm_zt (sc : ℕ → ℝ) (r r2 : Row) (e : Ex) (a b : RS) (L : ℕ) :
    rsEm sc r r2 (zt e a b) L =
      if e.eval sc r r2 = 0 then rsEm sc r r2 a L else rsEm sc r r2 b L := by
  simp only [zt, rsEm]
  have e1 : (eneg e).eval sc r r2 = 0 - e.eval sc r r2 := rfl
  split_ifs with h1 h2 h3 h3 h3 <;> rw [e1] at * <;>
    first | rfl | (exfalso; linarith) | (exfalso; apply h3; linarith)

theorem rsInc_zt (sc : ℕ → ℝ) (r r2 : Row) (e : Ex) (a b : RS) (s : ℕ) :
    rsInc sc r r2 (zt e a b) s =
      if e.eval sc r r2 = 0 then rsInc sc r r2 a s else rsInc sc r r2 b s := by
  simp only [zt, rsInc]
  have e1 : (eneg e).eval sc r r2 = 0 - e.eval sc r r2 := rfl
  split_ifs with h1 h2 h3 h3 h3 <;> rw [e1] at * <;>
    first | rfl | (exfalso; linarith) | (exfalso; apply h3; linarith)

theorem good_body1 (b : ℕ) :
    rsGood (fun s => s = b ∨ s = b + 1 ∨ s = b + 2) (body1 b) := by
  simp [body1, zt, incr, rsGood, exNR, eneg]

theorem inc_body1 (b : ℕ) (sc : ℕ → ℝ) (r r2 : Row) (s : ℕ) :
    rsInc sc r r2 (body1 b) s = (if s = b then 1 else 0) +
      (if r 0 = 0 then (if s = b + 1 then 1 else 0) else (if s = b + 2 then 1 else 0)) := by
  simp only [body1, rsInc, rsInc_zt, incr, Ex.eval, Nat.add_zero]
  by_cases h : r 0 = 0 <;> simp [h]

theorem em_body1 (b : ℕ) (sc : ℕ → ℝ) (r r2 : Row) (L : ℕ) :
    rsEm sc r r2 (body1 b) L = if r 0 ≠ 0 ∧ L = b + 12 then [mkRow [r 1 / r 0]] else [] := by
  simp only [body1, rsEm, rsEm_zt, incr, Ex.eval, List.nil_append, List.map_cons, List.map_nil]
  by_cases h : r 0 = 0
  · simp [h]
  · by_cases hL : L = b + 12 <;> simp [h, hL]

theorem good_bodyB (D n b : ℕ) : rsGood (fun s => s = b + 5) (bodyB D n b) := by
  simp [bodyB, zt, incr, rsGood, exNR, eneg, cmu, lowBEs, cols]
  rintro _ (⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩) <;> trivial

theorem inc_bodyB (D n b : ℕ) (sc : ℕ → ℝ) (r r2 : Row) (s : ℕ) :
    rsInc sc r r2 (bodyB D n b) s =
      if r 0 ≠ 0 ∧ cR (sc (b + 4)) r = 0 ∧ s = b + 5 then 1 else 0 := by
  simp only [bodyB, rsInc_zt, rsInc, incr, Ex.eval, cmu, cR]
  by_cases h : r 0 = 0
  · simp [h]
  · by_cases h2 : r 1 / r 0 - sc (b + 4) = 0 <;> by_cases hs : s = b + 5 <;> simp [h, h2, hs]

theorem em_bodyB (D n b : ℕ) (sc : ℕ → ℝ) (r r2 : Row) (L : ℕ) :
    rsEm sc r r2 (bodyB D n b) L =
      if r 0 ≠ 0 ∧ cR (sc (b + 4)) r = 0 ∧ L = b + 10 then [lowB D n r] else [] := by
  simp only [bodyB, rsEm_zt, rsEm, incr, Ex.eval, cmu, cR, lowB_eq, List.nil_append]
  by_cases h : r 0 = 0
  · simp [h]
  · by_cases h2 : r 1 / r 0 - sc (b + 4) = 0 <;> by_cases hs : L = b + 10 <;> simp [h, h2, hs]

theorem rows_split (rows : List Row) :
    rows.length = (rowsZ rows).length + (rowsNZ rows).length := by
  unfold rowsZ rowsNZ
  rw [List.length_eq_length_filter_add (fun r => decide (r 0 = 0))]
  congr 2
  apply List.filter_congr
  intro r _
  simp

theorem step_spec {d : ℕ} (hd : 1 ≤ d) {m : Gen} {szm wm Cm Am : ℕ → ℕ} (hm : LvOK d m szm wm Cm Am)
    (hA : CaseAOK d m szm Cm Am) (hB : CaseBOK d m szm Cm Am) (hC : CaseCOK d m szm Cm Am) :
    ∀ p b inV outV ctx orc qv σv doneV θv Dtop inp Inv X Ko,
      Hyp (d + 1) (szStep szm (d + 1) p) p b inV outV ctx orc qv σv doneV θv Dtop inp Inv X Ko →
      ∀ E, Inv E → (∀ r ∈ E.ls inV, ∃ j < d + 1, r j ≠ 0) → (∀ pr ∈ ctx, E.sc pr.1 ≠ 0 ∨ E.sc pr.2 ≠ 0) →
      Concl (d + 1) p (stepG m (d + 1) p b inV outV ctx orc qv σv doneV θv Dtop) inp Inv X inV outV doneV θv
        Dtop ctx (CStep Cm (d + 1) p) (AStep Am (d + 1) p) Ko E := by
  intro p b inV outV ctx orc qv σv doneV θv Dtop inp Inv X Ko H E hI0 hnz hctx
  let P : Prm := ⟨p, b, inV, outV, ctx, orc, qv, σv, doneV, θv, Dtop⟩
  have HP : HypP (d + 1) (szStep szm (d + 1) p) P inp Inv X Ko := H
  have hS : szStep szm (d + 1) p = 16 + szS + szm (pL (d + 1) p) := rfl
  have hin := H.hin; have hout := H.hout; have hio := H.hio
  set rows := E.ls inV with hrows
  obtain ⟨N, hN⟩ : ∃ N, N = rows.length := ⟨_, rfl⟩
  have own_of : ∀ s, b ≤ s → s < b + 16 → Own (szStep szm (d + 1) p) P s :=
    fun s h1 h2 => Or.inl ⟨h1, by show s < b + szStep szm (d + 1) p; rw [hS]; omega⟩

  obtain ⟨E1, h1, h1sc, h1o, h1l⟩ := ex_clear inp E outV
  obtain ⟨E2, h2, h2sc, h2T, h2l⟩ := ex_clear inp E1 (b + 12)
  obtain ⟨E3, h3, h3a, h3o, h3l⟩ := ex_set inp E2 b (.c 0)
  obtain ⟨E4, h4, h4a, h4o, h4l⟩ := ex_set inp E3 (b + 1) (.c 0)
  obtain ⟨E5, h5, h5a, h5o, h5l⟩ := ex_set inp E4 (b + 2) (.c 0)
  obtain ⟨E6, h6, h6a, h6o, h6l⟩ := ex_set inp E5 (b + 8) (.c 0)
  obtain ⟨E7, h7, h7a, h7o, h7l⟩ := ex_set inp E6 (b + 9) (.c 1)
  have e7ls : E7.ls = E2.ls := by rw [h7l, h6l, h5l, h4l, h3l]
  have e7in : E7.ls inV = rows := by rw [e7ls, h2l _ (by omega), h1l _ hio]
  have e7sc : ∀ s, E7.sc s = if s = b + 9 then 1 else
      if s = b + 8 ∨ s = b + 2 ∨ s = b + 1 ∨ s = b then 0 else E.sc s := by
    intro s
    by_cases s9 : s = b + 9
    · subst s9; rw [h7a]; simp [Ex.evalO, Ex.eval]
    rw [if_neg s9, h7o s s9]
    by_cases s8 : s = b + 8
    · subst s8; rw [h6a]; simp [Ex.evalO, Ex.eval]
    rw [h6o s s8]
    by_cases s2 : s = b + 2
    · subst s2; rw [h5a]; simp [Ex.evalO, Ex.eval]
    rw [h5o s s2]
    by_cases s1 : s = b + 1
    · subst s1; rw [h4a]; simp [Ex.evalO, Ex.eval]
    rw [h4o s s1]
    by_cases s0 : s = b
    · subst s0; rw [h3a]; simp [Ex.evalO, Ex.eval]
    rw [h3o s s0, h2sc, h1sc]; simp [s8, s2, s1, s0]
  obtain ⟨E8, h8, h8sc, h8ls⟩ := ex_sscan inp _ (good_body1 b) E7 inV
    (by simp [body1, zt, incr, rsTg]; omega)
  have hsum : ∀ s (f : Row → ℕ), (∀ r : Row, (if s = b then 1 else 0) +
      (if r 0 = 0 then (if s = b + 1 then 1 else 0) else (if s = b + 2 then 1 else 0)) = f r) →
      E8.sc s = E7.sc s + (((rows.map f).sum : ℕ) : ℝ) := by
    intro s f hf
    rw [h8sc, e7in, List.map_congr_left (fun r _ => (inc_body1 b E7.sc r (fun _ => 0) s).trans (hf r))]
  have e8b : E8.sc b = (N : ℝ) := by
    rw [hsum b (fun _ => 1) (fun r => by split_ifs <;> omega), e7sc]; simp; exact_mod_cast hN.symm
  have e8z : E8.sc (b + 1) = ((rowsZ rows).length : ℝ) := by
    rw [hsum (b + 1) (fun r => if r 0 = 0 then 1 else 0) (fun r => by split_ifs <;> omega),
      sum_ite_count, e7sc]
    simp [rowsZ]
  have e8m : E8.sc (b + 2) = ((rowsNZ rows).length : ℝ) := by
    rw [hsum (b + 2) (fun r => if r 0 ≠ 0 then 1 else 0) (fun r => by by_cases h : r 0 = 0 <;> simp [h]),
      sum_ite_count, e7sc]
    simp [rowsNZ]
  have e8o : ∀ s, s ≠ b → s ≠ b + 1 → s ≠ b + 2 → E8.sc s = E7.sc s := by
    intro s h0 h1 h2
    rw [hsum s (fun _ => 0) (fun r => by split_ifs <;> omega)]; simp
  have e8ls : ∀ L, E8.ls L = E7.ls L ++
      rows.flatMap (fun r => if r 0 ≠ 0 ∧ L = b + 12 then [mkRow [r 1 / r 0]] else []) := by
    intro L; rw [h8ls, e7in]; simp only [em_body1]
  have e8rat : E8.ls (b + 12) = (rowsNZ rows).map (fun r => mkRow [r 1 / r 0]) := by
    rw [e8ls, e7ls, h2T]
    simp only [and_true, List.nil_append]
    exact flatMap_ite rows (fun r => r 0 ≠ 0) _
  have e8l : ∀ L, L ≠ b + 12 → E8.ls L = E7.ls L := by
    intro L hL; rw [e8ls, flatMap_nil_of (fun r => by simp [hL]), List.append_nil]
  have hsplit := rows_split rows
  have pre : Pre (szStep szm (d + 1) p) P E E8 := by
    refine ⟨?_, ?_, e8b.trans (by rw [hN]), e8z, e8m, ?_, ?_, e8rat⟩
    · intro s hs
      have hb : ∀ k, k < 16 → s ≠ b + k := fun k hk h => hs (own_of s (by omega) (by omega))
      have ho : s ≠ outV := fun h => hs (Or.inr (Or.inl h))
      refine ⟨?_, ?_⟩
      · rw [e8o s (by simpa using hb 0 (by omega)) (hb 1 (by omega)) (hb 2 (by omega)), e7sc]
        rw [if_neg (hb 9 (by omega)), if_neg]
        rintro (h | h | h | h)
        · exact hb 8 (by omega) h
        · exact hb 2 (by omega) h
        · exact hb 1 (by omega) h
        · exact hb 0 (by omega) (by simpa using h)
      · rw [e8l s (hb 12 (by omega)), e7ls, h2l s (hb 12 (by omega)), h1l s ho]
    · show E8.ls outV = []
      rw [e8l _ (by omega), e7ls, h2l _ (by omega), h1o]
    · show E8.sc (b + 8) = 0
      rw [e8o _ (by omega) (by omega) (by omega), e7sc]; simp
    · show E8.sc (b + 9) = 1
      rw [e8o _ (by omega) (by omega) (by omega), e7sc]; simp
  have hCS : CStep Cm (d + 1) p = CS + 2 * Cm (pL (d + 1) p) + 80 := rfl
  have hAS : AStep Am (d + 1) p = 2 * Am (pL (d + 1) p) := rfl
  unfold Concl
  by_cases hAc : N ≤ 3 * (rowsZ rows).length
  ·
    obtain ⟨E', c, hex, hc, hI, hperm, hd', hcond⟩ :=
      hA P inp Inv X Ko HP E E8 hI0 hnz hctx pre (by rw [← hN]; exact hAc)
    change c ≤ (Cm (pL (d + 1) p) + 10) * (rows.length + 1) + Am (pL (d + 1) p) * Ko at hc
    refine ⟨E', _, LExec.seq h1 (LExec.seq h2 (LExec.seq h3 (LExec.seq h4 (LExec.seq h5
      (LExec.seq h6 (LExec.seq h7 (LExec.seq h8 (LExec.seq (LExec.iteT ?_ hex) LExec.skip)))))))),
      ?_, hI, hperm, hd', hcond⟩
    · simp only [Ex.evalO, Ex.eval, e8b, e8z]
      have : (N : ℝ) ≤ 3 * ((rowsZ rows).length : ℝ) := by exact_mod_cast hAc
      linarith
    · rw [hCS, hAS, e7in, ← hN]
      rw [← hN] at hc
      nlinarith

  set M := (rowsNZ rows).length with hM
  have hM1 : 1 ≤ M := by omega
  obtain ⟨c9, h9, hc9⟩ := halfUp_run inp (k := b + 3) (m := b + 2) (by omega) E8 M e8m
  set E9 : Env := ⟨Function.update E8.sc (b + 3) (((M + 1) / 2 : ℕ) : ℝ), E8.ls⟩ with hE9
  have e9rat : (E9.ls (b + 12)).length = M := by simp [hE9, e8rat, hM]
  obtain ⟨E10, c10, h10, hc10, hK⟩ := selOK.spec inp E9 (b + 16) (b + 12) (b + 3) (b + 4) ((M + 1) / 2)
    (by omega) (by omega) (by omega) (by simp [hE9]) (by omega) (by rw [e9rat]; omega)
  rw [e9rat] at hc10
  have ag10 : Ag (fun s => (b + 16 ≤ s ∧ s < b + 16 + szS) ∨ s = b + 4) E9 E10 :=
    (ag_exec h10).mono fun s hs => selOK.writes _ _ _ _ s hs
  obtain ⟨E11, h11, h11sc, h11o, h11l⟩ := ex_clear inp E10 (b + 10)
  obtain ⟨E12, h12, h12a, h12o, h12l⟩ := ex_set inp E11 (b + 5) (.c 0)
  have e12in : E12.ls inV = rows := by
    rw [h12l, h11l _ (by omega), (ag10 inV (by omega)).2]
    show E8.ls inV = rows
    rw [e8l _ (by omega), e7in]
  obtain ⟨E13, h13, h13sc, h13ls⟩ := ex_sscan inp _ (good_bodyB (d + 1) (d + 1 + 1 + p) b) E12 inV
    (by simp [bodyB, zt, incr, rsTg]; omega)
  set μ := E12.sc (b + 4) with hμ
  have e13sc : ∀ s, E13.sc s = E12.sc s + ((((rows.map fun r =>
      if r 0 ≠ 0 ∧ cR μ r = 0 ∧ s = b + 5 then 1 else 0).sum : ℕ)) : ℝ) := by
    intro s; rw [h13sc, e12in]; simp only [inc_bodyB, ← hμ]
  have e13o : ∀ s, s ≠ b + 5 → E13.sc s = E12.sc s := by
    intro s hs; rw [e13sc, sum_zero_of (fun r => by simp [hs])]; simp
  have e13E : E13.sc (b + 5) = ((rowsE μ rows).length : ℝ) := by
    rw [e13sc]; simp only [and_true]
    rw [sum_ite_count, h12a]; simp [Ex.evalO, Ex.eval, rowsE]
  have e13ls : ∀ L, E13.ls L = E12.ls L ++ rows.flatMap
      (fun r => if r 0 ≠ 0 ∧ cR μ r = 0 ∧ L = b + 10 then [lowB (d + 1) (d + 1 + 1 + p) r] else []) := by
    intro L; rw [h13ls, e12in]; simp only [em_bodyB, ← hμ]
  have e13lin : E13.ls (b + 10) = (rowsE μ rows).map (lowB (d + 1) (d + 1 + 1 + p)) := by
    rw [e13ls, h12l, h11o]; simp only [and_true, List.nil_append]
    exact flatMap_ite rows (fun r => r 0 ≠ 0 ∧ cR μ r = 0) _
  have e13l : ∀ L, L ≠ b + 10 → E13.ls L = E12.ls L := by
    intro L hL; rw [e13ls, flatMap_nil_of (fun r => by simp [hL]), List.append_nil]

  have ag13 : Ag (fun s => s = b + 3 ∨ s = b + 4 ∨ s = b + 5 ∨ s = b + 10 ∨
      (b + 16 ≤ s ∧ s < b + 16 + szS)) E8 E13 := by
    intro s hs
    have s3 : s ≠ b + 3 := fun h => hs (Or.inl h)
    have s4 : s ≠ b + 4 := fun h => hs (Or.inr (Or.inl h))
    have s5 : s ≠ b + 5 := fun h => hs (Or.inr (Or.inr (Or.inl h)))
    have s10 : s ≠ b + 10 := fun h => hs (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have sS : ¬ (b + 16 ≤ s ∧ s < b + 16 + szS) := fun h => hs (Or.inr (Or.inr (Or.inr (Or.inr h))))
    have a10 := ag10 s (by rintro (h | h) <;> [exact sS h; exact s4 h])
    refine ⟨?_, ?_⟩
    · rw [e13o s s5, h12o s s5, h11sc, a10.1]; simp [hE9, s3]
    · rw [e13l s s10, h12l, h11l s s10, a10.2]
  have e13μ : E13.sc (b + 4) = μ := by rw [e13o _ (by omega)]
  have own_of' : ∀ s, b ≤ s → s < b + 16 + szS → Own (szStep szm (d + 1) p) P s :=
    fun s h1 h2 => Or.inl ⟨h1, by show s < b + szStep szm (d + 1) p; rw [hS]; omega⟩
  have hK' : IsKth ((rowsNZ rows).map fun r => r 1 / r 0) ((M + 1) / 2) (E13.sc (b + 4)) := by
    have e : (E9.ls (b + 12)).map (fun row => row 0) = (rowsNZ rows).map fun r => r 1 / r 0 := by
      simp [hE9, e8rat, mkRow_single]
    rw [e13μ, hμ, h12o _ (by omega), h11sc, ← e]; exact hK
  have preBC : PreBC (d + 1) (szStep szm (d + 1) p) P E E13 := by
    refine ⟨pre.ag.trans (ag13.mono fun s hs => own_of' s ?_ ?_), ?_, ?_, ?_, ?_, ?_, hK', ?_, ?_⟩
    · rcases hs with h | h | h | h | h <;> omega
    · rcases hs with h | h | h | h | h <;> omega
    · show E13.ls outV = []
      rw [(ag13 outV (by omega)).2]; exact pre.out
    · show E13.sc b = _
      rw [(ag13 b (by omega)).1]; exact pre.cN
    · show E13.sc (b + 1) = _
      rw [(ag13 (b + 1) (by omega)).1]; exact pre.cZ
    · show E13.sc (b + 8) = _
      rw [(ag13 (b + 8) (by omega)).1]; exact pre.l0
    · show E13.sc (b + 9) = _
      rw [(ag13 (b + 9) (by omega)).1]; exact pre.l1
    · show E13.sc (b + 5) = _
      rw [e13E, e13μ]
    · show E13.ls (b + 10) = _
      rw [e13lin, e13μ]
  have e13b : E13.sc b = (N : ℝ) := by rw [(ag13 b (by omega)).1, e8b]
  have e13E' : E13.sc (b + 5) = ((rowsE (E13.sc (b + 4)) rows).length : ℝ) := by rw [e13E, e13μ]
  have condA : ¬ Ex.evalO E8.sc (.sub (.v b) (.mul (.c 3) (.v (b + 1)))) ≤ 0 := by
    simp only [Ex.evalO, Ex.eval, e8b, e8z, not_le]
    have : 3 * ((rowsZ rows).length : ℝ) < N := by exact_mod_cast (by omega : 3 * (rowsZ rows).length < N)
    linarith
  have hc13 : (E12.ls inV).length = N := by rw [e12in, hN]
  have hMN : M ≤ N := by omega
  have hCSM : CS * (M + 1) ≤ CS * (N + 1) := Nat.mul_le_mul_left _ (by omega)
  by_cases hBc : N ≤ 3 * (rowsE (E13.sc (b + 4)) rows).length
  · obtain ⟨E', c, hex, hc, hI, hperm, hd', hcond⟩ :=
      hB P inp Inv X Ko HP E E13 hI0 hnz hctx preBC (by rw [← hN]; exact hBc)
    change c ≤ (Cm (pL (d + 1) p) + 10) * (rows.length + 1) + Am (pL (d + 1) p) * Ko at hc
    refine ⟨E', _, LExec.seq h1 (LExec.seq h2 (LExec.seq h3 (LExec.seq h4 (LExec.seq h5
      (LExec.seq h6 (LExec.seq h7 (LExec.seq h8 (LExec.seq (LExec.iteF condA
        (LExec.seq h9 (LExec.seq h10 (LExec.seq h11 (LExec.seq h12 (LExec.seq h13
          (LExec.seq (LExec.iteT ?_ hex) LExec.skip))))))) LExec.skip)))))))),
      ?_, hI, hperm, hd', hcond⟩
    · simp only [Ex.evalO, Ex.eval, e13b, e13E']
      have : (N : ℝ) ≤ 3 * ((rowsE (E13.sc (b + 4)) rows).length : ℝ) := by exact_mod_cast hBc
      linarith
    · rw [hCS, hAS, e7in, hc13, ← hN]
      rw [← hN] at hc
      nlinarith
  · obtain ⟨E', c, hex, hc, hI, hperm, hd', hcond⟩ :=
      hC P inp Inv X Ko HP E E13 hI0 hnz hctx preBC
        (by show 3 * (rowsZ rows).length < rows.length; omega)
        (by show 3 * (rowsE (E13.sc (b + 4)) rows).length < rows.length; omega)
    change c ≤ (2 * Cm (pL (d + 1) p) + 30) * (rows.length + 1) + 2 * Am (pL (d + 1) p) * Ko at hc
    refine ⟨E', _, LExec.seq h1 (LExec.seq h2 (LExec.seq h3 (LExec.seq h4 (LExec.seq h5
      (LExec.seq h6 (LExec.seq h7 (LExec.seq h8 (LExec.seq (LExec.iteF condA
        (LExec.seq h9 (LExec.seq h10 (LExec.seq h11 (LExec.seq h12 (LExec.seq h13
          (LExec.seq (LExec.iteF ?_ hex) LExec.skip))))))) LExec.skip)))))))),
      ?_, hI, hperm, hd', hcond⟩
    · simp only [Ex.evalO, Ex.eval, e13b, e13E', not_le]
      have : 3 * ((rowsE (E13.sc (b + 4)) rows).length : ℝ) < N := by exact_mod_cast (by omega :
        3 * (rowsE (E13.sc (b + 4)) rows).length < N)
      linarith
    · rw [hCS, hAS, e7in, hc13, ← hN]
      rw [← hN] at hc
      nlinarith

end MegiddoLP.LL.MDS


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

theorem mkRow_cols0 (sc : ℕ → ℝ) (r r2 : Row) (n : ℕ) :
    mkRow ((cols 0 n).map (Ex.eval sc r r2)) = trunc n r := by
  funext j; rw [cols_eval, mkRow_range]; simp [trunc]

section split
variable (n outV b : ℕ) (sc : ℕ → ℝ) (r r2 : Row)

theorem cmu_eval : (cmu (b + 4) Ex.col).eval sc r r2 = cR (sc (b + 4)) r := rfl

theorem exNR_cols (K : ℕ → Prop) (a k : ℕ) : ∀ e ∈ cols a k, exNR K e := by
  intro e he
  simp only [cols, List.mem_map, List.mem_range] at he
  obtain ⟨j, _, rfl⟩ := he
  trivial

@[simp] theorem exNR_cols_iff (K : ℕ → Prop) (a k : ℕ) : (∀ e ∈ cols a k, exNR K e) ↔ True :=
  ⟨fun _ => trivial, fun _ => exNR_cols K a k⟩

theorem good_split : rsGood (fun s => s = b + 6 ∨ s = b + 7) (bodySplit n outV b) := by
  simp [bodySplit, zt, eneg, incr, emitS, rsGood, exNR, cmu]
  rintro e (he | rfl)
  · exact exNR_cols _ _ _ e he
  · trivial

theorem em_split (L : ℕ) : rsEm sc r r2 (bodySplit n outV b) L =
    if r 0 = 0 then (if L = outV then [ext n r 0] else [])
    else if cR (sc (b + 4)) r < 0 then (if L = b + 14 then [trunc n r] else [])
    else if cR (sc (b + 4)) r = 0 then (if L = b + 15 then [trunc n r] else [])
    else (if L = b + 13 then [trunc n r] else []) := by
  simp only [bodySplit, rsEm_zt, rsEm, emitS, mkRow_ext, mkRow_cols0, incr, Ex.eval, cmu_eval,
    List.nil_append, List.append_nil]
  by_cases h0 : r 0 = 0
  · simp [h0]
  · rcases lt_trichotomy (cR (sc (b + 4)) r) 0 with h | h | h
    · simp [h0, h, h.ne, h.le]
    · simp [h0, h]
    · simp [h0, h, h.ne', not_le.mpr h, not_lt.mpr h.le]

theorem inc_split (s : ℕ) : rsInc sc r r2 (bodySplit n outV b) s =
    if r 0 = 0 then 0
    else if cR (sc (b + 4)) r < 0 then (if s = b + 7 then 1 else 0)
    else if cR (sc (b + 4)) r = 0 then 0
    else (if s = b + 6 then 1 else 0) := by
  simp only [bodySplit, rsInc_zt, rsInc, emitS, incr, Ex.eval, cmu_eval]
  by_cases h0 : r 0 = 0
  · simp [h0]
  · rcases lt_trichotomy (cR (sc (b + 4)) r) 0 with h | h | h
    · simp [h0, h, h.ne, h.le]
    · simp [h0, h]
    · simp [h0, h, h.ne', not_le.mpr h, not_lt.mpr h.le]

end split

theorem perm_zip1 : ∀ (S B : List Row), B.length ≤ S.length →
    ((S.zip B).flatMap (fun pr => [pr.2, pr.1]) ++ S.drop B.length).Perm (B ++ S)
  | S, [], _ => by simp
  | [], _ :: _, h => by simp at h
  | s :: S, b :: B, h => by
      simp only [List.zip_cons_cons, List.flatMap_cons, List.length_cons, List.drop_succ_cons,
        List.cons_append, List.singleton_append, List.append_assoc]
      have ih := perm_zip1 S B (by simp at h; omega)
      refine List.Perm.cons b ?_
      refine List.Perm.trans (List.Perm.cons s ih) ?_
      exact List.perm_middle.symm

theorem perm_zip2 : ∀ (S B : List Row), B.length ≤ S.length →
    ((S.zip B).flatMap (fun pr => [pr.1, pr.2]) ++ S.drop B.length).Perm (S ++ B)
  | S, [], _ => by simp
  | [], _ :: _, h => by simp at h
  | s :: S, b :: B, h => by
      simp only [List.zip_cons_cons, List.flatMap_cons, List.length_cons, List.drop_succ_cons,
        List.cons_append, List.singleton_append, List.append_assoc]
      have ih := perm_zip2 S B (by simp at h; omega)
      refine List.Perm.cons s ?_
      refine List.Perm.trans (List.Perm.cons b ih) ?_
      exact List.perm_middle.symm

theorem mem_zip_fst {S B : List Row} {pr : Row × Row} (h : pr ∈ S.zip B) : pr.1 ∈ S :=
  (List.of_mem_zip h).1
theorem mem_zip_snd {S B : List Row} {pr : Row × Row} (h : pr ∈ S.zip B) : pr.2 ∈ B :=
  (List.of_mem_zip h).2

theorem good_pair_emit (L : ℕ) (es : List Ex) : rsGood (fun _ => False) (.emit L es) :=
  fun e _ => exNR_false e

theorem good_emitS (L n : ℕ) (s : ℝ) : rsGood (fun _ => False) (emitS L n s) :=
  fun e _ => exNR_false e

theorem g1_eval21 (D n μv : ℕ) (sc : ℕ → ℝ) (r r2 : Row) :
    mkRow ((g1Es D n μv Ex.col2 Ex.col).map (Ex.eval sc r r2)) = g1Row D n (sc μv) r2 r :=
  g1_eval D n μv Ex.col2 Ex.col sc r r2 r2 r (fun _ => rfl) (fun _ => rfl)

theorem g1_eval12 (D n μv : ℕ) (sc : ℕ → ℝ) (r r2 : Row) :
    mkRow ((g1Es D n μv Ex.col Ex.col2).map (Ex.eval sc r r2)) = g1Row D n (sc μv) r r2 :=
  g1_eval D n μv Ex.col Ex.col2 sc r r2 r r2 (fun _ => rfl) (fun _ => rfl)

@[simp] theorem flatMap_fun_nil {α β : Type} (l : List α) : l.flatMap (fun _ => ([] : List β)) = [] := by
  induction l <;> simp_all

theorem em_pair_b (outV n : ℕ) (sc : ℕ → ℝ) (r h : Row) (L : ℕ) :
    rsEm sc r h (emitS outV n 0) L = if L = outV then [ext n r 0] else [] := by
  simp only [emitS, rsEm, mkRow_ext]

theorem em_emit_cols (L' n : ℕ) (sc : ℕ → ℝ) (r h : Row) (L : ℕ) :
    rsEm sc r h (.emit L' (cols 0 n)) L = if L = L' then [trunc n r] else [] := by
  simp [rsEm, mkRow_cols0]

theorem flatMap_if_eq {α : Type} (l : List α) (f : α → Row) (L L' : ℕ) :
    l.flatMap (fun a => if L = L' then [f a] else []) = if L = L' then l.map f else [] := by
  split_ifs <;> simp [List.map_eq_flatMap]

theorem pairing_run (inp : ℤ → ℝ) (D : ℕ) (P : Prm) (E19 : Env) (μ : ℝ) (Gl Ll El : List Row)
    (hout : P.outV < P.b)
    (hG : E19.ls (P.b + 13) = Gl) (hL : E19.ls (P.b + 14) = Ll) (hE : E19.ls (P.b + 15) = El)
    (hcG : E19.sc (P.b + 6) = Gl.length) (hcL : E19.sc (P.b + 7) = Ll.length)
    (hμ : E19.sc (P.b + 4) = μ)
    (hm1 : Ll.length ≤ Gl.length → Gl.length ≤ Ll.length + El.length)
    (hm2 : Gl.length < Ll.length → Ll.length ≤ Gl.length + El.length)
    (hEt : ∀ r ∈ El, trunc (D + 1 + P.p) r = r) :
    ∃ (E' : Env) (c : ℕ) (pairs : List (Row × Row)) (left : List Row), LExec inp (pairing D P) E19 E' c ∧
      c ≤ 2 * (Gl.length + Ll.length + El.length) + 10 ∧
      E'.ls (P.b + 10) = pairs.map (fun pq => g1Row D (D + 1 + P.p) μ pq.1 pq.2) ∧
      E'.ls P.outV = E19.ls P.outV ++ left.map (fun r => ext (D + 1 + P.p) r 0) ∧
      E'.sc = E19.sc ∧
      (∀ s, s ≠ P.b + 10 → s ≠ P.b + 13 → s ≠ P.b + 14 → s ≠ P.outV → E'.ls s = E19.ls s) ∧
      ((pairs.flatMap fun pq => [pq.1, pq.2]) ++ left).Perm (Gl ++ Ll ++ El) ∧
      (∀ pq ∈ pairs, (pq.1 ∈ Gl ++ El ∧ pq.2 ∈ Ll) ∨ (pq.1 ∈ Gl ∧ pq.2 ∈ Ll ++ El)) ∧
      max Gl.length Ll.length ≤ pairs.length ∧ pairs.length ≤ Gl.length + Ll.length + El.length := by
  have hEt' : El.map (trunc (D + 1 + P.p)) = El := by
    conv_rhs => rw [← List.map_id El]
    exact List.map_congr_left hEt
  have n13 : P.outV ≠ P.b + 13 := by omega
  have n14 : P.outV ≠ P.b + 14 := by omega
  have n10 : P.outV ≠ P.b + 10 := by omega
  have hb2 : ∀ (sc : ℕ → ℝ) (r h h' : Row) (L : ℕ),
      rsEm sc r h (emitS P.outV (D + 1 + P.p) 0) L = rsEm sc r h' (emitS P.outV (D + 1 + P.p) 0) L := by
    intro sc r h h' L; simp [em_pair_b]
  by_cases hLG : Ll.length ≤ Gl.length
  ·
    obtain ⟨E1, h1, h1sc, h1ls⟩ := ex_sscan inp _ (good_pair_emit (P.b + 14) (cols 0 (D + 1 + P.p)))
      E19 (P.b + 15) (by simp [rsTg])
    have e1sc : E1.sc = E19.sc := by funext s; rw [h1sc]; simp [rsInc]
    have e1L : ∀ L, E1.ls L = E19.ls L ++ if L = P.b + 14 then El else [] := by
      intro L; rw [h1ls, hE]; simp only [em_emit_cols, flatMap_if_eq]; split_ifs <;> simp [hEt']
    obtain ⟨E2, h2, h2sc, h2T, h2l⟩ := ex_clear inp E1 (P.b + 10)
    have hgA := good_pair_emit (P.b + 10) (g1Es D (D + 1 + P.p) (P.b + 4) Ex.col2 Ex.col)
    have hgB := good_emitS P.outV (D + 1 + P.p) 0
    have hS : E2.ls (P.b + 14) = Ll ++ El := by rw [h2l _ (by omega), e1L]; simp [hL]
    have hB : E2.ls (P.b + 13) = Gl := by rw [h2l _ (by omega), e1L]; simp [hG]
    obtain ⟨hs3, hl3⟩ := scanEnv_next _ _ hgA hgB hb2 E2 (P.b + 13) (E2.ls (P.b + 14))
    have h3 : LExec inp (sscan (P.b + 14) (some (P.b + 13)) (bodyPair1 D (D + 1 + P.p) P.b P.outV)) E2
        (scanEnv E2 (some (P.b + 13)) (RS.next (.emit (P.b + 10) (g1Es D (D + 1 + P.p) (P.b + 4) Ex.col2 Ex.col)) (emitS P.outV (D + 1 + P.p) 0)) (E2.ls (P.b + 14)))
        ((E2.ls (P.b + 14)).length + 1) := by
      rw [sscan_eq (by simp [bodyPair1, rsTg, emitS]; omega) (by simp [bodyPair1, rsTg, emitS]; omega)]
      exact LExec.scan
    generalize scanEnv E2 (some (P.b + 13)) (RS.next (.emit (P.b + 10) (g1Es D (D + 1 + P.p) (P.b + 4) Ex.col2 Ex.col)) (emitS P.outV (D + 1 + P.p) 0)) (E2.ls (P.b + 14))
      = E3 at h3 hs3 hl3
    refine ⟨E3, _, (((Ll ++ El).zip Gl).map fun pr => (pr.2, pr.1)), (Ll ++ El).drop Gl.length,
      LExec.iteT ?_ (LExec.seq h1 (LExec.seq h2 (LExec.seq h3 LExec.skip))), ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · simp only [Ex.evalO, Ex.eval, hcG, hcL]
      have : (Ll.length : ℝ) ≤ Gl.length := by exact_mod_cast hLG
      linarith
    · rw [hE, hS]; simp; omega
    · rw [hl3, h2T, hS, hB, h2sc, e1sc]
      simp only [em_pair_b, if_neg n10.symm, List.flatMap_nil, List.append_nil, List.nil_append, rsEm,
        if_true, g1_eval21, hμ, List.map_map, flatMap_fun_nil]
      rw [← List.map_eq_flatMap]; rfl
    · rw [hl3, h2l _ n10, e1L, if_neg n14, List.append_nil, hS, hB, h2sc, e1sc]
      simp only [em_pair_b, if_true, rsEm, if_neg n10, flatMap_fun_nil, List.append_nil]
      rw [← List.map_eq_flatMap]
    · rw [hs3, h2sc, e1sc]
    · intro s s10 s13 s14 so
      rw [hl3, h2l _ s10, e1L, if_neg s14]
      simp only [em_pair_b, if_neg so, rsEm, if_neg s10, flatMap_fun_nil, List.append_nil]
    · rw [List.flatMap_map]
      have := perm_zip1 (Ll ++ El) Gl (by simp; exact hm1 hLG)
      simpa [List.append_assoc] using this
    · intro pq hpq
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hpq
      exact Or.inr ⟨mem_zip_snd hpr, mem_zip_fst hpr⟩
    · simp only [List.length_map, List.length_zip, List.length_append]
      have := hm1 hLG; omega
  ·
    have hGL : Gl.length < Ll.length := by omega
    obtain ⟨E1, h1, h1sc, h1ls⟩ := ex_sscan inp _ (good_pair_emit (P.b + 13) (cols 0 (D + 1 + P.p)))
      E19 (P.b + 15) (by simp [rsTg])
    have e1sc : E1.sc = E19.sc := by funext s; rw [h1sc]; simp [rsInc]
    have e1L : ∀ L, E1.ls L = E19.ls L ++ if L = P.b + 13 then El else [] := by
      intro L; rw [h1ls, hE]; simp only [em_emit_cols, flatMap_if_eq]; split_ifs <;> simp [hEt']
    obtain ⟨E2, h2, h2sc, h2T, h2l⟩ := ex_clear inp E1 (P.b + 10)
    have hgA := good_pair_emit (P.b + 10) (g1Es D (D + 1 + P.p) (P.b + 4) Ex.col Ex.col2)
    have hgB := good_emitS P.outV (D + 1 + P.p) 0
    have hS : E2.ls (P.b + 13) = Gl ++ El := by rw [h2l _ (by omega), e1L]; simp [hG]
    have hB : E2.ls (P.b + 14) = Ll := by rw [h2l _ (by omega), e1L]; simp [hL]
    obtain ⟨hs3, hl3⟩ := scanEnv_next _ _ hgA hgB hb2 E2 (P.b + 14) (E2.ls (P.b + 13))
    have h3 : LExec inp (sscan (P.b + 13) (some (P.b + 14)) (bodyPair2 D (D + 1 + P.p) P.b P.outV)) E2
        (scanEnv E2 (some (P.b + 14)) (RS.next (.emit (P.b + 10) (g1Es D (D + 1 + P.p) (P.b + 4) Ex.col Ex.col2)) (emitS P.outV (D + 1 + P.p) 0)) (E2.ls (P.b + 13)))
        ((E2.ls (P.b + 13)).length + 1) := by
      rw [sscan_eq (by simp [bodyPair2, rsTg, emitS]; omega) (by simp [bodyPair2, rsTg, emitS]; omega)]
      exact LExec.scan
    generalize scanEnv E2 (some (P.b + 14)) (RS.next (.emit (P.b + 10) (g1Es D (D + 1 + P.p) (P.b + 4) Ex.col Ex.col2)) (emitS P.outV (D + 1 + P.p) 0)) (E2.ls (P.b + 13))
      = E3 at h3 hs3 hl3
    refine ⟨E3, _, (Gl ++ El).zip Ll, (Gl ++ El).drop Ll.length,
      LExec.iteF ?_ (LExec.seq h1 (LExec.seq h2 (LExec.seq h3 LExec.skip))), ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · simp only [Ex.evalO, Ex.eval, hcG, hcL]
      have : (Gl.length : ℝ) < Ll.length := by exact_mod_cast hGL
      linarith
    · rw [hE, hS]; simp; omega
    · rw [hl3, h2T, hS, hB, h2sc, e1sc]
      simp only [em_pair_b, if_neg n10.symm, List.flatMap_nil, List.append_nil, List.nil_append, rsEm,
        if_true, g1_eval12, hμ, flatMap_fun_nil]
      rw [← List.map_eq_flatMap]
    · rw [hl3, h2l _ n10, e1L, if_neg n13, List.append_nil, hS, hB, h2sc, e1sc]
      simp only [em_pair_b, if_true, rsEm, if_neg n10, flatMap_fun_nil, List.append_nil]
      rw [← List.map_eq_flatMap]
    · rw [hs3, h2sc, e1sc]
    · intro s s10 s13 s14 so
      rw [hl3, h2l _ s10, e1L, if_neg s13]
      simp only [em_pair_b, if_neg so, rsEm, if_neg s10, flatMap_fun_nil, List.append_nil]
    · have := perm_zip2 (Gl ++ El) Ll (by simp; exact hm2 hGL)
      refine this.trans ?_
      simp only [List.append_assoc]
      exact List.Perm.append_left Gl List.perm_append_comm
    · intro pq hpq
      exact Or.inl ⟨mem_zip_fst hpq, mem_zip_snd hpq⟩
    · simp only [List.length_zip, List.length_append]
      have := hm2 hGL; omega

end MegiddoLP.LL.MDS


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

noncomputable def pq0 (D n : ℕ) (o : Row) : List Row := [ext n (shP D o) 0, ext n (shQ D n o) 0]

noncomputable def finR (D n : ℕ) (o : Row) : List Row :=
  if o (D + 2 * n + 1) = 0 then pq0 D n o
  else if o (D + 2 * n) - o (D + 2 * n + 1) = 0 then
    [ext n (shP D o) 0, ext n (shQ D n o) (if o (D + n) ≤ 0 then o (D + 2 * n) else 0 - o (D + 2 * n))]
  else [ext n (shP D o) (if o D ≤ 0 then 0 - o (D + 2 * n) else o (D + 2 * n)), ext n (shQ D n o) 0]

theorem extA_shP (sc : ℕ → ℝ) (o r2 : Row) (D n : ℕ) (e : Ex) :
    mkRow ((cols D n ++ [e]).map (Ex.eval sc o r2)) = ext n (shP D o) (e.eval sc o r2) :=
  mkRow_extA sc o r2 D n e

theorem extA_shQ (sc : ℕ → ℝ) (o r2 : Row) (D n : ℕ) (e : Ex) :
    mkRow ((cols (D + n) n ++ [e]).map (Ex.eval sc o r2)) = ext n (shQ D n o) (e.eval sc o r2) := by
  rw [mkRow_extA]; rfl

@[simp] theorem shP_add (D n : ℕ) (o : Row) : shP (D + n) o = shQ D n o := rfl

theorem good_R1 (D n b outV : ℕ) : rsGood (fun _ => False) (bodyR1 D n b outV) := by
  simp [bodyR1, zt, eneg, rsGood, exNR_false]

theorem good_fin (D n outV : ℕ) : rsGood (fun _ => False) (bodyFin D n outV) := by
  simp [bodyFin, zt, eneg, rsGood, exNR_false]

theorem em_R1 (D n b outV : ℕ) (h : outV ≠ b + 10) (sc : ℕ → ℝ) (o r2 : Row) (L : ℕ) :
    rsEm sc o r2 (bodyR1 D n b outV) L =
      if o (D + 2 * n + 1) = 0 then (if L = outV then pq0 D n o else [])
      else (if L = b + 10 then [g2Row D n (sc (b + 4)) o] else []) := by
  simp only [bodyR1, rsEm_zt, rsEm, extA_shP, extA_shQ, g2_eval, Ex.eval, pq0]
  split_ifs <;> simp_all

theorem em_fin (D n outV : ℕ) (sc : ℕ → ℝ) (o r2 : Row) (L : ℕ) :
    rsEm sc o r2 (bodyFin D n outV) L = if L = outV then finR D n o else [] := by
  simp only [bodyFin, rsEm_zt, rsEm, extA_shP, extA_shQ, Ex.eval, eneg, finR, pq0]
  split_ifs <;> simp_all

theorem perm_split (μ : ℝ) : ∀ rows : List Row,
    (rowsZ rows ++ rowsG μ rows ++ rowsL μ rows ++ rowsE μ rows).Perm rows
  | [] => by simp [rowsZ, rowsG, rowsL, rowsE]
  | r :: rows => by
      have ih := perm_split μ rows
      simp [rowsZ, rowsG, rowsL, rowsE] at ih
      by_cases h0 : r 0 = 0
      · simp [rowsZ, rowsG, rowsL, rowsE, h0]; exact ih
      · rcases lt_trichotomy (cR μ r) 0 with h | h | h
        · simp [rowsZ, rowsG, rowsL, rowsE, List.filter_cons, h0, h, h.ne, not_lt.mpr h.le]
          rw [← List.append_assoc]
          exact List.perm_middle.trans (List.Perm.cons r (by simpa using ih))
        · simp [rowsZ, rowsG, rowsL, rowsE, List.filter_cons, h0, h]
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.perm_middle.trans (List.Perm.cons r (by simpa using ih))
        · simp [rowsZ, rowsG, rowsL, rowsE, List.filter_cons, h0, h, h.ne', not_lt.mpr h.le]
          exact List.perm_middle.trans (List.Perm.cons r ih)

end MegiddoLP.LL.MDS


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

def PairGood (μ : ℝ) (n : ℕ) (pq : Row × Row) : Prop :=
  pq.1 0 ≠ 0 ∧ pq.2 0 ≠ 0 ∧ 0 ≤ cR μ pq.1 ∧ cR μ pq.2 ≤ 0 ∧ cR μ pq.2 < cR μ pq.1 ∧
    trunc n pq.1 = pq.1 ∧ trunc n pq.2 = pq.2

theorem cR_trunc {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) (r : Row) : cR μ (trunc n r) = cR μ r := by
  simp [cR, trunc, show 0 < n by omega, show 1 < n by omega]

theorem memG_cls {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} {rows : List Row} {x : Row}
    (h : x ∈ (rowsG μ rows).map (trunc n)) : x 0 ≠ 0 ∧ 0 < cR μ x ∧ trunc n x = x := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  simp only [rowsG, List.mem_filter, decide_eq_true_eq] at hr
  exact ⟨by simpa [trunc, show 0 < n by omega] using hr.2.1, by rw [cR_trunc hn]; exact hr.2.2,
    trunc_trunc le_rfl r⟩

theorem memL_cls {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} {rows : List Row} {x : Row}
    (h : x ∈ (rowsL μ rows).map (trunc n)) : x 0 ≠ 0 ∧ cR μ x < 0 ∧ trunc n x = x := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  simp only [rowsL, List.mem_filter, decide_eq_true_eq] at hr
  exact ⟨by simpa [trunc, show 0 < n by omega] using hr.2.1, by rw [cR_trunc hn]; exact hr.2.2,
    trunc_trunc le_rfl r⟩

theorem memE_cls {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} {rows : List Row} {x : Row}
    (h : x ∈ (rowsE μ rows).map (trunc n)) : x 0 ≠ 0 ∧ cR μ x = 0 ∧ trunc n x = x := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  simp only [rowsE, List.mem_filter, decide_eq_true_eq] at hr
  exact ⟨by simpa [trunc, show 0 < n by omega] using hr.2.1, by rw [cR_trunc hn]; exact hr.2.2,
    trunc_trunc le_rfl r⟩

theorem pairGood_of_mem {μ : ℝ} {n : ℕ} (hn : 2 ≤ n) {rows : List Row} {pq : Row × Row}
    (h : (pq.1 ∈ (rowsG μ rows).map (trunc n) ++ (rowsE μ rows).map (trunc n) ∧
          pq.2 ∈ (rowsL μ rows).map (trunc n)) ∨
        (pq.1 ∈ (rowsG μ rows).map (trunc n) ∧
          pq.2 ∈ (rowsL μ rows).map (trunc n) ++ (rowsE μ rows).map (trunc n))) :
    PairGood μ n pq := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨b0, b1, b2⟩ := memL_cls hn h2
    rcases List.mem_append.mp h1 with h1 | h1
    · obtain ⟨a0, a1, a2⟩ := memG_cls hn h1
      exact ⟨a0, b0, a1.le, b1.le, by linarith, a2, b2⟩
    · obtain ⟨a0, a1, a2⟩ := memE_cls hn h1
      exact ⟨a0, b0, a1.ge, b1.le, by linarith, a2, b2⟩
  · obtain ⟨a0, a1, a2⟩ := memG_cls hn h1
    rcases List.mem_append.mp h2 with h2 | h2
    · obtain ⟨b0, b1, b2⟩ := memL_cls hn h2
      exact ⟨a0, b0, a1.le, b1.le, by linarith, a2, b2⟩
    · obtain ⟨b0, b1, b2⟩ := memE_cls hn h2
      exact ⟨a0, b0, a1.le, b1.le, by linarith, a2, b2⟩

theorem g1_nz {d n : ℕ} (hd : 1 ≤ d) {μ : ℝ} {pq : Row × Row} (h : PairGood μ n pq) :
    ∃ j < d, g1Row (d + 1) n μ pq.1 pq.2 j ≠ 0 := by
  refine ⟨0, by omega, ?_⟩
  rw [g1Row_0 d n μ _ _ hd]
  have := h.2.2.2.2.1
  intro h0; linarith

theorem chain1 {d p : ℕ} (hd : 1 ≤ d) {μ : ℝ} {pairs : List (Row × Row)} {Lout1 : List Row}
    (hpg : ∀ pq ∈ pairs, PairGood μ (d + 1 + 1 + p) pq)
    (hp1 : (Lout1.map (trunc (d + 1 + pL (d + 1) p))).Perm
      ((pairs.map fun pq => g1Row (d + 1) (d + 1 + 1 + p) μ pq.1 pq.2).map
        (trunc (d + 1 + pL (d + 1) p)))) {o : Row} (ho : o ∈ Lout1) :
    ∃ pq ∈ pairs, PairGood μ (d + 1 + 1 + p) pq ∧
      (∀ j < d + 1 + 1 + p, shP (d + 1) o j = pq.1 j) ∧
      (∀ j < d + 1 + 1 + p, shQ (d + 1) (d + 1 + 1 + p) o j = pq.2 j) ∧
      trunc (d + 1 + pL (d + 1) p) o =
        trunc (d + 1 + pL (d + 1) p) (g1Row (d + 1) (d + 1 + 1 + p) μ pq.1 pq.2) := by
  obtain ⟨ℓ, hℓ, he⟩ := mem_trunc hp1 ho
  obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hℓ
  have hn' : d + 1 + pL (d + 1) p = d + 1 + 2 * (d + 1 + 1 + p) + 1 := by unfold pL; omega
  refine ⟨pq, hpq, hpg pq hpq, fun j hj => ?_, fun j hj => ?_, he⟩
  · simp only [shP]; rw [trunc_eq_at he (by omega), g1Row_P d _ μ _ _ hd hj]
  · simp only [shQ]; rw [trunc_eq_at he (by omega), g1Row_Q d _ μ _ _ hd hj]

theorem g2_nz {d p : ℕ} (hd : 1 ≤ d) {μ : ℝ} {pairs : List (Row × Row)} {Lout1 : List Row}
    (hpg : ∀ pq ∈ pairs, PairGood μ (d + 1 + 1 + p) pq)
    (hp1 : (Lout1.map (trunc (d + 1 + pL (d + 1) p))).Perm
      ((pairs.map fun pq => g1Row (d + 1) (d + 1 + 1 + p) μ pq.1 pq.2).map
        (trunc (d + 1 + pL (d + 1) p)))) :
    ∀ o ∈ Lout1, ∃ j < d, g2Row (d + 1) (d + 1 + 1 + p) μ o j ≠ 0 := by
  intro o ho
  obtain ⟨pq, _, hg, hP, hQ, _⟩ := chain1 hd hpg hp1 ho
  refine ⟨0, by omega, ?_⟩
  rw [g2Row_0 d _ μ o hd]
  have e1 : cR μ (shQ (d + 1) (d + 1 + 1 + p) o) = cR μ pq.2 := by
    simp only [cR]; rw [hQ 0 (by omega), hQ 1 (by omega)]
  have e2 : cR μ (shP (d + 1) o) = cR μ pq.1 := by
    simp only [cR]; rw [hP 0 (by omega), hP 1 (by omega)]
  rw [e1, e2]
  have := hg.2.2.2.2.1
  intro h0; linarith

noncomputable def pqT (D n : ℕ) (o : Row) : List Row := [trunc n (shP D o), trunc n (shQ D n o)]

theorem pqT_trunc {D n n' : ℕ} (h : D + 2 * n ≤ n') (o : Row) : pqT D n (trunc n' o) = pqT D n o := by
  simp only [pqT, List.cons.injEq, and_true]
  constructor
  · funext j; simp only [trunc, shP]; split_ifs <;> first | rfl | omega
  · funext j; simp only [trunc, shQ]; split_ifs <;> first | rfl | omega

theorem pq0_map (D n : ℕ) (o : Row) : (pq0 D n o).map (trunc n) = pqT D n o := by
  simp [pq0, pqT, trunc_ext]

theorem finR_map (D n : ℕ) (o : Row) : (finR D n o).map (trunc n) = pqT D n o := by
  unfold finR; split_ifs <;> simp [pq0, pqT, trunc_ext]

theorem pqT_g2 {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (μ : ℝ) (o : Row) :
    pqT (d + 1) n (g2Row (d + 1) n μ o) = pqT (d + 1) n o := by
  simp only [pqT, List.cons.injEq, and_true]
  constructor
  · funext j; simp only [trunc, shP]; split_ifs with hj
    · exact g2Row_pay d n μ o hd (by omega)
    · rfl
  · funext j; simp only [trunc, shQ]; split_ifs with hj
    · rw [show d + 1 + n + j = d + 1 + (n + j) by omega, g2Row_pay d n μ o hd (by omega)]
    · rfl

theorem pqT_g1 {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (μ : ℝ) (P Q : Row) (hP : trunc n P = P)
    (hQ : trunc n Q = Q) : pqT (d + 1) n (g1Row (d + 1) n μ P Q) = [P, Q] := by
  simp only [pqT, List.cons.injEq, and_true]
  constructor
  · conv_rhs => rw [← hP]
    funext j; simp only [trunc, shP]; split_ifs with hj
    · exact g1Row_P d n μ P Q hd hj
    · rfl
  · conv_rhs => rw [← hQ]
    funext j; simp only [trunc, shQ]; split_ifs with hj
    · exact g1Row_Q d n μ P Q hd hj
    · rfl

theorem flatMap_ite_nil {α β : Type} (l : List α) (q : α → Prop) [DecidablePred q] (f : α → List β) :
    l.flatMap (fun o => if q o then f o else []) = (l.filter fun o => decide (q o)).flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : q a <;> simp [h, ih]

theorem flatMap_congr_mem {α β : Type} (l : List α) (f g : α → List β) (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

noncomputable def outC (d p : ℕ) (rows left Lout1 Lout2 : List Row) : List Row :=
  (rowsZ rows).map (fun r => ext (d + 1 + 1 + p) r 0) ++ left.map (fun r => ext (d + 1 + 1 + p) r 0) ++
    Lout1.flatMap (fun o => if o (d + 1 + pL (d + 1) p) = 0 then pq0 (d + 1) (d + 1 + 1 + p) o else []) ++
    Lout2.flatMap (finR (d + 1) (d + 1 + 1 + p))

theorem caseC_perm {d p : ℕ} (hd : 1 ≤ d) (μ : ℝ) (rows : List Row) (pairs : List (Row × Row))
    (left Lout1 Lout2 : List Row)
    (hpg : ∀ pq ∈ pairs, PairGood μ (d + 1 + 1 + p) pq)
    (hpairs : ((pairs.flatMap fun pq => [pq.1, pq.2]) ++ left).Perm
      ((rowsG μ rows).map (trunc (d + 1 + 1 + p)) ++ (rowsL μ rows).map (trunc (d + 1 + 1 + p)) ++
        (rowsE μ rows).map (trunc (d + 1 + 1 + p))))
    (hp1 : (Lout1.map (trunc (d + 1 + pL (d + 1) p))).Perm
      ((pairs.map fun pq => g1Row (d + 1) (d + 1 + 1 + p) μ pq.1 pq.2).map
        (trunc (d + 1 + pL (d + 1) p))))
    (hp2 : (Lout2.map (trunc (d + 1 + pL (d + 1) p))).Perm
      (((Lout1.filter fun o => decide (o (d + 1 + pL (d + 1) p) ≠ 0)).map
        (g2Row (d + 1) (d + 1 + 1 + p) μ)).map (trunc (d + 1 + pL (d + 1) p)))) :
    ((outC d p rows left Lout1 Lout2).map (trunc (d + 1 + 1 + p))).Perm
      (rows.map (trunc (d + 1 + 1 + p))) := by
  have hT : ∀ o, pqT (d + 1) (d + 1 + 1 + p) (trunc (d + 1 + pL (d + 1) p) o) =
      pqT (d + 1) (d + 1 + 1 + p) o := pqT_trunc (by unfold pL; omega)
  have hleft : ∀ r ∈ left, trunc (d + 1 + 1 + p) r = r := by
    intro r hr
    have := hpairs.subset (List.mem_append_right _ hr)
    simp only [List.mem_append, List.mem_map] at this
    rcases this with ((⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) <;> exact trunc_trunc le_rfl x
  have eB : left.map (trunc (d + 1 + 1 + p)) = left := by
    conv_rhs => rw [← List.map_id left]
    exact List.map_congr_left hleft
  have eA : ((rowsZ rows).map fun r => ext (d + 1 + 1 + p) r 0).map (trunc (d + 1 + 1 + p)) =
      (rowsZ rows).map (trunc (d + 1 + 1 + p)) := by
    rw [List.map_map]; congr 1; funext r; simp [trunc_ext]
  have eB' : (left.map fun r => ext (d + 1 + 1 + p) r 0).map (trunc (d + 1 + 1 + p)) = left := by
    rw [List.map_map, ← eB]; congr 1; funext r; simp [trunc_ext]
  have eC : (Lout1.flatMap (fun o => if o (d + 1 + pL (d + 1) p) = 0 then
        pq0 (d + 1) (d + 1 + 1 + p) o else [])).map (trunc (d + 1 + 1 + p)) =
      (Lout1.filter fun o => decide (o (d + 1 + pL (d + 1) p) = 0)).flatMap
        (pqT (d + 1) (d + 1 + 1 + p)) := by
    rw [List.map_flatMap, ← flatMap_ite_nil]
    congr 1; funext o; split_ifs <;> simp [pq0_map]
  have eD : (Lout2.flatMap (finR (d + 1) (d + 1 + 1 + p))).map (trunc (d + 1 + 1 + p)) =
      Lout2.flatMap (pqT (d + 1) (d + 1 + 1 + p)) := by
    rw [List.map_flatMap]; congr 1; funext o; exact finR_map _ _ o
  have hF : Lout1.filter (fun o => decide (o (d + 1 + pL (d + 1) p) ≠ 0)) =
      Lout1.filter (fun o => !decide (o (d + 1 + pL (d + 1) p) = 0)) := by
    apply List.filter_congr; intro o _; simp
  have hD : (Lout2.flatMap (pqT (d + 1) (d + 1 + 1 + p))).Perm
      ((Lout1.filter fun o => !decide (o (d + 1 + pL (d + 1) p) = 0)).flatMap
        (pqT (d + 1) (d + 1 + 1 + p))) := by
    have := perm_flatMap_trunc hp2 (pqT (d + 1) (d + 1 + 1 + p)) hT
    rw [List.flatMap_map, hF] at this
    simpa only [pqT_g2 hd] using this
  have hCD : ((Lout1.filter fun o => decide (o (d + 1 + pL (d + 1) p) = 0)).flatMap
        (pqT (d + 1) (d + 1 + 1 + p)) ++
      (Lout1.filter fun o => !decide (o (d + 1 + pL (d + 1) p) = 0)).flatMap
        (pqT (d + 1) (d + 1 + 1 + p))).Perm (Lout1.flatMap (pqT (d + 1) (d + 1 + 1 + p))) := by
    rw [← List.flatMap_append]
    exact (List.filter_append_perm _ Lout1).flatMap_right _
  have h1 : (Lout1.flatMap (pqT (d + 1) (d + 1 + 1 + p))).Perm
      (pairs.flatMap fun pq => [pq.1, pq.2]) := by
    refine (perm_flatMap_trunc hp1 _ hT).trans (List.Perm.of_eq ?_)
    rw [List.flatMap_map]
    apply flatMap_congr_mem
    intro pq hpq
    have hg := hpg pq hpq
    exact pqT_g1 hd _ μ _ _ hg.2.2.2.2.2.1 hg.2.2.2.2.2.2
  unfold outC
  rw [List.map_append, List.map_append, List.map_append, eA, eB', eC, eD]
  simp only [List.append_assoc]
  refine List.Perm.trans (List.Perm.append_left _ (List.Perm.append_left left
    ((hD.append_left _).trans (hCD.trans h1)))) ?_
  refine (List.Perm.append_left _ (List.perm_append_comm.trans hpairs)).trans ?_
  have := (perm_split μ rows).map (trunc (d + 1 + 1 + p))
  simp only [List.map_append, List.append_assoc] at this ⊢
  exact this

end MegiddoLP.LL.MDS


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

noncomputable def c4V (Dtop : ℕ) (ctx : List (ℕ × ℕ)) (sc : ℕ → ℝ) (d : ℕ) (x : ℕ → ℝ) (r : Row) : ℝ :=
  dotN Dtop (liftAll ctx sc (trunc (d + 1) r)) x - r (d + 1)

theorem c4V_congr {Dtop : ℕ} {ctx : List (ℕ × ℕ)} {sc : ℕ → ℝ} {d n : ℕ} {x : ℕ → ℝ} {R P : Row}
    (hn : d + 1 < n) (h : ∀ j < n, R j = P j) : c4V Dtop ctx sc d x R = c4V Dtop ctx sc d x P := by
  have : trunc (d + 1) R = trunc (d + 1) P := by
    funext j; simp only [trunc]; split_ifs with hj
    · exact h j (by omega)
    · rfl
  simp only [c4V, this, h (d + 1) hn]

theorem c4V_ext {Dtop : ℕ} {ctx : List (ℕ × ℕ)} {sc : ℕ → ℝ} {d n : ℕ} {x : ℕ → ℝ}
    (hn : d + 1 < n) (X : Row) (s : ℝ) : c4V Dtop ctx sc d x (ext n X s) = c4V Dtop ctx sc d x X :=
  c4V_congr hn (fun _ hj => ext_lt hj X s)

theorem c4_val_g1 {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (μ : ℝ) (P Q : Row) (hP : P 0 ≠ 0) (hQ : Q 0 ≠ 0)
    (Dtop : ℕ) (ctx : List (ℕ × ℕ)) (sc x : ℕ → ℝ) :
    dotN Dtop (liftAll ctx sc (lift1 0 1 (trunc d (g1Row (d + 1) n μ P Q)))) x -
        g1Row (d + 1) n μ P Q d =
      (P 0)⁻¹ * c4V Dtop ctx sc d x P - (Q 0)⁻¹ * c4V Dtop ctx sc d x Q := by
  rw [lift_g1 hd μ P Q hP hQ, g1Row_d d n μ P Q hd]
  have := Fv_lin Dtop ctx sc x (P 0)⁻¹ (-(Q 0)⁻¹) (trunc (d + 1) P) (trunc (d + 1) Q)
  simp only [Fv] at this
  rw [this]; simp only [c4V, div_eq_inv_mul]; ring

theorem c4_val_g2 {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (μ : ℝ) (o : Row) (hP : shP (d + 1) o 0 ≠ 0)
    (hQ : shQ (d + 1) n o 0 ≠ 0) (Dtop : ℕ) (ctx : List (ℕ × ℕ)) (sc x : ℕ → ℝ) :
    dotN Dtop (liftAll ctx sc (lift1 1 μ (trunc d (g2Row (d + 1) n μ o)))) x - g2Row (d + 1) n μ o d =
      cR μ (shQ (d + 1) n o) * ((shP (d + 1) o 0)⁻¹ * c4V Dtop ctx sc d x (shP (d + 1) o)) -
        cR μ (shP (d + 1) o) * ((shQ (d + 1) n o 0)⁻¹ * c4V Dtop ctx sc d x (shQ (d + 1) n o)) := by
  rw [lift_g2 hd μ o hP hQ, g2Row_d d n μ o hd]
  have := Fv_lin Dtop ctx sc x (cR μ (shQ (d + 1) n o) * (shP (d + 1) o 0)⁻¹)
    (-(cR μ (shP (d + 1) o) * (shQ (d + 1) n o 0)⁻¹)) (trunc (d + 1) (shP (d + 1) o))
    (trunc (d + 1) (shQ (d + 1) n o))
  simp only [Fv] at this
  rw [this]; simp only [c4V, div_eq_inv_mul]; ring

theorem c4_chain1 {d p : ℕ} (hd : 1 ≤ d) {μ : ℝ} {pairs : List (Row × Row)} {Lout1 : List Row}
    (hpg : ∀ pq ∈ pairs, PairGood μ (d + 1 + 1 + p) pq)
    (hp1 : (Lout1.map (trunc (d + 1 + pL (d + 1) p))).Perm
      ((pairs.map fun pq => g1Row (d + 1) (d + 1 + 1 + p) μ pq.1 pq.2).map
        (trunc (d + 1 + pL (d + 1) p)))) {o : Row} (ho : o ∈ Lout1) :
    ∃ pq ∈ pairs, PairGood μ (d + 1 + 1 + p) pq ∧ (∀ j < d + 1 + 1 + p, o (d + 1 + j) = pq.1 j) ∧
      (∀ j < d + 1 + 1 + p, o (d + 1 + (d + 1 + 1 + p) + j) = pq.2 j) ∧
      trunc d o = trunc d (g1Row (d + 1) (d + 1 + 1 + p) μ pq.1 pq.2) ∧
      o d = g1Row (d + 1) (d + 1 + 1 + p) μ pq.1 pq.2 d := by
  obtain ⟨ℓ, hℓ, he⟩ := mem_trunc hp1 ho
  obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hℓ
  have hN : d + 1 + pL (d + 1) p = d + 1 + 2 * (d + 1 + 1 + p) + 1 := by unfold pL; omega
  refine ⟨pq, hpq, hpg pq hpq, fun j hj => ?_, fun j hj => ?_, trunc_eq_trunc he (by omega),
    trunc_eq_at he (by omega)⟩
  · rw [trunc_eq_at he (by omega), g1Row_P d _ μ _ _ hd hj]
  · rw [trunc_eq_at he (by omega), g1Row_Q d _ μ _ _ hd hj]

theorem c4_chain2 {d p : ℕ} (hd : 1 ≤ d) {μ : ℝ} {Lout1 Lout2 : List Row}
    (hp2 : (Lout2.map (trunc (d + 1 + pL (d + 1) p))).Perm
      (((Lout1.filter fun o => decide (o (d + 1 + pL (d + 1) p) ≠ 0)).map
        (g2Row (d + 1) (d + 1 + 1 + p) μ)).map (trunc (d + 1 + pL (d + 1) p)))) {o : Row}
    (ho : o ∈ Lout2) :
    ∃ o1 ∈ Lout1, o1 (d + 1 + pL (d + 1) p) ≠ 0 ∧
      (∀ j < 2 * (d + 1 + 1 + p), o (d + 1 + j) = o1 (d + 1 + j)) ∧
      o (d + 1 + 2 * (d + 1 + 1 + p)) = o1 (d + 1 + pL (d + 1) p) ∧
      trunc d o = trunc d (g2Row (d + 1) (d + 1 + 1 + p) μ o1) ∧
      o d = g2Row (d + 1) (d + 1 + 1 + p) μ o1 d := by
  obtain ⟨ℓ, hℓ, he⟩ := mem_trunc hp2 ho
  obtain ⟨o1, ho1, rfl⟩ := List.mem_map.mp hℓ
  rw [List.mem_filter, decide_eq_true_eq] at ho1
  have hN : d + 1 + pL (d + 1) p = d + 1 + 2 * (d + 1 + 1 + p) + 1 := by unfold pL; omega
  refine ⟨o1, ho1.1, ho1.2, fun j hj => ?_, ?_, trunc_eq_trunc he (by omega),
    trunc_eq_at he (by omega)⟩
  · rw [trunc_eq_at he (by omega), g2Row_pay d _ μ o1 hd hj]
  · rw [trunc_eq_at he (by omega), g2Row_s d _ μ o1 hd, hN]

theorem c4_finR_pm (D n : ℕ) (o : Row)
    (hs1 : o (D + 2 * n + 1) ≠ 0 → o (D + 2 * n) = 1 ∨ o (D + 2 * n) = -1) :
    ∀ r ∈ finR D n o, r n ≠ 0 → r n = 1 ∨ r n = -1 := by
  intro r hr hne
  simp only [finR, pq0] at hr
  split_ifs at hr with ha hb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
    rcases hr with rfl | rfl <;> rw [ext_at] at hne ⊢ <;>
    first | exact absurd rfl hne | (rcases hs1 ha with h | h <;> rw [h] <;> norm_num)

theorem c4_finR_cnt (D n : ℕ) (o : Row) (hs2 : o (D + 2 * n + 1) ≠ 0)
    (hs1 : o (D + 2 * n) = 1 ∨ o (D + 2 * n) = -1) : 1 ≤ nset n (finR D n o) := by
  unfold finR; rw [if_neg hs2]
  by_cases hb : o (D + 2 * n) - o (D + 2 * n + 1) = 0
  · rw [if_pos hb]
    rcases hs1 with h | h <;> by_cases hq : o (D + n) ≤ 0 <;> simp [nset, ext_at, h, hq]
  · rw [if_neg hb]
    rcases hs1 with h | h <;> by_cases hq : o D ≤ 0 <;> simp [nset, ext_at, h, hq]

theorem c4_finR_sign (D n : ℕ) (o : Row) (V : Row → ℝ) (vP vQ : ℝ)
    (hVP : ∀ s, V (ext n (shP D o) s) = vP) (hVQ : ∀ s, V (ext n (shQ D n o) s) = vQ)
    (hP0 : o (D + 2 * n + 1) ≠ 0 → o D ≠ 0) (hQ0 : o (D + 2 * n + 1) ≠ 0 → o (D + n) ≠ 0)
    (h1 : o (D + 2 * n + 1) ≠ 0 → o (D + 2 * n) ≠ o (D + 2 * n + 1) →
      SignIs ((o D)⁻¹ * vP) (o (D + 2 * n)))
    (h2 : o (D + 2 * n + 1) ≠ 0 → o (D + 2 * n) = o (D + 2 * n + 1) →
      SignIs ((o (D + n))⁻¹ * vQ) (-o (D + 2 * n)))
    : ∀ r ∈ finR D n o, r n ≠ 0 → SignIs (V r) (r n) := by
  intro r hr hne
  unfold finR at hr
  by_cases ha : o (D + 2 * n + 1) = 0
  · rw [if_pos ha] at hr
    simp only [pq0, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rw [ext_at] at hne <;> exact absurd rfl hne
  rw [if_neg ha] at hr
  by_cases hb : o (D + 2 * n) - o (D + 2 * n + 1) = 0
  · rw [if_pos hb] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [ext_at] at hne; exact absurd rfl hne
    · rw [hVQ, ext_at]
      have := sign_scale (hQ0 ha) (h2 ha (sub_eq_zero.mp hb))
      rw [neg_neg, ← zero_sub] at this
      exact this
  · rw [if_neg hb] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hVP, ext_at]
      have := sign_scale (hP0 ha) (h1 ha (fun h => hb (sub_eq_zero.mpr h)))
      rw [← zero_sub] at this
      exact this
    · rw [ext_at] at hne; exact absurd rfl hne

theorem c4_nset_flatMap (n N' : ℕ) (f : Row → List Row) : ∀ l : List Row,
    (∀ o ∈ l, o N' ≠ 0 → 1 ≤ nset n (f o)) → nset N' l ≤ nset n (l.flatMap f)
  | [] => fun _ => by simp [nset]
  | o :: l => fun h => by
      have ih := c4_nset_flatMap n N' f l (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
      rw [List.flatMap_cons, nset_append]
      by_cases h0 : o N' = 0
      · have : nset N' (o :: l) = nset N' l := by simp [nset, h0]
        omega
      · have : nset N' (o :: l) = nset N' l + 1 := by simp [nset, h0]
        have := h o List.mem_cons_self h0
        omega

theorem c4_key {d p Dtop : ℕ} (hd : 1 ≤ d) (ctx : List (ℕ × ℕ)) (sc : ℕ → ℝ) (μ : ℝ)
    (X1 X2 : Set (ℕ → ℝ)) (hX : X2 ⊆ X1) (pairs : List (Row × Row)) (Lout1 Lout2 : List Row)
    (hpg : ∀ pq ∈ pairs, PairGood μ (d + 1 + 1 + p) pq)
    (hp1 : (Lout1.map (trunc (d + 1 + pL (d + 1) p))).Perm
      ((pairs.map fun pq => g1Row (d + 1) (d + 1 + 1 + p) μ pq.1 pq.2).map
        (trunc (d + 1 + pL (d + 1) p))))
    (hp2 : (Lout2.map (trunc (d + 1 + pL (d + 1) p))).Perm
      (((Lout1.filter fun o => decide (o (d + 1 + pL (d + 1) p) ≠ 0)).map
        (g2Row (d + 1) (d + 1 + 1 + p) μ)).map (trunc (d + 1 + pL (d + 1) p))))
    (hout1 : MDSOut d (pL (d + 1) p) Dtop (fun u => liftAll ctx sc (lift1 0 1 u)) X1
      (pairs.map fun pq => g1Row (d + 1) (d + 1 + 1 + p) μ pq.1 pq.2) Lout1)
    (hout2 : MDSOut d (pL (d + 1) p) Dtop (fun u => liftAll ctx sc (lift1 1 μ u)) X2
      ((Lout1.filter fun o => decide (o (d + 1 + pL (d + 1) p) ≠ 0)).map
        (g2Row (d + 1) (d + 1 + 1 + p) μ)) Lout2)
    {o : Row} (ho : o ∈ Lout2) (hs2 : o (d + 1 + 2 * (d + 1 + 1 + p) + 1) ≠ 0) :
    (o (d + 1 + 2 * (d + 1 + 1 + p)) = 1 ∨ o (d + 1 + 2 * (d + 1 + 1 + p)) = -1) ∧
      o (d + 1) ≠ 0 ∧ o (d + 1 + (d + 1 + 1 + p)) ≠ 0 ∧
      ∀ x ∈ X2, ∃ vP vQ : ℝ,
        (∀ s, c4V Dtop ctx sc d x (ext (d + 1 + 1 + p) (shP (d + 1) o) s) = vP) ∧
        (∀ s, c4V Dtop ctx sc d x (ext (d + 1 + 1 + p) (shQ (d + 1) (d + 1 + 1 + p) o) s) = vQ) ∧
        (o (d + 1 + 2 * (d + 1 + 1 + p)) ≠ o (d + 1 + 2 * (d + 1 + 1 + p) + 1) →
          SignIs ((o (d + 1))⁻¹ * vP) (o (d + 1 + 2 * (d + 1 + 1 + p)))) ∧
        (o (d + 1 + 2 * (d + 1 + 1 + p)) = o (d + 1 + 2 * (d + 1 + 1 + p) + 1) →
          SignIs ((o (d + 1 + (d + 1 + 1 + p)))⁻¹ * vQ) (-o (d + 1 + 2 * (d + 1 + 1 + p)))) := by
  have hN : d + 1 + pL (d + 1) p = d + 1 + 2 * (d + 1 + 1 + p) + 1 := by unfold pL; omega
  have hn1 : d + 1 < d + 1 + 1 + p := by omega
  obtain ⟨o1, ho1, hne1, hpay, hs, ht2, hd2⟩ := c4_chain2 (μ := μ) hd hp2 ho
  obtain ⟨pq, hpq, hg, hP, hQ, ht1, hd1⟩ := c4_chain1 hd hpg hp1 ho1
  obtain ⟨hP0, hQ0, hcP, hcQ, hΔ, _, _⟩ := hg
  have aP2 : ∀ j < d + 1 + 1 + p, shP (d + 1) o j = pq.1 j := fun j hj => by
    show o (d + 1 + j) = _
    rw [hpay j (by omega), hP j hj]
  have aQ2 : ∀ j < d + 1 + 1 + p, shQ (d + 1) (d + 1 + 1 + p) o j = pq.2 j := fun j hj => by
    show o (d + 1 + (d + 1 + 1 + p) + j) = _
    have e : d + 1 + (d + 1 + 1 + p) + j = d + 1 + ((d + 1 + 1 + p) + j) := by omega
    rw [e, hpay _ (by omega), ← e, hQ j hj]
  have aP1 : ∀ j < d + 1 + 1 + p, shP (d + 1) o1 j = pq.1 j := hP
  have aQ1 : ∀ j < d + 1 + 1 + p, shQ (d + 1) (d + 1 + 1 + p) o1 j = pq.2 j := hQ
  have e0 : o (d + 1) = pq.1 0 := aP2 0 (by omega)
  have eQ0 : o (d + 1 + (d + 1 + 1 + p)) = pq.2 0 := aQ2 0 (by omega)
  have hs2' : o (d + 1 + pL (d + 1) p) ≠ 0 := by rwa [hN]
  obtain ⟨hpm1, hsg1⟩ := hout1.2.1 o1 ho1 hne1
  obtain ⟨hpm2, hsg2⟩ := hout2.2.1 o ho hs2'
  refine ⟨by rw [hs]; exact hpm1, by rw [e0]; exact hP0, by rw [eQ0]; exact hQ0, fun x hx => ?_⟩
  refine ⟨c4V Dtop ctx sc d x pq.1, c4V Dtop ctx sc d x pq.2, fun s => ?_, fun s => ?_, ?_⟩
  · rw [c4V_ext hn1, c4V_congr hn1 aP2]
  · rw [c4V_ext hn1, c4V_congr hn1 aQ2]
  have v1 := hsg1 x (hX hx)
  dsimp only at v1
  rw [ht1, hd1, c4_val_g1 hd _ μ _ _ hP0 hQ0] at v1
  have v2 := hsg2 x hx
  dsimp only at v2
  have cPe : cR μ (shP (d + 1) o1) = cR μ pq.1 := by
    simp only [cR, aP1 0 (by omega), aP1 1 (by omega)]
  have cQe : cR μ (shQ (d + 1) (d + 1 + 1 + p) o1) = cR μ pq.2 := by
    simp only [cR, aQ1 0 (by omega), aQ1 1 (by omega)]
  rw [ht2, hd2, c4_val_g2 hd _ μ o1 (by rw [aP1 0 (by omega)]; exact hP0)
    (by rw [aQ1 0 (by omega)]; exact hQ0), cPe, cQe, aP1 0 (by omega), aQ1 0 (by omega),
    c4V_congr hn1 aP1, c4V_congr hn1 aQ1] at v2
  obtain ⟨r1, r2⟩ := pair_sign hcP hcQ hΔ hpm1 hpm2 v1 v2
  have es2 : o (d + 1 + 2 * (d + 1 + 1 + p) + 1) = o (d + 1 + pL (d + 1) p) := by rw [hN]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [es2, hs] at h; rw [e0, hs]; exact r1 h
  · rw [es2, hs] at h; rw [eQ0, hs]; exact r2 h

theorem caseC_out {d p Dtop : ℕ} (hd : 1 ≤ d) (ctx : List (ℕ × ℕ)) (sc : ℕ → ℝ) (μ : ℝ)
    (X1 X2 : Set (ℕ → ℝ)) (hX : X2 ⊆ X1) (rows : List Row) (pairs : List (Row × Row))
    (left Lout1 Lout2 : List Row)
    (hpg : ∀ pq ∈ pairs, PairGood μ (d + 1 + 1 + p) pq)
    (hpairs : ((pairs.flatMap fun pq => [pq.1, pq.2]) ++ left).Perm
      ((rowsG μ rows).map (trunc (d + 1 + 1 + p)) ++ (rowsL μ rows).map (trunc (d + 1 + 1 + p)) ++
        (rowsE μ rows).map (trunc (d + 1 + 1 + p))))
    (hcnt : rows.length ≤ 6 * pairs.length)
    (hp1 : (Lout1.map (trunc (d + 1 + pL (d + 1) p))).Perm
      ((pairs.map fun pq => g1Row (d + 1) (d + 1 + 1 + p) μ pq.1 pq.2).map
        (trunc (d + 1 + pL (d + 1) p))))
    (hp2 : (Lout2.map (trunc (d + 1 + pL (d + 1) p))).Perm
      (((Lout1.filter fun o => decide (o (d + 1 + pL (d + 1) p) ≠ 0)).map
        (g2Row (d + 1) (d + 1 + 1 + p) μ)).map (trunc (d + 1 + pL (d + 1) p))))
    (hout1 : MDSOut d (pL (d + 1) p) Dtop (fun u => liftAll ctx sc (lift1 0 1 u)) X1
      (pairs.map fun pq => g1Row (d + 1) (d + 1 + 1 + p) μ pq.1 pq.2) Lout1)
    (hout2 : MDSOut d (pL (d + 1) p) Dtop (fun u => liftAll ctx sc (lift1 1 μ u)) X2
      ((Lout1.filter fun o => decide (o (d + 1 + pL (d + 1) p) ≠ 0)).map
        (g2Row (d + 1) (d + 1 + 1 + p) μ)) Lout2) :
    MDSOut (d + 1) p Dtop (liftAll ctx sc) X2 rows (outC d p rows left Lout1 Lout2) := by
  have hN : d + 1 + pL (d + 1) p = d + 1 + 2 * (d + 1 + 1 + p) + 1 := by unfold pL; omega
  have key := fun o (ho : o ∈ Lout2) => c4_key hd ctx sc μ X1 X2 hX pairs Lout1 Lout2 hpg hp1 hp2
    hout1 hout2 ho
  have hcount : Bc (d + 1) * (rows.length : ℝ) ≤
      (nset (d + 1 + 1 + p) (outC d p rows left Lout1 Lout2) : ℝ) := by
    have c1 : nset (d + 1 + 2 * (d + 1 + 1 + p) + 1) Lout2 ≤
        nset (d + 1 + 1 + p) (Lout2.flatMap (finR (d + 1) (d + 1 + 1 + p))) :=
      c4_nset_flatMap _ _ _ Lout2 (fun o ho hs => c4_finR_cnt _ _ o hs (key o ho hs).1)
    have c2 : nset (d + 1 + 1 + p) (Lout2.flatMap (finR (d + 1) (d + 1 + 1 + p))) ≤
        nset (d + 1 + 1 + p) (outC d p rows left Lout1 Lout2) := by
      simp only [outC, nset_append]; omega
    have h2 := hout2.2.2.1
    have h1 := hout1.2.2.1
    rw [List.length_map] at h1 h2
    change Bc d * (nset (d + 1 + pL (d + 1) p) Lout1 : ℝ) ≤ (nset (d + 1 + pL (d + 1) p) Lout2 : ℝ) at h2
    change Bc d * (pairs.length : ℝ) ≤ (nset (d + 1 + pL (d + 1) p) Lout1 : ℝ) at h1
    rw [hN] at h1 h2
    rw [Bc_succ d hd]
    have hb0 := Bc_pos d
    have hc : (rows.length : ℝ) ≤ 6 * pairs.length := by exact_mod_cast hcnt
    have h3 : (nset (d + 1 + 2 * (d + 1 + 1 + p) + 1) Lout2 : ℝ) ≤
        nset (d + 1 + 1 + p) (outC d p rows left Lout1 Lout2) := by exact_mod_cast c1.trans c2
    calc Bc d ^ 2 / 6 * (rows.length : ℝ) ≤ Bc d ^ 2 * pairs.length := by
          have := sq_nonneg (Bc d); nlinarith
      _ = Bc d * (Bc d * pairs.length) := by ring
      _ ≤ Bc d * nset (d + 1 + 2 * (d + 1 + 1 + p) + 1) Lout1 :=
          mul_le_mul_of_nonneg_left h1 hb0.le
      _ ≤ _ := h2
      _ ≤ _ := h3
  refine ⟨caseC_perm hd μ rows pairs left Lout1 Lout2 hpg hpairs hp1 hp2, ?_, hcount,
    last_of_ex hcount⟩
  intro o ho hne
  simp only [outC, List.mem_append, List.mem_map, List.mem_flatMap] at ho
  rcases ho with ((⟨r, _, rfl⟩ | ⟨r, _, rfl⟩) | ⟨o1, _, ho⟩) | ⟨o2, ho2, ho⟩
  · rw [ext_at] at hne; exact absurd rfl hne
  · rw [ext_at] at hne; exact absurd rfl hne
  · split_ifs at ho
    · simp only [pq0, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> rw [ext_at] at hne <;> exact absurd rfl hne
    · simp at ho
  · refine ⟨c4_finR_pm _ _ o2 (fun hs => (key o2 ho2 hs).1) o ho hne, fun x hx => ?_⟩
    by_cases hs2 : o2 (d + 1 + 2 * (d + 1 + 1 + p) + 1) = 0
    · exfalso
      unfold finR at ho; rw [if_pos hs2] at ho
      simp only [pq0, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> rw [ext_at] at hne <;> exact hne rfl
    obtain ⟨_, hP0, hQ0, hx'⟩ := key o2 ho2 hs2
    obtain ⟨vP, vQ, hVP, hVQ, h1, h2⟩ := hx' x hx
    exact c4_finR_sign (d + 1) (d + 1 + 1 + p) o2 (c4V Dtop ctx sc d x) vP vQ hVP hVQ
      (fun _ => hP0) (fun _ => hQ0) (fun _ => h1) (fun _ => h2) o ho hne

end MegiddoLP.LL.MDS


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

theorem zt_em (e : Ex) (a b : RS) (sc : ℕ → ℝ) (r r2 : Row) (L : ℕ) :
    rsEm sc r r2 (zt e a b) L = if e.eval sc r r2 = 0 then rsEm sc r r2 a L else rsEm sc r r2 b L := by
  simp only [zt, rsEm]
  have he : (eneg e).eval sc r r2 ≤ 0 ↔ 0 ≤ e.eval sc r r2 := by simp [eneg, Ex.eval]
  by_cases h : e.eval sc r r2 = 0
  · have h2 : (eneg e).eval sc r r2 ≤ 0 := he.mpr h.ge
    simp [h, h2]
  · by_cases h1 : e.eval sc r r2 ≤ 0
    · have h2 : ¬ (eneg e).eval sc r r2 ≤ 0 := fun h2 => h (le_antisymm h1 (he.mp h2))
      simp [h, h1, h2]
    · simp [h, h1]

theorem emitS_em (L n : ℕ) (s : ℝ) (sc : ℕ → ℝ) (r r2 : Row) (L' : ℕ) :
    rsEm sc r r2 (emitS L n s) L' = if L' = L then [ext n r s] else [] := by
  simp only [emitS, rsEm, mkRow_ext]

theorem flatMap_if_single {P : Row → Prop} [DecidablePred P] (l : List Row) (f : Row → Row) :
    l.flatMap (fun r => if P r then [f r] else []) = (l.filter fun r => decide (P r)).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.filter_cons, ih]
    by_cases h : P a <;> simp [h]

theorem flatMap_if_single' {P : Row → Prop} [DecidablePred P] (l : List Row) (f : Row → Row) :
    l.flatMap (fun r => if P r then [] else [f r]) = (l.filter fun r => !decide (P r)).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.filter_cons, ih]
    by_cases h : P a <;> simp [h]

theorem lowA_at (d n : ℕ) (r : Row) (j : ℕ) : lowA (d + 1) n r j =
    if j < d then r (1 + j) else if j = d then r (d + 1) else if j < d + 1 + n then r (j - (d + 1))
    else 0 := by
  simp only [lowA, lowAEs, List.map_append, cols_eval, mkRow_append, List.length_append,
    List.length_map, List.length_range, mkRow_range, List.map_cons, List.map_nil, mkRow_single,
    List.length_cons, List.length_nil, Ex.eval, Nat.add_sub_cancel]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem lowB_at (d n : ℕ) (hd : 1 ≤ d) (r : Row) (j : ℕ) : lowB (d + 1) n r j =
    if j = 0 then r 0 else if j < d then r (j + 1) else if j = d then r (d + 1)
    else if j < d + 1 + n then r (j - (d + 1)) else 0 := by
  simp only [lowB, lowBEs, List.map_append, cols_eval, mkRow_append, List.length_append,
    List.length_map, List.length_range, mkRow_range, List.map_cons, List.map_nil, mkRow_single,
    List.length_cons, List.length_nil, Ex.eval]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem lowA_lift (d n : ℕ) (hd : 1 ≤ d) (r : Row) (h0 : r 0 = 0) :
    lift1 0 1 (trunc d (lowA (d + 1) n r)) = trunc (d + 1) r := by
  funext j
  simp only [lift1, trunc]
  by_cases j0 : j = 0
  · subst j0; simp [h0]
  by_cases j1 : j = 1
  · subst j1; simp [lowA_at, show 0 < d by omega]
  rw [if_neg j0, if_neg j1]
  by_cases hj : j - 1 < d
  · rw [if_pos hj, if_pos (by omega), lowA_at, if_pos hj]; congr 1; omega
  · rw [if_neg hj, if_neg (by omega)]

theorem lowA_d (d n : ℕ) (r : Row) : lowA (d + 1) n r d = r (d + 1) := by
  rw [lowA_at, if_neg (by omega), if_pos rfl]

theorem lowA_pay (d n : ℕ) (r : Row) (j : ℕ) (hj : j < n) : lowA (d + 1) n r (d + 1 + j) = r j := by
  rw [lowA_at, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega

theorem lowA_nz (d n : ℕ) (r : Row) (h0 : r 0 = 0) (h : ∃ j < d + 1, r j ≠ 0) :
    ∃ j < d, lowA (d + 1) n r j ≠ 0 := by
  obtain ⟨j, hj, hr⟩ := h
  rcases j with _ | j
  · exact absurd h0 hr
  · refine ⟨j, by omega, ?_⟩
    rw [lowA_at, if_pos (by omega)]; rwa [Nat.add_comm]

theorem lowB_lift (d n : ℕ) (hd : 1 ≤ d) (μ : ℝ) (r : Row) (h1 : r 1 = μ * r 0) :
    lift1 1 μ (trunc d (lowB (d + 1) n r)) = trunc (d + 1) r := by
  funext j
  simp only [lift1, trunc]
  by_cases j0 : j = 0
  · subst j0; simp [lowB_at d n hd, show 0 < d by omega]
  by_cases j1 : j = 1
  · subst j1; simp [lowB_at d n hd, show 0 < d by omega, h1]
  rw [if_neg j0, if_neg j1]
  by_cases hj : j - 1 < d
  · rw [if_pos hj, if_pos (by omega), lowB_at d n hd, if_neg (by omega), if_pos hj]; congr 1; omega
  · rw [if_neg hj, if_neg (by omega)]

theorem lowB_d (d n : ℕ) (hd : 1 ≤ d) (r : Row) : lowB (d + 1) n r d = r (d + 1) := by
  rw [lowB_at d n hd, if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem lowB_pay (d n : ℕ) (hd : 1 ≤ d) (r : Row) (j : ℕ) (hj : j < n) :
    lowB (d + 1) n r (d + 1 + j) = r j := by
  rw [lowB_at d n hd, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1; omega

theorem lowB_0 (d n : ℕ) (hd : 1 ≤ d) (r : Row) : lowB (d + 1) n r 0 = r 0 := by
  rw [lowB_at d n hd, if_pos rfl]

noncomputable def mbRow (d n : ℕ) (o : Row) : Row := ext n (fun j => o (d + 1 + j)) (o (d + 1 + 2 * n + 1))

theorem pL_eq (d p : ℕ) : d + 1 + pL (d + 1) p = d + 1 + 2 * (d + 1 + 1 + p) + 1 := by unfold pL; omega

theorem mbRow_em (d n outV : ℕ) (sc : ℕ → ℝ) (o r2 : Row) :
    rsEm sc o r2 (bodyMB (d + 1) n outV) outV = [mbRow d n o] := by
  simp only [bodyMB, rsEm, if_true, mkRow_extA, Ex.eval, mbRow]

theorem permGen {d p : ℕ} (rows Lout : List Row) (q : Row → Bool) (low : Row → Row)
    (hpay : ∀ r ∈ rows, q r = true → ∀ j < d + 1 + 1 + p, low r (d + 1 + j) = r j)
    (hperm : (Lout.map (trunc (d + 1 + pL (d + 1) p))).Perm
      (((rows.filter q).map low).map (trunc (d + 1 + pL (d + 1) p)))) :
    ((Lout.map (mbRow d (d + 1 + 1 + p)) ++
      (rows.filter (fun r => !q r)).map (fun r => ext (d + 1 + 1 + p) r 0)).map
        (trunc (d + 1 + 1 + p))).Perm (rows.map (trunc (d + 1 + 1 + p))) := by
  have hf : ∀ o, (trunc (d + 1 + 1 + p) ∘ mbRow d (d + 1 + 1 + p)) (trunc (d + 1 + pL (d + 1) p) o) =
      (trunc (d + 1 + 1 + p) ∘ mbRow d (d + 1 + 1 + p)) o := by
    intro o; funext j
    simp only [Function.comp, trunc, mbRow, ext]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; rw [pL_eq] at *; omega)
  have h1 := perm_map_trunc hperm _ hf
  have h1' : ((Lout.map (mbRow d (d + 1 + 1 + p))).map (trunc (d + 1 + 1 + p))).Perm
      ((rows.filter q).map (trunc (d + 1 + 1 + p))) := by
    rw [List.map_map]
    refine h1.trans (List.Perm.of_eq ?_)
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    rw [List.mem_filter] at hr
    funext j
    simp only [Function.comp, trunc, mbRow, ext]
    split_ifs with hj
    · exact hpay r hr.1 hr.2 j hj
    · rfl
  have h2 : ((rows.filter (fun r => !q r)).map (fun r => ext (d + 1 + 1 + p) r 0)).map
      (trunc (d + 1 + 1 + p)) = (rows.filter (fun r => !q r)).map (trunc (d + 1 + 1 + p)) := by
    rw [List.map_map]; congr 1; funext r; simp [trunc_ext]
  rw [List.map_append, h2]
  refine (h1'.append_right _).trans ?_
  rw [← List.map_append]
  exact (List.filter_append_perm q rows).map _

theorem outGen {d p Dtop : ℕ} (hd : 1 ≤ d) (Λ Λ' : (ℕ → ℝ) → (ℕ → ℝ)) (a b : ℝ)
    (hΛ : ∀ u, Λ' u = Λ (lift1 a b u)) (Xs : Set (ℕ → ℝ)) (rows Lout : List Row)
    (q : Row → Bool) (low : Row → Row)
    (hlow : ∀ r ∈ rows, q r = true → lift1 a b (trunc d (low r)) = trunc (d + 1) r ∧ low r d = r (d + 1))
    (hpay : ∀ r ∈ rows, q r = true → ∀ j < d + 1 + 1 + p, low r (d + 1 + j) = r j)
    (hperm : (Lout.map (trunc (d + 1 + pL (d + 1) p))).Perm
      (((rows.filter q).map low).map (trunc (d + 1 + pL (d + 1) p))))
    (hout : MDSOut d (pL (d + 1) p) Dtop Λ' Xs ((rows.filter q).map low) Lout)
    (hcnt : rows.length ≤ 3 * (rows.filter q).length) :
    MDSOut (d + 1) p Dtop Λ Xs rows (Lout.map (mbRow d (d + 1 + 1 + p)) ++
      (rows.filter (fun r => !q r)).map (fun r => ext (d + 1 + 1 + p) r 0)) := by
  have hsg : ∀ o, mbRow d (d + 1 + 1 + p) o (d + 1 + 1 + p) = o (d + 1 + pL (d + 1) p) := by
    intro o; rw [mbRow, ext_at, pL_eq]
  have H3 : Bc (d + 1) * (rows.length : ℝ) ≤ (nset (d + 1 + 1 + p) (Lout.map (mbRow d (d + 1 + 1 + p)) ++
      (rows.filter (fun r => !q r)).map (fun r => ext (d + 1 + 1 + p) r 0)) : ℝ) := by
    rw [nset_append]
    have e1 : nset (d + 1 + 1 + p) (Lout.map (mbRow d (d + 1 + 1 + p))) =
        nset (d + 1 + pL (d + 1) p) Lout := by
      rw [nset_map]; simp only [hsg]; rfl
    have e2 : nset (d + 1 + 1 + p) ((rows.filter (fun r => !q r)).map (fun r => ext (d + 1 + 1 + p) r 0))
        = 0 := by
      rw [nset_map]; simp [ext_at]
    rw [e1, e2]
    have := hout.2.2.1
    rw [List.length_map] at this
    have h' : Bc d * ((rows.filter q).length : ℝ) ≤ (nset (d + 1 + pL (d + 1) p) Lout : ℝ) := this
    have := count_third hd hcnt h'
    push_cast; linarith
  refine ⟨permGen rows Lout q low hpay hperm, ?_, H3, last_of_ex H3⟩
  intro o ho hne
  rw [List.mem_append] at ho
  rcases ho with ho | ho
  · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    rw [hsg] at hne ⊢
    obtain ⟨hv, hs⟩ := hout.2.1 o' ho' hne
    refine ⟨hv, fun x hx => ?_⟩
    obtain ⟨ℓ, hℓ, he⟩ := mem_trunc hperm ho'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hℓ
    rw [List.mem_filter] at hr
    obtain ⟨hl1, hl2⟩ := hlow r hr.1 hr.2
    have hn' : d + 1 + pL (d + 1) p = d + 1 + 2 * (d + 1 + 1 + p) + 1 := pL_eq d p
    have t1 : trunc d o' = trunc d (low r) := trunc_eq_trunc he (by omega)
    have t2 : o' d = r (d + 1) := by rw [trunc_eq_at he (by omega), hl2]
    have tj : ∀ j < d + 1 + 1 + p, o' (d + 1 + j) = r j := fun j hj => by
      rw [trunc_eq_at he (by omega), hpay r hr.1 hr.2 j hj]
    have t3 : trunc (d + 1) (mbRow d (d + 1 + 1 + p) o') = trunc (d + 1) r := by
      funext j; simp only [trunc, mbRow, ext]
      split_ifs <;> first | exact tj j (by omega) | rfl | (exfalso; omega)
    have t4 : mbRow d (d + 1 + 1 + p) o' (d + 1) = r (d + 1) := by
      simp only [mbRow, ext]; rw [if_pos (by omega)]; exact tj (d + 1) (by omega)
    have := hs x hx
    rw [t1, t2, hΛ, hl1] at this
    rw [t3, t4]; exact this
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp ho
    simp [ext_at] at hne

end MegiddoLP.LL.MDS


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

theorem mbRow_em' (d n outV : ℕ) (sc : ℕ → ℝ) (o r2 : Row) (L : ℕ) :
    rsEm sc o r2 (bodyMB (d + 1) n outV) L = if L = outV then [mbRow d n o] else [] := by
  by_cases hL : L = outV
  · subst hL; rw [mbRow_em, if_pos rfl]
  · rw [if_neg hL, rsEm_nil]; simp [bodyMB, rsTg, hL]

theorem good_MB (D n outV : ℕ) : rsGood (fun _ => False) (bodyMB D n outV) := by
  simp [bodyMB, rsGood, exNR_false]

theorem not_sub {d : ℕ} {szm : ℕ → ℕ} {P : Prm} {inp : ℤ → ℝ} {Inv : Env → Prop}
    {X : ℝ → Set (ℕ → ℝ)} {Ko : ℕ} (H : HypP (d + 1) (szStep szm (d + 1) P.p) P inp Inv X Ko)
    (s : ℕ) (hs : s = P.inV ∨ s = P.outV) :
    ¬ ((P.b + 16 ≤ s ∧ s < P.b + 16 + szm (pL (d + 1) P.p)) ∨ s = P.b + 11 ∨
      (P.qv ≤ s ∧ s ≤ P.qv + P.Dtop) ∨ P.orc.writes s) := by
  have hin := H.hin; have hout := H.hout
  rintro (h | h | h | h)
  · rcases hs with rfl | rfl <;> omega
  · rcases hs with rfl | rfl <;> omega
  · have := H.hqd s h; rcases hs with rfl | rfl
    · exact this.1 rfl
    · exact this.2.1 rfl
  · have := H.horc s h; rcases hs with rfl | rfl
    · exact this.2.1 rfl
    · exact this.2.2.1 rfl

theorem caseA_ok {d : ℕ} (hd : 1 ≤ d) {m : Gen} {szm wm Cm Am : ℕ → ℕ}
    (hm : LvOK d m szm wm Cm Am) : CaseAOK d m szm Cm Am := by
  intro P inp Inv X Ko H E E8 hI hnz hctx pre hA
  have hS : szStep szm (d + 1) P.p = 16 + szS + szm (pL (d + 1) P.p) := rfl
  have hin := H.hin; have hout := H.hout; have hio := H.hio
  have e8in : E8.ls P.inV = E.ls P.inV := (pre.ag _ H.nOwn_in).2
  obtain ⟨E9, h9, h9sc, h9L, h9l⟩ := ex_clear inp E8 (P.b + 10)
  have hgA : rsGood (fun _ => False) (bodyA (d + 1) (d + 1 + 1 + P.p) (P.b + 10)) := by
    simp [bodyA, zt, eneg, rsGood, exNR_false]
  obtain ⟨E10, h10, h10sc, h10ls⟩ := ex_sscan inp _ hgA E9 P.inV (by simp [bodyA, zt, rsTg]; omega)
  have e9in : E9.ls P.inV = E.ls P.inV := by rw [h9l _ (by omega), e8in]
  have emA : ∀ sc r r2 L, rsEm sc r r2 (bodyA (d + 1) (d + 1 + 1 + P.p) (P.b + 10)) L =
      if r 0 = 0 then (if L = P.b + 10 then [lowA (d + 1) (d + 1 + 1 + P.p) r] else []) else [] := by
    intro sc r r2 L; simp only [bodyA, zt_em, rsEm, Ex.eval, lowA_eq]
  have e10L : E10.ls (P.b + 10) = (rowsZ (E.ls P.inV)).map (lowA (d + 1) (d + 1 + 1 + P.p)) := by
    rw [h10ls, h9L, e9in, List.nil_append, rowsZ, ← flatMap_if_single]
    congr 1; funext r; rw [emA, if_pos rfl]
  have e10sc : E10.sc = E9.sc := by
    funext s; rw [h10sc]; simp [rsInc_zero _ hgA _ _ _ s id]
  have e10l : ∀ L, L ≠ P.b + 10 → E10.ls L = E9.ls L := by
    intro L hL
    rw [h10ls, flatMap_nil_of (fun r => by rw [emA]; simp [hL]), List.append_nil]
  have ag10 : Ag (Own (szStep szm (d + 1) P.p) P) E E10 := by
    refine pre.ag.trans ?_
    intro s hs
    have hb : s ≠ P.b + 10 := fun h => hs (Or.inl ⟨by omega, by omega⟩)
    exact ⟨by rw [e10sc, h9sc], by rw [e10l s hb, h9l s hb]⟩
  have hI10 : Inv E10 := H.inv hI ag10
  have e10s : ∀ s, ¬ Own (szStep szm (d + 1) P.p) P s → E10.sc s = E.sc s := fun s hs => (ag10 s hs).1
  have e10_8 : E10.sc (P.b + 8) = 0 := by rw [e10sc, h9sc]; exact pre.l0
  have e10_9 : E10.sc (P.b + 9) = 1 := by rw [e10sc, h9sc]; exact pre.l1
  have hHyp := subHyp H (P.b + 8) (P.b + 9) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hnzL : ∀ ℓ ∈ E10.ls (P.b + 10), ∃ j < d, ℓ j ≠ 0 := by
    rw [e10L]; intro ℓ hℓ
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hℓ
    simp only [rowsZ, List.mem_filter, decide_eq_true_eq] at hr
    exact lowA_nz d _ r hr.2 (hnz r hr.1)
  have hctx' : ∀ pr ∈ (P.b + 8, P.b + 9) :: P.ctx, E10.sc pr.1 ≠ 0 ∨ E10.sc pr.2 ≠ 0 := by
    intro pr hpr
    simp only [List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · right; simp only; rw [e10_9]; norm_num
    · rw [e10s _ (H.nOwn_ctx pr hpr).1, e10s _ (H.nOwn_ctx pr hpr).2]; exact hctx pr hpr
  have hspec := hm.spec _ _ _ _ _ _ _ _ _ _ _ inp Inv X Ko hHyp E10 hI10 hnzL hctx'
  unfold Concl at hspec
  obtain ⟨E11, c11, h11, hc11, hI11, hp11, hd11, hcond11⟩ := hspec
  have ag11 := sub_ag hm (d + 1) P (P.b + 10) (P.b + 11) ((P.b + 8, P.b + 9) :: P.ctx) h11
  have e11in : E11.ls P.inV = E.ls P.inV := by
    rw [(ag11 _ (not_sub H _ (Or.inl rfl))).2, e10l _ (by omega), e9in]
  have e11out : E11.ls P.outV = [] := by
    rw [(ag11 _ (not_sub H _ (Or.inr rfl))).2, e10l _ (by omega), h9l _ (by omega)]; exact pre.out
  obtain ⟨E12, h12, h12sc, h12ls⟩ := ex_sscan inp _ (good_MB (d + 1) (d + 1 + 1 + P.p) P.outV) E11
    (P.b + 11) (by simp [bodyMB, rsTg]; omega)
  have hgA2 : rsGood (fun _ => False) (bodyA2 (d + 1 + 1 + P.p) P.outV) := by
    simp [bodyA2, zt, eneg, emitS, rsGood, exNR_false]
  obtain ⟨E13, h13, h13sc, h13ls⟩ := ex_sscan inp _ hgA2 E12 P.inV
    (by simp [bodyA2, zt, emitS, rsTg]; exact hio)
  have emA2 : ∀ sc r r2 L, rsEm sc r r2 (bodyA2 (d + 1 + 1 + P.p) P.outV) L =
      if r 0 = 0 then [] else (if L = P.outV then [ext (d + 1 + 1 + P.p) r 0] else []) := by
    intro sc r r2 L; simp only [bodyA2, zt_em, rsEm, emitS_em, Ex.eval]
  have e12sc : E12.sc = E11.sc := by
    funext s; rw [h12sc]; simp [rsInc_zero _ (good_MB (d + 1) (d + 1 + 1 + P.p) P.outV) _ _ _ s id]
  have e13sc : E13.sc = E12.sc := by
    funext s; rw [h13sc]; simp [rsInc_zero _ hgA2 _ _ _ s id]
  have e12l : ∀ L, L ≠ P.outV → E12.ls L = E11.ls L := by
    intro L hL; rw [h12ls, flatMap_nil_of (fun o => by rw [mbRow_em', if_neg hL]), List.append_nil]
  have e13l : ∀ L, L ≠ P.outV → E13.ls L = E12.ls L := by
    intro L hL; rw [h13ls, flatMap_nil_of (fun o => by rw [emA2]; simp [hL]), List.append_nil]
  have e12in : E12.ls P.inV = E.ls P.inV := by rw [e12l _ hio, e11in]
  have e13out : E13.ls P.outV = (E11.ls (P.b + 11)).map (mbRow d (d + 1 + 1 + P.p)) ++
      ((E.ls P.inV).filter (fun r => !decide (r 0 = 0))).map (fun r => ext (d + 1 + 1 + P.p) r 0) := by
    rw [h13ls, h12ls, e11out, e12in, List.nil_append]
    congr 1
    · rw [List.map_eq_flatMap]; congr 1; funext o; rw [mbRow_em', if_pos rfl]
    · rw [← flatMap_if_single']; congr 1; funext r; rw [emA2, if_pos rfl]
  have ag13 : Ag (Own (szStep szm (d + 1) P.p) P) E11 E13 := by
    intro s hs
    have ho : s ≠ P.outV := fun h => hs (Or.inr (Or.inl h))
    exact ⟨by rw [e13sc, e12sc], by rw [e13l s ho, e12l s ho]⟩
  have hlen11 : (E11.ls (P.b + 11)).length = (rowsZ (E.ls P.inV)).length := by
    rw [← List.length_map (f := trunc (d + 1 + pL (d + 1) P.p)), hp11.length_eq, List.length_map, e10L,
      List.length_map]
  have hZN : (rowsZ (E.ls P.inV)).length ≤ (E.ls P.inV).length := List.length_filter_le _ _
  have hpay : ∀ r ∈ E.ls P.inV, (fun r : Row => decide (r 0 = 0)) r = true →
      ∀ j < d + 1 + 1 + P.p, lowA (d + 1) (d + 1 + 1 + P.p) r (d + 1 + j) = r j :=
    fun r _ _ j hj => lowA_pay d _ r j hj
  rw [e10L] at hp11 hc11
  refine ⟨E13, _, LExec.seq h9 (LExec.seq h10 (LExec.seq h11 (LExec.seq h12 (LExec.seq h13
    LExec.skip)))), ?_, H.inv hI11 ag13, ?_, ?_, ?_⟩
  · rw [e9in, hlen11, e12in]
    rw [List.length_map] at hc11
    have := Nat.mul_le_mul_left (Cm (pL (d + 1) P.p)) (Nat.succ_le_succ hZN)
    nlinarith
  · rw [e13out]; exact permGen _ _ (fun r => decide (r 0 = 0)) _ hpay hp11
  · intro h; rw [e13sc, e12sc]; apply hd11; rw [e10s _ H.nOwn_done]; exact h
  · intro h0
    rw [e13sc, e12sc] at h0 ⊢
    obtain ⟨hθ11, hne11, hout11⟩ := hcond11 h0
    rw [e10s _ H.nOwn_θ] at hθ11 hne11
    refine ⟨hθ11, hne11, ?_⟩
    rw [e13out]
    rw [e10L] at hout11
    exact outGen hd (liftAll P.ctx E.sc) (liftAll ((P.b + 8, P.b + 9) :: P.ctx) E10.sc) 0 1
      (fun u => by rw [liftAll_cons]; simp only [e10_8, e10_9]; rw [H.lift_eq ag10]) _ (E.ls P.inV) _
      (fun r => decide (r 0 = 0)) (lowA (d + 1) (d + 1 + 1 + P.p))
      (fun r _ hq => ⟨lowA_lift d _ hd r (of_decide_eq_true hq), lowA_d d _ r⟩) hpay hp11 hout11 hA

theorem cR_eq {μ : ℝ} {r : Row} (h0 : r 0 ≠ 0) (h : cR μ r = 0) : r 1 = μ * r 0 := by
  unfold cR at h
  have : r 1 / r 0 = μ := by linarith
  rw [← this]; field_simp

theorem caseB_ok {d : ℕ} (hd : 1 ≤ d) {m : Gen} {szm wm Cm Am : ℕ → ℕ}
    (hm : LvOK d m szm wm Cm Am) : CaseBOK d m szm Cm Am := by
  intro P inp Inv X Ko H E E10 hI hnz hctx pre hB
  have hS : szStep szm (d + 1) P.p = 16 + szS + szm (pL (d + 1) P.p) := rfl
  have hin := H.hin; have hout := H.hout; have hio := H.hio
  set μ := E10.sc (P.b + 4) with hμ
  have hI10 : Inv E10 := H.inv hI pre.ag
  have e10s : ∀ s, ¬ Own (szStep szm (d + 1) P.p) P s → E10.sc s = E.sc s :=
    fun s hs => (pre.ag s hs).1
  have e10in : E10.ls P.inV = E.ls P.inV := (pre.ag _ H.nOwn_in).2
  have hHyp := subHyp H (P.b + 9) (P.b + 4) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hnzL : ∀ ℓ ∈ E10.ls (P.b + 10), ∃ j < d, ℓ j ≠ 0 := by
    rw [pre.lin]; intro ℓ hℓ
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hℓ
    simp only [rowsE, List.mem_filter, decide_eq_true_eq] at hr
    exact ⟨0, by omega, by rw [lowB_0 d _ hd]; exact hr.2.1⟩
  have hctx' : ∀ pr ∈ (P.b + 9, P.b + 4) :: P.ctx, E10.sc pr.1 ≠ 0 ∨ E10.sc pr.2 ≠ 0 := by
    intro pr hpr
    simp only [List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · left; simp only; rw [pre.l1]; norm_num
    · rw [e10s _ (H.nOwn_ctx pr hpr).1, e10s _ (H.nOwn_ctx pr hpr).2]; exact hctx pr hpr
  have hspec := hm.spec _ _ _ _ _ _ _ _ _ _ _ inp Inv X Ko hHyp E10 hI10 hnzL hctx'
  unfold Concl at hspec
  obtain ⟨E11, c11, h11, hc11, hI11, hp11, hd11, hcond11⟩ := hspec
  have ag11 := sub_ag hm (d + 1) P (P.b + 10) (P.b + 11) ((P.b + 9, P.b + 4) :: P.ctx) h11
  have e11in : E11.ls P.inV = E.ls P.inV := by
    rw [(ag11 _ (not_sub H _ (Or.inl rfl))).2, e10in]
  have e11out : E11.ls P.outV = [] := by
    rw [(ag11 _ (not_sub H _ (Or.inr rfl))).2]; exact pre.out
  have e11μ : E11.sc (P.b + 4) = μ := by
    refine (ag11 _ ?_).1
    rintro (h | h | h | h)
    · omega
    · omega
    · have := H.hq; omega
    · exact (H.horc _ h).1 ⟨by omega, by omega⟩
  obtain ⟨E12, h12, h12sc, h12ls⟩ := ex_sscan inp _ (good_MB (d + 1) (d + 1 + 1 + P.p) P.outV) E11
    (P.b + 11) (by simp [bodyMB, rsTg]; omega)
  have hgB2 : rsGood (fun _ => False) (bodyB2 (d + 1 + 1 + P.p) P.outV P.b) := by
    simp [bodyB2, zt, eneg, cmu, emitS, rsGood, exNR_false]
  obtain ⟨E13, h13, h13sc, h13ls⟩ := ex_sscan inp _ hgB2 E12 P.inV
    (by simp [bodyB2, zt, emitS, rsTg]; exact hio)
  have e12sc : E12.sc = E11.sc := by
    funext s; rw [h12sc]; simp [rsInc_zero _ (good_MB (d + 1) (d + 1 + 1 + P.p) P.outV) _ _ _ s id]
  have e13sc : E13.sc = E12.sc := by
    funext s; rw [h13sc]; simp [rsInc_zero _ hgB2 _ _ _ s id]
  have emB2 : ∀ r r2 L, rsEm E12.sc r r2 (bodyB2 (d + 1 + 1 + P.p) P.outV P.b) L =
      if (r 0 ≠ 0 ∧ cR μ r = 0) then [] else (if L = P.outV then [ext (d + 1 + 1 + P.p) r 0] else []) := by
    intro r r2 L
    simp only [bodyB2, zt_em, rsEm, emitS_em, Ex.eval, cmu]
    rw [e12sc, e11μ]
    by_cases h0 : r 0 = 0
    · simp [h0]
    · simp only [h0, if_false, cR, ne_eq, not_false_eq_true, true_and]
  have e12l : ∀ L, L ≠ P.outV → E12.ls L = E11.ls L := by
    intro L hL; rw [h12ls, flatMap_nil_of (fun o => by rw [mbRow_em', if_neg hL]), List.append_nil]
  have e13l : ∀ L, L ≠ P.outV → E13.ls L = E12.ls L := by
    intro L hL; rw [h13ls, flatMap_nil_of (fun o => by rw [emB2]; simp [hL]), List.append_nil]
  have e12in : E12.ls P.inV = E.ls P.inV := by rw [e12l _ hio, e11in]
  have e13out : E13.ls P.outV = (E11.ls (P.b + 11)).map (mbRow d (d + 1 + 1 + P.p)) ++
      ((E.ls P.inV).filter (fun r => !decide (r 0 ≠ 0 ∧ cR μ r = 0))).map
        (fun r => ext (d + 1 + 1 + P.p) r 0) := by
    rw [h13ls, h12ls, e11out, e12in, List.nil_append]
    congr 1
    · rw [List.map_eq_flatMap]; congr 1; funext o; rw [mbRow_em', if_pos rfl]
    · rw [← flatMap_if_single']; congr 1; funext r; rw [emB2, if_pos rfl]
  have ag13 : Ag (Own (szStep szm (d + 1) P.p) P) E11 E13 := by
    intro s hs
    have ho : s ≠ P.outV := fun h => hs (Or.inr (Or.inl h))
    exact ⟨by rw [e13sc, e12sc], by rw [e13l s ho, e12l s ho]⟩
  have hlen11 : (E11.ls (P.b + 11)).length = (rowsE μ (E.ls P.inV)).length := by
    rw [← List.length_map (f := trunc (d + 1 + pL (d + 1) P.p)), hp11.length_eq, List.length_map,
      pre.lin, List.length_map]
  have hEN : (rowsE μ (E.ls P.inV)).length ≤ (E.ls P.inV).length := List.length_filter_le _ _
  have hpay : ∀ r ∈ E.ls P.inV, (fun r : Row => decide (r 0 ≠ 0 ∧ cR μ r = 0)) r = true →
      ∀ j < d + 1 + 1 + P.p, lowB (d + 1) (d + 1 + 1 + P.p) r (d + 1 + j) = r j :=
    fun r _ _ j hj => lowB_pay d _ hd r j hj
  rw [pre.lin] at hp11 hc11
  refine ⟨E13, _, LExec.seq h11 (LExec.seq h12 (LExec.seq h13 LExec.skip)), ?_, H.inv hI11 ag13,
    ?_, ?_, ?_⟩
  · rw [hlen11, e12in]
    rw [List.length_map] at hc11
    have := Nat.mul_le_mul_left (Cm (pL (d + 1) P.p)) (Nat.succ_le_succ hEN)
    nlinarith
  · rw [e13out]; exact permGen _ _ (fun r => decide (r 0 ≠ 0 ∧ cR μ r = 0)) _ hpay hp11
  · intro h; rw [e13sc, e12sc]; apply hd11; rw [e10s _ H.nOwn_done]; exact h
  · intro h0
    rw [e13sc, e12sc] at h0 ⊢
    obtain ⟨hθ11, hne11, hout11⟩ := hcond11 h0
    rw [e10s _ H.nOwn_θ] at hθ11 hne11
    refine ⟨hθ11, hne11, ?_⟩
    rw [e13out]
    rw [pre.lin] at hout11
    exact outGen hd (liftAll P.ctx E.sc) (liftAll ((P.b + 9, P.b + 4) :: P.ctx) E10.sc) 1 μ
      (fun u => by rw [liftAll_cons]; simp only [pre.l1, ← hμ]; rw [H.lift_eq pre.ag]) _ (E.ls P.inV) _
      (fun r => decide (r 0 ≠ 0 ∧ cR μ r = 0)) (lowB (d + 1) (d + 1 + 1 + P.p))
      (fun r _ hq => by
        have hq' := of_decide_eq_true hq
        exact ⟨lowB_lift d _ hd μ r (cR_eq hq'.1 hq'.2), lowB_d d _ hd r⟩) hpay hp11 hout11 hB

end MegiddoLP.LL.MDS


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

section split
variable {n outV b : ℕ} {sc : ℕ → ℝ} {μ : ℝ}

theorem fm_split_out (hμ : sc (b + 4) = μ) (hb : outV < b) (rows : List Row) :
    rows.flatMap (fun r => rsEm sc r (fun _ => 0) (bodySplit n outV b) outV) =
      (rowsZ rows).map (fun r => ext n r 0) := by
  rw [rowsZ, ← flatMap_ite]
  congr 1; funext r
  rw [em_split (n := n) (outV := outV) (b := b), hμ]
  have h1 : outV ≠ b + 14 := by omega
  have h2 : outV ≠ b + 15 := by omega
  have h3 : outV ≠ b + 13 := by omega
  split_ifs <;> simp_all

theorem fm_split_G (hμ : sc (b + 4) = μ) (hb : outV < b) (rows : List Row) :
    rows.flatMap (fun r => rsEm sc r (fun _ => 0) (bodySplit n outV b) (b + 13)) =
      (rowsG μ rows).map (trunc n) := by
  rw [rowsG, ← flatMap_ite]
  congr 1; funext r
  rw [em_split (n := n) (outV := outV) (b := b), hμ]
  have h1 : b + 13 ≠ outV := by omega
  by_cases h0 : r 0 = 0
  · simp [h0, h1]
  · rcases lt_trichotomy (cR μ r) 0 with h | h | h
    · simp [h0, h, h1, not_lt.mpr h.le]
    · simp [h0, h, h1]
    · simp [h0, h, h1, not_lt.mpr h.le, h.ne']

theorem fm_split_L (hμ : sc (b + 4) = μ) (hb : outV < b) (rows : List Row) :
    rows.flatMap (fun r => rsEm sc r (fun _ => 0) (bodySplit n outV b) (b + 14)) =
      (rowsL μ rows).map (trunc n) := by
  rw [rowsL, ← flatMap_ite]
  congr 1; funext r
  rw [em_split (n := n) (outV := outV) (b := b), hμ]
  have h1 : b + 14 ≠ outV := by omega
  by_cases h0 : r 0 = 0
  · simp [h0, h1]
  · rcases lt_trichotomy (cR μ r) 0 with h | h | h
    · simp [h0, h]
    · simp [h0, h]
    · simp [h0, h, not_lt.mpr h.le, h.ne']

theorem fm_split_E (hμ : sc (b + 4) = μ) (hb : outV < b) (rows : List Row) :
    rows.flatMap (fun r => rsEm sc r (fun _ => 0) (bodySplit n outV b) (b + 15)) =
      (rowsE μ rows).map (trunc n) := by
  rw [rowsE, ← flatMap_ite]
  congr 1; funext r
  rw [em_split (n := n) (outV := outV) (b := b), hμ]
  have h1 : b + 15 ≠ outV := by omega
  by_cases h0 : r 0 = 0
  · simp [h0, h1]
  · rcases lt_trichotomy (cR μ r) 0 with h | h | h
    · simp [h0, h, h.ne]
    · simp [h0, h]
    · simp [h0, h, not_lt.mpr h.le, h.ne']

theorem fm_split_other (rows : List Row) (L : ℕ) (h1 : L ≠ outV) (h2 : L ≠ b + 13) (h3 : L ≠ b + 14)
    (h4 : L ≠ b + 15) : rows.flatMap (fun r => rsEm sc r (fun _ => 0) (bodySplit n outV b) L) = [] := by
  apply flatMap_nil_of; intro r
  rw [em_split (n := n) (outV := outV) (b := b)]
  split_ifs <;> rfl

theorem sum_split_G (hμ : sc (b + 4) = μ) (rows : List Row) :
    ((rows.map fun r => rsInc sc r (fun _ => 0) (bodySplit n outV b) (b + 6)).sum : ℕ) =
      (rowsG μ rows).length := by
  rw [rowsG, ← sum_ite_count]
  congr 1; apply List.map_congr_left; intro r _
  rw [inc_split (n := n) (outV := outV) (b := b), hμ]
  by_cases h0 : r 0 = 0
  · simp [h0]
  · rcases lt_trichotomy (cR μ r) 0 with h | h | h
    · simp [h0, h, not_lt.mpr h.le]
    · simp [h0, h]
    · simp [h0, h, not_lt.mpr h.le, h.ne']

theorem sum_split_L (hμ : sc (b + 4) = μ) (rows : List Row) :
    ((rows.map fun r => rsInc sc r (fun _ => 0) (bodySplit n outV b) (b + 7)).sum : ℕ) =
      (rowsL μ rows).length := by
  rw [rowsL, ← sum_ite_count]
  congr 1; apply List.map_congr_left; intro r _
  rw [inc_split (n := n) (outV := outV) (b := b), hμ]
  by_cases h0 : r 0 = 0
  · simp [h0]
  · rcases lt_trichotomy (cR μ r) 0 with h | h | h
    · simp [h0, h]
    · simp [h0, h]
    · simp [h0, h, not_lt.mpr h.le, h.ne']

end split

theorem caseC_ph1 (inp : ℤ → ℝ) (d : ℕ) (P : Prm) (hout : P.outV < P.b) (hin : P.inV < P.b)
    (hio : P.inV ≠ P.outV) (E0 : Env) (μ : ℝ) (rows : List Row) (h0in : E0.ls P.inV = rows)
    (h0out : E0.ls P.outV = []) (hμ : E0.sc (P.b + 4) = μ)
    (hmed : IsKth ((rowsNZ rows).map fun r => r 1 / r 0) (((rowsNZ rows).length + 1) / 2) μ)
    (hZ : 3 * (rowsZ rows).length < rows.length) (hE : 3 * (rowsE μ rows).length < rows.length) :
    ∃ (E7 : Env) (c7 : ℕ) (pairs : List (Row × Row)) (left : List Row),
      (∀ (rest : List OS) (E' : Env) (c' : ℕ), LExec inp (oseqs rest) E7 E' c' →
        LExec inp (oseqs ([.clear (P.b + 13), .clear (P.b + 14), .clear (P.b + 15),
          .set (P.b + 6) (.c 0), .set (P.b + 7) (.c 0),
          sscan P.inV none (bodySplit (d + 1 + 1 + P.p) P.outV P.b), pairing (d + 1) P] ++ rest))
          E0 E' (c7 + c')) ∧
      c7 ≤ 3 * rows.length + 16 ∧
      E7.ls (P.b + 10) = pairs.map (fun pq => g1Row (d + 1) (d + 1 + 1 + P.p) μ pq.1 pq.2) ∧
      E7.ls P.outV = (rowsZ rows).map (fun r => ext (d + 1 + 1 + P.p) r 0) ++
        left.map (fun r => ext (d + 1 + 1 + P.p) r 0) ∧
      (∀ s, s ≠ P.b + 6 → s ≠ P.b + 7 → E7.sc s = E0.sc s) ∧
      (∀ L, L ≠ P.b + 10 → L ≠ P.b + 13 → L ≠ P.b + 14 → L ≠ P.b + 15 → L ≠ P.outV →
        E7.ls L = E0.ls L) ∧
      ((pairs.flatMap fun pq => [pq.1, pq.2]) ++ left).Perm
        ((rowsG μ rows).map (trunc (d + 1 + 1 + P.p)) ++ (rowsL μ rows).map (trunc (d + 1 + 1 + P.p)) ++
          (rowsE μ rows).map (trunc (d + 1 + 1 + P.p))) ∧
      (∀ pq ∈ pairs, PairGood μ (d + 1 + 1 + P.p) pq) ∧
      rows.length ≤ 6 * pairs.length ∧ pairs.length ≤ rows.length := by
  obtain ⟨E1, h1, h1sc, h1L, h1l⟩ := ex_clear inp E0 (P.b + 13)
  obtain ⟨E2, h2, h2sc, h2L, h2l⟩ := ex_clear inp E1 (P.b + 14)
  obtain ⟨E3, h3, h3sc, h3L, h3l⟩ := ex_clear inp E2 (P.b + 15)
  obtain ⟨E4, h4, h4s, h4t, h4ls⟩ := ex_set inp E3 (P.b + 6) (.c 0)
  obtain ⟨E5, h5, h5s, h5t, h5ls⟩ := ex_set inp E4 (P.b + 7) (.c 0)
  have hg := good_split (n := d + 1 + 1 + P.p) (outV := P.outV) (b := P.b)
  obtain ⟨E6, h6, h6sc, h6ls⟩ := ex_sscan inp _ hg E5 P.inV
    (by simp [bodySplit, zt, emitS, rsTg, incr, hio]; omega)

  have e5l : ∀ L, L ≠ P.b + 13 → L ≠ P.b + 14 → L ≠ P.b + 15 → E5.ls L = E0.ls L := by
    intro L a1 a2 a3; rw [h5ls, h4ls, h3l _ a3, h2l _ a2, h1l _ a1]
  have e5c : ∀ L, (L = P.b + 13 ∨ L = P.b + 14 ∨ L = P.b + 15) → E5.ls L = [] := by
    intro L hL
    rw [h5ls, h4ls]
    rcases hL with rfl | rfl | rfl
    · rw [h3l _ (by omega), h2l _ (by omega), h1L]
    · rw [h3l _ (by omega), h2L]
    · exact h3L
  have e5s : ∀ s, s ≠ P.b + 6 → s ≠ P.b + 7 → E5.sc s = E0.sc s := by
    intro s a1 a2; rw [h5t s a2, h4t s a1, h3sc, h2sc, h1sc]
  have e5in : E5.ls P.inV = rows := by rw [e5l _ (by omega) (by omega) (by omega), h0in]
  have e5μ : E5.sc (P.b + 4) = μ := by rw [e5s _ (by omega) (by omega), hμ]

  have e6s : ∀ s, s ≠ P.b + 6 → s ≠ P.b + 7 → E6.sc s = E0.sc s := by
    intro s a1 a2
    rw [h6sc, e5s s a1 a2, sum_zero_of (fun r => rsInc_zero _ hg _ _ _ s (by omega))]
    simp
  have e6G : E6.sc (P.b + 6) = ((rowsG μ rows).length : ℝ) := by
    rw [h6sc, h5t _ (by omega), h4s, e5in, sum_split_G e5μ]; simp [Ex.evalO, Ex.eval]
  have e6L : E6.sc (P.b + 7) = ((rowsL μ rows).length : ℝ) := by
    rw [h6sc, h5s, e5in, sum_split_L e5μ]; simp [Ex.evalO, Ex.eval]
  have e6μ : E6.sc (P.b + 4) = μ := by rw [e6s _ (by omega) (by omega), hμ]
  have e6out : E6.ls P.outV = (rowsZ rows).map (fun r => ext (d + 1 + 1 + P.p) r 0) := by
    rw [h6ls, e5in, fm_split_out e5μ hout, e5l _ (by omega) (by omega) (by omega), h0out,
      List.nil_append]
  have e6G' : E6.ls (P.b + 13) = (rowsG μ rows).map (trunc (d + 1 + 1 + P.p)) := by
    rw [h6ls, e5in, fm_split_G e5μ hout, e5c _ (Or.inl rfl), List.nil_append]
  have e6L' : E6.ls (P.b + 14) = (rowsL μ rows).map (trunc (d + 1 + 1 + P.p)) := by
    rw [h6ls, e5in, fm_split_L e5μ hout, e5c _ (Or.inr (Or.inl rfl)), List.nil_append]
  have e6E' : E6.ls (P.b + 15) = (rowsE μ rows).map (trunc (d + 1 + 1 + P.p)) := by
    rw [h6ls, e5in, fm_split_E e5μ hout, e5c _ (Or.inr (Or.inr rfl)), List.nil_append]
  have e6l : ∀ L, L ≠ P.b + 13 → L ≠ P.b + 14 → L ≠ P.b + 15 → L ≠ P.outV → E6.ls L = E0.ls L := by
    intro L a1 a2 a3 a4
    rw [h6ls, fm_split_other _ L a4 a1 a2 a3, List.append_nil, e5l L a1 a2 a3]

  have hmed' := med_small μ rows hmed
  obtain ⟨E7, c, pairs, left, h7, hc7, h7L, h7out, h7sc, h7l, hperm, hmem, hmax, hle⟩ :=
    pairing_run inp (d + 1) P E6 μ _ _ _ hout e6G' e6L' e6E' (by rw [e6G, List.length_map])
      (by rw [e6L, List.length_map]) e6μ
      (by simp only [List.length_map]; exact hmed'.1) (by simp only [List.length_map]; exact hmed'.2)
      (by
        intro r hr
        obtain ⟨r', _, rfl⟩ := List.mem_map.mp hr
        exact trunc_trunc le_rfl r')
  simp only [List.length_map] at hc7 hmax hle
  have hsplit := len_split μ rows
  have hbig := big_many μ rows hZ hE
  refine ⟨E7, 1 + (1 + (1 + (1 + (1 + ((rows.length + 1) + c))))), pairs, left, ?_, ?_, h7L, ?_, ?_, ?_,
    hperm, ?_, ?_, ?_⟩
  · intro rest E' c' h
    have h6' : LExec inp (sscan P.inV none (bodySplit (d + 1 + 1 + P.p) P.outV P.b)) E5 E6
        (rows.length + 1) := by rw [← e5in]; exact h6
    have := LExec.seq h1 (LExec.seq h2 (LExec.seq h3 (LExec.seq h4 (LExec.seq h5 (LExec.seq h6'
      (LExec.seq h7 h))))))
    have e : 1 + (1 + (1 + (1 + (1 + ((rows.length + 1) + (c + c')))))) =
        1 + (1 + (1 + (1 + (1 + ((rows.length + 1) + c))))) + c' := by omega
    rw [e] at this
    exact this
  · omega
  · rw [h7out, e6out]
  · intro s a1 a2; rw [h7sc, e6s s a1 a2]
  · intro L a1 a2 a3 a4 a5; rw [h7l L a1 a2 a3 a5, e6l L a2 a3 a4 a5]
  · intro pq hpq
    exact pairGood_of_mem (by omega) (hmem pq hpq)
  · have : max (rowsG μ rows).length (rowsL μ rows).length ≤ pairs.length := hmax
    omega
  · omega

theorem caseC_ok {d : ℕ} (hd : 1 ≤ d) {m : Gen} {szm wm Cm Am : ℕ → ℕ}
    (hm : LvOK d m szm wm Cm Am) : CaseCOK d m szm Cm Am := by
  intro P inp Inv X Ko H E E0 hI hnz hctx pre hZ hE
  have hS : szStep szm (d + 1) P.p = 16 + szS + szm (pL (d + 1) P.p) := rfl
  have hin := H.hin; have hout := H.hout; have hio := H.hio; have hq := H.hq
  obtain ⟨μ, hμ⟩ : ∃ μ, E0.sc (P.b + 4) = μ := ⟨_, rfl⟩
  obtain ⟨rows, hrows⟩ : ∃ rows, E.ls P.inV = rows := ⟨_, rfl⟩
  have hmed := pre.med
  rw [hrows, hμ] at hmed
  rw [hrows] at hZ
  rw [hrows, hμ] at hE
  have e0in : E0.ls P.inV = rows := by rw [(pre.ag _ H.nOwn_in).2, hrows]
  obtain ⟨E7, c7, pairs, left, hx7, hc7, h7L, h7out, h7s, h7l, hperm, hpg, hcnt, hple⟩ :=
    caseC_ph1 inp d P hout hin hio E0 μ rows e0in pre.out hμ hmed hZ hE
  have ag07 : Ag (Own (szStep szm (d + 1) P.p) P) E0 E7 := by
    intro s hs
    have hb : ∀ k, k < 16 → s ≠ P.b + k := fun k hk h => hs (Or.inl ⟨by omega, by omega⟩)
    have ho : s ≠ P.outV := fun h => hs (Or.inr (Or.inl h))
    exact ⟨h7s s (hb 6 (by omega)) (hb 7 (by omega)),
      h7l s (hb 10 (by omega)) (hb 13 (by omega)) (hb 14 (by omega)) (hb 15 (by omega)) ho⟩
  have agE7 := pre.ag.trans ag07
  have hI7 : Inv E7 := H.inv hI agE7
  have e7_8 : E7.sc (P.b + 8) = 0 := by rw [h7s _ (by omega) (by omega)]; exact pre.l0
  have e7_9 : E7.sc (P.b + 9) = 1 := by rw [h7s _ (by omega) (by omega)]; exact pre.l1
  have e7μ : E7.sc (P.b + 4) = μ := by rw [h7s _ (by omega) (by omega)]; exact hμ
  have e7ctx : ∀ pr ∈ P.ctx, E7.sc pr.1 = E.sc pr.1 ∧ E7.sc pr.2 = E.sc pr.2 := fun pr hpr =>
    ⟨(agE7 _ (H.nOwn_ctx pr hpr).1).1, (agE7 _ (H.nOwn_ctx pr hpr).2).1⟩

  have hHyp1 := subHyp H (P.b + 8) (P.b + 9) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hnz1 : ∀ ℓ ∈ E7.ls (P.b + 10), ∃ j < d, ℓ j ≠ 0 := by
    rw [h7L]; intro ℓ hℓ
    obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hℓ
    exact g1_nz hd (hpg pq hpq)
  have hctx1 : ∀ pr ∈ (P.b + 8, P.b + 9) :: P.ctx, E7.sc pr.1 ≠ 0 ∨ E7.sc pr.2 ≠ 0 := by
    intro pr hpr
    simp only [List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · right; simp only; rw [e7_9]; norm_num
    · rw [(e7ctx pr hpr).1, (e7ctx pr hpr).2]; exact hctx pr hpr
  have hspec1 := hm.spec _ _ _ _ _ _ _ _ _ _ _ inp Inv X Ko hHyp1 E7 hI7 hnz1 hctx1
  unfold Concl at hspec1
  obtain ⟨E8, c8, h8, hc8, hI8, hp8, hd8, hcond8⟩ := hspec1
  have ag8 := sub_ag hm (d + 1) P (P.b + 10) (P.b + 11) ((P.b + 8, P.b + 9) :: P.ctx) h8
  obtain ⟨Lout1, hL1⟩ : ∃ L, E8.ls (P.b + 11) = L := ⟨_, rfl⟩
  rw [h7L, hL1] at hp8
  rw [h7L] at hc8
  have k8 : ∀ s, P.b ≤ s → s < P.b + 16 → s ≠ P.b + 11 → E8.sc s = E7.sc s ∧ E8.ls s = E7.ls s := by
    intro s a1 a2 a3
    refine ag8 s ?_
    rintro (h | h | h | h)
    · omega
    · omega
    · omega
    · exact (H.horc _ h).1 ⟨by omega, by omega⟩
  have k8ctx : ∀ pr ∈ P.ctx, E8.sc pr.1 = E7.sc pr.1 ∧ E8.sc pr.2 = E7.sc pr.2 := by
    intro pr hpr
    have hc := H.hctx pr hpr
    constructor
    · refine (ag8 _ ?_).1
      rintro (h | h | h | h)
      · omega
      · omega
      · exact ((H.hqd _ h).2.2.2.2.2 pr hpr).1 rfl
      · exact ((H.horc _ h).2.2.2.1 pr hpr).1 rfl
    · refine (ag8 _ ?_).1
      rintro (h | h | h | h)
      · omega
      · omega
      · exact ((H.hqd _ h).2.2.2.2.2 pr hpr).2 rfl
      · exact ((H.horc _ h).2.2.2.1 pr hpr).2 rfl
  have e8out : E8.ls P.outV = E7.ls P.outV := (ag8 _ (not_sub H _ (Or.inr rfl))).2

  obtain ⟨E9, h9, h9sc, h9L, h9l⟩ := ex_clear inp E8 (P.b + 10)
  have hg10 := good_R1 (d + 1) (d + 1 + 1 + P.p) P.b P.outV
  obtain ⟨E10, h10, h10sc, h10ls⟩ := ex_sscan inp _ hg10 E9 (P.b + 11)
    (by simp [bodyR1, zt, eneg, rsTg]; omega)
  have hn10 : P.outV ≠ P.b + 10 := by omega
  have e9_11 : E9.ls (P.b + 11) = Lout1 := by rw [h9l _ (by omega), hL1]
  have e10sc : E10.sc = E9.sc := by
    funext s; rw [h10sc]; simp [rsInc_zero _ hg10 _ _ _ s id]
  have e9μ : E9.sc (P.b + 4) = μ := by
    rw [h9sc, (k8 _ (by omega) (by omega) (by omega)).1, e7μ]
  have e10L : E10.ls (P.b + 10) = (Lout1.filter fun o => decide (o (d + 1 + pL (d + 1) P.p) ≠ 0)).map
      (g2Row (d + 1) (d + 1 + 1 + P.p) μ) := by
    rw [h10ls, h9L, e9_11, List.nil_append, ← flatMap_ite]
    congr 1; funext o
    rw [em_R1 _ _ _ _ hn10, pL_eq, e9μ]
    by_cases h : o (d + 1 + 2 * (d + 1 + 1 + P.p) + 1) = 0
    · simp [h, hn10.symm]
    · simp [h]
  have e10out : E10.ls P.outV = (rowsZ rows).map (fun r => ext (d + 1 + 1 + P.p) r 0) ++
      left.map (fun r => ext (d + 1 + 1 + P.p) r 0) ++
      Lout1.flatMap (fun o => if o (d + 1 + pL (d + 1) P.p) = 0 then pq0 (d + 1) (d + 1 + 1 + P.p) o
        else []) := by
    rw [h10ls, h9l _ hn10, e8out, h7out, e9_11]
    congr 1; congr 1; funext o
    rw [em_R1 _ _ _ _ hn10, pL_eq]
    by_cases h : o (d + 1 + 2 * (d + 1 + 1 + P.p) + 1) = 0
    · simp [h]
    · simp [h, hn10]
  have e10l : ∀ L, L ≠ P.b + 10 → L ≠ P.outV → E10.ls L = E8.ls L := by
    intro L a1 a2
    rw [h10ls, h9l _ a1, flatMap_nil_of (fun o => ?_), List.append_nil]
    rw [em_R1 _ _ _ _ hn10]; split_ifs <;> simp_all
  have ag810 : Ag (Own (szStep szm (d + 1) P.p) P) E8 E10 := by
    intro s hs
    have h1 : s ≠ P.b + 10 := fun h => hs (Or.inl ⟨by omega, by omega⟩)
    have h2 : s ≠ P.outV := fun h => hs (Or.inr (Or.inl h))
    exact ⟨by rw [e10sc, h9sc], e10l s h1 h2⟩
  have hI10 : Inv E10 := H.inv hI8 ag810
  have e10s : ∀ s, E10.sc s = E8.sc s := fun s => by rw [e10sc, h9sc]

  have hHyp2 := subHyp H (P.b + 9) (P.b + 4) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hnz2 : ∀ ℓ ∈ E10.ls (P.b + 10), ∃ j < d, ℓ j ≠ 0 := by
    rw [e10L]; intro ℓ hℓ
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hℓ
    exact g2_nz hd hpg hp8 o (List.mem_filter.mp ho).1
  have e10ctx : ∀ pr ∈ P.ctx, E10.sc pr.1 = E.sc pr.1 ∧ E10.sc pr.2 = E.sc pr.2 := by
    intro pr hpr
    rw [e10s, e10s, (k8ctx pr hpr).1, (k8ctx pr hpr).2]; exact e7ctx pr hpr
  have e10_9 : E10.sc (P.b + 9) = 1 := by
    rw [e10s, (k8 _ (by omega) (by omega) (by omega)).1, e7_9]
  have e10μ : E10.sc (P.b + 4) = μ := by rw [e10sc]; exact e9μ
  have hctx2 : ∀ pr ∈ (P.b + 9, P.b + 4) :: P.ctx, E10.sc pr.1 ≠ 0 ∨ E10.sc pr.2 ≠ 0 := by
    intro pr hpr
    simp only [List.mem_cons] at hpr
    rcases hpr with rfl | hpr
    · left; simp only; rw [e10_9]; norm_num
    · rw [(e10ctx pr hpr).1, (e10ctx pr hpr).2]; exact hctx pr hpr
  have hspec2 := hm.spec _ _ _ _ _ _ _ _ _ _ _ inp Inv X Ko hHyp2 E10 hI10 hnz2 hctx2
  unfold Concl at hspec2
  obtain ⟨E11, c11, h11, hc11, hI11, hp11, hd11, hcond11⟩ := hspec2
  have ag11 := sub_ag hm (d + 1) P (P.b + 10) (P.b + 11) ((P.b + 9, P.b + 4) :: P.ctx) h11
  obtain ⟨Lout2, hL2⟩ : ∃ L, E11.ls (P.b + 11) = L := ⟨_, rfl⟩
  rw [e10L, hL2] at hp11
  rw [e10L] at hc11
  have e11out : E11.ls P.outV = E10.ls P.outV := (ag11 _ (not_sub H _ (Or.inr rfl))).2

  have hg12 := good_fin (d + 1) (d + 1 + 1 + P.p) P.outV
  obtain ⟨E12, h12, h12sc, h12ls⟩ := ex_sscan inp _ hg12 E11 (P.b + 11)
    (by simp [bodyFin, zt, eneg, rsTg]; omega)
  have e12sc : E12.sc = E11.sc := by
    funext s; rw [h12sc]; simp [rsInc_zero _ hg12 _ _ _ s id]
  have e12out : E12.ls P.outV = outC d P.p rows left Lout1 Lout2 := by
    rw [h12ls, e11out, e10out, hL2, outC]
    congr 1; congr 1; funext o
    rw [em_fin, if_pos rfl]
  have e12l : ∀ L, L ≠ P.outV → E12.ls L = E11.ls L := by
    intro L hL
    rw [h12ls, flatMap_nil_of (fun o => by rw [em_fin, if_neg hL]), List.append_nil]
  have ag1112 : Ag (Own (szStep szm (d + 1) P.p) P) E11 E12 := by
    intro s hs
    have h2 : s ≠ P.outV := fun h => hs (Or.inr (Or.inl h))
    exact ⟨by rw [e12sc], e12l s h2⟩

  have hlen1 : Lout1.length = pairs.length := by
    rw [← List.length_map (f := trunc (d + 1 + pL (d + 1) P.p)), hp8.length_eq, List.length_map,
      List.length_map]
  have hF1 : (Lout1.filter fun o => decide (o (d + 1 + pL (d + 1) P.p) ≠ 0)).length ≤ Lout1.length :=
    List.length_filter_le _ _
  have hlen2 : Lout2.length = (Lout1.filter fun o => decide (o (d + 1 + pL (d + 1) P.p) ≠ 0)).length := by
    rw [← List.length_map (f := trunc (d + 1 + pL (d + 1) P.p)), hp11.length_eq, List.length_map,
      List.length_map]
  rw [List.length_map] at hc8 hc11
  have hx := hx7 [subC m (d + 1) P (P.b + 10) (P.b + 11) ((P.b + 8, P.b + 9) :: P.ctx), .clear (P.b + 10),
    sscan (P.b + 11) none (bodyR1 (d + 1) (d + 1 + 1 + P.p) P.b P.outV),
    subC m (d + 1) P (P.b + 10) (P.b + 11) ((P.b + 9, P.b + 4) :: P.ctx),
    sscan (P.b + 11) none (bodyFin (d + 1) (d + 1 + 1 + P.p) P.outV)] E12 _
    (LExec.seq h8 (LExec.seq h9 (LExec.seq h10 (LExec.seq h11 (LExec.seq h12 LExec.skip)))))
  refine ⟨E12, _, hx, ?_, H.inv hI11 ag1112, ?_, ?_, ?_⟩
  · rw [e9_11, hL2, hrows, hlen1, hlen2]
    have a1 := Nat.mul_le_mul_left (Cm (pL (d + 1) P.p)) (Nat.succ_le_succ hple)
    have a2 := Nat.mul_le_mul_left (Cm (pL (d + 1) P.p)) (Nat.succ_le_succ (hF1.trans (hlen1 ▸ hple)))
    nlinarith
  · rw [e12out, hrows]; exact caseC_perm hd μ rows pairs left Lout1 Lout2 hpg hperm hp8 hp11
  · intro h
    rw [e12sc]; apply hd11; rw [e10s]; apply hd8
    rw [(agE7 _ H.nOwn_done).1]; exact h
  · intro h0
    rw [e12sc] at h0 ⊢
    have h10d : E10.sc P.doneV = 0 := by
      by_contra hne; exact hd11 hne h0
    obtain ⟨hθ11, hne11, hout11⟩ := hcond11 h0
    rw [e10s] at h10d hθ11 hne11
    obtain ⟨hθ8, hne8, hout8⟩ := hcond8 h10d
    have eθ7 : E7.sc P.θv = E.sc P.θv := (agE7 _ H.nOwn_θ).1
    rw [eθ7] at hθ8 hne8
    refine ⟨hθ11.trans hθ8, fun hx => hne11 (hne8 hx), ?_⟩
    rw [e12out, hrows]
    have eΛ1 : liftAll ((P.b + 8, P.b + 9) :: P.ctx) E7.sc = fun u => liftAll P.ctx E.sc (lift1 0 1 u) := by
      funext u; rw [liftAll_cons]; simp only [e7_8, e7_9]; rw [H.lift_eq agE7]
    have eΛ2 : liftAll ((P.b + 9, P.b + 4) :: P.ctx) E10.sc = fun u => liftAll P.ctx E.sc (lift1 1 μ u) := by
      funext u; rw [liftAll_cons]; simp only [e10_9, e10μ]; rw [liftAll_congr_sc P.ctx e10ctx]
    rw [eΛ1, h7L, hL1] at hout8
    rw [eΛ2, e10L, hL2] at hout11
    exact caseC_out hd P.ctx E.sc μ _ _ (H.hO.antitone _ _ hθ11) rows pairs left Lout1 Lout2 hpg hperm
      hcnt hp8 hp11 hout8 hout11

end MegiddoLP.LL.MDS


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

def AllW (W : ℕ) (l : List Ex) : Prop := ∀ e ∈ l, e.colLt W

theorem AllW_append {W : ℕ} {l1 l2 : List Ex} (h1 : AllW W l1) (h2 : AllW W l2) :
    AllW W (l1 ++ l2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h

theorem AllW_single {W : ℕ} {e : Ex} (h : e.colLt W) : AllW W [e] := by
  intro e' he; rw [List.mem_singleton.mp he]; exact h

theorem AllW_range {W k : ℕ} {f : ℕ → Ex} (h : ∀ j < k, (f j).colLt W) :
    AllW W ((List.range k).map f) := by
  intro e he; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he; exact h j (List.mem_range.mp hj)

theorem AllW_cols {W a k : ℕ} (h : a + k ≤ W) : AllW W (cols a k) :=
  AllW_range fun j hj => show a + j < W by omega

theorem rsW_emit {W L : ℕ} {es : List Ex} (hl : es.length ≤ W) (ha : AllW W es) :
    rsW W (.emit L es) := ⟨hl, ha⟩

theorem rsW_zt {W : ℕ} {e : Ex} {a b : RS} (he : e.colLt W) (ha : rsW W a) (hb : rsW W b) :
    rsW W (zt e a b) := ⟨he, ⟨⟨trivial, he⟩, ha, hb⟩, hb⟩

theorem rsW_incr {W s : ℕ} : rsW W (incr s) := ⟨trivial, trivial⟩

theorem cmu_W {W μ : ℕ} {X : ℕ → Ex} (hX : ∀ j < W, (X j).colLt W) (h2 : 2 ≤ W) :
    (cmu μ X).colLt W := ⟨⟨hX 1 (by omega), hX 0 (by omega)⟩, trivial⟩

theorem rX_W {W j : ℕ} {X : ℕ → Ex} (hX : ∀ j < W, (X j).colLt W) (hj : j < W) :
    (rX X j).colLt W := ⟨hX j hj, hX 0 (by omega)⟩

theorem g1Es_W {W D n μ L : ℕ} {P Q : ℕ → Ex} (hP : ∀ j < W, (P j).colLt W)
    (hQ : ∀ j < W, (Q j).colLt W) (hD : D + 2 * n + 2 ≤ W) (hn : D < n) :
    rsW W (.emit L (g1Es D n μ P Q)) := by
  refine rsW_emit ?_ ?_
  · simp only [g1Es, List.length_append, List.length_singleton, List.length_map, List.length_range]
    omega
  · unfold g1Es
    refine AllW_append (AllW_append (AllW_append (AllW_append ?_ ?_) ?_) ?_) ?_
    · exact AllW_single ⟨cmu_W hP (by omega), cmu_W hQ (by omega)⟩
    · exact AllW_range fun j hj => ⟨rX_W hP (by omega), rX_W hQ (by omega)⟩
    · exact AllW_single ⟨rX_W hP (by omega), rX_W hQ (by omega)⟩
    · exact AllW_range fun j hj => hP j (by omega)
    · exact AllW_range fun j hj => hQ j (by omega)

theorem g2Es_W {W D n μ L : ℕ} (hD : D + 2 * n + 2 ≤ W) (hn : D < n) (h1 : 1 ≤ D) :
    rsW W (.emit L (g2Es D n μ)) := by
  have hP : ∀ j < W, j + D < W → ((fun j => Ex.col (D + j)) j).colLt W :=
    fun j _ h => show D + j < W by omega
  have hQ : ∀ j, D + n + j < W → ((fun j => Ex.col (D + n + j)) j).colLt W :=
    fun j h => h
  have cP : (cmu μ fun j => Ex.col (D + j)).colLt W :=
    ⟨⟨show D + 1 < W by omega, show D + 0 < W by omega⟩, trivial⟩
  have cQ : (cmu μ fun j => Ex.col (D + n + j)).colLt W :=
    ⟨⟨show D + n + 1 < W by omega, show D + n + 0 < W by omega⟩, trivial⟩
  refine rsW_emit ?_ ?_
  · simp only [g2Es, List.length_append, List.length_singleton, List.length_map, List.length_range,
      cols_length]
    omega
  · unfold g2Es
    refine AllW_append (AllW_append (AllW_append (AllW_append ?_ ?_) ?_) ?_) ?_
    · exact AllW_single ⟨cQ, cP⟩
    · exact AllW_range fun j hj =>
        ⟨⟨cQ, ⟨show D + (j + 2) < W by omega, show D + 0 < W by omega⟩⟩,
          ⟨cP, ⟨show D + n + (j + 2) < W by omega, show D + n + 0 < W by omega⟩⟩⟩
    · exact AllW_single ⟨⟨cQ, ⟨show D + D < W by omega, show D + 0 < W by omega⟩⟩,
          ⟨cP, ⟨show D + n + D < W by omega, show D + n + 0 < W by omega⟩⟩⟩
    · exact AllW_cols (by omega)
    · exact AllW_single (show D + 2 * n + 1 < W by omega)

theorem colsE_W {W a k L : ℕ} {e : Ex} (h : a + k + 1 ≤ W) (he : e.colLt W) :
    rsW W (.emit L (cols a k ++ [e])) :=
  rsW_emit (by simp; omega) (AllW_append (AllW_cols (by omega)) (AllW_single he))

theorem emitS_W' {W L n : ℕ} {s : ℝ} (h : n + 1 ≤ W) : rsW W (emitS L n s) :=
  colsE_W (by omega) trivial

section bodies
variable {W D n : ℕ} (hD : D + 2 * n + 2 ≤ W) (hn : D < n) (h1 : 1 ≤ D)
include hD hn h1

theorem body1_W (b : ℕ) : rsW W (body1 b) :=
  ⟨rsW_incr, rsW_zt (show 0 < W by omega) rsW_incr
    ⟨rsW_incr, rsW_emit (by simp; omega) (AllW_single ⟨show 1 < W by omega, show 0 < W by omega⟩)⟩⟩

theorem bodyA_W (L : ℕ) : rsW W (bodyA D n L) := by
  refine rsW_zt (show 0 < W by omega) (rsW_emit ?_ ?_) trivial
  · simp only [lowAEs, List.length_append, cols_length, List.length_singleton]; omega
  · exact AllW_append (AllW_append (AllW_cols (by omega)) (AllW_single (show D < W by omega)))
      (AllW_cols (by omega))

theorem bodyMB_W (L : ℕ) : rsW W (bodyMB D n L) := colsE_W (by omega) (show D + 2 * n + 1 < W by omega)

theorem bodyA2_W (L : ℕ) : rsW W (bodyA2 n L) :=
  rsW_zt (show 0 < W by omega) trivial (emitS_W' (by omega))

theorem lowB_W (L : ℕ) : rsW W (.emit L (lowBEs D n)) := by
  refine rsW_emit ?_ ?_
  · simp only [lowBEs, List.length_append, cols_length, List.length_singleton]; omega
  · exact AllW_append (AllW_append (AllW_append (AllW_single (show 0 < W by omega))
      (AllW_cols (by omega))) (AllW_single (show D < W by omega))) (AllW_cols (by omega))

theorem bodyB_W (b : ℕ) : rsW W (bodyB D n b) :=
  rsW_zt (show 0 < W by omega) trivial
    (rsW_zt (cmu_W (fun j hj => hj) (by omega)) ⟨rsW_incr, lowB_W hD hn h1 _⟩ trivial)

theorem bodyB2_W (L b : ℕ) : rsW W (bodyB2 n L b) :=
  rsW_zt (show 0 < W by omega) (emitS_W' (by omega))
    (rsW_zt (cmu_W (fun j hj => hj) (by omega)) trivial (emitS_W' (by omega)))

theorem bodySplit_W (L b : ℕ) : rsW W (bodySplit n L b) :=
  rsW_zt (show 0 < W by omega) (emitS_W' (by omega))
    ⟨cmu_W (fun j hj => hj) (by omega),
      rsW_zt (cmu_W (fun j hj => hj) (by omega)) (rsW_emit (by simp; omega) (AllW_cols (by omega)))
        ⟨rsW_incr, rsW_emit (by simp; omega) (AllW_cols (by omega))⟩,
      ⟨rsW_incr, rsW_emit (by simp; omega) (AllW_cols (by omega))⟩⟩

theorem bodyPair1_W (b L : ℕ) : rsW W (bodyPair1 D n b L) :=
  ⟨g1Es_W (fun j hj => hj) (fun j hj => hj) hD hn, emitS_W' (by omega)⟩

theorem bodyPair2_W (b L : ℕ) : rsW W (bodyPair2 D n b L) :=
  ⟨g1Es_W (fun j hj => hj) (fun j hj => hj) hD hn, emitS_W' (by omega)⟩

theorem bodyR1_W (b L : ℕ) : rsW W (bodyR1 D n b L) :=
  rsW_zt (show D + 2 * n + 1 < W by omega)
    ⟨colsE_W (by omega) trivial, colsE_W (by omega) trivial⟩ (g2Es_W hD hn h1)

theorem bodyFin_W (L : ℕ) : rsW W (bodyFin D n L) :=
  rsW_zt (show D + 2 * n + 1 < W by omega)
    ⟨colsE_W (by omega) trivial, colsE_W (by omega) trivial⟩
    (rsW_zt ⟨show D + 2 * n < W by omega, show D + 2 * n + 1 < W by omega⟩
      ⟨colsE_W (by omega) trivial,
        ⟨show D + n < W by omega, colsE_W (by omega) (show D + 2 * n < W by omega),
          colsE_W (by omega) ⟨trivial, show D + 2 * n < W by omega⟩⟩⟩
      ⟨⟨show D < W by omega, colsE_W (by omega) ⟨trivial, show D + 2 * n < W by omega⟩,
          colsE_W (by omega) (show D + 2 * n < W by omega)⟩,
        colsE_W (by omega) trivial⟩)

end bodies

theorem stepP_wf {d : ℕ} {m : Gen} {szm wm Cm Am : ℕ → ℕ} (hm : LvOK d m szm wm Cm Am) (P : Prm)
    (W V : ℕ) (hW : wStep wm (d + 1) P.p ≤ W) (hV : P.b + szStep szm (d + 1) P.p ≤ V)
    (hi : P.inV < V) (ho : P.outV < V) (horc : P.orc.wf W V) : (stepP m (d + 1) P).wf W V := by
  simp only [wStep, szStep] at hW hV
  have hD : (d + 1) + 2 * (d + 1 + 1 + P.p) + 2 ≤ W := by omega
  have hn : d + 1 < d + 1 + 1 + P.p := by omega
  have hsub : ∀ lin lout c, lin < V → lout < V → (subC m (d + 1) P lin lout c).wf W V :=
    fun lin lout c h1 h2 => hm.wf _ _ _ _ _ _ _ _ _ _ _ W V (by omega) (by omega) h1 h2 horc
  have hsel : (selG (P.b + 16) (P.b + 12) (P.b + 3) (P.b + 4)).wf W V :=
    selOK.wf W V _ _ _ _ (by omega) (by omega) (by omega)
  have hA : (caseA m (d + 1) P).wf W V := by
    apply oseqs_wf
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨show P.b + 10 < V by omega, ?_, hsub _ _ _ (by omega) (by omega), ?_, ?_⟩
    · exact sscan_wf hi (by simp) (bodyA_W hD hn (by omega) _) (by intro L hL; simp [bodyA, zt, rsTg] at hL; omega)
    · exact sscan_wf (by omega) (by simp) (bodyMB_W hD hn (by omega) _) (by intro L hL; simp [bodyMB, rsTg] at hL; omega)
    · exact sscan_wf hi (by simp) (bodyA2_W hD hn (by omega) _) (by intro L hL; simp [bodyA2, zt, emitS, rsTg] at hL; omega)
  have hB : (caseB m (d + 1) P).wf W V := by
    apply oseqs_wf
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hsub _ _ _ (by omega) (by omega), ?_, ?_⟩
    · exact sscan_wf (by omega) (by simp) (bodyMB_W hD hn (by omega) _) (by intro L hL; simp [bodyMB, rsTg] at hL; omega)
    · exact sscan_wf hi (by simp) (bodyB2_W hD hn (by omega) _ _) (by intro L hL; simp [bodyB2, zt, emitS, rsTg] at hL; omega)
  have hPair : (pairing (d + 1) P).wf W V := by
    refine ⟨by simp [Ex.noCol], ?_, ?_⟩
    · apply oseqs_wf
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, show P.b + 10 < V by omega, ?_⟩
      · exact sscan_wf (by omega) (by simp) (rsW_emit (by simp; omega) (AllW_cols (by omega)))
          (by intro L hL; simp [rsTg] at hL; omega)
      · exact sscan_wf (by omega) (by simp; omega) (bodyPair1_W hD hn (by omega) _ _)
          (by intro L hL; simp [bodyPair1, emitS, rsTg] at hL; omega)
    · apply oseqs_wf
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, show P.b + 10 < V by omega, ?_⟩
      · exact sscan_wf (by omega) (by simp) (rsW_emit (by simp; omega) (AllW_cols (by omega)))
          (by intro L hL; simp [rsTg] at hL; omega)
      · exact sscan_wf (by omega) (by simp; omega) (bodyPair2_W hD hn (by omega) _ _)
          (by intro L hL; simp [bodyPair2, emitS, rsTg] at hL; omega)
  have hC : (caseC m (d + 1) P).wf W V := by
    apply oseqs_wf
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨show P.b + 13 < V by omega, show P.b + 14 < V by omega, show P.b + 15 < V by omega,
      trivial, trivial, ?_, hPair, hsub _ _ _ (by omega) (by omega), show P.b + 10 < V by omega,
      ?_, hsub _ _ _ (by omega) (by omega), ?_⟩
    · exact sscan_wf hi (by simp) (bodySplit_W hD hn (by omega) _ _)
        (by intro L hL; simp [bodySplit, zt, incr, emitS, rsTg] at hL; omega)
    · exact sscan_wf (by omega) (by simp) (bodyR1_W hD hn (by omega) _ _) (by intro L hL; simp [bodyR1, zt, rsTg] at hL; omega)
    · exact sscan_wf (by omega) (by simp) (bodyFin_W hD hn (by omega) _) (by intro L hL; simp [bodyFin, zt, rsTg] at hL; omega)
  have hBC : (caseBC m (d + 1) P).wf W V := by
    apply oseqs_wf
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨halfUp_wf _ _, hsel, show P.b + 10 < V by omega, trivial, ?_, by simp [Ex.noCol], hB, hC⟩
    exact sscan_wf hi (by simp) (bodyB_W hD hn (by omega) _) (by intro L hL; simp [bodyB, zt, incr, rsTg] at hL; omega)
  apply oseqs_wf
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨ho, show P.b + 12 < V by omega, trivial, trivial, trivial, trivial, trivial, ?_,
    by simp [Ex.noCol], hA, hBC⟩
  exact sscan_wf hi (by simp) (body1_W hD hn (by omega) _) (by intro L hL; simp [body1, zt, incr, rsTg] at hL; omega)

theorem step_wf {d : ℕ} {m : Gen} {szm wm Cm Am : ℕ → ℕ} (hm : LvOK d m szm wm Cm Am) :
    ∀ p b inV outV ctx orc qv σv doneV θv Dtop W V, wStep wm (d + 1) p ≤ W →
      b + szStep szm (d + 1) p ≤ V → inV < V → outV < V → orc.wf W V →
      (stepG m (d + 1) p b inV outV ctx orc qv σv doneV θv Dtop).wf W V :=
  fun p b inV outV ctx orc qv σv doneV θv Dtop W V hW hV hi ho horc =>
    stepP_wf hm ⟨p, b, inV, outV, ctx, orc, qv, σv, doneV, θv, Dtop⟩ W V hW hV hi ho horc

theorem stepP_writes {d : ℕ} {m : Gen} {szm wm Cm Am : ℕ → ℕ} (hm : LvOK d m szm wm Cm Am)
    (P : Prm) (s : ℕ) (h : (stepP m (d + 1) P).writes s) :
    (P.b ≤ s ∧ s < P.b + szStep szm (d + 1) P.p) ∨ s = P.outV ∨ (P.qv ≤ s ∧ s ≤ P.qv + P.Dtop) ∨
      P.orc.writes s := by
  have hS : szStep szm (d + 1) P.p = 16 + szS + szm (pL (d + 1) P.p) := rfl
  rw [hS]
  have fin : (P.b ≤ s ∧ s < P.b + 16) ∨ s = P.outV →
      (P.b ≤ s ∧ s < P.b + (16 + szS + szm (pL (d + 1) P.p))) ∨ s = P.outV ∨
        (P.qv ≤ s ∧ s ≤ P.qv + P.Dtop) ∨ P.orc.writes s := by
    rintro (h | h)
    · exact Or.inl ⟨h.1, by omega⟩
    · exact Or.inr (Or.inl h)
  have sub : ∀ lin c, (subC m (d + 1) P lin (P.b + 11) c).writes s →
      (P.b ≤ s ∧ s < P.b + (16 + szS + szm (pL (d + 1) P.p))) ∨ s = P.outV ∨
        (P.qv ≤ s ∧ s ≤ P.qv + P.Dtop) ∨ P.orc.writes s := by
    intro lin c hw
    rcases hm.writes _ _ _ _ _ _ _ _ _ _ _ s hw with h | h | h | h
    · exact Or.inl ⟨by simp only [pL] at *; omega, by simp only [pL] at *; omega⟩
    · exact fin (by omega)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  obtain ⟨a, ha, hs⟩ := oseqs_writes _ s h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (exact fin (by simp only [OS.writes] at hs; omega))
  · exact fin (by have h' := sscan_writes hs; simp only [body1, zt, incr, RS.writes, or_false, false_or, or_self] at h'; omega)
  rcases hs with hs | hs
  ·
    obtain ⟨a, ha, hs⟩ := oseqs_writes _ s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    all_goals try (exact fin (by simp only [OS.writes] at hs; omega))
    all_goals try (exact fin (by have h' := sscan_writes hs; simp only [bodyA, bodyA2, bodyMB, zt, emitS, RS.writes, or_false, false_or, or_self] at h'; omega))
    exact sub _ _ hs
  · obtain ⟨a, ha, hs⟩ := oseqs_writes _ s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (exact fin (by simp only [OS.writes] at hs; omega))
    · exact fin (by have := halfUp_writes hs; omega)
    · rcases selOK.writes _ _ _ _ s hs with h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact fin (by omega)
    · exact fin (by have h' := sscan_writes hs; simp only [bodyB, zt, incr, RS.writes, or_false, false_or, or_self] at h'; omega)
    rcases hs with hs | hs
    ·
      obtain ⟨a, ha, hs⟩ := oseqs_writes _ s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact sub _ _ hs
      all_goals exact fin (by have h' := sscan_writes hs; simp only [bodyB2, bodyMB, zt, emitS, RS.writes, or_false, false_or, or_self] at h'; omega)
    ·
      obtain ⟨a, ha, hs⟩ := oseqs_writes _ s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (exact fin (by simp only [OS.writes] at hs; omega))
      all_goals try (exact fin (by have h' := sscan_writes hs; simp only [bodySplit, bodyR1, bodyFin, zt, incr, emitS, RS.writes, or_false, false_or, or_self] at h'; omega))
      all_goals try (exact sub _ _ hs)
      rcases hs with hs | hs
      all_goals
        obtain ⟨a, ha, hs⟩ := oseqs_writes _ s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        all_goals try (exact fin (by simp only [OS.writes] at hs; omega))
        all_goals exact fin (by have h' := sscan_writes hs; simp only [bodyPair1, bodyPair2, emitS, RS.writes, or_false, false_or, or_self] at h'; omega)

theorem step_writes {d : ℕ} {m : Gen} {szm wm Cm Am : ℕ → ℕ} (hm : LvOK d m szm wm Cm Am) :
    ∀ p b inV outV ctx orc qv σv doneV θv Dtop s,
      (stepG m (d + 1) p b inV outV ctx orc qv σv doneV θv Dtop).writes s →
      (b ≤ s ∧ s < b + szStep szm (d + 1) p) ∨ s = outV ∨ (qv ≤ s ∧ s ≤ qv + Dtop) ∨ orc.writes s :=
  fun p b inV outV ctx orc qv σv doneV θv Dtop s h =>
    stepP_writes hm ⟨p, b, inV, outV, ctx, orc, qv, σv, doneV, θv, Dtop⟩ s h

end MegiddoLP.LL.MDS


namespace MegiddoLP.LL.MDS
open MegiddoLP.LL

noncomputable def gens : ℕ → Gen
  | 0 => leaf
  | k + 1 => stepG (gens k) (k + 2)

noncomputable def szs : ℕ → ℕ → ℕ
  | 0 => szL
  | k + 1 => szStep (szs k) (k + 2)

noncomputable def wss : ℕ → ℕ → ℕ
  | 0 => wL
  | k + 1 => wStep (wss k) (k + 2)

noncomputable def Css : ℕ → ℕ → ℕ
  | 0 => CL
  | k + 1 => CStep (Css k) (k + 2)

noncomputable def Ass : ℕ → ℕ → ℕ
  | 0 => AL
  | k + 1 => AStep (Ass k) (k + 2)

theorem lv_ok : ∀ k, LvOK (k + 1) (gens k) (szs k) (wss k) (Css k) (Ass k)
  | 0 => leaf_ok
  | k + 1 => by
      have hm := lv_ok k
      have hd : 1 ≤ k + 1 := by omega
      exact ⟨step_wf hm, step_writes hm,
        step_spec hd hm (caseA_ok hd hm) (caseB_ok hd hm) (caseC_ok hd hm)⟩

noncomputable def mdsG : ℕ → Gen
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ => .skip
  | k + 1 => gens k

noncomputable def szG : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | k + 1 => szs k

noncomputable def wG : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | k + 1 => wss k

noncomputable def CG : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | k + 1 => Css k

noncomputable def AG : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | k + 1 => Ass k

theorem mdsG_ok : MDSOK mdsG szG wG CG AG where
  wf := by
    intro d p b inV outV ctx orc qv σv doneV θv Dtop W V hd hW hV hi ho horc
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    exact (lv_ok k).wf p b inV outV ctx orc qv σv doneV θv Dtop W V hW hV hi ho horc
  writes := by
    intro d p b inV outV ctx orc qv σv doneV θv Dtop s h
    cases d with
    | zero => exact h.elim
    | succ k => exact (lv_ok k).writes p b inV outV ctx orc qv σv doneV θv Dtop s h
  spec := by
    intro d p b inV outV ctx orc qv σv doneV θv Dtop inp Inv X Ko hd hD hin hout hq hσ hdone hθ hctx
      hio hqd hoσ hod hoθ hoc horc hO hInv E hI hnz hctxnz
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have H : Hyp (k + 1) (szs k p) p b inV outV ctx orc qv σv doneV θv Dtop inp Inv X Ko :=
      ⟨hD, hin, hout, hq, hσ, hdone, hθ, hctx, hio, hqd, hoσ, hod, hoθ, hoc, horc, hO, hInv⟩
    obtain ⟨E', c, hx, hc, hI', -, hdn, hcond⟩ :=
      (lv_ok k).spec p b inV outV ctx orc qv σv doneV θv Dtop inp Inv X Ko H E hI hnz hctxnz
    exact ⟨E', c, hx, hc, hI', hdn, hcond⟩

theorem mds_spec' : ∃ (mds : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → OS → ℕ → ℕ → ℕ → ℕ → ℕ → OS)
    (sz w C A : ℕ → ℕ → ℕ), MDSOK mds sz w C A :=
  ⟨mdsG, szG, wG, CG, AG, mdsG_ok⟩

end MegiddoLP.LL.MDS


open MegiddoLP.LL in
theorem solution : ∃ (mds : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → OS → ℕ → ℕ → ℕ → ℕ → ℕ → OS) (sz w C A : ℕ → ℕ → ℕ), MDSOK mds sz w C A :=
  MegiddoLP.LL.MDS.mds_spec'
