-- Prove2me | Definitions.hex_70.hex_5c.Def_ForgetAltPkD_L02_001
-- name    : ForgetAltPkD_L02_001
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T10:36:58.760064+00:00
-- url     : https://prove2.me/theorems/705c7741-d4c9-5e4e-af95-c1c3ec0a69eb
-- title:
--   Forgetting Alternation packaged proof, part 02_001
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkD_L02_001` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Definitions.hex_6a.hex_31.Def_ForgetAltPkD_L01_000
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
theorem Ok.frame0 {c : Ctx} {args : List ℤ} {μ : ℕ → ℤ} (hargs : ∀ a ∈ args, 0 ≤ a ∧ a ≤ c.B)
    (hstd : Std c μ) : Ok c ⟨frame (0 :: args), μ⟩ :=
  Ok.of_std (frame_bnd _ (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨le_rfl, c.B_nonneg⟩
    · exact hargs a ha) c.B_nonneg) hstd
section
variable {n : ℕ} {x : AugInstance n} (c : Ctx) (P : Program)
theorem push_ok (hm : c.m = x.edges.length) {t kind a b k bk : ℕ} (hk : kind ≤ 1)
    (ha : a < NN x) (hb : b < NN x) (hkk : k ≤ mpv x + 1) (hbk : bk ≤ mpv x) (htc : t < capC x) :
    SpecP c P 0 pushB [(kind : ℤ), a, b, k, bk] (fun μ => μ 20 = t) (fun _ => 400)
      (fun μ μ' _ => μ' = pushMem c.m μ t kind a b k bk) := by
  intro hargs d μ _ hstd ht
  have hB := bnd_cap (c := c) hm
  have hN := bnd_NN (c := c) hm
  have hM := bnd_mp (c := c) hm
  have hσ : Ok c ⟨frame (0 :: [(kind : ℤ), a, b, k, bk]), μ⟩ := Ok.frame0 hargs hstd
  unfold pushB
  refine X_set (t : ℤ) hσ rfl (by decide) (by simp [hdE, ht]) (by positivity) (by omega) (by norm_num)
    (fun hσ1 => ?_)
  refine X_wr t kind (by norm_num) hσ1 rfl rfl (by decide) (by simp) (by omega) (by simp)
    (by positivity) (by push_cast; omega) (by norm_num) (fun hσ2 => ?_)
  refine X_wr t a (by norm_num) hσ2 rfl rfl (by decide) (by simp) (by omega) (by simp)
    (by positivity) (by push_cast; omega) (by norm_num) (fun hσ3 => ?_)
  refine X_wr t b (by norm_num) hσ3 rfl rfl (by decide) (by simp) (by omega) (by simp)
    (by positivity) (by push_cast; omega) (by norm_num) (fun hσ4 => ?_)
  refine X_wr t k (by norm_num) hσ4 rfl rfl (by decide) (by simp) (by omega) (by simp)
    (by positivity) (by push_cast; omega) (by norm_num) (fun hσ5 => ?_)
  refine X_wr t (ar c.m μ 23 bk) (by norm_num) hσ5 rfl rfl (by decide) (by simp) (by omega)
    (by rw [vrd hσ5.2 23 (i := bk) (by simp)]; simp [ar_upd]) (hstd.1 _).1 (hstd.1 _).2
    (by norm_num) (fun hσ6 => ?_)
  refine X_wr bk ((t : ℤ) + 1) (by norm_num) hσ6 rfl rfl (by decide) (by simp) (by omega) (by simp)
    (by positivity) (by omega) (by norm_num) (fun hσ7 => ?_)
  refine X_sth1 ((t : ℤ) + 1) (by norm_num) (by norm_num) hσ7 rfl (by norm_num [Expr.cost, addE, V, C]) (by simp)
    (by positivity) (by omega) (fun hσ8 => ?_)
  exact ⟨hσ8.std, by simp, by simp [c.B_nonneg], rfl⟩
theorem find_ok (hm : c.m = x.edges.length) {u : ℕ} (hu' : u < NN x)
    (top : ExtV (Fin (n0 x)) → ExtV (Fin (n0 x))) :
    SpecP c P 0 findB [(u : ℤ)] (fun μ => ∃ rt dp, UFI x c.m μ top rt dp)
      (fun _ => 30 * Nat.log 2 (NN x) + 30)
      (fun μ μ' r => μ' = μ ∧ ∀ rt dp, UFI x c.m μ top rt dp → r = rt u) := by
  intro hargs d μ _ hstd ⟨rt, dp, hu⟩
  have hN := bnd_NN (c := c) hm
  have hσ : Ok c ⟨frame (0 :: [(u : ℤ)]), μ⟩ := Ok.frame0 hargs hstd
  have hdl := hu.dp_le hu'
  beta_reduce
  unfold findB
  refine X_seq (24 * dp u + 12) (by omega) ?_
  refine Ends.while' (fun i σ => σ.mem = μ ∧ Ok c σ ∧ ∃ w : ℕ, σ.loc 1 = w ∧ w < NN x ∧
      dp w + i = dp u ∧ ∀ rt' dp', UFI x c.m μ top rt' dp' → rt' w = rt' u) (dp u) (fun _ => 12)
    ⟨rfl, hσ, u, by simp, hu', by simp, fun _ _ _ => rfl⟩ ?_ ?_ ?_
  · rintro i σ hi ⟨hmem, hσ', w, hw, hwN, hdw, hall⟩
    have hne : ar c.m μ 20 w ≠ 0 := fun h0 => by have := hu.dp0 w hwN h0; omega
    obtain ⟨j, hj, hj1, hj2, hj3⟩ := hu.upp w hwN hne
    have hrd : (rdE 20 (V 1)).val σ = (j : ℤ) + 1 := by
      rw [vrd hσ'.2 20 (i := w) (by simp [hw]), hmem, hj1]
    refine ⟨safeC hσ'.1 rfl, ?_, ?_⟩
    · show (C 0).val σ < (rdE 20 (V 1)).val σ
      rw [hrd]; simp only [val_C]; omega
    · refine X_set1 (j : ℤ) hσ' rfl (by decide) (by rw [val_sub, hrd]; simp) (by positivity) (by omega)
        (fun hσ'' => ⟨hmem, hσ'', j, by simp, hj, by omega, fun rt' dp' hu2 => ?_⟩)
      obtain ⟨j', hj', hj1', hj2', -⟩ := hu2.upp w hwN hne
      have : j' = j := by rw [hj1] at hj1'; omega
      subst this; rw [hj2']; exact hall rt' dp' hu2
  · rintro σ ⟨hmem, hσ', w, hw, hwN, hdw, hall⟩
    have hd0 : dp w = 0 := by omega
    have h0 : ar c.m μ 20 w = 0 := by
      by_contra hne; obtain ⟨j, _, _, _, hj3⟩ := hu.upp w hwN hne; omega
    refine ⟨safeC hσ'.1 rfl, ?_, ?_⟩
    · show ¬ (C 0).val σ < (rdE 20 (V 1)).val σ
      rw [vrd hσ'.2 20 (i := w) (by simp [hw]), hmem, h0]; simp
    · refine X_set1 (w : ℤ) hσ' rfl (by simp only [Expr.cost, V]; omega) (by simp [hw])
        (by positivity) (by omega) (fun hσ'' => ⟨hσ''.std, by simp, by simp; omega, hmem, fun rt' dp' hu2 => ?_⟩)
      have := hall rt' dp' hu2
      have hr := (hu2.up0 w hwN).mp h0
      simp only [Function.update_self]; rw [← this, hr]
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    simp only [Cond.cost, Expr.cost, rdE, A, addE, mulE, hdE, C, V]; omega
theorem merge_ok (hm : c.m = x.edges.length) (μ0 : ℕ → ℤ) (s : St x) {xi p rx rp : ℕ}
    (hxi : xi < NN x) (hp : p < NN x) (hxt : s.top (ev x xi) = ev x xi)
    (hpt : s.top (ev x p) = ev x p) (hne : xi ≠ p) :
    SpecP c P 0 mergeB [(rx : ℤ), rp, p]
      (fun μ => Rep x c μ0 μ s ∧ ∀ rt dp, UFI x c.m μ s.top rt dp → rt xi = rx ∧ rt p = rp)
      (fun _ => 400)
      (fun μ μ' _ => Rep x c μ0 μ' { s with top := fun u => if s.top u = ev x xi then ev x p else s.top u } ∧
        ∀ a < 200, μ' a = μ a) := by
  intro hargs d μ _ hstd ⟨hrep, hroots⟩
  have hN := bnd_NN (c := c) hm
  have hσ : Ok c ⟨frame (0 :: [(rx : ℤ), rp, p]), μ⟩ := Ok.frame0 hargs hstd
  obtain ⟨rt, dp, hu⟩ := hrep.uf
  obtain ⟨hrx, hrp⟩ := hroots rt dp hu
  have hrxN : rx < NN x := hrx ▸ hu.rt_lt xi hxi
  have hrpN : rp < NN x := hrp ▸ hu.rt_lt p hp
  have hsx : ar c.m μ 21 rx = cls x rt xi := by rw [← hrx]; exact hu.sz xi hxi
  have hsp : ar c.m μ 21 rp = cls x rt p := by rw [← hrp]; exact hu.sz p hp
  have hcx := cls_le x rt xi
  have hcp := cls_le x rt p
  have hcx0 := cls_pos x rt hxi
  unfold mergeB
  refine X_set (ar c.m μ 21 rx) hσ rfl (by decide) (vrd hσ.2 21 (by simp)) (by rw [hsx]; positivity)
    (by rw [hsx]; omega) (by norm_num) (fun hσ1 => ?_)
  refine X_set (ar c.m μ 21 rp) hσ1 rfl (by decide) (vrd hσ1.2 21 (by simp)) (by rw [hsp]; positivity)
    (by rw [hsp]; omega) (by norm_num) (fun hσ2 => ?_)
  refine X_ite hσ2 rfl (by decide) (by norm_num) (fun hlt => ?_) (fun hlt => ?_)
  · simp only [Cond.Holds, val_V] at hlt; simp at hlt
    refine X_wr rx ((rp : ℤ) + 1) (by norm_num) hσ2 rfl rfl (by decide) (by simp) (by omega) (by simp)
      (by positivity) (by omega) (by norm_num) (fun hσ3 => ?_)
    refine X_wr rp (ar c.m μ 21 rx + ar c.m μ 21 rp) (by norm_num) hσ3 rfl rfl (by decide) (by simp)
      (by omega) (by simp) (by rw [hsx, hsp]; positivity) (by rw [hsx, hsp]; omega) (by norm_num)
      (fun hσ4 => ?_)
    refine X_wr1 rp (p : ℤ) (by norm_num) hσ4 rfl rfl (by norm_num [Expr.cost, A, addE, mulE, hdE, C, V])
      (by simp) (by omega) (by simp) (by positivity) (by omega) (fun hσ5 => ?_)
    refine ⟨hσ5.std, by simp, by simp [c.B_nonneg], ?_, fun a ha => by simp only [hdr_cell ha]⟩
    exact hrep.union (r1 := rx) (r2 := rp) hxi hp hxt hpt hne (fun rt' dp' hu' => by
      obtain ⟨a, b⟩ := hroots rt' dp' hu'
      exact ⟨Or.inl ⟨a, b⟩, by omega, rfl⟩)
  · simp only [Cond.Holds, val_V] at hlt; simp at hlt
    refine X_wr rp ((rx : ℤ) + 1) (by norm_num) hσ2 rfl rfl (by decide) (by simp) (by omega) (by simp)
      (by positivity) (by omega) (by norm_num) (fun hσ3 => ?_)
    refine X_wr rx (ar c.m μ 21 rx + ar c.m μ 21 rp) (by norm_num) hσ3 rfl rfl (by decide) (by simp)
      (by omega) (by simp) (by rw [hsx, hsp]; positivity) (by rw [hsx, hsp]; omega) (by norm_num)
      (fun hσ4 => ?_)
    refine X_wr1 rx (p : ℤ) (by norm_num) hσ4 rfl rfl (by norm_num [Expr.cost, A, addE, mulE, hdE, C, V])
      (by simp) (by omega) (by simp) (by positivity) (by omega) (fun hσ5 => ?_)
    refine ⟨hσ5.std, by simp, by simp [c.B_nonneg], ?_, fun a ha => by simp only [hdr_cell ha]⟩
    exact hrep.union (r1 := rp) (r2 := rx) hxi hp hxt hpt hne (fun rt' dp' hu' => by
      obtain ⟨a, b⟩ := hroots rt' dp' hu'
      exact ⟨Or.inr ⟨a, b⟩, by omega, by ring⟩)
end
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
theorem safeL {c : Ctx} {σ : State} (hσ : Ok c σ) (l : List Expr) (h : l.all okE = true) :
    ∀ e ∈ l, e.Safe c.lim σ := by
  intro e he
  exact safeE hσ.1 (List.all_eq_true.mp h e he)
section sem
variable {n : ℕ} {x : AugInstance n}
noncomputable def hstep (s s1 : St x) (v : ExtV (Fin (n0 x))) (θ : Parity) (y : ExtV (Fin (n0 x))) : St x :=
  { s1 with Q := s1.Q + ACD.newEnt (G0 x) (M0 x) (mpv x) s v θ y,
            ins := s1.ins ∪ {z | ACD.edgeCond (G0 x) (M0 x) (mpv x) s v θ y ∧ z = s(v, y)} }
theorem hstep_none {s s1 : St x} {v y : ExtV (Fin (n0 x))} {θ : Parity}
    (h0 : ACD.newEnt (G0 x) (M0 x) (mpv x) s v θ y = 0)
    (hc : ¬ ACD.edgeCond (G0 x) (M0 x) (mpv x) s v θ y) : hstep s s1 v θ y = s1 := by
  unfold hstep; rw [h0]; simp [hc]
theorem hstep_one {s s1 : St x} {v y : ExtV (Fin (n0 x))} {θ : Parity} (a : ℕ × ACD.Ent (Fin (n0 x)))
    (h0 : ACD.newEnt (G0 x) (M0 x) (mpv x) s v θ y = {a})
    (hc : ¬ ACD.edgeCond (G0 x) (M0 x) (mpv x) s v θ y) :
    hstep s s1 v θ y = { s1 with Q := a ::ₘ s1.Q } := by
  unfold hstep; rw [h0, add_comm, Multiset.singleton_add]
  congr 1; ext z; simp [hc]
theorem hstep_edge {s s1 : St x} {v y : ExtV (Fin (n0 x))} {θ : Parity} (a : ℕ × ACD.Ent (Fin (n0 x)))
    (h0 : ACD.newEnt (G0 x) (M0 x) (mpv x) s v θ y = {a})
    (hc : ACD.edgeCond (G0 x) (M0 x) (mpv x) s v θ y) :
    hstep s s1 v θ y = { { s1 with Q := a ::ₘ s1.Q } with ins := s1.ins ∪ {s(v, y)} } := by
  unfold hstep; rw [h0, add_comm, Multiset.singleton_add]
  congr 1; ext z; simp [hc]
theorem newEnt_rho_ne {s : St x} {v y : ExtV (Fin (n0 x))} {θ : Parity}
    (hr : rho (G0 x) (M0 x) s(v, y) ≠ θ) :
    ACD.newEnt (G0 x) (M0 x) (mpv x) s v θ y = 0 ∧ ¬ ACD.edgeCond (G0 x) (M0 x) (mpv x) s v θ y := by
  have hc : ¬ ACD.edgeCond (G0 x) (M0 x) (mpv x) s v θ y := fun h => hr h.2.1
  refine ⟨?_, hc⟩
  unfold ACD.newEnt; rw [if_neg (fun h => hr h.2.1), if_neg hc]
theorem newEnt_disc {s : St x} {v y : ExtV (Fin (n0 x))} {θ : Parity}
    (hadj : (extGraph (G0 x) (M0 x)).Adj v y) (hr : rho (G0 x) (M0 x) s(v, y) = θ)
    (hA : s.A y = ⊤) (hq : 2 * ((s.D θ v).toNat + 1) ≤ mpv x) :
    ACD.newEnt (G0 x) (M0 x) (mpv x) s v θ y =
      {(max (2 * ((s.D θ v).toNat + 1)) s.cur, .disc y v ((s.D θ v).toNat + 1))} ∧
    ¬ ACD.edgeCond (G0 x) (M0 x) (mpv x) s v θ y := by
  have hc : ¬ ACD.edgeCond (G0 x) (M0 x) (mpv x) s v θ y := fun h => h.2.2.1 hA
  refine ⟨?_, hc⟩
  unfold ACD.newEnt; rw [if_pos ⟨hadj, hr, hA, hq⟩]
theorem newEnt_disc_big {s : St x} {v y : ExtV (Fin (n0 x))} {θ : Parity}
    (hA : s.A y = ⊤) (hq : ¬ 2 * ((s.D θ v).toNat + 1) ≤ mpv x) :
    ACD.newEnt (G0 x) (M0 x) (mpv x) s v θ y = 0 ∧ ¬ ACD.edgeCond (G0 x) (M0 x) (mpv x) s v θ y := by
  have hc : ¬ ACD.edgeCond (G0 x) (M0 x) (mpv x) s v θ y := fun h => h.2.2.1 hA
  refine ⟨?_, hc⟩
  unfold ACD.newEnt; rw [if_neg (fun h => hq h.2.2.2), if_neg hc]
theorem newEnt_noedge {s : St x} {v y : ExtV (Fin (n0 x))} {θ : Parity}
    (hA : s.A y ≠ ⊤) (hc : ¬ ACD.edgeCond (G0 x) (M0 x) (mpv x) s v θ y) :
    ACD.newEnt (G0 x) (M0 x) (mpv x) s v θ y = 0 := by
  unfold ACD.newEnt; rw [if_neg (fun h => hA h.2.2.1), if_neg hc]
theorem newEnt_edge {s : St x} {v y : ExtV (Fin (n0 x))} {θ : Parity}
    (hA : s.A y ≠ ⊤) (hc : ACD.edgeCond (G0 x) (M0 x) (mpv x) s v θ y) :
    ACD.newEnt (G0 x) (M0 x) (mpv x) s v θ y = {(max (ACD.vol s θ v y) s.cur, .edge v y)} := by
  unfold ACD.newEnt; rw [if_neg (fun h => hA h.2.2.1), if_pos hc]
end sem
section rd
variable {n : ℕ} {x : AugInstance n} {c : Ctx} {μ0 μ : ℕ → ℤ} {s : St x}
theorem Rep.inA (h : Rep x c μ0 μ s) {r : ℕ} (hr : r < 16) (i : ℕ) : ar c.m μ r i = ar c.m μ0 r i :=
  Same.arr h.same (by simp [hsCD]) (by intro r' hr'; simp [rsCD] at hr'; omega) (by omega)
    (by simp [rsCD]; omega) i
theorem Rep.inH (h : Rep x c μ0 μ s) {a : ℕ} (ha : a < 20) : μ a = μ0 a :=
  Same.hdr h.same (by simp [hsCD]; omega) (by omega)
theorem Rep.h6 (h : Rep x c μ0 μ s) : μ 6 = 2 * n0 x + 1 := by rw [h.inH (by norm_num)]; exact St1.h6 h.st1
theorem Rep.h7 (h : Rep x c μ0 μ s) : μ 7 = mE x := by rw [h.inH (by norm_num)]; exact St1.h7 h.st1
theorem Rep.h5 (h : Rep x c μ0 μ s) : μ 5 = n0 x := by rw [h.inH (by norm_num)]; exact St1.h5 h.st1
theorem val_MP1E {σ : State} (h6 : σ.mem 6 = 2 * n0 x + 1) : MP1E.val σ = (mpv x : ℤ) + 1 := by
  simp only [MP1E, val_add, val_mul, val_C, val_hdE, h6]; push_cast; ring
end rd
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
theorem extIdx_eq_iff {N y : ℕ} (hy : y < 2 * N + 1) (p : ExtV (Fin N)) :
    (extIdx p : ℤ) = y ↔ p = eV N y := by
  constructor
  · intro h; have : extIdx p = y := by exact_mod_cast h
    rw [← this, eV_extIdx]
  · rintro rfl; rw [extIdx_eV hy]
section
variable {n : ℕ} {x : AugInstance n} (c : Ctx) (P : Program)
def HPost (μ0 : ℕ → ℤ) (s s1 : St x) (v y : ℕ) (θ : Parity) (μ μ' : ℕ → ℤ) : Prop :=
  Rep x c μ0 μ' (hstep s s1 (ev x v) θ (ev x y)) ∧ μ' 20 ≤ μ 20 + 1 ∧
    ∀ a < 200, a ≠ 20 → μ' a = μ a
variable (hm : c.m = x.edges.length) (hER : M_extRep) (hx : x.Valid)
  (hp23 : P[23]? = some pushB) (μ0 : ℕ → ℤ) (s s1 : St x) {v e dv : ℕ} {θ : Parity}
  (hv : v < NN x) (he : e ∈ lv c.m μ0 v) (hdv : s.D θ (ev x v) = (dv : ℕ∞)) (hdvb : dv ≤ mpv x)
  (hA : s1.A = s.A) (hD : s1.D = s.D) (hpar : s1.par = s.par) (hcur : s1.cur = s.cur)
  (hins : s(ev x v, ev x (oth x e v)) ∈ s1.ins ↔ s(ev x v, ev x (oth x e v)) ∈ s.ins)
  (hcurm : s.cur ≤ mpv x)
include hm hER hx hp23 hv he hdv hdvb hA hD hpar hcur hins hcurm
theorem handleR_ok {d : ℕ} (hd : d + 1 ≤ c.lim.depth) (σ : State) (hσ : Ok c σ)
    (hrep : Rep x c μ0 σ.mem s1) (hcnt : ∃ t : ℕ, σ.mem 20 = t ∧ t < capC x)
    (h1 : σ.loc 1 = v) (h2 : σ.loc 2 = pc θ) (h3 : σ.loc 3 = dv) (h4 : σ.loc 4 = e)
    (h7 : σ.loc 7 = oth x e v) :
    Ends c.lim P d handleR σ 1500
      (fun σ' => Ok c σ' ∧ HPost c μ0 s s1 v (oth x e v) θ σ.mem σ'.mem) := by
  have hst1 := hrep.st1
  obtain ⟨he1, hpe, hyN, hyv, hsym⟩ := oth_facts hER hx hst1 hv he
  set y := oth x e v with hy
  have hadj := adj_oth hER hx hst1 hv he
  have hrho := rho_oth hER hx hst1 hv he
  have hN := bnd_NN (c := c) hm
  have hMb := bnd_mp (c := c) hm
  have hCb := bnd_cap (c := c) hm
  have hθ := pc_le θ
  obtain ⟨t, ht, htc⟩ := hcnt
  have hdvt : (s.D θ (ev x v)).toNat = dv := by rw [hdv]; rfl
  have hskip : hstep s s1 (ev x v) θ (ev x y) = s1 → ∀ σ' : State, Ok c σ' → σ'.mem = σ.mem →
      Ok c σ' ∧ HPost c μ0 s s1 v y θ σ.mem σ'.mem := by
    intro hs σ' hσ' hm'; refine ⟨hσ', ?_, by rw [hm']; omega, fun _ _ _ => by rw [hm']⟩
    rw [hs, hm']; exact hrep
  have hxm : ar c.m σ.mem 8 e = if xm x e then 1 else 0 := by
    rw [hrep.inA (by norm_num)]; exact (St1.xa hst1 he1).2.2
  unfold handleR
  refine X_ite hσ rfl (by decide) (by norm_num) (fun hc1 => ?_) (fun hc1 => ?_)
  rotate_left
  · 
    refine X_skip (hskip (hstep_none (newEnt_rho_ne ?_).1 (newEnt_rho_ne ?_).2) σ hσ rfl) <;>
    · intro hr
      apply hc1
      show (rdE 8 (V 4)).val σ = (V 2).val σ
      rw [vrd hσ.2 8 (i := e) (by simp [h4]), hxm, val_V, h2, ← hr, hrho]
      cases xm x e <;> simp [pc]
  have hr : rho (G0 x) (M0 x) s(ev x v, ev x y) = θ := by
    have : (rdE 8 (V 4)).val σ = (V 2).val σ := hc1
    rw [vrd hσ.2 8 (i := e) (by simp [h4]), hxm, val_V, h2] at this
    rw [hrho]; cases hxe : xm x e <;> cases θ <;> simp_all [pc]
  have hAy := (hrep.aa y hyN).1
  refine X_ite hσ rfl (by decide) (by norm_num) (fun hc2 => ?_) (fun hc2 => ?_)
  · 
    have hAt : s.A (ev x y) = ⊤ := by
      have : (rdE 19 (V 7)).val σ = (C 0).val σ := hc2
      rw [vrd hσ.2 19 (i := y) (by simp [h7]), hAy] at this
      rw [← hA]; exact enatCode_eq_zero.mp (by simpa using this)
    have hMP : MP1E.val σ = (mpv x : ℤ) + 1 := val_MP1E hrep.h6
    have hqD : qD.val σ = 2 * (dv : ℤ) + 2 := by
      simp only [qD, val_add, val_mul, val_C, val_V, h3]; push_cast; ring
    refine X_ite hσ rfl (by decide) (by norm_num) (fun hc3 => ?_) (fun hc3 => ?_)
    · have hq : 2 * ((s.D θ (ev x v)).toNat + 1) ≤ mpv x := by
        have : qD.val σ < MP1E.val σ := hc3
        rw [hqD, hMP] at this; rw [hdvt]; omega
      obtain ⟨hne, hnc⟩ := newEnt_disc hadj hr hAt hq
      have htarget : ∀ bk : ℕ, bk = max (2 * (dv + 1)) s.cur →
          { s1 with Q := (bk, entOf x 0 y v (dv + 1)) ::ₘ s1.Q } = hstep s s1 (ev x v) θ (ev x y) := by
        intro bk hbk
        rw [hstep_one _ hne hnc, hdvt, ← hbk]; simp [entOf] <;> rfl
      have hpush : ∀ (bk : ℕ) (σ' : State), Ok c σ' → σ'.mem = σ.mem → σ'.loc 1 = v → σ'.loc 3 = dv →
          σ'.loc 7 = y → σ'.loc 8 = bk → bk = max (2 * (dv + 1)) s.cur →
          Ends c.lim P d pushDisc σ' 500
            (fun σ'' => Ok c σ'' ∧ HPost c μ0 s s1 v y θ σ.mem σ''.mem) := by
        intro bk σ' hσ' hm' h1' h3' h7' h8' hbk
        have hbkm : bk ≤ mpv x := by
          rw [hbk]; exact max_le (by omega) hcurm
        have hbkB : (bk : ℤ) ≤ c.B := by have := (Nat.cast_le (α := ℤ)).mpr hbkm; omega
        refine SpecP.call (push_ok c P hm (kind := 0) (t := t) (a := y) (b := v) (k := dv + 1) (bk := bk)
          (by norm_num) hyN hv (by omega) hbkm htc) hp23 (by omega) (by omega)
          (safeL hσ' _ rfl) (by simp [h1', h3', h7', h8']) ?_ hσ'.std (by rw [hm']; exact ht)
          (fun μ' r hstd' hr0 hrB hpost => ?_) (by simp [Expr.cost, addE, V, C])
        · intro a ha; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
          rcases ha with h' | h' | h' | h' | h' <;> rw [h'] <;> constructor <;> push_cast <;> omega
        · refine ⟨Ok.of_std (locs_update hσ'.1.1 9 hr0 hrB) hstd', ?_, ?_, ?_⟩
          · rw [hpost, hm', ← htarget bk hbk]
            exact hrep.push ht htc (by norm_num) hyN hv (by omega) hbkm hσ.1.2
          · simp only; rw [hpost, hm', pushMem]; simp [ht]
          · intro a ha ha20; simp only; rw [hpost, hm', pushMem_hdr ha ha20]
      have hcurv : (hdE 21).val σ = s.cur := by simp [hdE, hrep.cur, hcur]
      refine X_ite hσ rfl (by decide) (by norm_num) (fun hc4 => ?_) (fun hc4 => ?_)
      · refine X_set (s.cur : ℤ) hσ rfl (by decide) hcurv (by positivity)
          (by have := hrep.curb; rw [hcur] at this; omega) (by norm_num) (fun hσ' => ?_)
        refine Ends.mono' (hpush s.cur _ hσ' rfl (by simp [h1]) (by simp [h3]) (by simp [h7]) (by simp) ?_) (by omega) (fun _ h => h)
        have : qD.val σ < (hdE 21).val σ := hc4
        rw [hqD, hcurv] at this; omega
      · refine X_set (2 * (dv : ℤ) + 2) hσ rfl (by decide) hqD (by positivity) (by omega) (by norm_num)
          (fun hσ' => ?_)
        refine Ends.mono' (hpush (2 * dv + 2) _ hσ' rfl (by simp [h1]) (by simp [h3]) (by simp [h7])
          (by simp) ?_) (by omega) (fun _ h => h)
        have : ¬ qD.val σ < (hdE 21).val σ := hc4
        rw [hqD, hcurv] at this; omega
    · have hq : ¬ 2 * ((s.D θ (ev x v)).toNat + 1) ≤ mpv x := by
        have : ¬ qD.val σ < MP1E.val σ := hc3
        rw [hqD, hMP] at this; rw [hdvt]; omega
      obtain ⟨hne, hnc⟩ := newEnt_disc_big hAt hq
      exact X_skip (hskip (hstep_none hne hnc) σ hσ rfl)
  · 
    have hAt : s.A (ev x y) ≠ ⊤ := by
      intro h'
      apply hc2
      show (rdE 19 (V 7)).val σ = (C 0).val σ
      rw [vrd hσ.2 19 (i := y) (by simp [h7]), hAy, hA, h', enatCode_eq_zero.mpr rfl]; simp
    have hnoedge : ¬ ACD.edgeCond (G0 x) (M0 x) (mpv x) s (ev x v) θ (ev x y) →
        ∀ σ' : State, Ok c σ' → σ'.mem = σ.mem → Ok c σ' ∧ HPost c μ0 s s1 v y θ σ.mem σ'.mem :=
      fun hnc => hskip (hstep_none (newEnt_noedge hAt hnc) hnc)
    have hDy := hrep.dd θ y hyN
    rw [hD] at hDy
    set dx := ar c.m σ.mem (16 + pc θ) y with hdx
    refine X_set dx hσ rfl (by decide) (vrdD hσ.2 (by simp [h2]) (by simp [h7]))
      (by rw [hDy.1]; exact enatCode_nonneg _) (by have := hDy.2; omega) (by norm_num) (fun hσ1 => ?_)
    refine X_ite hσ1 rfl (by decide) (by norm_num) (fun hc5 => ?_) (fun hc5 => ?_)
    · refine X_skip (hnoedge (fun hec => hec.2.2.2.1 ?_) _ hσ1 rfl)
      have : dx = 0 := by simpa using hc5
      rw [hDy.1] at this; exact enatCode_eq_zero.mp this
    have hDne : s.D θ (ev x y) ≠ ⊤ := by
      intro h'; apply hc5; show (V 9).val _ = (C 0).val _
      simp only [val_V, Function.update_self, val_C]; rw [hDy.1, h', enatCode_eq_zero.mpr rfl]; simp
    have hdxv : dx = ((s.D θ (ev x y)).toNat : ℤ) + 1 := by rw [hDy.1, enatCode_of_ne hDne]
    have hpv := hrep.par v hv
    have hpy := hrep.par y hyN
    rw [hpar] at hpv hpy
    refine X_ite hσ1 rfl (by decide) (by norm_num) (fun hc6 => ?_) (fun hc6 => ?_)
    · refine X_skip (hnoedge (fun hec => hec.2.2.2.2.1 ?_) _ hσ1 rfl)
      have : (rdE 18 (V 1)).val _ = (V 7).val _ := hc6
      rw [vrd hσ1.2 18 (i := v) (by simp [h1])] at this
      simp only [val_V, Function.update_apply, show (7:ℕ) ≠ 9 by norm_num, if_false, h7] at this
      rw [hpv] at this; exact (extIdx_eq_iff hyN _).mp this
    refine X_ite hσ1 rfl (by decide) (by norm_num) (fun hc7 => ?_) (fun hc7 => ?_)
    · refine X_skip (hnoedge (fun hec => hec.2.2.2.2.2.1 ?_) _ hσ1 rfl)
      have : (rdE 18 (V 7)).val _ = (V 1).val _ := hc7
      rw [vrd hσ1.2 18 (i := y) (by simp [h7])] at this
      simp only [val_V, Function.update_apply, show (1:ℕ) ≠ 9 by norm_num, if_false, h1] at this
      rw [hpy] at this; exact (extIdx_eq_iff hv _).mp this
    have hpv' : s.par (ev x v) ≠ ev x y := by
      intro h'; apply hc6; show (rdE 18 (V 1)).val _ = (V 7).val _
      rw [vrd hσ1.2 18 (i := v) (by simp [h1])]
      simp only [val_V, Function.update_apply, show (7:ℕ) ≠ 9 by norm_num, if_false, h7]
      rw [hpv]; exact (extIdx_eq_iff hyN _).mpr h'
    have hpy' : s.par (ev x y) ≠ ev x v := by
      intro h'; apply hc7; show (rdE 18 (V 7)).val _ = (V 1).val _
      rw [vrd hσ1.2 18 (i := y) (by simp [h7])]
      simp only [val_V, Function.update_apply, show (1:ℕ) ≠ 9 by norm_num, if_false, h1]
      rw [hpy]; exact (extIdx_eq_iff hv _).mpr h'
    have hinsiff : s(ev x v, ev x y) ∈ s.ins ↔ ar c.m σ.mem 29 e = 1 := by
      rw [← hins, hrep.ins]; unfold insOf
      constructor
      · rintro ⟨e', he', hp', h1', hz⟩
        have := slot_uniq hER hx hst1 hv he he' hp' hz.symm
        subst this; exact h1'
      · intro h'; exact ⟨e, he1, hpe, h', (sym_ev hER hx hst1 hv he).symm⟩
    refine X_ite hσ1 rfl (by decide) (by norm_num) (fun hc8 => ?_) (fun hc8 => ?_)
    swap
    · refine X_skip (hnoedge (fun hec => hec.2.2.2.2.2.2.1 ?_) _ hσ1 rfl)
      rw [hinsiff]
      have h01 := hrep.ins01 e he1
      have : ¬ ar c.m σ.mem 29 e = 0 := by
        intro h'; apply hc8; show (rdE 29 (V 4)).val _ = (C 0).val _
        rw [vrd hσ1.2 29 (i := e) (by simp [h4])]; simpa using h'
      omega
    have hnins : s(ev x v, ev x y) ∉ s.ins := by
      rw [hinsiff]
      have : ar c.m σ.mem 29 e = 0 := by
        have : (rdE 29 (V 4)).val _ = (C 0).val _ := hc8
        rw [vrd hσ1.2 29 (i := e) (by simp [h4])] at this; simpa using this
      omega
    have hMP : MP1E.val ⟨Function.update σ.loc 9 dx, σ.mem⟩ = (mpv x : ℤ) + 1 := val_MP1E hrep.h6
    have hqE : qE.val ⟨Function.update σ.loc 9 dx, σ.mem⟩ = (dv : ℤ) + dx := by
      simp [qE, h3]
    have hvol : ACD.vol s θ (ev x v) (ev x y) = dv + (s.D θ (ev x y)).toNat + 1 := by
      unfold ACD.vol; rw [hdvt]
    refine X_ite hσ1 rfl (by decide) (by norm_num) (fun hc9 => ?_) (fun hc9 => ?_)
    · have hvm : ACD.vol s θ (ev x v) (ev x y) ≤ mpv x := by
        have : qE.val _ < MP1E.val _ := hc9
        rw [hqE, hMP, hdxv] at this; rw [hvol]; omega
      have hec : ACD.edgeCond (G0 x) (M0 x) (mpv x) s (ev x v) θ (ev x y) :=
        ⟨hadj, hr, hAt, hDne, hpv', hpy', hnins, hvm⟩
      have hne := newEnt_edge hAt hec
      have htarget : ∀ bk : ℕ, bk = max (ACD.vol s θ (ev x v) (ev x y)) s.cur →
          { { s1 with Q := (bk, entOf x 1 v y 0) ::ₘ s1.Q } with
            ins := s1.ins ∪ {s(ev x (xu x e), ev x (xv x e))} } = hstep s s1 (ev x v) θ (ev x y) := by
        intro bk hbk
        rw [hstep_edge _ hne hec, sym_ev hER hx hst1 hv he, ← hbk]; simp [entOf] <;> rfl
      have hpush : ∀ (bk : ℕ) (σ' : State), Ok c σ' → σ'.mem = σ.mem → σ'.loc 1 = v →
          σ'.loc 4 = e → σ'.loc 7 = y → σ'.loc 8 = bk → bk = max (ACD.vol s θ (ev x v) (ev x y)) s.cur →
          Ends c.lim P d pushEdge σ' 600
            (fun σ'' => Ok c σ'' ∧ HPost c μ0 s s1 v y θ σ.mem σ''.mem) := by
        intro bk σ' hσ' hm' h1' h4' h7' h8' hbk
        have hbkm : bk ≤ mpv x := by
          rw [hbk]; exact max_le hvm hcurm
        have hbkB : (bk : ℤ) ≤ c.B := by have := (Nat.cast_le (α := ℤ)).mpr hbkm; omega
        unfold pushEdge
        refine X_seq 450 (by norm_num) ?_
        refine SpecP.call (push_ok c P hm (kind := 1) (t := t) (a := v) (b := y) (k := 0) (bk := bk)
          (by norm_num) hv hyN (by omega) hbkm htc) hp23 (by omega) (by omega)
          (safeL hσ' _ rfl) (by simp [h1', h7', h8']) ?_ hσ'.std (by rw [hm']; exact ht)
          (fun μ' r hstd' hr0 hrB hpost => ?_) (by simp [Expr.cost, addE, V, C])
        · intro a ha; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
          rcases ha with h' | h' | h' | h' | h' <;> rw [h'] <;> constructor <;> push_cast <;> omega
        · have hσ'' : Ok c ⟨Function.update σ'.loc 9 r, μ'⟩ := Ok.of_std (locs_update hσ'.1.1 9 hr0 hrB) hstd'
          refine X_wr1 e 1 (by norm_num) hσ'' rfl rfl (by norm_num [Expr.cost, A, addE, mulE, hdE, C, V])
            (by simp [h4']) (by have := bnd_mE (c := c) hm; omega) (by simp) (by norm_num)
            (by have := c.B_ge; omega) (fun hσ3 => ⟨hσ3, ?_, ?_, ?_⟩)
          · simp only; rw [hpost, hm', ← htarget bk hbk]
            exact (hrep.push ht htc (by norm_num) hv hyN (by omega) hbkm hσ.1.2).setIns he1 hpe
          · simp only; rw [hdr_cell (by norm_num), hpost, hm', pushMem]; simp [ht]
          · intro a ha ha20; simp only; rw [hdr_cell ha, hpost, hm', pushMem_hdr ha ha20]
      have hcurv : (hdE 21).val ⟨Function.update σ.loc 9 dx, σ.mem⟩ = s.cur := by
        simp [hdE, hrep.cur, hcur]
      have hσ1' : Ok c ⟨Function.update σ.loc 9 dx, σ.mem⟩ := hσ1
      refine X_ite hσ1 rfl (by decide) (by norm_num) (fun hc10 => ?_) (fun hc10 => ?_)
      · refine X_set (s.cur : ℤ) hσ1 rfl (by decide) hcurv (by positivity)
          (by have := hrep.curb; rw [hcur] at this; omega) (by norm_num) (fun hσ' => ?_)
        refine Ends.mono' (hpush s.cur _ hσ' rfl (by simp [h1]) (by simp [h4]) (by simp [h7]) (by simp) ?_)
          (by omega) (fun _ h => h)
        have : qE.val _ < (hdE 21).val _ := hc10
        rw [hqE, hcurv, hdxv] at this; rw [hvol]; omega
      · refine X_set ((dv : ℤ) + dx) hσ1 rfl (by decide) hqE (by rw [hdxv]; positivity)
          (by rw [hdxv]; have := hvol; omega) (by norm_num) (fun hσ' => ?_)
        refine Ends.mono' (hpush (ACD.vol s θ (ev x v) (ev x y)) _ hσ' rfl (by simp [h1]) (by simp [h4])
          (by simp [h7]) (by simp [hvol, hdxv]; ring) ?_) (by omega) (fun _ h => h)
        have : ¬ qE.val _ < (hdE 21).val _ := hc10
        rw [hqE, hcurv, hdxv] at this; rw [hvol]; omega
    · refine X_skip (hnoedge (fun hec => ?_) _ hσ1 rfl)
      have hvm := hec.2.2.2.2.2.2.2
      apply hc9; show qE.val _ < MP1E.val _
      rw [hqE, hMP, hdxv]; rw [hvol] at hvm; omega
end
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
section
variable {n : ℕ} {x : AugInstance n} (c : Ctx) (P : Program)
noncomputable def npart (s : St x) (l : List ℕ) (v : ℕ) (θ : Parity) (j : ℕ) : St x :=
  { s with Q := s.Q + ((l.take j).map (fun e => ACD.newEnt (G0 x) (M0 x) (mpv x) s (ev x v) θ
                (ev x (oth x e v)))).sum,
           ins := s.ins ∪ {z | ∃ e ∈ l.take j, ACD.edgeCond (G0 x) (M0 x) (mpv x) s (ev x v) θ
                (ev x (oth x e v)) ∧ z = s(ev x v, ev x (oth x e v))} }
theorem npart_zero (s : St x) (l : List ℕ) (v : ℕ) (θ : Parity) : npart s l v θ 0 = s := by
  unfold npart; simp
theorem npart_succ (s : St x) (l : List ℕ) (v : ℕ) (θ : Parity) {j : ℕ} (hj : j < l.length) :
    hstep s (npart s l v θ j) (ev x v) θ (ev x (oth x l[j] v)) = npart s l v θ (j + 1) := by
  unfold hstep npart
  simp only [List.take_succ, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
  congr 1
  ext z
  simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append, List.mem_singleton]
  constructor
  · rintro ((h | ⟨e, he, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨e, Or.inl he, h⟩
    · exact Or.inr ⟨l[j], Or.inr rfl, h⟩
  · rintro (h | ⟨e, he | rfl, h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨e, he, h⟩)
    · exact Or.inr h
theorem not_mem_take_nodup {l : List ℕ} (hl : l.Nodup) {j : ℕ} (hj : j < l.length) :
    l[j] ∉ l.take j := by
  intro h
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_take] at hie
  have hi' : i < j := by simp at hi; omega
  have := (List.Nodup.getElem_inj_iff hl).mp hie
  omega
variable (hm : c.m = x.edges.length) (hER : M_extRep) (hx : x.Valid)
  (hp23 : P[23]? = some pushB) (hp28 : P[28]? = some handleB) (μ0 : ℕ → ℤ)
include hm hER hx hp23 in
theorem handle_ok (s s1 : St x) {v e dv : ℕ} {θ : Parity}
    (hv : v < NN x) (he : e ∈ lv c.m μ0 v) (hdv : s.D θ (ev x v) = (dv : ℕ∞)) (hdvb : dv ≤ mpv x)
    (hA : s1.A = s.A) (hD : s1.D = s.D) (hpar : s1.par = s.par) (hcur : s1.cur = s.cur)
    (hins : s(ev x v, ev x (oth x e v)) ∈ s1.ins ↔ s(ev x v, ev x (oth x e v)) ∈ s.ins)
    (hcurm : s.cur ≤ mpv x) :
    SpecP c P 1 handleB [(v : ℤ), pc θ, dv, e]
      (fun μ => Rep x c μ0 μ s1 ∧ ∃ t : ℕ, μ 20 = t ∧ t < capC x) (fun _ => 1700)
      (fun μ μ' _ => HPost c μ0 s s1 v (oth x e v) θ μ μ') := by
  intro hargs d μ hd hstd ⟨hrep, hcnt⟩
  beta_reduce
  have hσ : Ok c ⟨frame (0 :: [(v : ℤ), pc θ, dv, e]), μ⟩ := Ok.frame0 hargs hstd
  have hst1 := hrep.st1
  obtain ⟨he1, -⟩ := (mem_lv hER hx hst1 hv).mp he
  have hxa := St1.xa hst1 he1
  have hB := bnd_mE (c := c) hm
  have hN := bnd_NN (c := c) hm
  obtain ⟨hu, hvv, -⟩ := ext_slot hER hx he1 ((mem_lv hER hx hst1 hv).mp he).2.1
  unfold handleB
  refine X_set (xu x e : ℤ) hσ rfl (by decide)
    (by rw [vrd hσ.2 6 (i := e) (by simp), hrep.inA (by norm_num)]; exact hxa.1)
    (by positivity) (by omega) (by norm_num) (fun hσ1 => ?_)
  refine X_set (xv x e : ℤ) hσ1 rfl (by decide)
    (by rw [vrd hσ1.2 7 (i := e) (by simp), hrep.inA (by norm_num)]; exact hxa.2.1)
    (by positivity) (by omega) (by norm_num) (fun hσ2 => ?_)
  refine X_ite hσ2 rfl (by decide) (by norm_num) (fun hc => ?_) (fun hc => ?_)
  · have huv : xu x e = v := by
      have : (V 5).val _ = (V 1).val _ := hc
      simp at this; exact_mod_cast this
    refine X_set (xv x e : ℤ) hσ2 rfl (by decide) (by simp) (by positivity) (by omega) (by norm_num)
      (fun hσ3 => ?_)
    refine Ends.mono' (handleR_ok c P hm hER hx hp23 μ0 s s1 hv he hdv hdvb hA hD hpar hcur hins hcurm
      (by omega) _ hσ3 hrep hcnt (by simp) (by simp) (by simp) (by simp) (by simp [oth, huv]))
      (by omega) (fun σ' h => ⟨h.1.std, (h.1.loc 0).1, (h.1.loc 0).2, h.2⟩)
  · have huv : xu x e ≠ v := by
      intro h'; apply hc; show (V 5).val _ = (V 1).val _; simp [h']
    refine X_set (xu x e : ℤ) hσ2 rfl (by decide) (by simp) (by positivity) (by omega) (by norm_num)
      (fun hσ3 => ?_)
    refine Ends.mono' (handleR_ok c P hm hER hx hp23 μ0 s s1 hv he hdv hdvb hA hD hpar hcur hins hcurm
      (by omega) _ hσ3 hrep hcnt (by simp) (by simp) (by simp) (by simp) (by simp [oth, huv]))
      (by omega) (fun σ' h => ⟨h.1.std, (h.1.loc 0).1, (h.1.loc 0).2, h.2⟩)
def dg (m : ℕ) (μ0 : ℕ → ℤ) (v : ℕ) : ℕ := (ar m μ0 10 v).toNat
include hm hER hx hp23 hp28 in
theorem notify_ok (s : St x) {v dv : ℕ} {θ : Parity}
    (hv : v < NN x) (hdv : s.D θ (ev x v) = (dv : ℕ∞)) (hdvb : dv ≤ mpv x)
    (hcurm : s.cur ≤ mpv x) :
    SpecP c P 2 notifyB [(v : ℤ), pc θ, dv]
      (fun μ => Rep x c μ0 μ s ∧ ∃ t : ℕ, μ 20 = t ∧ t + dg c.m μ0 v ≤ capC x)
      (fun _ => 2000 * dg c.m μ0 v + 200)
      (fun μ μ' _ => Rep x c μ0 μ' (ACD.notify (G0 x) (M0 x) (mpv x) s (ev x v) θ) ∧
        μ' 20 ≤ μ 20 + dg c.m μ0 v ∧ ∀ a < 200, a ≠ 20 → μ' a = μ a) := by
  intro hargs d μ hd hstd ⟨hrep, t, ht, htc⟩
  beta_reduce
  have hσ : Ok c ⟨frame (0 :: [(v : ℤ), pc θ, dv]), μ⟩ := Ok.frame0 hargs hstd
  have hst1 := hrep.st1
  have hcsr := St1.csr hst1 hv
  have hB := bnd_mE (c := c) hm
  have hN := bnd_NN (c := c) hm
  set l := lv c.m μ0 v with hl
  set st := ar c.m μ0 11 v with hst
  set dgv := dg c.m μ0 v with hdgv
  have hlen : l.length = dgv := lv_length
  have hst0 : 0 ≤ st := hcsr.1
  have hdg0 : 0 ≤ ar c.m μ0 10 v := hcsr.2.1
  have hsd : st + ar c.m μ0 10 v ≤ 2 * mE x := hcsr.2.2.1
  have hdgz : (dgv : ℤ) = ar c.m μ0 10 v := by simp [hdgv, dg, hdg0]
  unfold notifyB
  refine X_set st hσ rfl (by decide)
    (by rw [vrd hσ.2 11 (i := v) (by simp), hrep.inA (by norm_num)]) hst0 (by omega) (by omega)
    (fun hσ1 => ?_)
  refine X_set (dgv : ℤ) hσ1 rfl (by decide)
    (by rw [vrd hσ1.2 10 (i := v) (by simp), hrep.inA (by norm_num), hdgz]) (by positivity) (by omega)
    (by omega) (fun hσ2 => ?_)
  refine Ends.forL' 0 dgv (Nat.zero_le _)
    (fun j σ => Ok c σ ∧ σ.loc 1 = v ∧ σ.loc 2 = pc θ ∧ σ.loc 3 = dv ∧ σ.loc 4 = st ∧
      σ.loc 5 = dgv ∧ σ.loc 6 = j ∧ Rep x c μ0 σ.mem (npart s l v θ j) ∧
      σ.mem 20 ≤ μ 20 + j ∧ ∀ a < 200, a ≠ 20 → σ.mem a = μ a)
    (fun _ => 1800) (safeE hσ2.1 rfl) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨hσ2.setl 6 le_rfl c.B_nonneg, by simp, by simp, by simp, by simp, by simp, by simp,
      by rw [npart_zero]; exact hrep, by simp, fun _ _ _ => rfl⟩
  · rintro j σ _ _ ⟨hσ', -, -, -, -, h5, h6, -⟩
    exact ⟨h6, safeE hσ'.1 rfl, by simp [h5]⟩
  · intro j σ _ hj _; push_cast; have := c.B4; have := c.B_ge; omega
  · rintro j σ _ hj ⟨hσ', h1, h2, h3, h4, h5, h6, hrep', hcnt', hhdr⟩
    have hjl : j < l.length := by omega
    have hel : l[j] ∈ l := List.getElem_mem hjl
    have hej : l[j] = (ar c.m μ0 12 (st.toNat + j)).toNat := by rw [lv_get]
    have he1 := ((mem_lv hER hx hst1 hv).mp hel).1
    have hstj : (st.toNat + j : ℕ) ≤ 2 * mE x := by omega
    have hadj0 : 0 ≤ ar c.m μ0 12 (st.toNat + j) := by
      rw [← hrep.inA (by norm_num)]; exact (hstd.1 _).1
    refine X_seq 50 (by norm_num) (X_set1 (l[j] : ℤ) hσ' rfl (by decide)
      (by rw [vrd hσ'.2 12 (i := st.toNat + j) (by simp [h4, h6]; omega), hrep'.inA (by norm_num), hej,
        Int.toNat_of_nonneg hadj0]) (by positivity) (by omega) (fun hσ'' => ?_))
    have hins : s(ev x v, ev x (oth x l[j] v)) ∈ (npart s l v θ j).ins ↔
        s(ev x v, ev x (oth x l[j] v)) ∈ s.ins := by
      unfold npart
      simp only [Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro (h | ⟨e, he, -, hz⟩)
        · exact h
        · exfalso
          have hy : ev x (oth x l[j] v) = ev x (oth x e v) := Sym2.congr_right.mp hz
          have := oth_inj hER hx hst1 hv hel (List.mem_of_mem_take he) hy
          rw [this] at hel
          exact not_mem_take_nodup hcsr.2.2.2.1 hjl (this ▸ he)
      · exact Or.inl
    have hcall := handle_ok c P hm hER hx hp23 μ0 s (npart s l v θ j) hv hel hdv hdvb rfl rfl rfl rfl hins hcurm
    refine SpecP.call hcall hp28 (by omega) (by omega) (safeL hσ'' _ rfl)
      (by simp [h1, h2, h3]) ?_ hσ''.std ⟨hrep', ?_⟩ (fun μ' r hstd' hr0 hrB hpost => ?_)
      (by simp [Expr.cost, V])
    · intro a ha; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      have := pc_le θ
      have hMb := bnd_mp (c := c) hm
      rcases ha with h' | h' | h' | h' <;> rw [h'] <;> constructor <;> push_cast <;> omega
    · show ∃ t' : ℕ, σ.mem 20 = t' ∧ t' < capC x
      have := (hσ'.mem 20).1
      refine ⟨(σ.mem 20).toNat, by omega, ?_⟩
      omega
    · obtain ⟨hrep2, hc2, hh2⟩ := hpost
      simp only at hc2 hh2
      refine ⟨by simp [h6], ?_⟩
      refine ⟨Ok.setl (Ok.of_std (locs_update hσ''.1.1 8 hr0 hrB) hstd') 6 (by positivity)
        (by push_cast; have := c.B_ge; omega), by simp [h1], by simp [h2], by simp [h3], by simp [h4],
        by simp [h5], by simp, ?_, ?_, ?_⟩
      · rw [← npart_succ s l v θ hjl]; exact hrep2
      · simp only; push_cast; omega
      · intro a ha ha20; simp only; rw [hh2 a ha ha20]; exact hhdr a ha ha20
  · rintro σ ⟨hσ', -, -, -, -, -, -, hrep', hcnt', hhdr⟩
    refine ⟨hσ'.std, (hσ'.loc 0).1, (hσ'.loc 0).2, ?_, hcnt', hhdr⟩
    have hfull : npart s l v θ dgv = ACD.notify (G0 x) (M0 x) (mpv x) s (ev x v) θ := by
      unfold npart ACD.notify
      rw [← hlen, List.take_length]
      congr 1
      · rw [sum_nbrs hER hx hst1 hv]
        intro y hy
        unfold ACD.newEnt
        rw [if_neg (fun h => hy h.1), if_neg (fun h => hy h.1)]
      · congr 1
        ext z
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨e, he, hec, rfl⟩; exact ⟨_, hec, rfl⟩
        · rintro ⟨y, hec, rfl⟩
          obtain ⟨e, he, rfl⟩ := nbr_ex hER hx hst1 hv hec.1
          exact ⟨e, he, hec, rfl⟩
    rw [← hfull]; exact hrep'
  · simp only [C, V, Expr.cost, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    omega
end
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
section pot
variable {n : ℕ} (x : AugInstance n)
noncomputable def cv (s : St x) (i : ℕ) : ℕ :=
  open Classical in
  if s.A (ev x i) = ⊤ then 2 else if s.D (ACD.ubeta s (ev x i)) (ev x i) = ⊤ then 1 else 0
theorem cv_le (s : St x) (i : ℕ) : cv x s i ≤ 2 := by unfold cv; split_ifs <;> omega
noncomputable def CV (s : St x) (w : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range (NN x), cv x s i * w i
theorem CV_drop {s s' : St x} (w : ℕ → ℕ) {v : ℕ} (hv : v < NN x)
    (ho : ∀ i < NN x, i ≠ v → cv x s' i = cv x s i) (hd : cv x s' v + 1 ≤ cv x s v) :
    CV x s' w + w v ≤ CV x s w := by
  unfold CV
  have hm : v ∈ Finset.range (NN x) := Finset.mem_range.mpr hv
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [ho i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)])]
  have : cv x s' v * w v + w v ≤ cv x s v * w v := by
    have := Nat.mul_le_mul_right (w v) hd; rw [add_mul, one_mul] at this; exact this
  omega
theorem CV_congr {s s' : St x} (w : ℕ → ℕ) (h : ∀ i < NN x, cv x s' i = cv x s i) :
    CV x s' w = CV x s w := by
  unfold CV; exact Finset.sum_congr rfl (fun i hi => by rw [h i (Finset.mem_range.mp hi)])
abbrev UU : ℕ := Nat.log 2 (NN x) + 1
noncomputable def inner (dgf : ℕ → ℕ) (s : St x) : ℕ :=
  2000 * (mpv x + 1 - s.cur) + 4000 * Multiset.card s.Q +
    CV x s (fun i => 6000 + 10000 * dgf i) + 2000 * (if s.walk = none then 0 else 1)
def CI (dg : ℕ → ℕ) (μ : ℕ → ℤ) (s : St x) : Prop :=
  ∃ t : ℕ, μ 20 = t ∧ t + CV x s dg ≤ 1 + 2 * ∑ i ∈ Finset.range (NN x), dg i
theorem CV_single (s : St x) (w : ℕ → ℕ) {v : ℕ} (hv : v < NN x) : cv x s v * w v ≤ CV x s w :=
  Finset.single_le_sum (f := fun i => cv x s i * w i) (fun i _ => Nat.zero_le _)
    (Finset.mem_range.mpr hv)
def Inv (c : Ctx) (μ0 : ℕ → ℤ) (σ : State) (s : St x) : Prop :=
  Ok c σ ∧ Rep x c μ0 σ.mem s ∧ WRep x σ.mem s ∧ CI x (dg c.m μ0) σ.mem s
end pot
section deg
variable {n : ℕ} {x : AugInstance n}
theorem sum_dg_le (hER : M_extRep) (hx : x.Valid) {c : Ctx} {μ0 : ℕ → ℤ} (h1 : St1 c x μ0) :
    ∑ i ∈ Finset.range (NN x), dg c.m μ0 i ≤ 2 * mE x := by
  classical
  have hdg : ∀ i ∈ Finset.range (NN x), dg c.m μ0 i =
      ((Finset.range (mE x)).filter (fun e => xp x e ∧ (xu x e = i ∨ xv x e = i))).card := by
    intro i hi
    have hv := Finset.mem_range.mp hi
    rw [dg, ← lv_length, ← List.toFinset_card_of_nodup (St1.csr h1 hv).2.2.2.1]
    congr 1; ext e
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
    rw [mem_lv hER hx h1 hv]
  rw [Finset.sum_congr rfl hdg]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ e ∈ Finset.range (mE x),
      (∑ i ∈ Finset.range (NN x), if xp x e ∧ (xu x e = i ∨ xv x e = i) then 1 else 0) ≤ 2 := by
    intro e _
    rw [← Finset.card_filter]
    calc ((Finset.range (NN x)).filter (fun i => xp x e ∧ (xu x e = i ∨ xv x e = i))).card
        ≤ ({xu x e, xv x e} : Finset ℕ).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter] at hi
          rcases hi.2.2 with h | h <;> simp [h]
      _ ≤ 2 := Finset.card_le_two
  calc _ ≤ ∑ e ∈ Finset.range (mE x), 2 := Finset.sum_le_sum this
    _ = 2 * mE x := by simp [mul_comm]
end deg
section cvops
variable {n : ℕ} {x : AugInstance n}
theorem cv_discover {s : St x} {v p : ℕ} {k : ℕ} (hv : v < NN x) (hA : s.A (ev x v) = ⊤) :
    (∀ i < NN x, i ≠ v → cv x (ACD.discover s (ev x v) (ev x p) k) i = cv x s i) ∧
    cv x (ACD.discover s (ev x v) (ev x p) k) v + 1 ≤ cv x s v := by
  constructor
  · intro i hi hiv
    have hne : ev x i ≠ ev x v := fun h => hiv (eV_inj hi hv h)
    unfold cv ACD.discover ACD.ubeta
    simp only [Function.update_of_ne hne, hne, and_false, if_false]
  · unfold cv ACD.discover
    simp only [Function.update_self, hA, if_true, ENat.coe_ne_top, if_false]
    split_ifs <;> omega
theorem cv_contract {s : St x} {xi : ℕ} {y : ExtV (Fin (n0 x))} {w : ℕ} (hxi : xi < NN x)
    (hA : s.A (ev x xi) ≠ ⊤) (hD : s.D (ACD.ubeta s (ev x xi)) (ev x xi) = ⊤) :
    (∀ i < NN x, i ≠ xi → cv x (ACD.contract s (ev x xi) y w) i = cv x s i) ∧
    cv x (ACD.contract s (ev x xi) y w) xi + 1 ≤ cv x s xi := by
  constructor
  · intro i hi hiv
    have hne : ev x i ≠ ev x xi := fun h => hiv (eV_inj hi hxi h)
    unfold cv ACD.contract ACD.ubeta
    simp only [hne, and_false, if_false]
  · have hub : ACD.ubeta (ACD.contract s (ev x xi) y w) (ev x xi) = ACD.ubeta s (ev x xi) := rfl
    unfold cv
    rw [hub]
    simp only [ACD.contract, hA, if_false, hD, if_true, and_self, ENat.coe_ne_top]
    omega
theorem card_notify (hER : M_extRep) (hx : x.Valid) {c : Ctx} {μ0 : ℕ → ℤ} (h1 : St1 c x μ0)
    {v : ℕ} (hv : v < NN x) (s : St x) (θ : Parity) :
    Multiset.card (ACD.notify (G0 x) (M0 x) (mpv x) s (ev x v) θ).Q ≤
      Multiset.card s.Q + dg c.m μ0 v := by
  unfold ACD.notify
  simp only [Multiset.card_add]
  rw [sum_nbrs hER hx h1 hv]
  · have : ∀ l : List ℕ, Multiset.card (l.map (fun e => ACD.newEnt (G0 x) (M0 x) (mpv x) s (ev x v) θ
        (ev x (oth x e v)))).sum ≤ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, Multiset.card_add, List.length_cons]
        have : Multiset.card (ACD.newEnt (G0 x) (M0 x) (mpv x) s (ev x v) θ (ev x (oth x a v))) ≤ 1 := by
          unfold ACD.newEnt; split_ifs <;> simp
        omega
    have := this (lv c.m μ0 v)
    rw [lv_length] at this; unfold dg; omega
  · intro y hy; unfold ACD.newEnt; rw [if_neg (fun h => hy h.1), if_neg (fun h => hy h.1)]
theorem CI_of {dgf : ℕ → ℕ} {μ μ' : ℕ → ℤ} {s s' : St x} (h : CI x dgf μ s) (h0 : 0 ≤ μ' 20)
    (hle : μ' 20 + CV x s' dgf ≤ μ 20 + CV x s dgf) : CI x dgf μ' s' := by
  obtain ⟨t, ht, hle'⟩ := h
  refine ⟨(μ' 20).toNat, by omega, ?_⟩
  omega
theorem CI_cap (hER : M_extRep) (hx : x.Valid) {c : Ctx} {μ0 μ : ℕ → ℤ} (h1 : St1 c x μ0) {s : St x}
    (h : CI x (dg c.m μ0) μ s) : ∃ t : ℕ, μ 20 = t ∧ t + CV x s (dg c.m μ0) ≤ capC x := by
  obtain ⟨t, ht, hle⟩ := h
  have := sum_dg_le hER hx h1
  exact ⟨t, ht, by unfold capC; omega⟩
theorem Rep.congrSt {c : Ctx} {μ0 μ : ℕ → ℤ} {s : St x} (h : Rep x c μ0 μ s) {s' : St x}
    (hA : s'.A = s.A) (hD : s'.D = s.D) (hp : s'.par = s.par) (ht : s'.top = s.top)
    (hQ : s'.Q = s.Q) (hc : s'.cur = s.cur) (hi : s'.ins = s.ins) : Rep x c μ0 μ s' := by
  cases s; cases s'; simp only at hA hD hp ht hQ hc hi; subst hA hD hp ht hQ hc hi
  exact ⟨h.st1, h.same, h.aa, h.dd, h.par, h.uf, h.cur, h.curb, h.cnt, h.q, h.ins01, h.ins, h.pt⟩
theorem WRep.none {μ : ℕ → ℤ} {s : St x} (h : WRep x μ s) (h22 : μ 22 = 0) : s.walk = none := by
  rcases h with h | h
  · exact h.2
  · rw [h22] at h; exact absurd h.1 (by norm_num)
theorem Qof_empty {m : ℕ} {μ : ℕ → ℤ} {b : ℕ} (h : ar m μ 23 b = 0) (e : ACD.Ent (Fin (n0 x))) :
    (b, e) ∉ Qof x m μ := by
  intro hm
  unfold Qof at hm
  obtain ⟨b', -, hb'⟩ := Multiset.mem_sum.mp hm
  unfold bq at hb'
  simp only [Multiset.mem_coe, List.mem_map] at hb'
  obtain ⟨e', he', heq⟩ := hb'
  have : b' = b := (Prod.mk.inj heq).1
  subst this
  rw [h] at he'; simp [lst_zero] at he'
section drops
variable (dgf : ℕ → ℕ)
theorem inner_adv (s : St x) (hc : s.cur ≤ mpv x) :
    inner x dgf { s with cur := s.cur + 1 } + 2000 ≤ inner x dgf s := by
  have e1 : CV x { s with cur := s.cur + 1 } (fun i => 6000 + 10000 * dgf i) =
    CV x s (fun i => 6000 + 10000 * dgf i) := rfl
  unfold inner; rw [e1]; simp only; omega
theorem inner_old (s : St x) {e : ℕ × ACD.Ent (Fin (n0 x))} (hm : e ∈ s.Q) :
    inner x dgf { s with Q := s.Q.erase e } + 4000 ≤ inner x dgf s := by
  have e1 : CV x { s with Q := s.Q.erase e } (fun i => 6000 + 10000 * dgf i) =
    CV x s (fun i => 6000 + 10000 * dgf i) := rfl
  have := Multiset.card_erase_add_one hm
  unfold inner; rw [e1]; simp only; omega
theorem inner_edge (s : St x) {e : ℕ × ACD.Ent (Fin (n0 x))} (hm : e ∈ s.Q) (hw : s.walk = none)
    (w : ExtV (Fin (n0 x)) × ExtV (Fin (n0 x)) × ℕ) :
    inner x dgf { s with Q := s.Q.erase e, walk := some w } + 2000 ≤ inner x dgf s := by
  have e1 : CV x { s with Q := s.Q.erase e, walk := some w } (fun i => 6000 + 10000 * dgf i) =
    CV x s (fun i => 6000 + 10000 * dgf i) := rfl
  have := Multiset.card_erase_add_one hm
  unfold inner; rw [e1]; simp only [hw, reduceCtorEq, if_true, if_false]; omega
theorem inner_end (s : St x) (hw : s.walk ≠ none) :
    inner x dgf { s with walk := none } + 2000 ≤ inner x dgf s := by
  have e1 : CV x { s with walk := none } (fun i => 6000 + 10000 * dgf i) =
    CV x s (fun i => 6000 + 10000 * dgf i) := rfl
  unfold inner; rw [e1]; simp only [hw, if_true, if_false]; omega
end drops
theorem inner_new (hER : M_extRep) (hx : x.Valid) {c : Ctx} {μ0 : ℕ → ℤ} (h1 : St1 c x μ0)
    (s : St x) {e : ℕ × ACD.Ent (Fin (n0 x))} (hm : e ∈ s.Q) {v p k : ℕ} (hv : v < NN x)
    (hA : s.A (ev x v) = ⊤) (θ : Parity) :
    inner x (dg c.m μ0) (ACD.notify (G0 x) (M0 x) (mpv x)
        (ACD.discover { s with Q := s.Q.erase e } (ev x v) (ev x p) k) (ev x v) θ) +
      (10000 + 6000 * dg c.m μ0 v) ≤ inner x (dg c.m μ0) s ∧
    CV x (ACD.notify (G0 x) (M0 x) (mpv x)
        (ACD.discover { s with Q := s.Q.erase e } (ev x v) (ev x p) k) (ev x v) θ) (dg c.m μ0) +
      dg c.m μ0 v ≤ CV x s (dg c.m μ0) := by
  have hQ := card_notify hER hx h1 hv (ACD.discover { s with Q := s.Q.erase e } (ev x v) (ev x p) k) θ
  have hE := Multiset.card_erase_add_one hm
  obtain ⟨ho, hd⟩ := cv_discover (x := x) (s := { s with Q := s.Q.erase e }) (p := p) (k := k) hv hA
  have hC := CV_drop x (fun i => 6000 + 10000 * dg c.m μ0 i) hv ho hd
  have hC' := CV_drop x (dg c.m μ0) hv ho hd
  have e1 : ∀ w, CV x (ACD.notify (G0 x) (M0 x) (mpv x)
        (ACD.discover { s with Q := s.Q.erase e } (ev x v) (ev x p) k) (ev x v) θ) w =
      CV x (ACD.discover { s with Q := s.Q.erase e } (ev x v) (ev x p) k) w := fun _ => rfl
  have e2 : ∀ w, CV x { s with Q := s.Q.erase e } w = CV x s w := fun _ => rfl
  have eQ : (ACD.discover { s with Q := s.Q.erase e } (ev x v) (ev x p) k).Q = s.Q.erase e := rfl
  rw [eQ] at hQ
  rw [e2] at hC hC'
  refine ⟨?_, by rw [e1]; exact hC'⟩
  unfold inner; rw [e1]
  have ec : (ACD.notify (G0 x) (M0 x) (mpv x)
        (ACD.discover { s with Q := s.Q.erase e } (ev x v) (ev x p) k) (ev x v) θ).cur = s.cur := rfl
  have ew : (ACD.notify (G0 x) (M0 x) (mpv x)
        (ACD.discover { s with Q := s.Q.erase e } (ev x v) (ev x p) k) (ev x v) θ).walk = s.walk := rfl
  rw [ec, ew]
  have : (6000 + 10000 * dg c.m μ0 v) = 6000 + 10000 * dg c.m μ0 v := rfl
  nlinarith
theorem inner_walk (hER : M_extRep) (hx : x.Valid) {c : Ctx} {μ0 : ℕ → ℤ} (h1 : St1 c x μ0)
    (s : St x) {xi : ℕ} (y : ExtV (Fin (n0 x))) (w : ℕ) (hxi : xi < NN x)
    (hA : s.A (ev x xi) ≠ ⊤) (hD : s.D (ACD.ubeta s (ev x xi)) (ev x xi) = ⊤) (hw : s.walk ≠ none) :
    inner x (dg c.m μ0) (ACD.notify (G0 x) (M0 x) (mpv x) (ACD.contract s (ev x xi) y w) (ev x xi)
        (ACD.ubeta s (ev x xi))) + (6000 + 6000 * dg c.m μ0 xi) ≤ inner x (dg c.m μ0) s ∧
    CV x (ACD.notify (G0 x) (M0 x) (mpv x) (ACD.contract s (ev x xi) y w) (ev x xi)
        (ACD.ubeta s (ev x xi))) (dg c.m μ0) + dg c.m μ0 xi ≤ CV x s (dg c.m μ0) := by
  have hQ := card_notify hER hx h1 hxi (ACD.contract s (ev x xi) y w) (ACD.ubeta s (ev x xi))
  obtain ⟨ho, hd⟩ := cv_contract (x := x) (s := s) (y := y) (w := w) hxi hA hD
  have hC := CV_drop x (fun i => 6000 + 10000 * dg c.m μ0 i) hxi ho hd
  have hC' := CV_drop x (dg c.m μ0) hxi ho hd
  have e1 : ∀ w', CV x (ACD.notify (G0 x) (M0 x) (mpv x) (ACD.contract s (ev x xi) y w) (ev x xi)
        (ACD.ubeta s (ev x xi))) w' = CV x (ACD.contract s (ev x xi) y w) w' := fun _ => rfl
  have eQ : (ACD.contract s (ev x xi) y w).Q = s.Q := rfl
  rw [eQ] at hQ
  refine ⟨?_, by rw [e1]; exact hC'⟩
  unfold inner; rw [e1]
  have ec : (ACD.notify (G0 x) (M0 x) (mpv x) (ACD.contract s (ev x xi) y w) (ev x xi)
        (ACD.ubeta s (ev x xi))).cur = s.cur := rfl
  have ew : (ACD.notify (G0 x) (M0 x) (mpv x) (ACD.contract s (ev x xi) y w) (ev x xi)
        (ACD.ubeta s (ev x xi))).walk = some (s.top (s.par (ev x xi)), y, w) := rfl
  rw [ec, ew]
  simp only [hw, reduceCtorEq, if_false]
  nlinarith
end cvops
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
section
variable {n : ℕ} {x : AugInstance n} (c : Ctx) (P : Program)
def IPost (μ0 : ℕ → ℤ) (s : St x) (D : ℕ) (σ' : State) : Prop :=
  ∃ s', ACD.Step (G0 x) (M0 x) (mpv x) s s' ∧ Inv x c μ0 σ' s' ∧
    inner x (dg c.m μ0) s' + D ≤ inner x (dg c.m μ0) s
theorem decE_disc {m : ℕ} {μ : ℕ → ℤ} {t : ℕ} (h : ar m μ 24 t = 0) :
    decE x m μ t = .disc (ev x (ar m μ 25 t).toNat) (ev x (ar m μ 26 t).toNat) (ar m μ 27 t).toNat := by
  unfold decE; rw [if_pos h]
theorem decE_edge {m : ℕ} {μ : ℕ → ℤ} {t : ℕ} (h : ar m μ 24 t ≠ 0) :
    decE x m μ t = .edge (ev x (ar m μ 25 t).toNat) (ev x (ar m μ 26 t).toNat) := by
  unfold decE; rw [if_neg h]
variable (hm : c.m = x.edges.length) (μ0 : ℕ → ℤ)
include hm in
theorem pop_adv {d : ℕ} (σ : State) (s : St x) (hinv : Inv x c μ0 σ s) (h22 : σ.mem 22 = 0)
    (hc : s.cur ≤ mpv x) (h0 : ar c.m σ.mem 23 s.cur = 0) :
    Ends c.lim P d popB σ 300 (IPost c μ0 s 2000) := by
  obtain ⟨hσ, hrep, hw, hci⟩ := hinv
  have hwn := hw.none h22
  have hB := bnd_mp (c := c) hm
  unfold popB
  refine X_set 0 hσ rfl (by decide) (by rw [vrd hσ.2 23 (i := s.cur) (by simp [hrep.cur]), h0])
    le_rfl c.B_nonneg (by norm_num) (fun hσ1 => ?_)
  refine X_ite hσ1 rfl (by decide) (by norm_num) (fun _ => ?_)
    (fun hc1 => absurd (show (V 1).val _ = (C 0).val _ by simp) hc1)
  refine X_sth1 ((s.cur : ℤ) + 1) (by norm_num) (by norm_num) hσ1 rfl (by decide)
    (by simp [hrep.cur]) (by positivity) (by push_cast; omega) (fun hσ2 => ?_)
  refine ⟨_, ACD.Step.advance s hwn (fun e => ?_) hc,
    ⟨hσ2, hrep.adv hc, Or.inl ⟨?_, hwn⟩, ?_⟩, inner_adv _ s hc⟩
  · rw [hrep.q]; exact Qof_empty h0 e
  · simp [h22]
  · exact CI_of hci (by simp; exact (hσ.mem 20).1) (by simp; exact le_rfl)
include hm in
theorem pop_ne {d : ℕ} (σ : State) (s : St x) (hinv : Inv x c μ0 σ s)
    (hc : s.cur ≤ mpv x) {t : ℕ} (ht : ar c.m σ.mem 23 s.cur = (t : ℤ) + 1) {T : ℕ} (hT : 300 ≤ T)
    {Q : State → Prop}
    (k : ∀ σ' : State, Ok c σ' →
      σ'.mem = Function.update σ.mem (cell c.m 23 s.cur) (ar c.m σ.mem 28 t) →
      σ'.loc 2 = t → σ'.loc 3 = ar c.m σ.mem 25 t → σ'.loc 4 = ar c.m σ.mem 26 t →
      Ends c.lim P d (.ite (.eq (rdE 24 (V 2)) (C 0))
          (.seq (.set 5 (rdE 27 (V 2))) (.ite (.eq (rdE 19 (V 3)) (C 0)) discB .skip)) edgeB)
        σ' (T - 300) Q) :
    Ends c.lim P d popB σ T Q := by
  obtain ⟨hσ, hrep, -, -⟩ := hinv
  obtain ⟨k0, hk0, hk0c, hheads, hents⟩ := hrep.cnt
  have htk : t < k0 := by have := hheads _ hc; omega
  obtain ⟨hn, -, h25, h26, -⟩ := hents t htk
  have hB := bnd_cap (c := c) hm
  have hM := bnd_mp (c := c) hm
  have hN := bnd_NN (c := c) hm
  have h28 := (hσ.mem (cell c.m 28 t))
  have h25' := (hσ.mem (cell c.m 25 t))
  have h26' := (hσ.mem (cell c.m 26 t))
  unfold popB
  refine X_set ((t : ℤ) + 1) hσ rfl (by decide)
    (by rw [vrd hσ.2 23 (i := s.cur) (by simp [hrep.cur]), ht]) (by positivity) (by omega)
    (by omega) (fun hσ1 => ?_)
  refine X_ite hσ1 rfl (by decide) (by omega)
    (fun hc1 => by
      exfalso; have h' : (V 1).val _ = (C 0).val _ := hc1; simp at h'; omega) (fun _ => ?_)
  refine X_set (t : ℤ) hσ1 rfl (by decide) (by simp) (by positivity) (by omega) (by omega)
    (fun hσ2 => ?_)
  refine X_wr s.cur (ar c.m σ.mem 28 t) (by norm_num) hσ2 rfl rfl (by decide)
    (by simp [hrep.cur]) (by push_cast; omega)
    (by rw [vrd hσ2.2 28 (i := t) (by simp)]) h28.1 h28.2 (by omega) (fun hσ3 => ?_)
  refine X_set (ar c.m σ.mem 25 t) hσ3 rfl (by decide)
    (by rw [vrd hσ3.2 25 (i := t) (by simp)]; exact ar_upd_ne' (by norm_num) (by norm_num) (by norm_num) _ _ _)
    h25'.1 h25'.2 (by omega) (fun hσ4 => ?_)
  refine X_set (ar c.m σ.mem 26 t) hσ4 rfl (by decide)
    (by rw [vrd hσ4.2 26 (i := t) (by simp)]; exact ar_upd_ne' (by norm_num) (by norm_num) (by norm_num) _ _ _)
    h26'.1 h26'.2 (by omega) (fun hσ5 => ?_)
  exact Ends.mono' (k _ hσ5 rfl (by simp) (by simp) (by simp)) (by omega) (fun _ h => h)
end
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
section
variable {n : ℕ} {x : AugInstance n} (c : Ctx) (P : Program)
variable (hm : c.m = x.edges.length) (μ0 : ℕ → ℤ)
include hm in
theorem pop_old {d : ℕ} (σ : State) (s : St x) (hinv : Inv x c μ0 σ s) (h22 : σ.mem 22 = 0)
    (hc : s.cur ≤ mpv x) {t : ℕ} (ht : ar c.m σ.mem 23 s.cur = (t : ℤ) + 1)
    (hk : ar c.m σ.mem 24 t = 0) (hA : ar c.m σ.mem 19 (ar c.m σ.mem 25 t).toNat ≠ 0) :
    Ends c.lim P d popB σ 700 (IPost c μ0 s 4000) := by
  have hinv' := hinv
  obtain ⟨hσ, hrep, hw, hci⟩ := hinv
  have hwn := hw.none h22
  obtain ⟨hmem, hrep1⟩ := hrep.pop rfl hc ht hσ.1.2
  rw [decE_disc hk] at hmem hrep1
  obtain ⟨k0, hk0, hk0c, hheads, hents⟩ := hrep.cnt
  have htk : t < k0 := by have := hheads _ hc; omega
  obtain ⟨hn, -, h25, h26, h27⟩ := hents t htk
  have hN := bnd_NN (c := c) hm
  have h25' := hσ.mem (cell c.m 25 t)
  have h27' := hσ.mem (cell c.m 27 t)
  have haz : (((ar c.m σ.mem 25 t).toNat : ℕ) : ℤ) = ar c.m σ.mem 25 t := Int.toNat_of_nonneg h25'.1
  have haN : (ar c.m σ.mem 25 t).toNat < NN x := by omega
  have hAt : s.A (ev x (ar c.m σ.mem 25 t).toNat) ≠ ⊤ := by
    intro h; apply hA; rw [(hrep.aa _ haN).1]; exact enatCode_eq_zero.mpr h
  refine pop_ne c P hm μ0 σ s hinv' hc ht (by norm_num) (fun σ' hσ' hmem' h2 h3 h4 => ?_)
  rcases σ' with ⟨l', m'⟩
  simp only at hmem' h2 h3 h4
  subst hmem'
  refine X_ite hσ' rfl (by decide) (by norm_num) (fun _ => ?_) (fun hc1 => absurd ?_ hc1)
  rotate_left
  · show (rdE 24 (V 2)).val _ = (C 0).val _
    rw [vrd hσ'.2 24 (i := t) (by simp [h2]), ar_upd_ne' (by norm_num) (by norm_num) (by norm_num)]
    simpa using hk
  refine X_set (ar c.m σ.mem 27 t) hσ' rfl (by decide)
    (by rw [vrd hσ'.2 27 (i := t) (by simp [h2])]; exact ar_upd_ne' (by norm_num) (by norm_num) (by norm_num) _ _ _)
    h27'.1 h27'.2 (by norm_num) (fun hσ'' => ?_)
  refine X_ite hσ'' rfl (by decide) (by norm_num) (fun hc1 => absurd hc1 ?_) (fun _ => X_skip ?_)
  · show ¬ (rdE 19 (V 3)).val _ = (C 0).val _
    rw [vrd hσ''.2 19 (i := (ar c.m σ.mem 25 t).toNat) (by simp [h3, haz]),
      ar_upd_ne' (by norm_num) (by norm_num) (by norm_num)]
    simpa using hA
  refine ⟨_, ACD.Step.discOld s _ _ _ hwn hmem hAt, ⟨hσ'', hrep1, Or.inl ⟨?_, hwn⟩, ?_⟩,
    inner_old _ s hmem⟩
  · show Function.update σ.mem (cell c.m 23 s.cur) _ 22 = 0
    rw [hdr_cell (by norm_num)]; exact h22
  · refine CI_of hci (hσ''.mem 20).1 ?_
    show Function.update σ.mem (cell c.m 23 s.cur) _ 20 + _ ≤ _
    rw [hdr_cell (by norm_num)]; exact le_rfl
variable (hp22 : P[22]? = some findB)
include hm hp22 in
theorem pop_edge {d : ℕ} (hd : d + 1 ≤ c.lim.depth) (σ : State) (s : St x) (hinv : Inv x c μ0 σ s)
    (h22 : σ.mem 22 = 0) (hc : s.cur ≤ mpv x) {t : ℕ} (ht : ar c.m σ.mem 23 s.cur = (t : ℤ) + 1)
    (hk : ar c.m σ.mem 24 t ≠ 0) :
    Ends c.lim P d popB σ (700 + 60 * UU x) (IPost c μ0 s 2000) := by
  have hinv' := hinv
  obtain ⟨hσ, hrep, hw, hci⟩ := hinv
  have hwn := hw.none h22
  obtain ⟨hmem, hrep1⟩ := hrep.pop rfl hc ht hσ.1.2
  rw [decE_edge hk] at hmem hrep1
  obtain ⟨k0, hk0, hk0c, hheads, hents⟩ := hrep.cnt
  have htk : t < k0 := by have := hheads _ hc; omega
  obtain ⟨hn, -, h25, h26, h27⟩ := hents t htk
  have hN := bnd_NN (c := c) hm
  have hMp := bnd_mp (c := c) hm
  have hU : UU x = Nat.log 2 (NN x) + 1 := rfl
  have hNN : (NN x : ℤ) = 2 * (n0 x : ℤ) + 1 := by simp [NN]
  have h25' := hσ.mem (cell c.m 25 t)
  have h26' := hσ.mem (cell c.m 26 t)
  have haz : (((ar c.m σ.mem 25 t).toNat : ℕ) : ℤ) = ar c.m σ.mem 25 t := Int.toNat_of_nonneg h25'.1
  have hbz : (((ar c.m σ.mem 26 t).toNat : ℕ) : ℤ) = ar c.m σ.mem 26 t := Int.toNat_of_nonneg h26'.1
  have haN : (ar c.m σ.mem 25 t).toNat < NN x := by omega
  have hbN : (ar c.m σ.mem 26 t).toNat < NN x := by omega
  set a := (ar c.m σ.mem 25 t).toNat with ha
  set b := (ar c.m σ.mem 26 t).toNat with hb
  refine pop_ne c P hm μ0 σ s hinv' hc ht (by omega) (fun σ' hσ' hmem' h2 h3 h4 => ?_)
  rcases σ' with ⟨l', m'⟩
  simp only at hmem' h2 h3 h4
  subst hmem'
  refine X_ite hσ' rfl (by decide) (by omega) (fun hc1 => absurd hc1 ?_) (fun _ => ?_)
  · show ¬ (rdE 24 (V 2)).val _ = (C 0).val _
    rw [vrd hσ'.2 24 (i := t) (by simp [h2]), ar_upd_ne' (by norm_num) (by norm_num) (by norm_num)]
    simpa using hk
  obtain ⟨rt, dp, hu⟩ := hrep1.uf
  set μ1 := Function.update σ.mem (cell c.m 23 s.cur) (ar c.m σ.mem 28 t) with hμ1
  unfold edgeB
  refine X_seq (30 * Nat.log 2 (NN x) + 40) (by omega) ?_
  refine SpecP.call (find_ok c P hm (u := a) haN s.top) hp22 (by omega) (by omega) (safeL hσ' _ rfl)
    (by simp [h3, haz]) (by intro z hz; simp at hz; subst hz; constructor <;> omega) hσ'.std
    ⟨rt, dp, hu⟩ (fun μ' r hstd' hr0 hrB hpost => ?_) (by simp [Expr.cost, V] <;> omega)
  obtain ⟨rfl, hr⟩ := hpost
  have hr5 := hr rt dp hu
  have hσ5 : Ok c ⟨Function.update l' 5 r, μ1⟩ := Ok.of_std (locs_update hσ'.1.1 5 hr0 hrB) hstd'
  refine X_seq (30 * Nat.log 2 (NN x) + 40) (by omega) ?_
  refine SpecP.call (find_ok c P hm (u := b) hbN s.top) hp22 (by omega) (by omega) (safeL hσ5 _ rfl)
    (by simp [h4, hbz]) (by intro z hz; simp at hz; subst hz; constructor <;> omega) hσ5.std
    ⟨rt, dp, hu⟩ (fun μ' r' hstd'' hr0' hrB' hpost' => ?_) (by simp [Expr.cost, V] <;> omega)
  obtain ⟨rfl, hr'⟩ := hpost'
  have hr6 := hr' rt dp hu
  have hσ6 : Ok c ⟨Function.update (Function.update l' 5 r) 6 r', μ1⟩ :=
    Ok.of_std (locs_update hσ5.1.1 6 hr0' hrB') hstd''
  have hta : ar c.m μ1 22 (rt a) = extIdx (s.top (ev x a)) := hu.ctop a haN
  have htb : ar c.m μ1 22 (rt b) = extIdx (s.top (ev x b)) := hu.ctop b hbN
  have hcz := hrep1.cur
  simp only at hcz
  refine X_sth (extIdx (s.top (ev x a)) : ℤ) (by norm_num) (by norm_num) hσ6 rfl (by decide)
    (by rw [vrd hσ6.2 22 (i := rt a) (by simp [hr5])]; exact hta) (by positivity)
    (by have := extIdx_lt (s.top (ev x a)); omega) (by omega) (fun hσ7 => ?_)
  refine X_sth (extIdx (s.top (ev x b)) : ℤ) (by norm_num) (by norm_num) hσ7 rfl (by decide)
    (by rw [vrd hσ7.2 22 (i := rt b) (by simp [hr6])]; rw [arf_hdr (by norm_num)]; exact htb)
    (by positivity) (by have := extIdx_lt (s.top (ev x b)); omega) (by omega) (fun hσ8 => ?_)
  refine X_sth (s.cur : ℤ) (by norm_num) (by norm_num) hσ8 rfl (by decide)
    (by simp [hcz]) (by positivity) (by omega) (by omega) (fun hσ9 => ?_)
  refine X_sth1 1 (by norm_num) (by norm_num) hσ9 rfl (by simp [C, Expr.cost]; omega) (by simp) (by norm_num)
    (by have := c.B_ge; omega) (fun hσ10 => ?_)
  have hrepF := ((((hrep1.hdr (a := 23) (by norm_num) (by norm_num) (extIdx (s.top (ev x a)) : ℤ)).hdr
    (a := 24) (by norm_num) (by norm_num) (extIdx (s.top (ev x b)) : ℤ)).hdr (a := 25) (by norm_num)
    (by norm_num) (s.cur : ℤ)).hdr (a := 22) (by norm_num) (by norm_num) 1)
  refine ⟨_, ACD.Step.edge s _ _ hwn hmem,
    ⟨hσ10, hrepF.congrSt (s' := { s with Q := s.Q.erase _, walk := some _ }) rfl rfl rfl rfl rfl rfl rfl,
      Or.inr ⟨by simp, hc, extIdx (s.top (ev x a)), extIdx (s.top (ev x b)), s.cur, extIdx_lt _,
        extIdx_lt _, hc, by simp [ev, eV_extIdx], by simp, by simp, by simp, ?_, ?_⟩, ?_⟩,
    inner_edge _ s hmem hwn _⟩
  · show s.top (ev x (extIdx (s.top (ev x a)))) = ev x (extIdx (s.top (ev x a)))
    simp only [ev, eV_extIdx]; exact hu.top_top _
  · show s.top (ev x (extIdx (s.top (ev x b)))) = ev x (extIdx (s.top (ev x b)))
    simp only [ev, eV_extIdx]; exact hu.top_top _
  · refine CI_of hci (hσ10.mem 20).1 (le_of_eq ?_)
    congr 1
    simp [hμ1, hdr_cell]
end
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
section
variable {n : ℕ} {x : AugInstance n} (c : Ctx) (P : Program)
variable (hm : c.m = x.edges.length) (hER : M_extRep) (hx : x.Valid)
  (hp23 : P[23]? = some pushB) (hp24 : P[24]? = some notifyB) (hp28 : P[28]? = some handleB)
  (μ0 : ℕ → ℤ)
theorem cv_top {s : St x} {v : ℕ} (hA : s.A (ev x v) = ⊤) : cv x s v = 2 := by
  unfold cv; simp [hA]
include hm hER hx hp23 hp24 hp28 in
theorem pop_new {d : ℕ} (hd : d + 3 ≤ c.lim.depth) (σ : State) (s : St x) (hinv : Inv x c μ0 σ s)
    (h22 : σ.mem 22 = 0) (hc : s.cur ≤ mpv x) {t : ℕ} (ht : ar c.m σ.mem 23 s.cur = (t : ℤ) + 1)
    (hk : ar c.m σ.mem 24 t = 0) (hA : ar c.m σ.mem 19 (ar c.m σ.mem 25 t).toNat = 0) :
    Ends c.lim P d popB σ (900 + 2000 * dg c.m μ0 (ar c.m σ.mem 25 t).toNat)
      (IPost c μ0 s (10000 + 6000 * dg c.m μ0 (ar c.m σ.mem 25 t).toNat)) := by
  have hinv' := hinv
  obtain ⟨hσ, hrep, hw, hci⟩ := hinv
  have hwn := hw.none h22
  obtain ⟨hmem, hrep1⟩ := hrep.pop rfl hc ht hσ.1.2
  rw [decE_disc hk] at hmem hrep1
  obtain ⟨k0, hk0, hk0c, hheads, hents⟩ := hrep.cnt
  have htk : t < k0 := by have := hheads _ hc; omega
  obtain ⟨hn, -, h25, h26, h27⟩ := hents t htk
  have hN := bnd_NN (c := c) hm
  have hMp := bnd_mp (c := c) hm
  have h25' := hσ.mem (cell c.m 25 t)
  have h26' := hσ.mem (cell c.m 26 t)
  have h27' := hσ.mem (cell c.m 27 t)
  have haz : (((ar c.m σ.mem 25 t).toNat : ℕ) : ℤ) = ar c.m σ.mem 25 t := Int.toNat_of_nonneg h25'.1
  have hbz : (((ar c.m σ.mem 26 t).toNat : ℕ) : ℤ) = ar c.m σ.mem 26 t := Int.toNat_of_nonneg h26'.1
  have hkz : (((ar c.m σ.mem 27 t).toNat : ℕ) : ℤ) = ar c.m σ.mem 27 t := Int.toNat_of_nonneg h27'.1
  have haN : (ar c.m σ.mem 25 t).toNat < NN x := by omega
  have hbN : (ar c.m σ.mem 26 t).toNat < NN x := by omega
  have hkM : (ar c.m σ.mem 27 t).toNat ≤ mpv x := by omega
  set a := (ar c.m σ.mem 25 t).toNat with ha
  set b := (ar c.m σ.mem 26 t).toNat with hb
  set kk := (ar c.m σ.mem 27 t).toNat with hkk
  have hAt : s.A (ev x a) = ⊤ := by
    rw [← enatCode_eq_zero, ← (hrep.aa _ haN).1]; exact hA
  have hst1 := hrep.st1
  obtain ⟨t0, ht0, hcap⟩ := CI_cap hER hx hst1 hci
  have hcv := CV_single (x := x) s (dg c.m μ0) haN
  rw [cv_top hAt] at hcv
  refine pop_ne c P hm μ0 σ s hinv' hc ht (by omega) (fun σ' hσ' hmem' h2 h3 h4 => ?_)
  rcases σ' with ⟨l', m'⟩
  simp only at hmem' h2 h3 h4
  subst hmem'
  set μ1 := Function.update σ.mem (cell c.m 23 s.cur) (ar c.m σ.mem 28 t) with hμ1
  refine X_ite hσ' rfl (by decide) (by omega) (fun _ => ?_) (fun hc1 => absurd ?_ hc1)
  rotate_left
  · show (rdE 24 (V 2)).val _ = (C 0).val _
    rw [vrd hσ'.2 24 (i := t) (by simp [h2]), ar_upd_ne' (by norm_num) (by norm_num) (by norm_num)]
    simpa using hk
  refine X_set (kk : ℤ) hσ' rfl (by decide)
    (by rw [vrd hσ'.2 27 (i := t) (by simp [h2]), hkz]
        exact ar_upd_ne' (by norm_num) (by norm_num) (by norm_num) _ _ _)
    (by positivity) (by omega) (by omega) (fun hσ'' => ?_)
  refine X_ite hσ'' rfl (by decide) (by omega) (fun _ => ?_) (fun hc1 => absurd ?_ hc1)
  rotate_left
  · show (rdE 19 (V 3)).val _ = (C 0).val _
    rw [vrd hσ''.2 19 (i := a) (by simp [h3, haz]),
      ar_upd_ne' (by norm_num) (by norm_num) (by norm_num)]
    simpa using hA
  unfold discB
  refine X_wr a ((kk : ℤ) + 1) (by norm_num) hσ'' rfl rfl (by decide) (by simp [h3, haz])
    (by omega) (by simp) (by positivity) (by omega) (by omega) (fun hσ3 => ?_)
  refine X_wr a (b : ℤ) (by norm_num) hσ3 rfl rfl (by decide) (by simp [h3, haz])
    (by omega) (by simp [h4, hbz]) (by positivity) (by omega) (by omega) (fun hσ4 => ?_)
  have hpt : ar c.m μ1 30 kk = pc (parityOf kk) := by
    rw [hμ1, ar_upd_ne' (by norm_num) (by norm_num) (by norm_num)]; exact hrep.pt kk (by omega)
  have hpc := pc_le (parityOf kk)
  refine X_set (pc (parityOf kk) : ℤ) hσ4 rfl (by decide)
    (by rw [vrd hσ4.2 30 (i := kk) (by simp),
          ar_upd_ne' (by norm_num) (by norm_num) (by norm_num),
          ar_upd_ne' (by norm_num) (by norm_num) (by norm_num)]; exact hpt)
    (by positivity) (by omega) (by omega) (fun hσ5 => ?_)
  refine X_wrD (pc (parityOf kk)) a ((kk : ℤ) + 1) hpc hσ5 rfl (by decide) (by decide)
    (by simp) (by simp [h3, haz]) (by omega) (by simp) (by positivity) (by omega) (by omega)
    (fun hσ6 => ?_)
  have hrepD := hrep1.disc (p := b) haN hbN hkM
  have hdv : (ACD.discover { s with Q := s.Q.erase (s.cur, .disc (ev x a) (ev x b) kk) }
      (ev x a) (ev x b) kk).D (parityOf kk) (ev x a) = (kk : ℕ∞) := by simp [ACD.discover]
  have hcall := notify_ok c P hm hER hx hp23 hp28 μ0 _ haN hdv hkM hc
  refine SpecP.call hcall hp24 (by omega) (by omega) (safeL hσ6 _ rfl)
    (by simp [h3, haz, hkz]) ?_ hσ6.std ⟨hrepD, t0, by simp [hμ1, hdr_cell, ht0], by omega⟩
    (fun μ' r hstd' hr0 hrB hpost => ?_) (by simp [Expr.cost, V, C] <;> omega)
  · intro z hz; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
    rcases hz with h' | h' | h' <;> rw [h'] <;> constructor <;> push_cast <;> omega
  obtain ⟨hrep2, hc2, hh2⟩ := hpost
  have hnew := inner_new hER hx hst1 s hmem (p := b) (k := kk) haN hAt (parityOf kk)
  refine ⟨_, ACD.Step.discNew s _ _ _ hwn hmem hAt,
    ⟨Ok.of_std (locs_update hσ6.1.1 7 hr0 hrB) hstd', hrep2, Or.inl ⟨?_, hwn⟩, ?_⟩, hnew.1⟩
  · show μ' 22 = 0
    rw [hh2 22 (by norm_num) (by norm_num)]; simp [hμ1, hdr_cell, h22]
  · refine CI_of hci (hstd'.1 20).1 ?_
    have := hnew.2
    simp [hμ1, hdr_cell] at hc2
    push_cast; omega
end
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
def walkRest : Stmt :=
  .seq (.store (AD (V 8) (V 4)) (addE (subE (V 3) (V 7)) (C 1)))
  (.seq (.call 22 [C 0, V 4] 11)
  (.seq (.call 27 [C 0, V 11, V 9, V 10] 12)
  (.seq (.store (C 23) (V 10))
  (.seq (.store (C 24) (V 5))
    (.call 24 [C 0, V 4, V 8, subE (V 3) (V 7)] 12)))))
theorem Ok.upd {c : Ctx} {σ : State} (h : Ok c σ) (y : ℕ) {r : ℤ} (h0 : 0 ≤ r) (h1 : r ≤ c.B)
    {μ' : ℕ → ℤ} (hs : Std c μ') : Ok c ⟨Function.update σ.loc y r, μ'⟩ :=
  Ok.of_std (locs_update h.1.1 y h0 h1) hs
section
variable {n : ℕ} {x : AugInstance n} (c : Ctx) (P : Program)
variable (hm : c.m = x.edges.length) (hp22 : P[22]? = some findB) (μ0 : ℕ → ℤ)
include hm hp22 in
theorem walkR_gen {d : ℕ} (hd : d + 1 ≤ c.lim.depth) (σ : State) (s : St x) (hσ : Ok c σ)
    (hrep : Rep x c μ0 σ.mem s) {xi w : ℕ} (hxiN : xi < NN x) (hwM : w ≤ mpv x)
    (h3 : σ.loc 3 = w) (h4 : σ.loc 4 = xi) {T : ℕ} (hT : 550 + 30 * UU x ≤ T)
    {Q : State → Prop}
    (hQa : ACD.bad s (ev x xi) w → ∀ σ' : State, Ok c σ' → σ'.mem = Function.update σ.mem 22 0 → Q σ')
    (KS : ∀ σ' : State, Ok c σ' → σ'.mem = σ.mem → σ'.loc 3 = w → σ'.loc 4 = xi →
      σ'.loc 5 = σ.loc 5 → σ'.loc 7 = (s.A (ev x xi)).toNat →
      σ'.loc 8 = pc (ACD.ubeta s (ev x xi)) →
      (∀ rt dp, UFI x c.m σ.mem s.top rt dp → σ'.loc 9 = rt (extIdx (s.par (ev x xi)))) →
      σ'.loc 10 = extIdx (s.top (s.par (ev x xi))) →
      s.A (ev x xi) ≠ ⊤ → s.D (ACD.ubeta s (ev x xi)) (ev x xi) = ⊤ →
      s.top (s.par (ev x xi)) ≠ ev x xi → (s.A (ev x xi)).toNat ≤ w →
      Ends c.lim P d walkRest σ' (T - 550 - 30 * UU x) Q) :
    Ends c.lim P d walkR σ T Q := by
  have hU : UU x = Nat.log 2 (NN x) + 1 := rfl
  have hN := bnd_NN (c := c) hm
  have hMp := bnd_mp (c := c) hm
  have hNN : (NN x : ℤ) = 2 * (n0 x : ℤ) + 1 := by simp [NN]
  have hca := hrep.aa xi hxiN
  have hc0 := enatCode_nonneg (s.A (ev x xi))
  unfold walkR
  refine X_set (enatCode (s.A (ev x xi))) hσ rfl (by decide)
    (by rw [vrd hσ.2 19 (i := xi) (by simp [h4])]; exact hca.1) hc0 (by omega) (by omega)
    (fun hσ1 => ?_)
  refine X_ite hσ1 rfl (by decide) (by omega) (fun hc1 => ?_) (fun hc1 => ?_)
  · have hA : s.A (ev x xi) = ⊤ := enatCode_eq_zero.mp
      (by have h' : (V 6).val _ = (C 0).val _ := hc1; simpa using h')
    exact X_sth1 0 (by norm_num) (by norm_num) hσ1 rfl (by simp [C, Expr.cost]; omega) (by simp)
      le_rfl c.B_nonneg (fun hσ' => hQa (Or.inl hA) _ hσ' rfl)
  have hA : s.A (ev x xi) ≠ ⊤ := fun h => hc1 (by
    show (V 6).val _ = (C 0).val _; simp [enatCode_eq_zero.mpr h])
  have hcode : enatCode (s.A (ev x xi)) = ((s.A (ev x xi)).toNat : ℤ) + 1 := enatCode_of_ne hA
  set k := (s.A (ev x xi)).toNat with hk
  have hkM : k ≤ mpv x := by have := hca.2; omega
  refine X_set (k : ℤ) hσ1 rfl (by decide) (by simp [hcode]) (by positivity) (by omega) (by omega)
    (fun hσ2 => ?_)
  have hpt := hrep.pt k (by omega)
  have hpub : (pc (ACD.ubeta s (ev x xi)) : ℤ) = 1 - pc (parityOf k) := by
    have h2 := pc_le (parityOf k)
    show (pc (parityOf k).flip : ℤ) = _
    rw [pc_flip, Nat.cast_sub h2]; simp
  have hpc := pc_le (ACD.ubeta s (ev x xi))
  refine X_set (pc (ACD.ubeta s (ev x xi)) : ℤ) hσ2 rfl (by decide)
    (by rw [val_sub, vrd hσ2.2 30 (i := k) (by simp), hpt, hpub]; simp) (by positivity) (by omega)
    (by omega) (fun hσ3 => ?_)
  have hdd := hrep.dd (ACD.ubeta s (ev x xi)) xi hxiN
  have hvD : (ldE (AD (V 8) (V 4))).val ⟨Function.update (Function.update (Function.update σ.loc 6
      (enatCode (s.A (ev x xi)))) 7 (k : ℤ)) 8 (pc (ACD.ubeta s (ev x xi)) : ℤ), σ.mem⟩ =
      enatCode (s.D (ACD.ubeta s (ev x xi)) (ev x xi)) := by
    rw [vrdD hσ3.2 (j := pc (ACD.ubeta s (ev x xi))) (i := xi) (by simp) (by simp [h4])]
    exact hdd.1
  refine X_ite hσ3 rfl (by decide) (by omega) (fun hc2 => ?_) (fun hc2 => ?_)
  rotate_right
  · have hD : s.D (ACD.ubeta s (ev x xi)) (ev x xi) ≠ ⊤ := fun h => hc2 (by
      show (ldE (AD (V 8) (V 4))).val _ = (C 0).val _
      rw [hvD, enatCode_eq_zero.mpr h]; simp)
    exact X_sth1 0 (by norm_num) (by norm_num) hσ3 rfl (by simp [C, Expr.cost]; omega) (by simp)
      le_rfl c.B_nonneg (fun hσ' => hQa (Or.inr (Or.inl hD)) _ hσ' rfl)
  have hD : s.D (ACD.ubeta s (ev x xi)) (ev x xi) = ⊤ := enatCode_eq_zero.mp
    (by have h' : (ldE (AD (V 8) (V 4))).val _ = (C 0).val _ := hc2; rw [hvD] at h'; simpa using h')
  have hpi := extIdx_lt (s.par (ev x xi))
  have hpar := hrep.par xi hxiN
  obtain ⟨rt, dp, hu⟩ := hrep.uf
  refine X_seq (30 * Nat.log 2 (NN x) + 60) (by omega) ?_
  refine SpecP.call (find_ok c P hm (u := extIdx (s.par (ev x xi))) hpi s.top) hp22 (by omega)
    (by omega) (safeL hσ3 _ rfl)
    (by simp only [List.map_cons, List.map_nil]; rw [vrd hσ3.2 18 (i := xi) (by simp [h4]), hpar])
    (by intro z hz; simp at hz; subst hz; constructor <;> omega) hσ3.std ⟨rt, dp, hu⟩
    (fun μ' r hstd' hr0 hrB hpost => ?_) (by simp [Expr.cost, V, C, rdE, A, addE, mulE, hdE] <;> omega)
  obtain ⟨rfl, hr⟩ := hpost
  have hr9 := hr rt dp hu
  have e : ev x (extIdx (s.par (ev x xi))) = s.par (ev x xi) := eV_extIdx _
  have hctop : ar c.m σ.mem 22 (rt (extIdx (s.par (ev x xi)))) = extIdx (s.top (s.par (ev x xi))) := by
    rw [hu.ctop _ hpi, e]
  have hptN := extIdx_lt (s.top (s.par (ev x xi)))
  have hσ4 := hσ3.upd 9 hr0 hrB hstd'
  refine X_set (extIdx (s.top (s.par (ev x xi))) : ℤ) hσ4 rfl (by decide)
    (by rw [vrd hσ4.2 22 (i := rt (extIdx (s.par (ev x xi)))) (by simp [hr9])]; exact hctop)
    (by positivity) (by omega) (by omega) (fun hσ5 => ?_)
  refine X_ite hσ5 rfl (by decide) (by omega) (fun hc3 => ?_) (fun hc3 => ?_)
  · have hpx : extIdx (s.top (s.par (ev x xi))) = xi := by
      have h' : (V 10).val _ = (V 4).val _ := hc3; simp [h4] at h'; exact_mod_cast h'
    have e2 : ev x (extIdx (s.top (s.par (ev x xi)))) = s.top (s.par (ev x xi)) := eV_extIdx _
    rw [hpx] at e2
    have hbad : ACD.bad s (ev x xi) w := Or.inr (Or.inr (Or.inl e2.symm))
    exact X_sth1 0 (by norm_num) (by norm_num) hσ5 rfl (by simp [C, Expr.cost]; omega) (by simp)
      le_rfl c.B_nonneg (fun hσ' => hQa hbad _ hσ' rfl)
  have hpx : s.top (s.par (ev x xi)) ≠ ev x xi := by
    intro h; apply hc3; show (V 10).val _ = (V 4).val _; simp [h4, h, ev, extIdx_eV hxiN]
  refine X_ite hσ5 rfl (by decide) (by omega) (fun hc4 => ?_) (fun hc4 => ?_)
  · have hwk : w < k := by
      have h' : (V 3).val _ < (V 7).val _ := hc4; simp [h3] at h'; exact_mod_cast h'
    have hbad : ACD.bad s (ev x xi) w := Or.inr (Or.inr (Or.inr (by
      rw [← ENat.natCast_toNat hA, ← hk]; exact_mod_cast hwk)))
    exact X_sth1 0 (by norm_num) (by norm_num) hσ5 rfl (by simp [C, Expr.cost]; omega) (by simp)
      le_rfl c.B_nonneg (fun hσ' => hQa hbad _ hσ' rfl)
  have hkw : k ≤ w := by
    by_contra hh; apply hc4; show (V 3).val _ < (V 7).val _; simp [h3]; omega
  refine Ends.mono' (KS _ hσ5 rfl (by simp [h3]) (by simp [h4]) (by simp) (by simp) (by simp)
    (fun rt' dp' hu' => by simp; exact hr rt' dp' hu') (by simp) hA hD hpx hkw) (by omega)
    (fun _ h => h)
variable (hp27 : P[27]? = some mergeB)
include hm hp22 in
theorem walkR_abort {d : ℕ} (hd : d + 1 ≤ c.lim.depth) (σ : State) (s : St x)
    (hinv : Inv x c μ0 σ s) {a b xi w : ℕ} (hwalk : s.walk = some (ev x a, ev x b, w))
    (hab : ev x a ≠ ev x b) (hx1 : (ACD.ord s (ev x a) (ev x b)).1 = ev x xi) (hxiN : xi < NN x)
    (hwM : w ≤ mpv x) (h3 : σ.loc 3 = w) (h4 : σ.loc 4 = xi) (hbad : ACD.bad s (ev x xi) w) :
    Ends c.lim P d walkR σ (600 + 30 * UU x) (IPost c μ0 s 2000) := by
  obtain ⟨hσ, hrep, hw, hci⟩ := hinv
  refine walkR_gen c P hm hp22 μ0 hd σ s hσ hrep hxiN hwM h3 h4 (by omega)
    (fun _ σ' hσ' hmem => ?_) (fun σ' _ _ _ _ _ _ _ _ _ hA hD hpx hkw => absurd hbad ?_)
  · refine ⟨_, ACD.Step.walkAbort s _ _ w hwalk hab (by rw [hx1]; exact hbad),
      ⟨hσ', ?_, Or.inl ⟨by rw [hmem]; simp, rfl⟩, CI_of hci (hσ'.mem 20).1 ?_⟩,
      inner_end _ s (by rw [hwalk]; simp)⟩
    · rw [hmem]; exact (hrep.hdr (a := 22) (by norm_num) (by norm_num) 0).congrSt rfl rfl rfl rfl rfl rfl rfl
    · rw [hmem]; simp; exact le_rfl
  · rintro (h | h | h | h)
    · exact hA h
    · exact h hD
    · exact hpx h
    · rw [← ENat.natCast_toNat hA] at h
      have := ENat.coe_lt_coe.mp h
      omega
end
end ForgetAlt.FA.CDR
end


