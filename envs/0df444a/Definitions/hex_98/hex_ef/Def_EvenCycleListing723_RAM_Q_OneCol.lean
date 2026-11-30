-- Prove2me | Definitions.hex_98.hex_ef.Def_EvenCycleListing723_RAM_Q_OneCol
-- name    : EvenCycleListing723_RAM_Q_OneCol
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:54:49.775961+00:00
-- url     : https://prove2.me/theorems/98ef8d7b-2ec6-4220-bf37-daf44d2e411c
-- title:
--   Proof: one coloring round
-- statement:
--   Composition of layer assignment, pruning, out-lists, depth-first search and clearing.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_40.hex_d3.Def_EvenCycleListing723_RAM_Specs2

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ECL
open Light EvenCycleListing723.Main M
open Classical

theorem OutOK.of_same {n kk : ℕ} {rs : List ℕ} {m m' : ℕ → ℤ} {O : List (List (Fin n))}
    (hO : OutOK m kk O) (h : Same n rs m m') (h13 : 13 ∉ rs) (h14 : 14 ∉ rs) : OutOK m' kk O := by
  refine ⟨by rw [h.ar (by norm_num) h13]; exact hO.1, hO.2.1, fun i hi => ?_⟩
  rw [h.ar (by norm_num) h14]; exact hO.2.2 i hi

theorem RoundPre.of_same {c : Ctx} {G : SimpleGraph (Fin c.n)} {F : ℕ → ℕ → ℕ} {A : Finset (Fin c.n)}
    {u : Fin c.n} {rs : List ℕ} {m m' : ℕ → ℤ} (hR : RoundPre c G F A u m) (h : Same c.n rs m m')
    (h0 : 0 ∉ rs) (h1 : 1 ∉ rs) (h2 : 2 ∉ rs) (h3 : 3 ∉ rs) (h4 : 4 ∉ rs) (h11 : 11 ∉ rs)
    (h12 : ar c.n m' 12 0 = ar c.n m 12 0) : RoundPre c G F A u m' := by
  obtain ⟨a, b, c', d, e, f, g⟩ := hR
  exact ⟨a.of_same h, b.of_same h h0 h1 h2 h3, c', d.of_same h h4, e.of_same h h11, f, by rw [h12]; exact g⟩

theorem Same.comp {n : ℕ} {rs1 rs2 rs : List ℕ} {m1 m2 m3 : ℕ → ℤ} (h1 : Same n rs1 m1 m2)
    (h2 : Same n rs2 m2 m3) (hs1 : rs1 ⊆ rs) (hs2 : rs2 ⊆ rs) : Same n rs m1 m3 :=
  (h1.mono hs1).trans (h2.mono hs2)

theorem std_call_bounds {c : Ctx} {l : ℕ → ℤ} (hl : ∀ x, 0 ≤ l x ∧ l x ≤ c.B) (x : ℕ) {r : ℤ}
    (h0 : 0 ≤ r) (h1 : r ≤ c.B) : ∀ y, 0 ≤ Function.update l x r y ∧ Function.update l x r y ≤ c.B :=
  locs_update hl x h0 h1

end ECL

namespace ECL
open Light EvenCycleListing723.Main M
open Classical

theorem oneCol_ok (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n))
    (u : Fin c.n) (ci : ℕ)
    (hasg : S_assign c G F A u ci) (hpr : S_prune c G F A u ci) (hbo : S_buildOut c G F A u ci)
    (hrd : ∀ O, S_runDfs c G F A u ci O) (hcc : S_clearCol c) :
    ∀ O, S_oneCol c G F A u ci O := by
  intro O hargs d m hd hstd hpre
  obtain ⟨hR, hci, hcc0, hout, hroom⟩ := hpre
  have hB0 := c.B_nonneg
  have hu : (0:ℤ) ≤ u.val ∧ (u.val : ℤ) ≤ c.B := hargs _ (by simp)
  have hcB : (0:ℤ) ≤ ci ∧ (ci : ℤ) ≤ c.B := hargs _ (by simp)
  unfold oneColB
  obtain ⟨X, hX⟩ : ∃ X, X = Xr G c.kk A u := ⟨_, rfl⟩
  obtain ⟨RD, hRD⟩ : ∃ RD, RD = K * (c.n + 1) + ∑ x ∈ Finset.univ.filter (fun x : Fin c.n =>
        layv G c.kk F ci A u x = 1 ∧ surv G c.kk F ci A u x), dfsCost c G F A u ci x := ⟨_, rfl⟩
  have hT : (5 + K * (c.n + 1)) + ((3 + K * (sC c.kk + 1) * (c.n + 1 + X)) + ((3 + K * (c.n + 1 + X)) +
      ((4 + RD) + (3 + K * (c.n + 1))))) ≤ oneColCost c G F A u ci := by
    unfold oneColCost; rw [← hX, ← hRD]; omega
  refine Ends.seq' (5 + K * (c.n + 1)) _ ?_ hT
  -- 1. assign
  refine SpecP.call (hasg) (by rfl)
    (by omega) (by omega) (by simp [V, Expr.Safe]) (by simp [V, Expr.val, frame]) hargs hstd
    ⟨hR, hci, hcc0⟩ ?_ (by simp only [V, List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
  intro m1 r1 hstd1 _ _ ⟨hsame1, hlay1⟩
  have hR1 : RoundPre c G F A u m1 :=
    hR.of_same hsame1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (hsame1.ar (by norm_num) (by simp) 0)
  -- 2. prune
  refine Ends.seq' (3 + K * (sC c.kk + 1) * (c.n + 1 + X)) _ ?_ le_rfl
  refine SpecP.call hpr (by rfl) (by omega) (by omega) (by simp) (by simp) (by simp) hstd1
    ⟨hR1, hci, hlay1⟩ ?_ (by simp only [List.map, List.sum_nil, hX]; omega)
  intro m2 r2 hstd2 _ _ ⟨hsame2, hsurv2⟩
  have hR2 : RoundPre c G F A u m2 :=
    hR1.of_same hsame2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (hsame2.ar (by norm_num) (by simp) 0)
  -- 3. buildOut
  refine Ends.seq' (3 + K * (c.n + 1 + X)) _ ?_ le_rfl
  refine SpecP.call hbo (by rfl) (by omega) (by omega) (by simp) (by simp) (by simp) hstd2
    ⟨hR2, hci, fun v hv => ?_, fun y => ⟨?_, hsurv2 y⟩⟩ ?_ (by simp only [List.map, List.sum_nil, hX]; omega)
  · rw [hsame2.ar (by norm_num) (by simp), hsame1.ar (by norm_num) (by simp)]; exact (hcc0 v hv).2.2
  · rw [hsame2.ar (by norm_num) (by simp)]; exact (hlay1 y).1
  intro m3 r3 hstd3 _ _ ⟨hsame3, hol3⟩
  have hR3 : RoundPre c G F A u m3 :=
    hR2.of_same hsame3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (hsame3.ar (by norm_num) (by simp) 0)
  have hO3 : OutOK m3 c.kk O :=
    ((hout.of_same hsame1 (by simp) (by simp)).of_same hsame2 (by simp) (by simp)).of_same hsame3
      (by simp) (by simp)
  -- 4. runDfs
  refine Ends.seq' (4 + RD) _ ?_ le_rfl
  refine SpecP.call (hrd O) (by rfl) (by omega) (by omega) (by simp [V, Expr.Safe])
    (by simp [V, Expr.val, frame, Function.update_apply]) (by intro a ha; simp at ha; subst ha; exact hcB) hstd3
    ⟨⟨hR3, hci, hol3, fun y => ⟨?_, ?_⟩⟩, hO3, hroom⟩ ?_
    (by simp only [V, List.map, Expr.cost, List.sum_cons, List.sum_nil, hRD]; omega)
  · rw [hsame3.ar (by norm_num) (by simp), hsame2.ar (by norm_num) (by simp)]; exact (hlay1 y).1
  · rw [hsame3.ar (by norm_num) (by simp)]; exact hsurv2 y
  intro m4 r4 hstd4 _ _ ⟨hsame4, hscal4, hp4, O', hO4, hO'⟩
  -- 5. clearCol
  refine SpecP.call hcc (by rfl) (by omega) (by omega) (by simp) (by simp) (by simp) hstd4 trivial ?_
    (by simp only [List.map, List.sum_nil]; omega)
  intro m5 r5 hstd5 h50 h5B ⟨hsame5, hclean5⟩
  refine ⟨hstd5, by simp [h50], by simpa using h5B, ?_, ?_, ?_, hclean5, O', ?_, hO'⟩
  · have L : List ℕ := [6, 7, 8, 9, 12, 13, 14]
    refine Same.comp (rs1 := [6, 7, 8, 9, 12, 13, 14]) (Same.comp (rs1 := [6, 7, 8, 9, 12, 13, 14])
      (Same.comp (rs1 := [6, 7, 8, 9, 12, 13, 14]) (Same.comp (rs := [6, 7, 8, 9, 12, 13, 14])
        hsame1 hsame2 (by simp) (by simp)) hsame3
      (by simp) (by simp)) hsame4 (by simp) (by simp)) hsame5 (by simp) (by simp)
  · intro i hi
    rw [hsame5.ar (by norm_num) (by simp), hscal4 i hi, hsame3.ar (by norm_num) (by simp),
      hsame2.ar (by norm_num) (by simp), hsame1.ar (by norm_num) (by simp)]
  · rw [hsame5.ar (by norm_num) (by simp), hp4, hsame3.ar (by norm_num) (by simp),
      hsame2.ar (by norm_num) (by simp), hsame1.ar (by norm_num) (by simp)]
  · exact hO4.of_same hsame5 (by simp) (by simp)

end ECL


