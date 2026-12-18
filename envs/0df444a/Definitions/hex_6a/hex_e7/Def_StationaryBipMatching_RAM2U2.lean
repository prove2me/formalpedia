-- Prove2me | Definitions.hex_6a.hex_e7.Def_StationaryBipMatching_RAM2U2
-- name    : StationaryBipMatching_RAM2U2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:09:07.139592+00:00
-- url     : https://prove2.me/theorems/6ae7ea36-8c47-5da8-8fe5-6afc663b633b
-- title:
--   Selection program library II (Algorithm 1 tail, program, run lemma, poly bound)
-- statement:
--   This is the second library unit for the real-RAM selection program of Theorem 1.1. The program first solves (TLPon) through the separation-oracle convex optimisation instruction. It then decides whether the optimal solution $x$ is $(q,2q)$-VWHC (Definition 3.4) and branches on the answer:
--
--   - if $x$ is VWHC, it runs Balanced Greedy (Algorithm 2) with parameters $(q,2q)$;
--   - otherwise, it runs Correlated Proposals (Algorithm 1) with the probabilities
--   $$p_{i,j} = \frac{x_{i,j}/\gamma_j}{x_{i,a}/\mu_i}.$$
--
--   The unit contains the following parts:
--
--   1. the Algorithm 1 tail, which computes $p_{i,j}$, the proposal order and the pivotal sample;
--   2. the full program `progS q`;
--   3. its run lemma: on every decision input, the output equals the Balanced Greedy rule if $x$ is VWHC and the Algorithm 1 rule otherwise;
--   4. the independence of the result from the fuel budget;
--   5. a polynomial bound $4000\,(m+k+|L|+1)^4$ on the number of steps.
-- source:
--   Improved Approximations for Stationary Bipartite Matching, Theorem 1.1 (p. 3), Section 3, Algorithms 1-2

import Definitions.hex_a2.hex_29.Def_StationaryBipMatching_RAM2U1
import Definitions.hex_81.hex_4d.Def_StationaryBipMatching_RAMU3
namespace SBMRam2
open StationaryBipMatching SBMRam
def pLoopOn : Cmd := forC 20 3 (block [.natMul 21 20 4, .natAdd 21 21 5, .natConst 22 64, .natAdd 22 22 21,
  .realLoad 20 22, .natAdd 22 9 3, .natAdd 22 22 3, .natAdd 22 22 5, .realLoad 21 22, .realDiv 20 20 21,
  .natConst 22 64, .natAdd 22 22 8, .natAdd 22 22 20, .realLoad 21 22,
  .natAdd 22 9 3, .natAdd 22 22 20, .realLoad 22 22, .realDiv 21 21 22, .realDiv 20 20 21,
  .natAdd 22 19 20, .realStore 22 20])
noncomputable def pvalOn (g : ℕ → ℝ) (HR m k J i : ℕ) : ℝ :=
  (g (64 + (i*k + J)) / g (HR + m + m + J)) / (g (64 + (m*k + i)) / g (HR + m + i))
lemma pLoopOn_spec (s : Mem) (m k J HR PA : ℕ) (h1 : s.nat 1 = 1) (h3 : s.nat 3 = m) (h4 : s.nat 4 = k)
    (h5 : s.nat 5 = J) (h8 : s.nat 8 = m*k) (h9 : s.nat 9 = HR) (h19 : s.nat 19 = PA) (hJ : J < k)
    (hHR : 64 + (m*k+m) ≤ HR) (hPA : HR + m + m + k ≤ PA) :
    ∃ t, Ev pLoopOn s t (m * 26 + 2) ∧ (∀ i, i < m → t.real (PA + i) = pvalOn s.real HR m k J i) ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → t.nat r = s.nat r) ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → (r < PA ∨ PA + m ≤ r) → t.real r = s.real r) := by
  obtain ⟨t, e, ⟨hn, hA, hB⟩, -, -, -⟩ := Ev.forC (c := 20) (b := 3) (N := m) (K := 21)
    (body := block [.natMul 21 20 4, .natAdd 21 21 5, .natConst 22 64, .natAdd 22 22 21,
  .realLoad 20 22, .natAdd 22 9 3, .natAdd 22 22 3, .natAdd 22 22 5, .realLoad 21 22, .realDiv 20 20 21,
  .natConst 22 64, .natAdd 22 22 8, .natAdd 22 22 20, .realLoad 21 22,
  .natAdd 22 9 3, .natAdd 22 22 20, .realLoad 22 22, .realDiv 21 21 22, .realDiv 20 20 21,
  .natAdd 22 19 20, .realStore 22 20])
    (fun n w => (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → w.nat r = s.nat r) ∧
      (∀ i, i < n → w.real (PA + i) = pvalOn s.real HR m k J i) ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 22 → (r < PA ∨ PA + n ≤ r) → w.real r = s.real r)) s
    (by decide) (by decide) h3 h1
    ⟨fun r a _ _ => by simp [Function.update_apply, a], fun i hi => absurd hi (Nat.not_lt_zero _),
     fun r _ _ _ _ => rfl⟩
    (by
      intro n hn w ⟨hA, hB, hC⟩ hc hb h1'
      have w3 : w.nat 3 = m := by rw [hA 3 (by decide) (by decide) (by decide), h3]
      have w4 : w.nat 4 = k := by rw [hA 4 (by decide) (by decide) (by decide), h4]
      have w5 : w.nat 5 = J := by rw [hA 5 (by decide) (by decide) (by decide), h5]
      have w8 : w.nat 8 = m*k := by rw [hA 8 (by decide) (by decide) (by decide), h8]
      have w9 : w.nat 9 = HR := by rw [hA 9 (by decide) (by decide) (by decide), h9]
      have w19 : w.nat 19 = PA := by rw [hA 19 (by decide) (by decide) (by decide), h19]
      have hik : n * k + J < m * k := by
        have : (n+1) * k ≤ m * k := Nat.mul_le_mul_right _ hn
        nlinarith
      have g1 : w.real (64 + (n*k + J)) = s.real (64 + (n*k + J)) := hC _ (by omega) (by omega) (by omega)
        (Or.inl (by omega))
      have g2 : w.real (HR + m + m + J) = s.real (HR + m + m + J) := hC _ (by omega) (by omega) (by omega)
        (Or.inl (by omega))
      have g3 : w.real (64 + m*k + n) = s.real (64 + (m*k + n)) := by
        rw [show 64 + m*k + n = 64 + (m*k + n) by ring]
        exact hC _ (by omega) (by omega) (by omega) (Or.inl (by omega))
      have g4 : w.real (HR + m + n) = s.real (HR + m + n) :=
        hC _ (by omega) (by omega) (by omega) (Or.inl (by omega))
      refine ⟨_, Ev.blk (by decide) w, ?_, ?_, ?_, ?_⟩
      · simp [execList, exec, hc]
      · simp [execList, exec, hb]
      · simp [execList, exec, h1']
      · refine ⟨fun r a b c => ?_, fun i hi => ?_, fun r a b c hr => ?_⟩
        · simp [execList, exec, Function.update_apply, a, b, c]; exact hA r a b c
        · simp (disch := omega) only [execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real, Mem.R_nat,
            Function.update_self, Function.update_of_ne, upd_eq', w3, w4, w5, w8, w9, w19, hc, Nat.reduceEqDiff,
            ite_true, ite_false]
          by_cases hin : i = n
          · subst hin
            rw [Function.update_self, g1, g2, g3, g4]
            simp only [pvalOn]
          · rw [Function.update_of_ne (by omega)]
            simp (disch := omega) only [Function.update_of_ne]
            exact hB i (by omega)
        · simp (disch := omega) only [execList, exec, Mem.N_nat, Mem.R_real, Mem.N_real, Mem.R_nat,
            Function.update_self, Function.update_of_ne, upd_eq', w3, w4, w5, w8, w9, w19, hc, Nat.reduceEqDiff,
            ite_true, ite_false]
          exact hC r a b c (by omega))
  exact ⟨t, Ev.mono e (by ring_nf; omega), hA, hn, hB⟩
def c2On : Cmd := .seq pLoopOn (.seq rankLoop pivPhase)
theorem post_cvxOn (w : Mem) (m k J n : ℕ) (ty : ℕ → ℕ) (hJ : J < k)
    (h1 : w.nat 1 = 1) (h2 : w.nat 2 = 0) (h3 : w.nat 3 = m) (h4 : w.nat 4 = k) (h5 : w.nat 5 = J) (h8 : w.nat 8 = m*k)
    (h6 : w.nat 6 = n) (h9 : w.nat 9 = 64 + (m*k+m) + (lenR m k + 2*n + 1)) (h11 : w.nat 11 = lenR m k)
    (h16 : w.nat 16 = n + 70*k + 68) (h17 : w.nat 17 = n + 70*k + 68 + n)
    (h19 : w.nat 19 = 64 + (m*k+m) + (lenR m k + 2*n + 1) + (lenR m k + 2*n + 1))
    (hty : ∀ l, l < n → w.nat (n + 70*k + 68 + l) = ty l) (htym : ∀ l, l < n → ty l < m) :
    let HR := 64 + (m*k+m) + (lenR m k + 2*n + 1)
    let PA := HR + (lenR m k + 2*n + 1)
    let rv : ℕ → ℝ := fun b => w.real (ty b * k + J + HR + m + m + k)
    ∃ t, Ev c2On w t ((m * 26 + 2) + (n * (n * 23 + 17) + 2) + (n * 63 + 40)) ∧
      ∀ σ : ℕ → ℕ, (∀ a b, a < n → b < n → cntB rv ty n a = cntB rv ty n b → a = b) →
        (∀ c, c < n → σ c < n ∧ cntB rv ty n (σ c) = c) →
        t.nat 0 = (let p := (List.range n).map (fun l => pvalOn w.real HR m k J (ty (σ l)))
          let S := pivotalSample p (fun l => w.real (HR + lenR m k + n + l))
          if h : S.Nonempty then σ (S.min' h) + 1 else 0) := by
  intro HR PA rv
  have hlen : 2*m + k + m*k = lenR m k := rfl
  obtain ⟨tP, eP, pv, pn, pr⟩ := pLoopOn_spec w m k J HR PA h1 h3 h4 h5 h8 h9 h19 hJ (by simp [HR])
    (by simp [PA, lenR]; omega)
  obtain ⟨tK, eK, kA, kn, kr⟩ := rank_spec tP rv ty n (n + 70*k + 68) (n + 70*k + 68 + n) HR m k J
    (by rw [pn 1 (by decide) (by decide) (by decide), h1]) (by rw [pn 6 (by decide) (by decide) (by decide), h6])
    (by rw [pn 16 (by decide) (by decide) (by decide), h16]) (by rw [pn 17 (by decide) (by decide) (by decide), h17])
    (by rw [pn 9 (by decide) (by decide) (by decide), h9]) (by rw [pn 3 (by decide) (by decide) (by decide), h3])
    (by rw [pn 4 (by decide) (by decide) (by decide), h4]) (by rw [pn 5 (by decide) (by decide) (by decide), h5])
    (by omega) le_rfl (by simp only [HR]; omega)
    (fun b hb => by rw [pn _ (by omega) (by omega) (by omega), hty b hb])
    (fun b hb => by
      have hb' := htym b hb
      have : ty b * k + J < m * k := by
        have : (ty b + 1) * k ≤ m * k := Nat.mul_le_mul_right _ hb'
        nlinarith
      rw [pr _ (by simp [HR]; omega) (by simp [HR]; omega) (by simp [HR]; omega)
        (Or.inl (by simp [PA, HR, lenR]; omega))])
    (∀ a b, a < n → b < n → cntB rv ty n a = cntB rv ty n b → a = b) id
  have kn' : ∀ r, r < 20 → tK.nat r = w.nat r := fun r hr => by
    rw [kn r (Or.inl hr) (Or.inl (by omega)), pn r (by omega) (by omega) (by omega)]
  set p := (List.range n).map (fun l => tK.real (PA + tK.nat (n + 70*k + 68 + tK.nat (n + 70*k + 68 + n + l))))
    with hp
  have hpl : p.length = n := by simp [hp]
  obtain ⟨tF, eF, hF⟩ := pivPhase_spec p (fun l => w.real (HR + lenR m k + n + l)) tK HR (lenR m k)
    (n + 70*k + 68) (n + 70*k + 68 + n) PA (by rw [kn' 1 (by omega), h1]) (by rw [kn' 2 (by omega), h2])
    (by rw [kn' 6 (by omega), h6, hpl]) (by rw [kn' 9 (by omega), h9]) (by rw [kn' 11 (by omega), h11])
    (by rw [kn' 16 (by omega), h16]) (by rw [kn' 17 (by omega), h17]) (by rw [kn' 19 (by omega), h19])
    (by omega) (by omega) (by simp [PA, HR]; omega) (by simp only [HR]; omega)
    (fun l hl => by simp [hp])
    (fun l hl => by
      rw [hpl] at hl ⊢
      rw [kr _ (by simp [HR]; omega) (by simp [HR]; omega),
        pr _ (by simp [HR]; omega) (by simp [HR]; omega) (by simp [HR]; omega)
          (Or.inl (by simp [PA, HR, lenR]; omega))])
  refine ⟨tF, Ev.mono (Ev.seq eP (Ev.seq eK eF)) (by rw [hpl]; omega), fun σ hinj hσ => ?_⟩
  have hSA : ∀ c, c < n → tK.nat (n + 70*k + 68 + n + c) = σ c := fun c hc => by
    have := kA hinj (σ c) (hσ c hc).1
    rwa [(hσ c hc).2] at this
  have hpe : p = (List.range n).map (fun l => pvalOn w.real HR m k J (ty (σ l))) := by
    rw [hp]
    apply List.map_congr_left
    intro l hl
    rw [List.mem_range] at hl
    have hσl := (hσ l hl).1
    have hσm := htym _ hσl
    rw [hSA l hl, kn _ (Or.inr (by omega)) (Or.inl (by omega)), pn _ (by omega) (by omega) (by omega),
      hty _ (hσ l hl).1, kr _ (by simp [PA, HR]; omega) (by simp [PA, HR]; omega), pv _ (htym _ (hσ l hl).1)]
  rw [hF]
  simp only
  rw [← hpe]
  split_ifs with h
  · rw [hSA _ (by have := pivotalSample_lt p _ _ (Finset.min'_mem _ h); omega)]
  · rfl
end SBMRam2
namespace SBMRam2
open StationaryBipMatching SBMRam DynStochMatching.Reward
open scoped Classical
variable {m k : ℕ}
def c2S (q : ℚ) : Cmd := .seq (vwhcCmd q) (.condN 44 2 c2On (bgCmd q))
def progS (q : ℚ) : Program := ⟨mainCode c1A (c2S q), sepCode true⟩
noncomputable def xOn (O : ConvexOracle) (M : Market m k) : LPSol m k :=
  decV m k (O.solve (m*k+m) {y | Feas true M (decV m k y)} (fun l => cobj M l.val))
lemma xOn_opt (O : ConvexOracle) (M : Market m k) : M.IsTLPonOptimal (xOn O M) := by
  have h := oracle_opt O true M (m*k+m) rfl {y | Feas true M (decV m k y)} (fun l => cobj M l.val)
    (fun y => Iff.rfl) (cobj M) (fun l => rfl)
    (fun i j => by
      have hl : i.val*k + j.val < m*k := by have := ik_lt i j; omega
      simp only [cobj, if_pos hl, mrd, mr_rew M i j, Option.getD_some])
    (fun i => by simp [cobj])
  simp only [IsOpt, if_true] at h; exact h
lemma solve_congrOn (O : ConvexOracle) (M : Market m k) (D : ℕ) (hD : D = m*k+m) (K : Set (Fin D → ℝ))
    (c : Fin D → ℝ) (hK : ∀ y, y ∈ K ↔ Feas true M (decV m k y)) (hc : ∀ l : Fin D, c l = cobj M l.val)
    (l : ℕ) (hl : l < D) :
    O.solve D K c ⟨l, hl⟩ = O.solve (m*k+m) {y | Feas true M (decV m k y)} (fun l => cobj M l.val)
      ⟨l, by omega⟩ := by
  subst hD
  have h1 : K = {y | Feas true M (decV m k y)} := Set.ext hK
  have h2 : c = fun l => cobj M l.val := funext hc
  subst h1; subst h2; rfl
def vSteps (m k : ℕ) : ℕ := k*((m+1)*(m*38+34)+11)+12
def bSteps (m n : ℕ) : ℕ := (m+1)*(m*38+36)+4 + 5 + (n*45+2) + (n*45+2)
noncomputable def stepsS (m k n : ℕ) : ℕ := stepsA m k n + vSteps m k + bSteps m n + 2
theorem s_run (q : ℚ) (hq : 0 < q) (O : ConvexOracle) (M : Market m k) (j : Fin k)
    (L : List (ℕ × Fin m)) (u : ℕ → ℝ) (F : ℕ)
    (hF1 : stepsS m k L.length ≤ F) (hF2 : SB m k + 1 ≤ F) :
    ∃ t n', run O (progS q) F F (decisionInput M [] j L u) = some (t, n') ∧
      (L.Pairwise (fun a b => a.1 < b.1) →
        (if t.nat 0 = 0 then none else (L[t.nat 0 - 1]?).map Prod.fst) =
          if M.IsVWHC (xOn O M) (q : ℝ) (2 * (q : ℝ)) then M.bgRule (xOn O M) (q : ℝ) (2 * (q : ℝ)) j L u
          else M.proposalRule (M.pOn (xOn O M)) j L u) := by
  obtain ⟨tO, eO, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o16, o17, o19, oty, ore, ob1, ob2⟩ :=
    pre_cvx M j L u
  set n := L.length with hn
  have hpre : SepPre M (64 + (m*k+m) + (lenR m k + 2*n + 1)) (n + 70*k + 68 + n + n) tO :=
    { n3 := o3, n4 := o4, n7 := o7, n8 := o8, n9 := o9, n10 := o10
      hHR := by omega
      hFB := by omega
      mkt := fun r hr => by
        rw [ore r (by simp [lenR]; omega), inMem_real, if_pos (by simpa [lenR] using hr)]; rfl }
  obtain ⟨hv, hacc⟩ := valid_sep true M _ _ (tO.at c1A.len) hpre F hF2
  set aft := afterCvx O (sepCode true) F tO c1A.len with haft
  have an : aft.nat = tO.nat := rfl
  have ar : ∀ r, ¬ (64 ≤ r ∧ r < 64 + (m*k+m)) → aft.real r = tO.real r := fun r hr => by
    simp only [aft, afterCvx]; rw [dif_neg (by rw [o7]; omega)]
  have hD : tO.nat 7 = m*k+m := o7
  have gx : ∀ l (hl : l < m*k+m), aft.real (64 + l) =
      O.solve (m*k+m) {y | Feas true M (decV m k y)} (fun l => cobj M l.val) ⟨l, hl⟩ := by
    intro l hl
    simp only [aft, afterCvx]
    rw [dif_pos (by rw [o7]; omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [solve_congrOn O M (tO.nat 7) hD {y | sepAccepts (sepCode true) F (tO.at c1A.len) (tO.nat 7) 64 y} _
      (fun y => hacc y)
      (fun l => by
        show tO.real (64 + l.val) = cobj M l.val
        by_cases hl : l.val < m*k
        · rw [ob1 _ hl, cobj, if_pos hl]
        · have h7 : l.val < m*k+m := hD ▸ l.2
          obtain ⟨i', hi'⟩ : ∃ i', l.val = m*k + i' := ⟨l.val - m*k, by omega⟩
          rw [hi', ob2 _ (by omega), cobj, if_neg (by omega)])]
  have hreg : ∀ r, r < lenR m k →
      aft.real (64 + (m*k+m) + (lenR m k + 2*n + 1) + r) = mrd M r := fun r hr => by
    rw [ar _ (by omega), ore r (by omega), inMem_real, if_pos hr]
  have hcoin : ∀ l, l < 2*n + 1 →
      aft.real (64 + (m*k+m) + (lenR m k + 2*n + 1) + lenR m k + l) = u l := fun l hl => by
    rw [ar _ (by omega), show 64 + (m*k+m) + (lenR m k + 2*n + 1) + lenR m k + l =
      64 + (m*k+m) + (lenR m k + 2*n + 1) + (lenR m k + l) by ring, ore _ (by omega), inMem_real,
      if_neg (by omega)]
    congr 1; omega
  have hc : Ctx M (xOn O M) (64 + (m*k+m) + (lenR m k + 2*n + 1)) aft :=
    { n1 := by rw [an, o1]
      n2 := by rw [an, o2]
      n3 := by rw [an, o3]
      n4 := by rw [an, o4]
      n8 := by rw [an, o8]
      n9 := by rw [an, o9]
      hHR := by omega
      xe := fun i j' => by
        have hik := ik_lt i j'
        rw [gx _ (by omega)]; simp only [xOn, decV_edge]
      xa := fun i => by
        have := i.isLt
        rw [gx _ (by omega)]; simp only [xOn, decV_ab]
      mu := fun i => by
        have := i.isLt
        rw [hreg _ (by simp only [lenR]; omega)]; simp [mrd, mr_pat M i]
      ga := fun j' => by
        have := j'.isLt
        rw [hreg _ (by simp only [lenR]; omega)]; simp [mrd, mr_on M j']
      rew := fun i j' => by
        have := ik_lt i j'
        rw [hreg _ (by simp only [lenR]; omega)]; simp [mrd, mr_rew M i j'] }
  obtain ⟨s5, e5, f5, f5le, s5n, s5r⟩ := vwhc_spec q hq M (xOn O M) (xOn_opt O M).1 _ aft hc
  have sn : ∀ r, (r < 38 ∨ 64 ≤ r) → s5.nat r = tO.nat r := fun r hr => by rw [s5n r hr, an]
  have s5_2 : s5.nat 2 = 0 := by rw [sn 2 (by omega), o2]
  by_cases hV : s5.nat 44 ≤ s5.nat 2
  · 
    have hnV : ¬ M.IsVWHC (xOn O M) (q : ℝ) (2 * (q : ℝ)) := fun h => by have := f5.mpr h; omega
    have hk : j.val < k := j.2
    obtain ⟨tF, eF, hF⟩ := post_cvxOn s5 m k j.val n (tyL L) hk (by rw [sn 1 (by omega), o1])
      (by rw [sn 2 (by omega), o2]) (by rw [sn 3 (by omega), o3]) (by rw [sn 4 (by omega), o4])
      (by rw [sn 5 (by omega), o5]) (by rw [sn 8 (by omega), o8]) (by rw [sn 6 (by omega), o6])
      (by rw [sn 9 (by omega), o9]) (by rw [sn 11 (by omega), o11]) (by rw [sn 16 (by omega), o16])
      (by rw [sn 17 (by omega), o17]) (by rw [sn 19 (by omega), o19])
      (fun l hl => by rw [sn _ (by omega), oty l hl])
      (fun l hl => by simp [tyL, show l < L.length from hl])
    obtain ⟨n', hrun⟩ := run_shape O c1A (c2S q) (sepCode true) F (inMem M j L u) tO tF _
      (vSteps m k + ((m * 26 + 2) + (n * (n * 23 + 17) + 2) + (n * 63 + 40)) + bSteps m n + 2) eO hv
      (Ev.mono (Ev.seq e5 (Ev.yesN hV eF)) (by simp only [vSteps]; omega)) F
      (by simp only [stepsS, stepsA, lenR] at hF1 ⊢; ring_nf at hF1 ⊢; omega)
    refine ⟨_, n', hrun, fun hL => ?_⟩
    simp only [Mem.at_nat]
    rw [if_neg hnV]
    have hrv : ∀ b, b < n →
        s5.real (tyL L b * k + j.val + (64 + (m*k+m) + (lenR m k + 2*n + 1)) + m + m + k)
          = rvL M j L b := fun b hb => by
      have hty : tyL L b < m := by simp [tyL, show b < L.length from hb]
      have : tyL L b * k + j.val < m * k := by
        have : (tyL L b + 1) * k ≤ m * k := Nat.mul_le_mul_right _ hty
        nlinarith
      rw [s5r _ (by omega), ar _ (by omega),
        show tyL L b * k + j.val + (64 + (m*k+m) + (lenR m k + 2*n + 1)) + m + m + k =
        (64 + (m*k+m) + (lenR m k + 2*n + 1)) + (2*m + k + (tyL L b * k + j.val)) by ring,
        ore _ (by simp [lenR]; omega), inMem_real, if_pos (by simp [lenR]; omega)]
      have e : tyL L b = (L[b]'hb).2.val := by simp [tyL, show b < L.length from hb]
      simp only [rvL, dif_pos hb, mrd]
      rw [e, mr_rew M (L[b]'hb).2 j]; simp [show b < L.length from hb]
    have hty' : ∀ b, b < n → tyL L b = tyL' L b := fun _ _ => rfl
    obtain ⟨binj, bsig⟩ := bridge_sig M j L hL
    have hF' := hF (sig M j L)
      (fun a b ha hb h => binj a b ha hb (by
        rwa [cntB_congr _ (rvL M j L) _ (tyL' L) n a ha hrv hty',
          cntB_congr _ (rvL M j L) _ (tyL' L) n b hb hrv hty'] at h))
      (fun c hc => ⟨(bsig c hc).1, by
        rw [cntB_congr _ (rvL M j L) _ (tyL' L) n _ (bsig c hc).1 hrv hty']; exact (bsig c hc).2⟩)
    simp only [hF']
    have hpf : ∀ i : Fin m, pvalOn s5.real (64 + (m*k+m) + (lenR m k + 2*n + 1)) m k j.val i.val =
        M.pOn (xOn O M) i j := by
      intro i
      have hi := i.isLt
      have hik := ik_lt i j
      have g1 : s5.real (64 + (i.val*k + j.val)) = (xOn O M).edge i j := by
        rw [s5r _ (by omega)]; exact hc.xe i j
      have g2 : s5.real (64 + (m*k+m) + (lenR m k + 2*n + 1) + m + m + j.val) = M.onRate j := by
        rw [s5r _ (by omega), show 64 + (m*k+m) + (lenR m k + 2*n + 1) + m + m + j.val =
          64 + (m*k+m) + (lenR m k + 2*n + 1) + (2*m + j.val) by ring]
        exact hc.ga j
      have g3 : s5.real (64 + (m*k + i.val)) = (xOn O M).abandon i := by
        rw [s5r _ (by omega)]; exact hc.xa i
      have g4 : s5.real (64 + (m*k+m) + (lenR m k + 2*n + 1) + m + i.val) = M.patience i := by
        rw [s5r _ (by omega), show 64 + (m*k+m) + (lenR m k + 2*n + 1) + m + i.val =
          64 + (m*k+m) + (lenR m k + 2*n + 1) + (m + i.val) by ring]
        exact hc.mu i
      simp only [pvalOn, g1, g2, g3, g4, Market.pOn]
    have hu : ∀ l, l ≤ ((List.range n).map (fun l => pvalOn s5.real (64 + (m*k+m) + (lenR m k + 2*n + 1))
        m k j.val (tyL L (sig M j L l)))).length →
        s5.real (64 + (m*k+m) + (lenR m k + 2*n + 1) + lenR m k + n + l) = u (L.length + l) := by
      intro l hl
      simp only [List.length_map, List.length_range] at hl
      rw [s5r _ (by omega), show 64 + (m*k+m) + (lenR m k + 2*n + 1) + lenR m k + n + l =
        64 + (m*k+m) + (lenR m k + 2*n + 1) + lenR m k + (n + l) by ring, hcoin _ (by omega)]
    rw [pivotalSample_congr _ _ (fun l => u (L.length + l)) hu]
    exact bridge_out M j L (fun i => M.pOn (xOn O M) i j)
      (fun t => pvalOn s5.real (64 + (m*k+m) + (lenR m k + 2*n + 1)) m k j.val t) hpf _
  · 
    have hV' : M.IsVWHC (xOn O M) (q : ℝ) (2 * (q : ℝ)) := f5.mp (by omega)
    obtain ⟨tF, eF, hF⟩ := bg_spec q M (xOn O M) _ s5
      (hc.frame (fun r hr => s5n r (by omega)) (fun r hr => s5r r hr)) j
      (by rw [sn 5 (by omega), o5]) L u (n + 70*k + 68) (lenR m k) (by rw [sn 6 (by omega), o6])
      (by rw [sn 16 (by omega), o16]) (by rw [sn 11 (by omega), o11]) (by omega)
      (fun r h => by rw [sn _ (by omega), oty r h]; simp [tyL, h])
      (fun r h => by rw [s5r _ (by omega)]; exact hcoin r (by omega))
    obtain ⟨n', hrun⟩ := run_shape O c1A (c2S q) (sepCode true) F (inMem M j L u) tO tF _
      (vSteps m k + ((m * 26 + 2) + (n * (n * 23 + 17) + 2) + (n * 63 + 40)) + bSteps m n + 2) eO hv
      (Ev.mono (Ev.seq e5 (Ev.noN hV eF)) (by simp only [vSteps, bSteps]; omega)) F
      (by simp only [stepsS, stepsA, lenR] at hF1 ⊢; ring_nf at hF1 ⊢; omega)
    refine ⟨_, n', hrun, fun _ => ?_⟩
    simp only [Mem.at_nat]
    rw [if_pos hV']
    exact hF
lemma prog_rule_eqS (q : ℚ) (hq : 0 < q) (O : ConvexOracle) (M : Market m k) (j : Fin k)
    (L : List (ℕ × Fin m)) (u : ℕ → ℝ) (hL : L.Pairwise (fun a b => a.1 < b.1)) :
    programRule O (progS q) [] M j L u =
      if M.IsVWHC (xOn O M) (q : ℝ) (2 * (q : ℝ)) then M.bgRule (xOn O M) (q : ℝ) (2 * (q : ℝ)) j L u
      else M.proposalRule (M.pOn (xOn O M)) j L u := by
  unfold programRule
  have hex : ∃ f, (run O (progS q) f f (decisionInput M [] j L u)).isSome := by
    obtain ⟨t, n, h, -⟩ := s_run q hq O M j L u (max (stepsS m k L.length) (SB m k + 1)) (le_max_left _ _)
      (le_max_right _ _)
    exact ⟨_, by rw [h]; rfl⟩
  rw [dif_pos hex]
  obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
  set F := max (Nat.find hex) (max (stepsS m k L.length) (SB m k + 1)) with hF
  obtain ⟨t, n, hrun, hout⟩ := s_run q hq O M j L u F
    (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h2 := run_mono' O (progS q) F (le_max_left (Nat.find hex) (max (stepsS m k L.length) (SB m k + 1)))
    (run_budget_mono O (progS q) (le_max_left (Nat.find hex) (max (stepsS m k L.length) (SB m k + 1)))
      (Nat.find hex) _ _ hr0)
  rw [hrun] at h2
  rw [hr0, ← h2]
  exact hout hL
lemma poly_boundA (m k n : ℕ) :
    stepsA m k n ≤ 2000 * (m + k + n + 1) ^ 4 ∧ SB m k + 1 ≤ 2000 * (m + k + n + 1) ^ 4 := by
  set T := m + k + n + 1 with hT
  have hm : m ≤ T := by omega
  have hk : k ≤ T := by omega
  have hn : n ≤ T := by omega
  have h1 : 1 ≤ T := by omega
  have h2 : T ≤ T^2 := by nlinarith
  have h3 : T^2 ≤ T^3 := by nlinarith
  have h4 : T^3 ≤ T^4 := by nlinarith
  have s1 : stepsA m k n ≤ stepsA T T T := by unfold stepsA; gcongr
  have s2 : SB m k ≤ SB T T := by unfold SB; gcongr
  constructor
  · refine le_trans s1 ?_
    unfold stepsA; ring_nf; nlinarith
  · refine le_trans (Nat.add_le_add_right s2 1) ?_
    unfold SB; ring_nf; nlinarith
lemma poly_boundS (m k n : ℕ) :
    stepsS m k n ≤ 4000 * (m + k + n + 1) ^ 4 ∧ SB m k + 1 ≤ 4000 * (m + k + n + 1) ^ 4 := by
  obtain ⟨a, b⟩ := poly_boundA m k n
  set T := m + k + n + 1 with hT
  have hm : m ≤ T := by omega
  have hk : k ≤ T := by omega
  have hn : n ≤ T := by omega
  have h1 : 1 ≤ T := by omega
  have h2 : T ≤ T^2 := by nlinarith
  have h3 : T^2 ≤ T^3 := by nlinarith
  have h4 : T^3 ≤ T^4 := by nlinarith
  have hv : vSteps m k ≤ vSteps T T := by unfold vSteps; gcongr
  have hb : bSteps m n ≤ bSteps T T := by unfold bSteps; gcongr
  have hvb : vSteps T T + bSteps T T + 2 ≤ 2000 * T^4 := by
    unfold vSteps bSteps; ring_nf; nlinarith
  constructor
  · unfold stepsS; omega
  · omega
end SBMRam2


