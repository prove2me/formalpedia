-- Prove2me | Definitions.hex_62.hex_6e.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_F
-- name    : SubsetSumPartialMatch_SubsetSum_L28Lib_F
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:01:07.964957+00:00
-- url     : https://prove2.me/theorems/626e86c0-f2e5-587a-8342-931d8f7eedc9
-- title:
--   L28 library F: group loop and bisection
-- statement:
--   The loop over all distinct keys that calls the partial-match decider once per key bucket and remembers a key whose bucket contains a matching pair, and a bisection loop that halves the left range of that bucket $T$ times while preserving the existence of a matching pair, ending with a single left string that has a partner.
--
--   **Formalization Note** Infrastructure for the formal proof of Lemma 2.8 (recovering a solution from surviving records); sorry-free.
-- source:
--   Subset Sum via Partial Match, Lemma 2.8 (proof, p. 14) and Section 2 algorithm description (pp. 11-12)

import Mathlib
import Definitions.hex_bc.hex_ca.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_E


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

/-! ## The loop over the key groups -/

abbrev rE := 74
abbrev rER := 75
abbrev rFK := 76
abbrev rFND := 77

/-- The decision bit of a decision output. -/
noncomputable def dv (p : Prop) : ℤ := (decisionWords p).headI

theorem dw_eq (p : Prop) : decisionWords p = [dv p] := by
  unfold dv decisionWords; rfl

theorem dv_cases (p : Prop) : (dv p = 1 ∧ p) ∨ (dv p = 0 ∧ ¬p) := by
  unfold dv decisionWords; by_cases h : p <;> simp [h]

theorem Aof_congr {σ σ' : St} (h : σ 8 = σ' 8) (b n2 na : ℕ) : Aof σ b n2 na = Aof σ' b n2 na := by
  unfold Aof; rw [h]

theorem Bof_congr {σ σ' : St} (h : σ 9 = σ' 9) (b n2 nb : ℕ) : Bof σ b n2 nb = Bof σ' b n2 nb := by
  unfold Bof; rw [h]

/-- The group `key` restricted to `lo ≤ j < hi` contains a matching pair. -/
def Mt (σ : St) (key lo hi nb n2 L : ℕ) : Prop :=
  ∃ x ∈ Aof σ (key * L + lo * n2) n2 (hi - lo), ∃ y ∈ Bof σ (key * L) n2 nb, Matches x y

def g1 : List Op := [.rd rKEYc rC6 rE, .set rLO 0, .set rTMPd 10, .rd rHI rTMPd rKEYc]
def g2 : List Op := [.sub rTMPc rKEYc rFK, .mul rTMPc rTMPc rRES, .add rFK rFK rTMPc,
  .add rFND rFND rRES]
def grpBody (Q : Program) : Block := opsB g1 ;; mkCall Q ;; opsB g2
def grpLoop (Q : Program) : Block := vFor rE rER rONE (grpBody Q)

abbrev Egrp : List ℕ := [rG, rNF, rNA, rTMPd, rNB, rTMPc, rLEN, rKL, rCB, rCT, rWT, rWP, rDELTA, rT,
  rTR, rA, rX, rRES, rKEYc, rLO, rHI, rFK, rFND, rE, rER]

/-- Invariant of the group loop after `k` groups. -/
def GI (σ₀ : St) (NF0 V : ℕ) (Mk : ℕ → Prop) (ks : ℕ → ℕ) (k : ℕ) (σ : St) : Prop :=
  (∀ t i, t ≠ 1 → t < NF0 → σ t i = σ₀ t i) ∧ (∀ t i, NF0 + k ≤ t → σ t i = 0) ∧
  (∀ r, r ∉ Egrp → σ 1 r = σ₀ 1 r) ∧ σ 1 rNF = NF0 + k ∧
  0 ≤ σ 1 rFND ∧ σ 1 rFND ≤ k ∧ 0 ≤ σ 1 rFK ∧ σ 1 rFK ≤ V ∧
  (0 < σ 1 rFND ↔ ∃ e < k, Mk e) ∧ (0 < σ 1 rFND → ∃ e < k, Mk e ∧ σ 1 rFK = ks e)

section Grp
variable {K : ℕ} {low : ℕ → ℤ}

theorem GI_upd {σ₀ σ : St} {NF0 V k : ℕ} {Mk : ℕ → Prop} {ks : ℕ → ℕ} {r : ℕ} (hr : r = rE ∨ r = rER)
    (hN : 2 ≤ NF0) (v : ℤ) (h : GI σ₀ NF0 V Mk ks k σ) : GI σ₀ NF0 V Mk ks k (vupd σ 1 r v) := by
  obtain ⟨G1, G2, G3, G4, G5, G6, G7, G8, G9, G10⟩ := h
  have rr : ∀ x, x ≠ r → vupd σ 1 r v 1 x = σ 1 x := fun x hx => vupd_reg_ne _ _ _ _ hx
  have nf : rNF ≠ r := by rcases hr with rfl | rfl <;> decide
  have nd : rFND ≠ r := by rcases hr with rfl | rfl <;> decide
  have nk : rFK ≠ r := by rcases hr with rfl | rfl <;> decide
  refine ⟨fun t i ht hl => by rw [vupd_ne_t _ _ _ _ _ _ ht]; exact G1 t i ht hl,
    fun t i hl => ?_, fun x hx => ?_, by rw [rr _ nf]; exact G4, by rw [rr _ nd]; exact G5,
    by rw [rr _ nd]; exact G6, by rw [rr _ nk]; exact G7, by rw [rr _ nk]; exact G8,
    by rw [rr _ nd]; exact G9, by rw [rr _ nd, rr _ nk]; exact G10⟩
  · rw [vupd_apply]; split_ifs with h
    · exact absurd hl (by have := h.1; omega)
    · exact G2 t i hl
  · have : x ≠ r := by rintro rfl; rcases hr with rfl | rfl <;> exact hx (by decide)
    rw [rr _ this]; exact G3 x hx

set_option maxHeartbeats 4000000 in
theorem VT_grpLoop {Q : Program} (hQ : Deterministic Q) (Wb V : ℕ) (σ₀ : St)
    (NK NF0 n2 L : ℕ) (ks ca cb : ℕ → ℕ) (Tc : ℕ → ℝ) (hTc : ∀ e, 0 ≤ Tc e)
    (e0 : σ₀ 1 rE = 0) (eR : σ₀ 1 rER = NK) (eO : σ₀ 1 rONE = 1) (eZ : σ₀ 1 rZERO = 0)
    (eTI : σ₀ 1 rTI = 2) (eTH : σ₀ 1 rTHREE = 3) (e6 : σ₀ 1 rC6 = 6) (eN2 : σ₀ 1 rN2 = n2)
    (eL : σ₀ 1 rL = L) (eNF : σ₀ 1 rNF = NF0) (eFND : σ₀ 1 rFND = 0) (eFK : σ₀ 1 rFK = 0)
    (hN : 20 ≤ NF0) (hK : NF0 + NK < K) (hfz : ∀ t i, NF0 ≤ t → σ₀ t i = 0)
    (hks : ∀ e < NK, σ₀ 6 e = ks e) (hca : ∀ e < NK, σ₀ 10 (ks e) = ca e)
    (hcb : ∀ e < NK, σ₀ 11 (ks e) = cb e)
    (hAc : ∀ e < NK, ∀ u < (ca e - 0) * n2, σ₀ 8 (ks e * L + 0 * n2 + u) = 0 ∨
      σ₀ 8 (ks e * L + 0 * n2 + u) = 1)
    (hBc : ∀ e < NK, ∀ u < cb e * n2, σ₀ 9 (ks e * L + u) = 0 ∨
      σ₀ 9 (ks e * L + u) = 1 ∨ σ₀ 9 (ks e * L + u) = 2)
    (hsz : ∀ e < NK, ca e * n2 ≤ L ∧ cb e * n2 ≤ L ∧ ca e ≤ L ∧ cb e ≤ L ∧ ks e ≤ V ∧
      ks e * L + L ≤ V)
    (hn2L : n2 ≤ L) (hV2 : 4 + 2 * L ≤ V) (hV3 : NF0 + NK + 1 ≤ V) (hV4 : 11 ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb)
    (hPM : ∀ e < NK, Outputs Q blankTape
        (pmWords (Aof σ₀ (ks e * L + 0 * n2) n2 (ca e - 0)) (Bof σ₀ (ks e * L) n2 (cb e)))
        (decisionWords (Mt σ₀ (ks e) 0 (ca e) (cb e) n2 L)) ∧
      CostWithin Q blankTape
        (pmWords (Aof σ₀ (ks e * L + 0 * n2) n2 (ca e - 0)) (Bof σ₀ (ks e * L) n2 (cb e))) (Tc e)) :
    VT K low (grpLoop Q) (fun σ => σ = σ₀)
      (fun _ σ' => GI σ₀ NF0 V (fun e => Mt σ₀ (ks e) 0 (ca e) (cb e) n2 L) ks NK σ' ∧
        σ' 1 rE = NK ∧ σ' 1 rER = 0 ∧ σ' 1 rONE = 1)
      (fun _ => (∑ e ∈ Finset.range NK, (8 * U K Wb + mkCost K Wb (ca e - 0) (cb e) n2 (Tc e))) +
        NK * oFor K Wb + 2 * oFor K Wb) := by
  have hU := U_nonneg (K := K) Wb
  have hO : 0 ≤ oFor K Wb := by unfold oFor; positivity
  have wl : ∀ x : ℤ, 0 ≤ x → x ≤ V → wordLen x ≤ Wb := fun x h0 h1 => wl_le (by omega) hVW
  have wn : ∀ x : ℕ, x ≤ V → wordLen (x : ℤ) ≤ Wb := fun x h => wl _ (by positivity)
    (by exact_mod_cast h)
  set Mk : ℕ → Prop := fun e => Mt σ₀ (ks e) 0 (ca e) (cb e) n2 L with hMk
  unfold grpLoop
  refine (VT_forG (rt := rE) (rr := rER) (r1 := rONE) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) NK Wb
    (fun σs k σ => σs 1 rE = 0 ∧ GI σ₀ NF0 V Mk ks k σ)
    (fun e => 8 * U K Wb + mkCost K Wb (ca e - 0) (cb e) n2 (Tc e))
    (fun e => by unfold mkCost; have := hTc e; positivity) ?_ ?_).conseq ?_ ?_ ?_
  · rintro σs k σ v w ⟨a, b⟩
    exact ⟨a, GI_upd (Or.inr rfl) (by omega) w (GI_upd (Or.inl rfl) (by omega) v b)⟩
  · intro σs k hk
    refine VT_pt ?_
    rintro σ ⟨⟨hs, G⟩, eRk, eEk, eOk⟩
    obtain ⟨G1, G2, G3, G4, G5, G6, G7, G8, G9, G10⟩ := G
    have eE : σ 1 rE = k := by rw [eEk, hs]; simp
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsz k hk
    have gr : ∀ r, r ∉ Egrp → σ 1 r = σ₀ 1 r := G3
    have fr : ∀ t i, t ≠ 1 → t < NF0 → σ t i = σ₀ t i := G1
    have q1 : (1 : ℕ) ≠ NF0 + k := by omega
    refine VT.costc (c := ((g1.length : ℕ) : ℝ) * U K Wb + (mkCost K Wb (ca k - 0) (cb k) n2 (Tc k) +
      ((g2.length : ℕ) : ℝ) * U K Wb)) ?_ (le_of_eq (by simp [g1, g2]; ring))
    refine VT_stepG (VT_ops (K := K) (low := low) Wb g1 (by unfold g1; decide)) ?_
      (fun σ1 hσ1 => ?_)
    · simp only [g1, okOps, Op.ok, Op.sem, vupd_apply]
      norm_num [gr rC6 (by decide), gr rZERO (by decide), e6, eE, fr 6 k (by norm_num) (by omega),
        hks k hk, fr 10 (ks k) (by norm_num) (by omega), hca k hk]
      have w6 : wordLen (6 : ℤ) ≤ Wb := wl _ (by norm_num) (by omega)
      have w0 : wordLen (0 : ℤ) ≤ Wb := wl _ (by norm_num) (by omega)
      have w10 : wordLen (10 : ℤ) ≤ Wb := wl _ (by norm_num) (by omega)
      have wk : wordLen (k : ℤ) ≤ Wb := wn _ (by omega)
      have wks : wordLen (ks k : ℤ) ≤ Wb := wn _ s5
      have wca : wordLen (ca k : ℤ) ≤ Wb := wn _ (by omega)
      and_intros
      all_goals first | omega | assumption
    have f1 : ∀ t, t ≠ 1 → σ1 t = σ t := fun t ht => funext fun i => by
      rw [hσ1]; exact runOps_frame low g1 (by unfold g1; decide) σ ht i
    have r1 : ∀ r, r ∉ [rKEYc, rLO, rTMPd, rHI] → σ1 1 r = σ 1 r := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hσ1]; simp only [g1, runOps, Op.sem, vupd_apply]; simp [hr]
    have k1 : ∀ r, r ∉ Egrp → σ1 1 r = σ₀ 1 r := by
      intro r hr
      have a : r ∉ [rKEYc, rLO, rTMPd, rHI] := by
        intro h; apply hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h <;> simp [h]
      rw [r1 r a, gr r hr]
    have g1K : σ1 1 rKEYc = ks k := by
      rw [hσ1]; simp only [g1, runOps, Op.sem, vupd_apply]
      norm_num [gr rC6 (by decide), e6, eE, fr 6 k (by norm_num) (by omega), hks k hk]
    have g1L : σ1 1 rLO = 0 := by
      rw [hσ1]; simp only [g1, runOps, Op.sem, vupd_apply]; norm_num
    have g1H : σ1 1 rHI = ca k := by
      rw [hσ1]; simp only [g1, runOps, Op.sem, vupd_apply]
      norm_num [gr rC6 (by decide), e6, eE, fr 6 k (by norm_num) (by omega), hks k hk,
        fr 10 (ks k) (by norm_num) (by omega), hca k hk]
    have g1F : σ1 1 rFK = σ 1 rFK := r1 rFK (by decide)
    have g1D : σ1 1 rFND = σ 1 rFND := r1 rFND (by decide)
    have g1E : σ1 1 rE = k := by rw [r1 rE (by decide), eE]
    have g1R : σ1 1 rER = σ 1 rER := r1 rER (by decide)
    have c8 : σ1 8 = σ₀ 8 := funext fun i => by rw [f1 8 (by norm_num), fr 8 i (by norm_num) (by omega)]
    have c9 : σ1 9 = σ₀ 9 := funext fun i => by rw [f1 9 (by norm_num), fr 9 i (by norm_num) (by omega)]
    have hdv := dv_cases (Mk k)
    have hdvw : wordLen (dv (Mk k)) ≤ Wb := by
      rcases hdv with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> exact wl _ (by norm_num) (by omega)
    -- the call
    refine VT_stepG (VT_mkCall (K := K) (low := low) hQ Wb V σ1 (ks k) 0 (ca k) (NF0 + k) n2 L
      (cb k) _ (Tc k) g1K g1L g1H (by rw [r1 rNF (by decide), G4]; push_cast; ring)
      (by rw [k1 rN2 (by decide), eN2]) (by rw [k1 rL (by decide), eL])
      (by rw [k1 rZERO (by decide), eZ]) (by rw [k1 rONE (by decide), eO])
      (by rw [k1 rTI (by decide), eTI]) (by rw [k1 rTHREE (by decide), eTH])
      (Nat.zero_le _) (by omega) (by omega) (by omega)
      (fun i => by rw [f1 _ (by omega)]; exact G2 _ i (by omega))
      (by rw [f1 11 (by norm_num), fr 11 _ (by norm_num) (by omega), hcb k hk])
      (fun u hu => by rw [c8]; exact hAc k hk u hu) (fun u hu => by rw [c9]; exact hBc k hk u hu)
      s1 s2 s3 s4 s5 hn2L s6 hV2 (by omega) hV4 hVW
      (by rw [Aof_congr c8, Bof_congr c9]; exact (hPM k hk).1)
      (by rw [Aof_congr c8, Bof_congr c9]; exact (hPM k hk).2) (dv (Mk k)) (dw_eq _) hdvw) rfl
      (fun σ2 h2 => ?_)
    obtain ⟨qm, hAg, hfq, hout', hres, hnf⟩ := h2
    have r2 : ∀ r, r ∉ Emk → σ2 1 r = σ1 1 r := fun r hr => hAg 1 r q1 (fun _ => hr)
    have f2 : ∀ t, t ≠ 1 → t ≠ NF0 + k → σ2 t = σ1 t := fun t h1 ht => funext fun i =>
      hAg t i ht (fun h => absurd h h1)
    have g2K : σ2 1 rKEYc = ks k := by rw [r2 rKEYc (by decide), g1K]
    have g2F : σ2 1 rFK = σ 1 rFK := by rw [r2 rFK (by decide), g1F]
    have g2D : σ2 1 rFND = σ 1 rFND := by rw [r2 rFND (by decide), g1D]
    have hKF : wordLen ((ks k : ℤ) - σ 1 rFK) ≤ Wb := wl_le (by
      have : (ks k : ℤ) ≤ V := by exact_mod_cast s5
      omega) hVW
    have hKFd : wordLen (((ks k : ℤ) - σ 1 rFK) * dv (Mk k)) ≤ Wb := by
      rcases hdv with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · rw [mul_one]; exact hKF
      · rw [mul_zero]; exact wl _ le_rfl (by omega)
    -- the update of the found key and the count
    refine VT_last (VT_ops (K := K) (low := low) Wb g2 (by unfold g2; decide)) ?_
      (fun σ3 hσ3 => ?_)
    · simp only [g2, okOps, Op.ok, Op.sem, vupd_apply]
      norm_num [g2K, g2F, g2D, hres]
      have wFND : wordLen (σ 1 rFND) ≤ Wb := wl _ G5 (by
        have h1 : ((k + 1 : ℕ) : ℤ) ≤ V := by exact_mod_cast (show k + 1 ≤ V by omega)
        push_cast at h1; linarith)
      refine ⟨⟨wn _ s5, wl _ G7 G8⟩, ⟨hKF, hdvw⟩, ⟨wl _ G7 G8, hKFd⟩, wFND, hdvw⟩
    have f3 : ∀ t, t ≠ 1 → σ3 t = σ2 t := fun t ht => funext fun i => by
      rw [hσ3]; exact runOps_frame low g2 (by unfold g2; decide) σ2 ht i
    have r3 : ∀ r, r ∉ [rTMPc, rFK, rFND] → σ3 1 r = σ2 1 r := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hσ3]; simp only [g2, runOps, Op.sem, vupd_apply]; simp [hr]
    have g3F : σ3 1 rFK = σ 1 rFK + ((ks k : ℤ) - σ 1 rFK) * dv (Mk k) := by
      rw [hσ3]; simp only [g2, runOps, Op.sem, vupd_apply]; norm_num [g2K, g2F, hres]
    have g3D : σ3 1 rFND = σ 1 rFND + dv (Mk k) := by
      rw [hσ3]; simp only [g2, runOps, Op.sem, vupd_apply]; norm_num [g2D, hres]
    have fall : ∀ t i, t ≠ 1 → t ≠ NF0 + k → σ3 t i = σ t i := fun t i h1 ht => by
      rw [f3 t h1, f2 t h1 ht, f1 t h1]
    have rall : ∀ r, r ∉ Egrp → σ3 1 r = σ 1 r := fun r hr => by
      have a1 : r ∉ [rTMPc, rFK, rFND] := fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h <;> simp [h])
      have a2 : r ∉ Emk := fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          simp [h])
      have a3 : r ∉ [rKEYc, rLO, rTMPd, rHI] := fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h <;> simp [h])
      rw [r3 r a1, r2 r a2, r1 r a3]
    refine ⟨⟨hs, fun t i h1 hl => by rw [fall t i h1 (by omega)]; exact G1 t i h1 hl,
      fun t i hl => by rw [fall t i (by omega) (by omega)]; exact G2 t i (by omega),
      fun r hr => by rw [rall r hr]; exact G3 r hr,
      by rw [r3 rNF (by decide), hnf]; push_cast; ring, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by rw [r3 rER (by decide), r2 rER (by decide), r1 rER (by decide)],
      by rw [r3 rE (by decide), r2 rE (by decide), r1 rE (by decide)],
      by rw [rall rONE (by decide), gr rONE (by decide), eO]⟩
    · rw [g3D]; rcases hdv with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
    · rw [g3D]; push_cast; rcases hdv with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
    · rw [g3F]; rcases hdv with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> push_cast <;> linarith
    · have : (ks k : ℤ) ≤ V := by exact_mod_cast s5
      rw [g3F]; rcases hdv with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> push_cast <;> linarith
    · rw [g3D]; rcases hdv with ⟨h, hm⟩ | ⟨h, hm⟩ <;> rw [h]
      · constructor
        · intro _; exact ⟨k, by omega, hm⟩
        · intro _; linarith
      · rw [add_zero, G9]; constructor
        · rintro ⟨e, he, hme⟩; exact ⟨e, by omega, hme⟩
        · rintro ⟨e, he, hme⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
          · exact ⟨e, he, hme⟩
          · exact absurd hme hm
    · rw [g3D, g3F]; rcases hdv with ⟨h, hm⟩ | ⟨h, hm⟩ <;> rw [h]
      · intro _; exact ⟨k, by omega, hm, by ring⟩
      · intro hp
        obtain ⟨e, he, hme, hf⟩ := G10 (by linarith)
        exact ⟨e, by omega, hme, by rw [hf]; ring⟩
  · rintro σ rfl
    refine ⟨⟨e0, fun t i _ _ => rfl, fun t i h => hfz t i (by omega), fun r _ => rfl,
      by rw [eNF]; simp, by rw [eFND], by rw [eFND]; simp, by rw [eFK], by rw [eFK]; positivity,
      by rw [eFND]; simp, by rw [eFND]; simp⟩, eR, eO, by rw [e0], by rw [e0, zero_add]; exact wn _ (by omega),
      wn _ (by omega)⟩
  · rintro σ σ' rfl ⟨⟨-, hG⟩, h1, h2, h3⟩
    exact ⟨hG, by rw [h2, e0]; simp, h1, h3⟩
  · intro _ _; exact le_rfl

end Grp

end L28
end SubsetSumPartialMatch.SubsetSum


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

/-! ## Bisection over the left strings of the found group -/

theorem Mt_split (σ : St) (ky lo mid hi nb n2 L : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (h : Mt σ ky lo hi nb n2 L) : Mt σ ky lo mid nb n2 L ∨ Mt σ ky mid hi nb n2 L := by
  obtain ⟨x, hx, y, hy, hm⟩ := h
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le h2
  unfold Aof at hx
  rw [List.mem_ofFn] at hx
  obtain ⟨⟨j, hj⟩, rfl⟩ := hx
  by_cases hje : j < e
  · left
    refine ⟨_, ?_, y, hy, hm⟩
    unfold Aof; rw [List.mem_ofFn]
    exact ⟨⟨j, by omega⟩, rfl⟩
  · right
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hje)
    refine ⟨_, ?_, y, hy, hm⟩
    unfold Aof; rw [List.mem_ofFn]
    refine ⟨⟨d, by omega⟩, ?_⟩
    funext t
    simp only
    congr 3
    push_cast; ring

theorem Mt_empty (σ : St) (ky lo nb n2 L : ℕ) : ¬ Mt σ ky lo lo nb n2 L := by
  rintro ⟨x, hx, -⟩
  simp [Aof] at hx

abbrev rBL := 78
abbrev rBH := 79
abbrev rBT := 80
abbrev rBTR := 81

def b1 : List Op := [.add rKEYc rFK rZERO, .add rLO rBL rZERO, .add rTMPc rBL rBH, .set rTMPd 2,
  .div rHI rTMPc rTMPd]
def b2 : List Op := [.sub rTMPc rHI rBH, .mul rTMPc rTMPc rRES, .add rBH rBH rTMPc,
  .sub rTMPc rBL rHI, .mul rTMPc rTMPc rRES, .add rBL rHI rTMPc]
def bisBody (Q : Program) : Block := opsB b1 ;; mkCall Q ;; opsB b2
def bisLoop (Q : Program) : Block := vFor rBT rBTR rONE (bisBody Q)

abbrev Ebis : List ℕ := [rG, rNF, rNA, rTMPd, rNB, rTMPc, rLEN, rKL, rCB, rCT, rWT, rWP, rDELTA, rT,
  rTR, rA, rX, rRES, rKEYc, rLO, rHI, rBL, rBH, rBT, rBTR]

def BI (σ₀ : St) (NF0 T ky ca cb n2 L : ℕ) (k : ℕ) (σ : St) : Prop :=
  (∀ t i, t ≠ 1 → t < NF0 → σ t i = σ₀ t i) ∧ (∀ t i, NF0 + k ≤ t → σ t i = 0) ∧
  (∀ r, r ∉ Ebis → σ 1 r = σ₀ 1 r) ∧ σ 1 rNF = NF0 + k ∧
  ∃ lo hi : ℕ, σ 1 rBL = lo ∧ σ 1 rBH = hi ∧ lo < hi ∧ hi ≤ ca ∧ hi - lo ≤ 2 ^ (T - k) ∧
    Mt σ₀ ky lo hi cb n2 L

theorem BI_upd {σ₀ σ : St} {NF0 T ky ca cb n2 L k r : ℕ} (hr : r = rBT ∨ r = rBTR)
    (hN : 2 ≤ NF0) (v : ℤ) (h : BI σ₀ NF0 T ky ca cb n2 L k σ) :
    BI σ₀ NF0 T ky ca cb n2 L k (vupd σ 1 r v) := by
  obtain ⟨G1, G2, G3, G4, lo, hi, h1, h2, h3⟩ := h
  have rr : ∀ x, x ≠ r → vupd σ 1 r v 1 x = σ 1 x := fun x hx => vupd_reg_ne _ _ _ _ hx
  have nf : rNF ≠ r := by rcases hr with rfl | rfl <;> decide
  have nl : rBL ≠ r := by rcases hr with rfl | rfl <;> decide
  have nh : rBH ≠ r := by rcases hr with rfl | rfl <;> decide
  refine ⟨fun t i ht hl => by rw [vupd_ne_t _ _ _ _ _ _ ht]; exact G1 t i ht hl,
    fun t i hl => ?_, fun x hx => ?_, by rw [rr _ nf]; exact G4,
    lo, hi, by rw [rr _ nl]; exact h1, by rw [rr _ nh]; exact h2, h3⟩
  · rw [vupd_apply]; split_ifs with h
    · exact absurd hl (by have := h.1; omega)
    · exact G2 t i hl
  · have : x ≠ r := by rintro rfl; rcases hr with rfl | rfl <;> exact hx (by decide)
    rw [rr _ this]; exact G3 x hx

theorem mkCost_mono {K Wb na na' nb n2 : ℕ} {T T' : ℝ} (h1 : na ≤ na') (h2 : T ≤ T') :
    mkCost K Wb na nb n2 T ≤ mkCost K Wb na' nb n2 T' := by
  have hU := U_nonneg (K := K) Wb
  have hO : 0 ≤ oFor K Wb := by unfold oFor; positivity
  unfold mkCost
  have : ((na * n2 : ℕ) : ℝ) ≤ ((na' * n2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right _ h1
  have h3 : (0 : ℝ) ≤ 200 * (2 * wordLen (K : ℤ) + 20) := by positivity
  nlinarith

section Bis
variable {K : ℕ} {low : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
theorem VT_bisLoop {Q : Program} (hQ : Deterministic Q) (Wb V : ℕ) (σ₀ : St)
    (NF0 T ky ca cb n2 L : ℕ) (Tmax : ℝ) (hTm : 0 ≤ Tmax)
    (e0 : σ₀ 1 rBT = 0) (eR : σ₀ 1 rBTR = T) (eO : σ₀ 1 rONE = 1) (eZ : σ₀ 1 rZERO = 0)
    (eTI : σ₀ 1 rTI = 2) (eTH : σ₀ 1 rTHREE = 3) (eN2 : σ₀ 1 rN2 = n2)
    (eL : σ₀ 1 rL = L) (eNF : σ₀ 1 rNF = NF0) (eFK : σ₀ 1 rFK = ky)
    (hN : 20 ≤ NF0) (hK : NF0 + T < K) (hfz : ∀ t i, NF0 ≤ t → σ₀ t i = 0)
    (hcb : σ₀ 11 ky = cb)
    (hAc : ∀ u < ca * n2, σ₀ 8 (ky * L + u) = 0 ∨ σ₀ 8 (ky * L + u) = 1)
    (hBc : ∀ u < cb * n2, σ₀ 9 (ky * L + u) = 0 ∨ σ₀ 9 (ky * L + u) = 1 ∨ σ₀ 9 (ky * L + u) = 2)
    (s1 : ca * n2 ≤ L) (s2 : cb * n2 ≤ L) (s3 : ca ≤ L) (s4 : cb ≤ L) (s5 : ky ≤ V)
    (s6 : ky * L + L ≤ V)
    (hn2L : n2 ≤ L) (hV2 : 4 + 2 * L ≤ V) (hV3 : NF0 + T + 1 ≤ V) (hV4 : 11 ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb)
    (hPM : ∀ lo hi, lo ≤ hi → hi ≤ ca → Outputs Q blankTape
        (pmWords (Aof σ₀ (ky * L + lo * n2) n2 (hi - lo)) (Bof σ₀ (ky * L) n2 cb))
        (decisionWords (Mt σ₀ ky lo hi cb n2 L)) ∧
      CostWithin Q blankTape
        (pmWords (Aof σ₀ (ky * L + lo * n2) n2 (hi - lo)) (Bof σ₀ (ky * L) n2 cb)) Tmax)
    (hI0 : ∃ lo hi : ℕ, σ₀ 1 rBL = lo ∧ σ₀ 1 rBH = hi ∧ lo < hi ∧ hi ≤ ca ∧ hi - lo ≤ 2 ^ T ∧
      Mt σ₀ ky lo hi cb n2 L) :
    VT K low (bisLoop Q) (fun σ => σ = σ₀)
      (fun _ σ' => BI σ₀ NF0 T ky ca cb n2 L T σ' ∧ σ' 1 rBT = T ∧ σ' 1 rBTR = 0 ∧ σ' 1 rONE = 1)
      (fun _ => T * ((11 * U K Wb + mkCost K Wb ca cb n2 Tmax) + oFor K Wb) + 2 * oFor K Wb) := by
  have hU := U_nonneg (K := K) Wb
  have hO : 0 ≤ oFor K Wb := by unfold oFor; positivity
  have wl : ∀ x : ℤ, 0 ≤ x → x ≤ V → wordLen x ≤ Wb := fun x h0 h1 => wl_le (by omega) hVW
  have wn : ∀ x : ℕ, x ≤ V → wordLen (x : ℤ) ≤ Wb := fun x h => wl _ (by positivity)
    (by exact_mod_cast h)
  unfold bisLoop
  refine (VT_for (rt := rBT) (rr := rBTR) (r1 := rONE) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) T Wb
    (fun σs k σ => σs 1 rBT = 0 ∧ BI σ₀ NF0 T ky ca cb n2 L k σ)
    (11 * U K Wb + mkCost K Wb ca cb n2 Tmax)
    (by unfold mkCost; positivity) ?_ ?_).conseq ?_ ?_ ?_
  · rintro σs k σ v w ⟨a, b⟩
    exact ⟨a, BI_upd (Or.inr rfl) (by omega) w (BI_upd (Or.inl rfl) (by omega) v b)⟩
  · intro σs k hk
    refine VT_pt ?_
    rintro σ ⟨⟨hs, G⟩, eRk, eEk, eOk⟩
    obtain ⟨G1, G2, G3, G4, lo, hi, hlo, hhi, hlh, hhc, hsz, hM⟩ := G
    have gr : ∀ r, r ∉ Ebis → σ 1 r = σ₀ 1 r := G3
    have q1 : (1 : ℕ) ≠ NF0 + k := by omega
    set mid := (lo + hi) / 2 with hmid
    have hm1 : lo ≤ mid := by omega
    have hm2 : mid < hi := by omega
    have hmc : mid ≤ ca := by omega
    have hmidz : ((lo : ℤ) + hi) / 2 = (mid : ℤ) := by rw [hmid]; push_cast; omega
    have wlo : wordLen (lo : ℤ) ≤ Wb := wn _ (by omega)
    have whi : wordLen (hi : ℤ) ≤ Wb := wn _ (by omega)
    have wlh : wordLen ((lo : ℤ) + hi) ≤ Wb := wl _ (by positivity) (by
      have : lo + hi ≤ V := by omega
      exact_mod_cast this)
    have wky : wordLen (ky : ℤ) ≤ Wb := wn _ s5
    have w0 : wordLen (0 : ℤ) ≤ Wb := wl _ (by norm_num) (by omega)
    have w2 : wordLen (2 : ℤ) ≤ Wb := wl _ (by norm_num) (by omega)
    refine VT.costc (c := ((b1.length : ℕ) : ℝ) * U K Wb + (mkCost K Wb (mid - lo) cb n2 Tmax +
      ((b2.length : ℕ) : ℝ) * U K Wb)) ?_ (by
        have := mkCost_mono (K := K) (Wb := Wb) (nb := cb) (n2 := n2) (show mid - lo ≤ ca by omega)
          (le_refl Tmax)
        simp [b1, b2]; linarith)
    refine VT_stepG (VT_ops (K := K) (low := low) Wb b1 (by unfold b1; decide)) ?_
      (fun σ1 hσ1 => ?_)
    · simp only [b1, okOps, Op.ok, Op.sem, vupd_apply]
      norm_num [gr rFK (by decide), gr rZERO (by decide), eFK, eZ, hlo, hhi]
      and_intros
      all_goals first | omega | assumption
    have f1 : ∀ t, t ≠ 1 → σ1 t = σ t := fun t ht => funext fun i => by
      rw [hσ1]; exact runOps_frame low b1 (by unfold b1; decide) σ ht i
    have r1 : ∀ r, r ∉ [rKEYc, rLO, rTMPc, rTMPd, rHI] → σ1 1 r = σ 1 r := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hσ1]; simp only [b1, runOps, Op.sem, vupd_apply]; simp [hr]
    have k1 : ∀ r, r ∉ Ebis → σ1 1 r = σ₀ 1 r := by
      intro r hr
      have a : r ∉ [rKEYc, rLO, rTMPc, rTMPd, rHI] := by
        intro h; apply hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h | h <;> simp [h]
      rw [r1 r a, gr r hr]
    have g1K : σ1 1 rKEYc = ky := by
      rw [hσ1]; simp only [b1, runOps, Op.sem, vupd_apply]
      norm_num [gr rFK (by decide), gr rZERO (by decide), eFK, eZ]
    have g1L : σ1 1 rLO = lo := by
      rw [hσ1]; simp only [b1, runOps, Op.sem, vupd_apply]
      norm_num [gr rZERO (by decide), eZ, hlo]
    have g1H : σ1 1 rHI = mid := by
      rw [hσ1]; simp only [b1, runOps, Op.sem, vupd_apply]
      norm_num [hlo, hhi]; exact hmidz
    have g1BL : σ1 1 rBL = lo := by rw [r1 rBL (by decide), hlo]
    have g1BH : σ1 1 rBH = hi := by rw [r1 rBH (by decide), hhi]
    have c8 : σ1 8 = σ₀ 8 := funext fun i => by rw [f1 8 (by norm_num), G1 8 i (by norm_num) (by omega)]
    have c9 : σ1 9 = σ₀ 9 := funext fun i => by rw [f1 9 (by norm_num), G1 9 i (by norm_num) (by omega)]
    have hdv := dv_cases (Mt σ₀ ky lo mid cb n2 L)
    have hdvw : wordLen (dv (Mt σ₀ ky lo mid cb n2 L)) ≤ Wb := by
      rcases hdv with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> exact wl _ (by norm_num) (by omega)
    have hmn : mid * n2 ≤ ca * n2 := Nat.mul_le_mul_right _ hmc
    have hsub : (mid - lo) * n2 + lo * n2 = mid * n2 := by
      rw [← add_mul, Nat.sub_add_cancel hm1]
    refine VT_stepG (VT_mkCall (K := K) (low := low) hQ Wb V σ1 ky lo mid (NF0 + k) n2 L
      cb _ Tmax g1K g1L g1H (by rw [r1 rNF (by decide), G4]; push_cast; ring)
      (by rw [k1 rN2 (by decide), eN2]) (by rw [k1 rL (by decide), eL])
      (by rw [k1 rZERO (by decide), eZ]) (by rw [k1 rONE (by decide), eO])
      (by rw [k1 rTI (by decide), eTI]) (by rw [k1 rTHREE (by decide), eTH])
      hm1 (by omega) (by omega) (by omega)
      (fun i => by rw [f1 _ (by omega)]; exact G2 _ i (by omega))
      (by rw [f1 11 (by norm_num), G1 11 _ (by norm_num) (by omega), hcb])
      (fun u hu => by rw [c8, add_assoc]; exact hAc _ (by nlinarith))
      (fun u hu => by rw [c9]; exact hBc u hu)
      (by omega) s2 (by omega) s4 s5 hn2L s6 hV2 (by omega) hV4 hVW
      (by rw [Aof_congr c8, Bof_congr c9]; exact (hPM lo mid hm1 hmc).1)
      (by rw [Aof_congr c8, Bof_congr c9]; exact (hPM lo mid hm1 hmc).2) _ (dw_eq _) hdvw) rfl
      (fun σ2 h2 => ?_)
    obtain ⟨qm, hAg, hfq, hout', hres, hnf⟩ := h2
    have r2 : ∀ r, r ∉ Emk → σ2 1 r = σ1 1 r := fun r hr => hAg 1 r q1 (fun _ => hr)
    have f2 : ∀ t, t ≠ 1 → t ≠ NF0 + k → σ2 t = σ1 t := fun t h1 ht => funext fun i =>
      hAg t i ht (fun h => absurd h h1)
    have g2H : σ2 1 rHI = mid := by rw [r2 rHI (by decide), g1H]
    have g2BL : σ2 1 rBL = lo := by rw [r2 rBL (by decide), g1BL]
    have g2BH : σ2 1 rBH = hi := by rw [r2 rBH (by decide), g1BH]
    have wmid : wordLen (mid : ℤ) ≤ Wb := wn _ (by omega)
    have wA : wordLen ((mid : ℤ) - hi) ≤ Wb := wl_le (by omega) hVW
    have wB : wordLen ((lo : ℤ) - mid) ≤ Wb := wl_le (by omega) hVW
    have wA' : wordLen (((mid : ℤ) - hi) * dv (Mt σ₀ ky lo mid cb n2 L)) ≤ Wb := by
      rcases hdv with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · rw [mul_one]; exact wA
      · rw [mul_zero]; exact w0
    have wB' : wordLen (((lo : ℤ) - mid) * dv (Mt σ₀ ky lo mid cb n2 L)) ≤ Wb := by
      rcases hdv with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · rw [mul_one]; exact wB
      · rw [mul_zero]; exact w0
    refine VT_last (VT_ops (K := K) (low := low) Wb b2 (by unfold b2; decide)) ?_
      (fun σ3 hσ3 => ?_)
    · simp only [b2, okOps, Op.ok, Op.sem, vupd_apply]
      norm_num [g2H, g2BL, g2BH, hres]
      and_intros
      all_goals first | omega | assumption
    have f3 : ∀ t, t ≠ 1 → σ3 t = σ2 t := fun t ht => funext fun i => by
      rw [hσ3]; exact runOps_frame low b2 (by unfold b2; decide) σ2 ht i
    have r3 : ∀ r, r ∉ [rTMPc, rBH, rBL] → σ3 1 r = σ2 1 r := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hσ3]; simp only [b2, runOps, Op.sem, vupd_apply]; simp [hr]
    have g3H : σ3 1 rBH = hi + ((mid : ℤ) - hi) * dv (Mt σ₀ ky lo mid cb n2 L) := by
      rw [hσ3]; simp only [b2, runOps, Op.sem, vupd_apply]; norm_num [g2H, g2BH, hres]
    have g3L : σ3 1 rBL = mid + ((lo : ℤ) - mid) * dv (Mt σ₀ ky lo mid cb n2 L) := by
      rw [hσ3]; simp only [b2, runOps, Op.sem, vupd_apply]; norm_num [g2H, g2BL, hres]
    have fall : ∀ t i, t ≠ 1 → t ≠ NF0 + k → σ3 t i = σ t i := fun t i h1 ht => by
      rw [f3 t h1, f2 t h1 ht, f1 t h1]
    have rall : ∀ r, r ∉ Ebis → σ3 1 r = σ 1 r := fun r hr => by
      have a1 : r ∉ [rTMPc, rBH, rBL] := fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h <;> simp [h])
      have a2 : r ∉ Emk := fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          simp [h])
      have a3 : r ∉ [rKEYc, rLO, rTMPc, rTMPd, rHI] := fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h | h <;> simp [h])
      rw [r3 r a1, r2 r a2, r1 r a3]
    have hP : 2 ^ (T - k) = 2 * 2 ^ (T - (k + 1)) := by
      rw [← pow_succ']; congr 1; omega
    refine ⟨⟨hs, fun t i h1 hl => by rw [fall t i h1 (by omega)]; exact G1 t i h1 hl,
      fun t i hl => by rw [fall t i (by omega) (by omega)]; exact G2 t i (by omega),
      fun r hr => by rw [rall r hr]; exact G3 r hr,
      by rw [r3 rNF (by decide), hnf]; push_cast; ring, ?_⟩,
      by rw [r3 rBTR (by decide), r2 rBTR (by decide), r1 rBTR (by decide)],
      by rw [r3 rBT (by decide), r2 rBT (by decide), r1 rBT (by decide)],
      by rw [rall rONE (by decide), gr rONE (by decide), eO]⟩
    rcases hdv with ⟨h, hm⟩ | ⟨h, hm⟩
    · have hlm : lo < mid := by
        by_contra hc
        have : mid = lo := by omega
        rw [this] at hm; exact Mt_empty _ _ _ _ _ _ hm
      refine ⟨lo, mid, by rw [g3L, h]; ring, by rw [g3H, h]; ring, hlm, hmc, by omega, hm⟩
    · refine ⟨mid, hi, by rw [g3L, h]; ring, by rw [g3H, h]; ring, hm2, hhc, by omega,
        (Mt_split σ₀ ky lo mid hi cb n2 L hm1 hm2.le hM).resolve_left hm⟩
  · rintro σ rfl
    obtain ⟨lo, hi, h1, h2, h3⟩ := hI0
    refine ⟨⟨e0, fun t i _ _ => rfl, fun t i h => hfz t i (by omega), fun r _ => rfl,
      by rw [eNF]; simp, lo, hi, h1, h2, by simpa using h3⟩, eR, eO, by rw [e0],
      by rw [e0, zero_add]; exact wn _ (by omega), wn _ (by omega)⟩
  · rintro σ σ' rfl ⟨⟨-, hG⟩, h1, h2, h3⟩
    exact ⟨hG, by rw [h2, e0]; simp, h1, h3⟩
  · intro _ _; exact le_rfl

end Bis

end L28
end SubsetSumPartialMatch.SubsetSum


