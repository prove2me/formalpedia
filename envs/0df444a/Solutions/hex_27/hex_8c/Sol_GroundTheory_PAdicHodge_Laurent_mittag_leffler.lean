-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.mittag_leffler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:18.586126+00:00
-- url     : https://prove2.me/submissions/6e0d5e33-dc08-4e72-a403-03fbd57002cb

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
import Theorems.hex_5a.hex_9b.Thm_GroundTheory_PAdicHodge_Laurent_weight_le_max
import Theorems.hex_4a.hex_f6.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_tail_le
import Theorems.hex_68.hex_ea.Thm_GroundTheory_PAdicHodge_Laurent_convergesAt_trunc_Icc
import Theorems.hex_00.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_tailM_spec
import Theorems.hex_bd.hex_9c.Thm_GroundTheory_PAdicHodge_Laurent_ring_identities
import Theorems.hex_68.hex_4d.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_convergesAt_of_eventually
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_96.hex_1c.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_gaussNorm_sub_le
import Theorems.hex_f2.hex_f4.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_add_le
import Theorems.hex_e8.hex_83.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_eq_zero_iff
import Theorems.hex_ff.hex_2a.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_neg
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_f8.hex_b6.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_sub_le
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {r : ℝ} {s : ℕ → ℝ} {f g : ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hr : 0 < r) (hs0 : r ≤ s 0) (hmono : Monotone s) (hs1 : ∀ k, s k < 1)
    (hlim : ∀ ρ < 1, ∃ k, ρ ≤ s k)
    (hf : ∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt f ρ) (hg : ∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt g ρ)
    (hloc : ∀ k, ∃ a b : ℤ → K, (∀ ρ, r ≤ ρ → ρ ≤ s k → ConvergesAt a ρ ∧ ConvergesAt b ρ) ∧
      cmul a f + cmul b g = Pi.single 0 1) :
    ∃ a b : ℤ → K, (∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt a ρ ∧ ConvergesAt b ρ) ∧
      cmul a f + cmul b g = Pi.single 0 1 := by
  choose a₀ b₀ hab₀ hid₀ using hloc
  have hrs : ∀ k, r ≤ s k := fun k => hs0.trans (hmono (Nat.zero_le k))
  have pos : ∀ ρ, r ≤ ρ → 0 < ρ := fun ρ h => hr.trans_le h
  have fconv : ∀ k ρ, r ≤ ρ → ρ ≤ s k → ConvergesAt f ρ := fun k ρ h1 h2 =>
    hf ρ h1 (h2.trans_lt (hs1 k))
  have gconv : ∀ k ρ, r ≤ ρ → ρ ≤ s k → ConvergesAt g ρ := fun k ρ h1 h2 =>
    hg ρ h1 (h2.trans_lt (hs1 k))

  let C : ℕ → ℝ := fun k => 1 + gaussNorm f r + gaussNorm f (s (k - 1)) + gaussNorm g r +
    gaussNorm g (s (k - 1))
  have gf0 : ∀ k, 0 ≤ gaussNorm f (s k) := fun k => gaussNorm_nonneg (pos _ (hrs k))
  have gg0 : ∀ k, 0 ≤ gaussNorm g (s k) := fun k => gaussNorm_nonneg (pos _ (hrs k))
  have gfr : 0 ≤ gaussNorm f r := gaussNorm_nonneg hr
  have ggr : 0 ≤ gaussNorm g r := gaussNorm_nonneg hr
  have hC : ∀ k, 1 ≤ C k := fun k => by
    have := gf0 (k - 1); have := gg0 (k - 1)
    simp only [C]; linarith
  let ε : ℕ → ℝ := fun k => (1 / 2) ^ k / C k
  have hε : ∀ k, 0 < ε k := fun k => div_pos (by positivity) (by linarith [hC k])
  let step : ℕ → (ℤ → K) × (ℤ → K) → (ℤ → K) × (ℤ → K) := fun k AB =>
    let c := cmul AB.2 (a₀ (k + 1) - AB.1) - cmul AB.1 (b₀ (k + 1) - AB.2)
    let c' := trunc c (Set.Icc (-(tailM c r (s (k - 1)) (ε k) : ℤ))
      (tailM c r (s (k - 1)) (ε k)))
    (a₀ (k + 1) - cmul c' g, b₀ (k + 1) + cmul c' f)
  let seq : ℕ → (ℤ → K) × (ℤ → K) := fun k => Nat.rec (a₀ 0, b₀ 0) step k
  have seq_succ : ∀ k, seq (k + 1) = step k (seq k) := fun k => rfl

  have inv : ∀ k, (∀ ρ, r ≤ ρ → ρ ≤ s k → ConvergesAt (seq k).1 ρ ∧ ConvergesAt (seq k).2 ρ) ∧
      cmul (seq k).1 f + cmul (seq k).2 g = Pi.single 0 1 := by
    intro k
    induction k with
    | zero => exact ⟨hab₀ 0, hid₀ 0⟩
    | succ k ih =>
      rw [seq_succ]
      set c := cmul (seq k).2 (a₀ (k + 1) - (seq k).1) - cmul (seq k).1 (b₀ (k + 1) - (seq k).2)
      set M := tailM c r (s (k - 1)) (ε k)
      have hc' : ∀ ρ, ConvergesAt (trunc c (Set.Icc (-(M : ℤ)) M)) ρ := fun ρ =>
        convergesAt_trunc_Icc c M ρ
      refine ⟨fun ρ h1 h2 => ⟨?_, ?_⟩, ?_⟩
      · exact ((hab₀ (k + 1) ρ h1 h2).1).sub (pos ρ h1)
          ((hc' ρ).cmul (pos ρ h1) (gconv _ ρ h1 h2))
      · exact ((hab₀ (k + 1) ρ h1 h2).2).add (pos ρ h1)
          ((hc' ρ).cmul (pos ρ h1) (fconv _ ρ h1 h2))
      · haveI : Fact (∃ ρ ∈ Set.Icc r (s (k + 1)), 0 < ρ) := ⟨⟨r, ⟨le_rfl, hrs _⟩, hr⟩⟩
        let I := Set.Icc r (s (k + 1))
        have cv : ∀ x : ℤ → K, (∀ ρ, r ≤ ρ → ρ ≤ s (k + 1) → ConvergesAt x ρ) →
            ∀ ρ ∈ I, 0 < ρ → ConvergesAt x ρ := fun x hx ρ hρ _ => hx ρ hρ.1 hρ.2
        let ea : AnnulusRing K I := ⟨a₀ (k + 1), cv _ fun ρ h1 h2 => (hab₀ _ ρ h1 h2).1⟩
        let eb : AnnulusRing K I := ⟨b₀ (k + 1), cv _ fun ρ h1 h2 => (hab₀ _ ρ h1 h2).2⟩
        let ef : AnnulusRing K I := ⟨f, cv _ (fconv _)⟩
        let eg : AnnulusRing K I := ⟨g, cv _ (gconv _)⟩
        let ec : AnnulusRing K I := ⟨trunc c (Set.Icc (-(M : ℤ)) M), cv _ fun ρ _ _ => hc' ρ⟩
        have k2 : ea * ef + eb * eg = 1 := AnnulusRing.ext (hid₀ (k + 1))
        have : (ea - ec * eg) * ef + (eb + ec * ef) * eg = 1 := by linear_combination k2
        exact congrArg AnnulusRing.coeff this

  have small : ∀ k ρ, (ρ = r ∨ ρ = s (k - 1)) →
      gaussNorm ((seq (k + 1)).1 - (seq k).1) ρ ≤ (1 / 2) ^ k ∧
      gaussNorm ((seq (k + 1)).2 - (seq k).2) ρ ≤ (1 / 2) ^ k := by
    intro k ρ hρ
    have hρr : r ≤ ρ := by rcases hρ with rfl | rfl; exacts [le_rfl, hrs _]
    have hρk : ρ ≤ s k := by
      rcases hρ with rfl | rfl; exacts [hrs k, hmono (Nat.sub_le k 1)]
    have hρ0 := pos ρ hρr
    rw [seq_succ]
    set c := cmul (seq k).2 (a₀ (k + 1) - (seq k).1) - cmul (seq k).1 (b₀ (k + 1) - (seq k).2)
      with hcdef
    set M := tailM c r (s (k - 1)) (ε k)
    set c' := trunc c (Set.Icc (-(M : ℤ)) M)
    have hsk : s k ≤ s (k + 1) := hmono (Nat.le_succ k)
    have cvk : ∀ ρ, r ≤ ρ → ρ ≤ s k → ConvergesAt c ρ := fun ρ h1 h2 => by
      have h0 := pos ρ h1
      obtain ⟨iA, iB⟩ := (inv k).1 ρ h1 h2
      obtain ⟨ja, jb⟩ := hab₀ (k + 1) ρ h1 (h2.trans hsk)
      exact (iB.cmul h0 (ja.sub h0 iA)).sub h0 (iA.cmul h0 (jb.sub h0 iB))
    haveI : Fact (∃ ρ ∈ Set.Icc r (s k), 0 < ρ) := ⟨⟨r, ⟨le_rfl, hrs _⟩, hr⟩⟩
    obtain ⟨e1, e2⟩ := ring_identities (I := Set.Icc r (s k)) (c' := c')
      (fun ρ hρ _ => ((inv k).1 ρ hρ.1 hρ.2).1) (fun ρ hρ _ => ((inv k).1 ρ hρ.1 hρ.2).2)
      (fun ρ hρ _ => (hab₀ (k + 1) ρ hρ.1 (hρ.2.trans hsk)).1)
      (fun ρ hρ _ => (hab₀ (k + 1) ρ hρ.1 (hρ.2.trans hsk)).2)
      (fun ρ hρ _ => fconv k ρ hρ.1 hρ.2) (fun ρ hρ _ => gconv k ρ hρ.1 hρ.2)
      (fun ρ hρ _ => cvk ρ hρ.1 hρ.2) (fun ρ _ _ => convergesAt_trunc_Icc c M ρ)
      (inv k).2 (hid₀ (k + 1)) hcdef
    have hcc' : ConvergesAt (c - c') ρ := (cvk ρ hρr hρk).sub hρ0 (convergesAt_trunc_Icc c M ρ)
    have htail : gaussNorm (c - c') ρ ≤ ε k := by
      have hspec := tailM_spec (cvk r le_rfl (hrs k)) (cvk (s (k - 1)) (hrs _)
        (hmono (Nat.sub_le k 1))) (hε k)
      refine gaussNorm_tail_le hρ0 (hε k).le fun n hn => ?_
      rcases hρ with rfl | rfl
      · exact (hspec n hn).1
      · exact (hspec n hn).2
    have hgC : gaussNorm g ρ ≤ C k := by
      rcases hρ with rfl | rfl <;> simp only [C] <;> linarith [gf0 (k - 1), gg0 (k - 1)]
    have hfC : gaussNorm f ρ ≤ C k := by
      rcases hρ with rfl | rfl <;> simp only [C] <;> linarith [gf0 (k - 1), gg0 (k - 1)]
    have hεC : ε k * C k = (1 / 2) ^ k := div_mul_cancel₀ _ (by linarith [hC k])
    have hεpos := (hε k).le
    refine ⟨?_, ?_⟩
    · change gaussNorm ((a₀ (k + 1) - cmul c' g) - (seq k).1) ρ ≤ _
      rw [e1]
      calc gaussNorm (cmul (c - c') g) ρ ≤ gaussNorm (c - c') ρ * gaussNorm g ρ :=
            gaussNorm_cmul_le hρ0 hcc' (gconv k ρ hρr hρk)
        _ ≤ ε k * C k := mul_le_mul htail hgC (gaussNorm_nonneg hρ0) hεpos
        _ = _ := hεC
    · change gaussNorm ((b₀ (k + 1) + cmul c' f) - (seq k).2) ρ ≤ _
      rw [e2, gaussNorm_neg]
      calc gaussNorm (cmul (c - c') f) ρ ≤ gaussNorm (c - c') ρ * gaussNorm f ρ :=
            gaussNorm_cmul_le hρ0 hcc' (fconv k ρ hρr hρk)
        _ ≤ ε k * C k := mul_le_mul htail hfC (gaussNorm_nonneg hρ0) hεpos
        _ = _ := hεC

  let xA : ℕ → ℤ → K := fun k => (seq k).1
  let xB : ℕ → ℤ → K := fun k => (seq k).2
  have cauchy : ∀ m ρ, r ≤ ρ → ρ ≤ s m → UCauchy xA ρ ∧ UCauchy xB ρ := by
    intro m ρ h1 h2
    have hρ0 := pos ρ h1
    have key : ∀ j, m + 1 ≤ j → ∀ n,
        ‖xA (j + 1) n - xA j n‖ * ρ ^ n ≤ (1 / 2) ^ j ∧
        ‖xB (j + 1) n - xB j n‖ * ρ ^ n ≤ (1 / 2) ^ j := by
      intro j hj n
      have hmj : s m ≤ s (j - 1) := hmono (by omega)
      have hcv : ∀ ρ', r ≤ ρ' → ρ' ≤ s j → ConvergesAt (xA (j + 1) - xA j) ρ' ∧
          ConvergesAt (xB (j + 1) - xB j) ρ' := fun ρ' g1 g2 => by
        have h0 := pos ρ' g1
        obtain ⟨u1, u2⟩ := (inv (j + 1)).1 ρ' g1 (g2.trans (hmono (Nat.le_succ j)))
        obtain ⟨v1, v2⟩ := (inv j).1 ρ' g1 g2
        exact ⟨u1.sub h0 v1, u2.sub h0 v2⟩
      have hsj : s (j - 1) ≤ s j := hmono (Nat.sub_le j 1)
      obtain ⟨sr1, sr2⟩ := small j r (Or.inl rfl)
      obtain ⟨ss1, ss2⟩ := small j (s (j - 1)) (Or.inr rfl)
      constructor
      · refine (weight_le_max hr h1 (h2.trans hmj) _ n).trans (max_le ?_ ?_)
        · exact ((hcv r le_rfl (hrs j)).1.le_gaussNorm n).trans sr1
        · exact ((hcv _ (hrs _) hsj).1.le_gaussNorm n).trans ss1
      · refine (weight_le_max hr h1 (h2.trans hmj) _ n).trans (max_le ?_ ?_)
        · exact ((hcv r le_rfl (hrs j)).2.le_gaussNorm n).trans sr2
        · exact ((hcv _ (hrs _) hsj).2.le_gaussNorm n).trans ss2
    have hpow : ∀ e > (0 : ℝ), ∃ K₀, ∀ j ≥ K₀, m + 1 ≤ j ∧ (1 / 2 : ℝ) ^ j ≤ e := by
      intro e he
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨max N (m + 1), fun j hj => ⟨(le_max_right _ _).trans hj, ?_⟩⟩
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) ((le_max_left _ _).trans hj)).trans
        hN.le
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · obtain ⟨K₀, hK⟩ := hpow e he
      exact ⟨K₀, fun j hj n => ((key j (hK j hj).1 n).1).trans (hK j hj).2⟩
    · obtain ⟨K₀, hK⟩ := hpow e he
      exact ⟨K₀, fun j hj n => ((key j (hK j hj).1 n).2).trans (hK j hj).2⟩

  have limconv : ∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt (limSeq xA) ρ ∧ ConvergesAt (limSeq xB) ρ := by
    intro ρ h1 h2
    obtain ⟨m, hm⟩ := hlim ρ h2
    obtain ⟨cA, cB⟩ := cauchy m ρ h1 hm
    have ev : ∀ k ≥ m, ConvergesAt (xA k) ρ ∧ ConvergesAt (xB k) ρ := fun k hk =>
      (inv k).1 ρ h1 (hm.trans (hmono hk))
    exact ⟨cA.convergesAt_of_eventually (pos ρ h1) (K₁ := m) fun k hk => (ev k hk).1,
      cB.convergesAt_of_eventually (pos ρ h1) (K₁ := m) fun k hk => (ev k hk).2⟩
  refine ⟨limSeq xA, limSeq xB, limconv, ?_⟩

  obtain ⟨cA, cB⟩ := cauchy 0 r le_rfl (hrs 0)
  set D := cmul (limSeq xA) f + cmul (limSeq xB) g - Pi.single 0 1 with hD
  have hDc : ConvergesAt D r := by
    obtain ⟨l1, l2⟩ := limconv r le_rfl ((hrs 0).trans_lt (hs1 0))
    exact ((l1.cmul hr (hf r le_rfl ((hrs 0).trans_lt (hs1 0)))).add hr
      (l2.cmul hr (hg r le_rfl ((hrs 0).trans_lt (hs1 0))))).sub hr (convergesAt_single 0 1 r)
  have hbound : ∀ e > (0 : ℝ), gaussNorm D r ≤ e := by
    intro e he
    set G := 1 + gaussNorm f r + gaussNorm g r
    have hG : 0 < G := by simp only [G]; linarith
    obtain ⟨K₁, hK₁⟩ := cA.gaussNorm_sub_le hr (div_pos he hG)
    obtain ⟨K₂, hK₂⟩ := cB.gaussNorm_sub_le hr (div_pos he hG)
    set k := max K₁ K₂
    haveI : Fact (∃ ρ ∈ Set.Icc r (s 0), 0 < ρ) := ⟨⟨r, ⟨le_rfl, hrs _⟩, hr⟩⟩
    let I := Set.Icc r (s 0)
    have cv0 : ∀ x : ℤ → K, (∀ ρ, r ≤ ρ → ρ ≤ s 0 → ConvergesAt x ρ) →
        ∀ ρ ∈ I, 0 < ρ → ConvergesAt x ρ := fun x hx ρ hρ _ => hx ρ hρ.1 hρ.2
    let eA : AnnulusRing K I := ⟨limSeq xA, cv0 _ fun ρ h1 h2 =>
      (limconv ρ h1 (h2.trans_lt (hs1 0))).1⟩
    let eB : AnnulusRing K I := ⟨limSeq xB, cv0 _ fun ρ h1 h2 =>
      (limconv ρ h1 (h2.trans_lt (hs1 0))).2⟩
    let eAk : AnnulusRing K I := ⟨xA k, cv0 _ fun ρ h1 h2 =>
      ((inv k).1 ρ h1 (h2.trans (hmono (Nat.zero_le k)))).1⟩
    let eBk : AnnulusRing K I := ⟨xB k, cv0 _ fun ρ h1 h2 =>
      ((inv k).1 ρ h1 (h2.trans (hmono (Nat.zero_le k)))).2⟩
    let ef : AnnulusRing K I := ⟨f, cv0 _ (fconv 0)⟩
    let eg : AnnulusRing K I := ⟨g, cv0 _ (gconv 0)⟩
    have k1 : eAk * ef + eBk * eg = 1 := AnnulusRing.ext (inv k).2
    have iden : eA * ef + eB * eg - 1 = (eA - eAk) * ef + (eB - eBk) * eg := by
      linear_combination k1
    have hDeq : D = cmul (limSeq xA - xA k) f + cmul (limSeq xB - xB k) g :=
      congrArg AnnulusRing.coeff iden
    have hconvA := (limconv r le_rfl ((hrs 0).trans_lt (hs1 0))).1.sub hr
      ((inv k).1 r le_rfl (hrs k)).1
    have hconvB := (limconv r le_rfl ((hrs 0).trans_lt (hs1 0))).2.sub hr
      ((inv k).1 r le_rfl (hrs k)).2
    have hfr := hf r le_rfl ((hrs 0).trans_lt (hs1 0))
    have hgr := hg r le_rfl ((hrs 0).trans_lt (hs1 0))
    rw [hDeq]
    refine (gaussNorm_add_le hr (hconvA.cmul hr hfr) (hconvB.cmul hr hgr)).trans (max_le ?_ ?_)
    · refine (gaussNorm_cmul_le hr hconvA hfr).trans ?_
      calc gaussNorm (limSeq xA - xA k) r * gaussNorm f r ≤ (e / G) * G :=
            mul_le_mul (hK₁ k (le_max_left _ _)) (by simp only [G]; linarith) gfr
              (div_pos he hG).le
        _ = e := div_mul_cancel₀ _ hG.ne'
    · refine (gaussNorm_cmul_le hr hconvB hgr).trans ?_
      calc gaussNorm (limSeq xB - xB k) r * gaussNorm g r ≤ (e / G) * G :=
            mul_le_mul (hK₂ k (le_max_right _ _)) (by simp only [G]; linarith) ggr
              (div_pos he hG).le
        _ = e := div_mul_cancel₀ _ hG.ne'
  have hD0 : gaussNorm D r = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun e he => by simpa using hbound e he)
      (gaussNorm_nonneg hr)
  have := (gaussNorm_eq_zero_iff hr hDc).1 hD0
  rw [hD, sub_eq_zero] at this
  exact this
end GroundTheory.PAdicHodge.Laurent
