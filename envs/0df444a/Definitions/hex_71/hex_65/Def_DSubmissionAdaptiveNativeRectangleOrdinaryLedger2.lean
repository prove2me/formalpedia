-- Prove2me | Definitions.hex_71.hex_65.Def_DSubmissionAdaptiveNativeRectangleOrdinaryLedger2
-- name    : DSubmissionAdaptiveNativeRectangleOrdinaryLedger2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T11:58:23.229095+00:00
-- url     : https://prove2.me/theorems/71657893-3767-5276-8ee8-00e6d595242d
-- title:
--   D module Submission.AdaptiveNative.RectangleOrdinaryLedger
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_1b.hex_4a.Def_DSubmissionAdaptiveNativeChargedRectangleBoundaryRAM
import Definitions.hex_2b.hex_4a.Def_DSubmissionAdaptiveNativeFreeRectangleBoundaryRAM
import Definitions.hex_a8.hex_28.Def_DSubmissionAdaptiveNativeLinearMiddleEnvelope2
import Definitions.hex_5b.hex_3e.Def_DSubmissionAdaptiveNativeLinearCoverPlanRAM
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Ordinary work on prepared rectangle plans

The charged readout uses the local label count. In a free coset the
spectrum, ingress, and egress have the same number of labels. These
shape conditions let the whole boundary charge each label incidence
once for each query, physical row, and short label-transform stage. -/

namespace AdaptiveDFT.RectangleOrdinaryLedger
open OAI.PowerSaving Finset
open AdaptiveWalshRecurrence

abbrev Queries := Tape ChargedRectangleQueriesRAM.Query.T

/-- One charged rectangle, with the source descriptor and rank tapes
sized to its own label set and the actual destination grade. -/
theorem charged {w B V m : ℕ} (Q : Queries) (hw : 0 < w) (hm : Q.len = m)
    (hr : ∀ j < Q.len, (ChargedRectangleQueriesRAM.atQuery Q j).2.1.len = B)
    (hc : ∀ j < Q.len, (ChargedRectangleQueriesRAM.atQuery Q j).2.2.len = w) :
    ChargedRectangleBoundaryRAM.localWork w B V Q ≤ 6000*(m+1)*(B+1)*(V+1)*w := by
  have hsum : (∑ j ∈ range Q.len, ChargedRectangleQueriesRAM.localWork V
      (ChargedRectangleQueriesRAM.atQuery Q j)) =
      m*(440*(B+1)*(V+1)*(w+1)+1500*(B+1)*(V+1)+40) := by
    calc
      _ = ∑ j ∈ range Q.len, (440*(B+1)*(V+1)*(w+1)+1500*(B+1)*(V+1)+40) := by
        apply sum_congr rfl
        intro j hj
        rw [ChargedRectangleQueriesRAM.localWork,hr j (mem_range.mp hj),hc j (mem_range.mp hj)]
      _ = _ := by simp [hm]
  unfold ChargedRectangleBoundaryRAM.localWork
  rw [hsum,hm]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  simp only [Nat.succ_eq_add_one]
  ring_nf
  omega

/-- One free coset. Its spectral width equals its number of incident source
labels and target labels. The bound allows any smaller number of label stages. -/
theorem free {H rin rout s ell stages m f : ℕ} (hf : 0 < f) (hs : 0 < s) (he : ell ≤ stages) :
    let V := 2^(f*(2*H))
    FreeRectangleBoundaryRAM.ordinary H V ell s s rin rout m s ≤
      16000*(m+1)*(max rin rout+1)*(V+1)*s*(stages+1) := by
  intro V
  have hb := FreeRectangleBoundaryRAM.ordinary_bound H ell s s rin rout m s f hf
  change FreeRectangleBoundaryRAM.ordinary H V ell s s rin rout m s ≤ _ at hb
  apply hb.trans
  unfold FreeQueryMixingRAM.Work
  let R := max rin rout
  have hi : rin ≤ R := le_max_left _ _
  have ho : rout ≤ R := le_max_right _ _
  calc
    _ ≤ 2200*((s+1)*(R+1)+(s+1)*(R+1))*(V+1) +
          1800*(s+1)*(R+1)*(V+1)*(m+1)*(stages+1)+140 := by gcongr
    _ ≤ _ := by
      change _ ≤ 16000*(m+1)*(R+1)*(V+1)*s*(stages+1)
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      simp only [Nat.succ_eq_add_one]
      ring_nf
      omega

/-- Sum the actual ordinary bill from every charged and free rectangle.
Coverage hypotheses count local label incidences; the free summand uses
the spectrum length independently for each coset. -/
theorem boundary_total {nC nF L H rin rout m f W J stages : ℕ} (hf : 0 < f)
    (w : Fin nC → ℕ) (Q : Fin nC → Queries) (s ell : Fin nF → ℕ)
    (hw : ∀ i, 0 < w i) (hm : ∀ i, (Q i).len = m)
    (hr : ∀ i j, j < (Q i).len → (ChargedRectangleQueriesRAM.atQuery (Q i) j).2.1.len = rout)
    (hc : ∀ i j, j < (Q i).len → (ChargedRectangleQueriesRAM.atQuery (Q i) j).2.2.len = w i)
    (hs : ∀ i, 0 < s i) (he : ∀ i, ell i ≤ stages)
    (hC : (∑ i, w i) ≤ W*2^L) (hF : (∑ i, s i) ≤ W*J) :
    let V := 2^(f*(2*H))
    (∑ i, ChargedRectangleBoundaryRAM.localWork (w i) rout V (Q i)) +
        (∑ i, FreeRectangleBoundaryRAM.ordinary H V (ell i) (s i) (s i) rin rout m (s i)) ≤
      16000*(m+1)*(max rin rout+1)*(V+1)*W*(2^L+J*(stages+1)) := by
  intro V
  let K := 16000*(m+1)*(max rin rout+1)*(V+1)
  have hK : 6000*(m+1)*(rout+1)*(V+1) ≤ K := by
    dsimp only [K]
    gcongr <;> omega
  have hc' (i : Fin nC) : ChargedRectangleBoundaryRAM.localWork (w i) rout V (Q i) ≤ K*w i :=
    (charged _ (hw i) (hm i) (hr i) (hc i)).trans (Nat.mul_le_mul_right _ hK)
  have hf' (i : Fin nF) : FreeRectangleBoundaryRAM.ordinary H V (ell i) (s i) (s i) rin rout m (s i) ≤
      (K*(stages+1))*s i := (free (H:=H) (rin:=rin) (rout:=rout) (m:=m) hf (hs i) (he i)).trans_eq (by ring)
  calc
    _ ≤ ∑ i, K*w i + ∑ i, (K*(stages+1))*s i := by
      exact Nat.add_le_add (sum_le_sum fun i _ => hc' i) (sum_le_sum fun i _ => hf' i)
    _ = K*(∑ i, w i)+(K*(stages+1))*(∑ i,s i) := by rw [mul_sum,mul_sum]
    _ ≤ K*(W*2^L)+(K*(stages+1))*(W*J) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hC) (Nat.mul_le_mul_left _ hF)
    _ = K*W*(2^L+J*(stages+1)) := by ring

/-- Both orientations may bill the larger grade. The traversal then costs
at most twice the existing padded-row allowance, including the per-grade unit. -/
theorem both_grades {t K : ℕ} (work : Bool → ℕ → ℕ)
    (h : ∀ u r, r<t → work u r ≤ K*((2*t).choose (r+1)+1)) :
    (∑ r ∈ range t, (work false r+work true r)) ≤ 2*K*MiddleLayer.paddedRows t := by
  calc
    _ ≤ ∑ r ∈ range t, 4*K*(2*t).choose (r+1) := by
      apply sum_le_sum
      intro r hr
      have hr' := mem_range.mp hr
      have hp := Nat.choose_pos (show r+1≤2*t by omega)
      have hb := Nat.mul_le_mul_left K (show (2*t).choose (r+1)+1 ≤ 2*(2*t).choose (r+1) by omega)
      have hd := (h false r hr').trans hb
      have hu := (h true r hr').trans hb
      exact (Nat.add_le_add hd hu).trans_eq (by ring)
    _ = _ := by rw [←mul_sum, MiddleLayer.paddedRows]; ring

theorem logWidth_nonneg (k : ℕ) : 0 ≤ logWidth k := by
  unfold logWidth
  exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k])

/-- The cube-root query policy cancels the query count times the square-root
grade factor against the parent square-root width. -/
theorem query_grade_normalization (k t : ℕ) (ht : t ≤ linearQueryCount k) :
    ((linearQueryCount k : ℝ)+1) * (2*Real.sqrt t+1) ≤ 36 * Real.sqrt ((k : ℝ)+1) := by
  let m := linearQueryCount k
  let j := Nat.log 2 k / 3
  have hge : 1 ≤ m := (by decide : 1 ≤ 3).trans (le_max_left _ _)
  have hpow : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
  have hmb : m ≤ 3*2^j := max_le (by omega) (by change 2^j+1 ≤ 3*2^j; omega)
  have hc : (2:ℕ)^(j*3) ≤ k+1 := by
    by_cases hz : k=0
    · subst k; decide
    exact (Nat.pow_le_pow_right (by decide) (show j*3 ≤ Nat.log 2 k by dsimp [j]; omega)).trans
      ((Nat.pow_log_le_self 2 hz).trans (Nat.le_succ _))
  have hcub : m^3 ≤ 27*(k+1) := by
    calc
      _ ≤ (3*2^j)^3 := Nat.pow_le_pow_left hmb _
      _ = 27*2^(j*3) := by rw [mul_pow,←pow_mul]; norm_num
      _ ≤ _ := Nat.mul_le_mul_left 27 hc
  have hreal : (m:ℝ)^3 ≤ 27*((k:ℝ)+1) := by exact_mod_cast hcub
  have hm : (1:ℝ) ≤ m := by exact_mod_cast hge
  have hs : 1 ≤ Real.sqrt m := by simpa using Real.sqrt_le_sqrt hm
  have hroot : (m:ℝ)*Real.sqrt m ≤ 6*Real.sqrt ((k:ℝ)+1) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have htm : Real.sqrt t ≤ Real.sqrt m := Real.sqrt_le_sqrt (by exact_mod_cast ht)
  change ((m:ℝ)+1)*(2*Real.sqrt t+1) ≤ _
  calc
    _ ≤ (2*(m:ℝ))*(3*Real.sqrt m) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by linarith only [hroot]

theorem label_log_bound (k : ℕ) :
    let m := linearQueryCount k
    (linearLabelWidth m : ℝ)*Real.log 3 ≤
      3*Real.log 3+Real.sqrt (Real.log 3/3)*Real.sqrt (logWidth k) := by
  intro m
  let c := Real.log 3
  let x := logWidth k
  let n := Nat.log 3 m
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hx : 0 ≤ x := logWidth_nonneg k
  have hm : 0 < m := (by decide : 0 < 3).trans_le (le_max_left _ _)
  have hpn : (3:ℝ)^n ≤ m := by exact_mod_cast Nat.pow_log_le_self 3 hm.ne'
  have hn : (n:ℝ)*c ≤ Real.log m := by simpa only [Real.log_pow] using Real.log_le_log (by positivity) hpn
  have hlog := linearQueryCount_log_le k
  change Real.log m ≤ c+x/3 at hlog
  have hs : (n.sqrt:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast Nat.sqrt_le' n
  have hroot : (n.sqrt:ℝ)*c ≤ c+Real.sqrt (c/3)*Real.sqrt x := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have he : (Real.sqrt (c/3)*Real.sqrt x)^2 = (c/3)*x := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hx]
    have hsq := mul_le_mul_of_nonneg_right hs (sq_nonneg c)
    have hmul := mul_le_mul_of_nonneg_right (hn.trans hlog) hc.le
    nlinarith only [he,hsq,hmul,mul_nonneg hc.le (mul_nonneg (Real.sqrt_nonneg (c/3)) (Real.sqrt_nonneg x))]
  change ((max 2 n.sqrt:ℕ):ℝ)*c ≤ _
  rw [Nat.cast_max,Nat.cast_ofNat,max_mul_of_nonneg _ _ hc.le]
  exact max_le (by change 2*c ≤ 3*c+Real.sqrt (c/3)*Real.sqrt x; linarith [mul_nonneg (Real.sqrt_nonneg (c/3)) (Real.sqrt_nonneg x)])
    (by change _ ≤ 3*c+Real.sqrt (c/3)*Real.sqrt x; linarith)

theorem stage_bound (k : ℕ) :
    let m := linearQueryCount k
    1+(linearLabelWidth m:ℝ)*(linearAlphabetBits m:ℝ) ≤ 20*(1+logWidth k) := by
  intro m
  have hm : 2 ≤ m := (by decide : 2 ≤ 3).trans (le_max_left _ _)
  have hw := linearLabelCount_le m hm
  rw [←pow_mul] at hw
  have hW : (2:ℝ)^(linearAlphabetBits m*linearLabelWidth m) ≤ 8*(m:ℝ)^3 := by exact_mod_cast hw
  have hl := Real.log_le_log (by positivity) hW
  rw [Real.log_pow,Real.log_mul (by norm_num) (by exact_mod_cast pow_ne_zero 3 (by omega : m ≠ 0)),
    Real.log_pow,Nat.cast_mul] at hl
  have h2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h8 : Real.log 8 ≤ 3 := by
    rw [show (8:ℝ)=2^3 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_three_lt_d9]
  have hp := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (linearAlphabetBits m)) (Nat.cast_nonneg (linearLabelWidth m)))
  have hq := linearQueryCount_log_le k
  change Real.log m ≤ _ at hq
  norm_num at hl
  nlinarith only [hp,hq,h8,h3,hl,logWidth_nonneg k]

/-- The normalized ordinary rectangle multiplier fits the original setup
coefficient, including both short label-Walsh passes and per-label incidence. -/
theorem ordinary_exp_budget (M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ k in Filter.atTop,
      let m := linearQueryCount k
      let L := linearLabelWidth m
      let b := linearAlphabetBits m
      M*((2:ℝ)^L+(3:ℝ)^L*(1+(L:ℝ)*b)^2) ≤ squareRootEnvelope (5/8) k := by
  filter_upwards [LinearMiddleEnvelope.absorb linearMiddle_margins.1 (800*M*Real.exp (3*Real.log 3)) 2]
    with k hk
  intro m L b
  let x := logWidth k
  have hx : 0 ≤ x := logWidth_nonneg k
  have hL := Real.exp_le_exp.mpr (label_log_bound k)
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<3),Real.exp_add] at hL
  change (3:ℝ)^L ≤ Real.exp (3*Real.log 3)*squareRootEnvelope (Real.sqrt (Real.log 3/3)) k at hL
  have hbase : (2:ℝ)^L ≤ 3^L := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hstage := stage_bound k
  change 1+(L:ℝ)*b ≤ 20*(1+x) at hstage
  have hsq := pow_le_pow_left₀ (by positivity) hstage 2
  have hone : (1:ℝ) ≤ (1+(L:ℝ)*b)^2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hsum : (2:ℝ)^L + 3^L*(1+(L:ℝ)*b)^2 ≤ 2*(3:ℝ)^L*(20*(1+x))^2 := by
    have h1 := mul_le_mul_of_nonneg_left hone (show 0 ≤ (3:ℝ)^L by positivity)
    have h2 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (3:ℝ)^L by positivity)
    nlinarith only [hbase,h1,h2]
  calc
    _ ≤ M*(2*(3:ℝ)^L*(20*(1+x))^2) := mul_le_mul_of_nonneg_left hsum hM
    _ ≤ M*(2*(Real.exp (3*Real.log 3)*squareRootEnvelope (Real.sqrt (Real.log 3/3)) k)*(20*(1+x))^2) := by gcongr
    _ = (800*M*Real.exp (3*Real.log 3))*(1+x)^2*squareRootEnvelope (Real.sqrt (Real.log 3/3)) k := by ring
    _ ≤ _ := hk

/-- Cancel the two traversal orientations, grade padding and the rounded
query count against the middle bank's occupied size and parent square root. -/
theorem normalized_grades (C W V k t F : ℕ) (ht : 0 < t) (htm : t ≤ linearQueryCount k)
    (hv : 0 < V) (work : Bool → ℕ → ℕ)
    (hwork : ∀ u r, r < t → work u r ≤
      C*(linearQueryCount k+1)*(V+1)*W*F*((2*t).choose (r+1)+1)) :
    ((∑ r ∈ range t, (work false r+work true r) : ℕ) : ℝ) ≤
      (144*(C:ℝ)*F) * ((W:ℝ)*Nat.centralBinom t*V*Real.sqrt ((k:ℝ)+1)) := by
  let m := linearQueryCount k
  have hg := both_grades work hwork
  have hc : ((∑ r ∈ range t, (work false r+work true r) : ℕ) : ℝ) ≤
    2*((C:ℝ)*(m+1)*(V+1)*W*F)*MiddleLayer.paddedRows t := by exact_mod_cast hg
  have hp := MiddleLayer.paddedRows_le t ht
  have hn := query_grade_normalization k t htm
  change ((m:ℝ)+1)*(2*Real.sqrt t+1) ≤ _ at hn
  have hV : (V:ℝ)+1 ≤ 2*(V:ℝ) := by
    have : (1:ℝ) ≤ V := by exact_mod_cast hv
    linarith
  calc
    _ ≤ 2*((C:ℝ)*(m+1)*(V+1)*W*F)*((2*Real.sqrt t+1)*Nat.centralBinom t) :=
      hc.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    _ = 2*(C:ℝ)*W*F*Nat.centralBinom t*((V:ℝ)+1)*(((m:ℝ)+1)*(2*Real.sqrt t+1)) := by ring
    _ ≤ 2*(C:ℝ)*W*F*Nat.centralBinom t*(2*(V:ℝ))*(36*Real.sqrt ((k:ℝ)+1)) := by gcongr
    _ = _ := by ring

/-- A prepared bank whose boundaries satisfy the rectangle-incidence bill
fits the recurrence's entire ordinary work term, at its actual bank volume
`W * choose (2*t) t * V`. The threshold is uniform over banks and grades. -/
theorem prepared_ordinary_envelope (C : ℕ) :
    ∀ᶠ k in Filter.atTop,
      let m := linearQueryCount k
      let L := linearLabelWidth m
      let b := linearAlphabetBits m
      ∀ t W V : ℕ, 0 < t → t ≤ m → 0 < V → ∀ work : Bool → ℕ → ℕ,
        (∀ u r, r < t → work u r ≤ C*(m+1)*(V+1)*W*(2^L+3^L*(1+L*b)^2)*((2*t).choose (r+1)+1)) →
        ((∑ r ∈ range t, (work false r+work true r) : ℕ) : ℝ) ≤
          squareRootEnvelope (5/8) k * ((W:ℝ)*Nat.centralBinom t*V*Real.sqrt ((k:ℝ)+1)) := by
  filter_upwards [ordinary_exp_budget (144*(C:ℝ)) (by positivity)] with k hk
  intro m L b t W V ht htm hV work hw
  apply (normalized_grades C W V k t (2^L+3^L*(1+L*b)^2) ht htm hV work hw).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast
  exact hk

/-- For the implemented parameter rule, one colour family at any
differing-coordinate count has a uniform polynomial preparation bill
and word ceiling in the logarithmic Walsh width. This accounts for
the generated family before emitting the physical rectangles. -/
theorem cover_setup_budget (k s : ℕ)
    (hs : s ≤ linearLabelWidth (linearQueryCount k)) :
    let b := linearAlphabetBits (linearQueryCount k)
    let P := 16*(8*(k+3)^3)^2
    0 < b ∧ LinearCoverPlanRAM.work s b ≤ 5000*P^6 ∧
      LinearCoverPlanRAM.peak s b ≤ 20*P^2 := by
  let m := linearQueryCount k
  let L := linearLabelWidth m
  let b := linearAlphabetBits m
  let P := 16*(8*(k+3)^3)^2
  change 0 < b ∧ LinearCoverPlanRAM.work s b ≤ 5000*P^6 ∧
    LinearCoverPlanRAM.peak s b ≤ 20*P^2
  have hm : 3 ≤ m := le_max_left _ _
  have ht := linearAlphabet_covers m (by omega)
  have hb : 0 < b := by
    by_contra! hz
    have he : b=0 := by omega
    change m ≤ (2^b)^linearLabelGap m at ht
    simp [he] at ht
    omega
  have hL : 0 < L := (show 0 < 2 by decide).trans_le (le_max_left _ _)
  have hlabels := (linearLabelCount_le m (by omega)).trans
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (linearQueryCount_le k) 3))
  have hSize : LinearCoverPlanRAM.sizeEnvelope s b ≤ P :=
    (LinearCoverPlanRAM.sizeEnvelope_le s b L hs hb hL).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hlabels 2))
  obtain ⟨hWork, hPeak⟩ := LinearCoverPlanRAM.polynomial_budget s b
  exact ⟨hb, hWork.trans (Nat.mul_le_mul_left 5000 (Nat.pow_le_pow_left hSize 6)),
    hPeak.trans (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hSize 2))⟩

end AdaptiveDFT.RectangleOrdinaryLedger


