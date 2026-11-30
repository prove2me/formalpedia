-- Prove2me | Definitions.hex_d1.hex_e5.Def_LinearSetReconciliation327_Main_ZR_Final
-- name    : LinearSetReconciliation327_Main_ZR_Final
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T19:40:13.512642+00:00
-- url     : https://prove2.me/theorems/d1e58bc5-a3dd-5a10-99dc-0c0f22ba23e4
-- title:
--   Theorem 6.5 library chunk Final
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Theorems.hex_23.hex_18.Thm_LinearSetReconciliation327_Main_theorem_5_1
import Theorems.hex_76.hex_17.Thm_LinearSetReconciliation327_Main_proposition_2_1
import Theorems.hex_10.hex_37.Thm_LinearSetReconciliation327_Main_proposition_2_3
import Theorems.hex_30.hex_1d.Thm_LinearSetReconciliation327_Main_lemma_6_3
import Theorems.hex_79.hex_15.Thm_LinearSetReconciliation327_Main_lemma_6_4
import Definitions.hex_bc.hex_bf.Def_LinearSetReconciliation327_Main_ZR_AsmB
import Definitions.hex_14.hex_c4.Def_LinearSetReconciliation327_Main_ZR_AsmC
import Definitions.hex_2f.hex_05.Def_LinearSetReconciliation327_Main_ZR_AsmD
import Definitions.hex_4c.hex_5a.Def_LinearSetReconciliation327_Main_ZR_D2Main

set_option maxHeartbeats 4000000

section
open Finset
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
theorem mode2_concl (G : EmuGen) (hG : EmuOK G) (progs : List Program)
    (t0 t1 t2 d0 d1 d2 : St)
    (htog : Tog2Spec G progs t2) (htime : Dec2TimeSpec G progs d2)
    (hcorr : Dec2CorrectSpecT G progs d2)
    {cW5 α C₁ C₂ C₃ Cu5 Cd5 : ℝ} {p₁ pu5 : ℕ}
    (h51 : T51 (progs.getD kHup []) (progs.getD kHdec []) cW5 α C₁ C₂ C₃ Cu5 Cd5 p₁ pu5)
    {K21 cW21 : ℝ} {p21 : ℕ} (h21 : P21 (progs.getD kPdec []) K21 cW21 p21)
    {K23 cW23 : ℝ} (h23 : P23 (progs.getD kCup []) (progs.getD kCdec []) K23 cW23) :
    ∃ C₀ : ℕ, ∀ C' : ℕ, C₀ ≤ C' → ∃ (cW Cl Cu Cd : ℝ) (pl pu : ℕ),
      0 < cW ∧ 0 ≤ Cl ∧ 0 < Cu ∧ 0 < Cd ∧
      ∀ (n d : ℕ) (ε : ℝ), 2 ≤ d → d ≤ n → 0 < ε → ε ≤ 1 / 2 →
        (⟨10, C', n, d, ⌈lg (1 / ε)⌉₊⟩ : TopParams).RowColumnRegime →
        Concl (upProg G progs t0 t1 t2) (decProg G progs d0 d1 d2) cW Cl Cu Cd pl pu n d ε := by
  obtain ⟨hcW5, hα, hC₁, hC₂, hC₃, hCu5, hCd5, h51⟩ := h51
  obtain ⟨hK21, hcW21, h21⟩ := h21
  obtain ⟨hK23, hcW23, h23⟩ := h23
  obtain ⟨K63, hK63, C03, h63⟩ := lemma_6_3 10 (by norm_num) α hα
  obtain ⟨K64, hK64, C04, h64⟩ := lemma_6_4 10 (by norm_num) K23
  obtain ⟨Kt, htog⟩ := htog
  obtain ⟨Kd, htime⟩ := htime
  refine ⟨max (max C03 C04) 10, fun C' hC' => ?_⟩
  have hC03 : C03 ≤ C' := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hC'
  have hC04 : C04 ≤ C' := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hC'
  have hC10 : 10 ≤ C' := le_trans (le_max_right _ _) hC'
  have hC1 : 1 ≤ C' := le_trans (by norm_num) hC10
  obtain ⟨cF, hcFw, hcFf⟩ := asm_cF cW5 cW21 cW23 Cd5 Cu5 K21 K23 pu5 p21
  obtain ⟨cW, hcW, hdet⟩ := exists_det2 progs cF
  obtain ⟨Cl, pl, hCl, hlen⟩ := len2 C₁ C₂ C₃ α K63 K23 p₁ C' hC₁ hC₂ hC₃ hα hK63.le hK23.le hC1
  obtain ⟨Cu1, pu1, hCu1, htogn⟩ := tog2_num Kt Cu5 K23 pu5 C' hCu5 hK23
  obtain ⟨Cd, hCd, htimen⟩ := time2_num Kd Cd5 Cu5 K21 K23 pu5 p21 C' hCd5 hCu5 hK21 hK23
  have hCu2pos : 0 < 9 * (4 * (C' : ℝ) + 1) * Cu5 + 9 * K23 := Cuc_pos hCu5 hK23
  refine ⟨cW, Cl, Cu1 + (9 * (4 * (C' : ℝ) + 1) * Cu5 + 9 * K23), Cd, pl, pu1 + (pu5 + 2),
    hcW, hCl, by linarith, hCd, ?_⟩
  intro n d ε hd2 hdn hε hε2 hreg
  unfold Concl
  intro lam
  have hlam1 : 1 ≤ lam := one_le_lam hε hε2
  let P : TopParams := ⟨10, C', n, d, lam⟩
  have hargs : P.Args := ⟨hd2, hdn, hlam1⟩
  have hreg' : P.RowColumnRegime := hreg
  obtain ⟨hn2, h2dn, hw1, hB1, hBN, hN1, hNn, hwlg, hell, hresn, hresd, hell1, hBell⟩ :=
    P_facts P rfl hC1 hargs hreg'
  have hlg1 : (1 : ℝ) ≤ lg (n : ℝ) := one_le_lg hn2
  have hlg0 : (0 : ℝ) ≤ lg (n : ℝ) := le_trans zero_le_one hlg1
  have hw0 : P.w ≠ 0 := by omega
  let b : Module.Basis (Fin P.w) (ZMod 2) (GF P.w) := gfBasis P.w hw0
  let ι : ℕ → GF P.w := iota b
  have hι : P.IsAddress ι := P.isAddress_iota b
  have hcard : Fintype.card (GF P.w) = 2 ^ P.w := GF_card hw0
  have hch := fun s : Fin P.ell => h51 n (lam + P.ell + 1) d (P.capX (P.wordIdx s).val)
    (P.capY (P.wordIdx s).val (P.bitIdx s).val) hn2 (by omega) (by omega) hdn
    (min_le_left _ _) (min_le_left _ _)
  choose Ws Ms cspec cdet cH hch using hch
  have hpin := fun i : ℕ => (h21 P.N (min i P.B) hN1 (le_trans (min_le_right _ _) hBN)
    (GF P.w) P.w rfl b ι hι.1 hι.2).2.2.1
  choose Wp pdet hpin using hpin
  obtain ⟨Wcr, R, crdet, Hcr, hcrW, hcrWords, hcrR, hcrCol, hcrTog, hcrDec⟩ :=
    h23 n P.resid (by omega) hresn
  let I : Inst2 (GF P.w) := ⟨P, b, ι, hw1, Ws, Ms, cspec, cdet, cH, fuUp5 Cu5 pu5 n,
    fuDec5 Cd5 n d, Wp, pdet, fuPin K21 p21 P.B P.w, Wcr, R, crdet, Hcr, fuUpCR K23 n,
    fuDecCR K23 n P.resid⟩
  have hyps : Hyps2 progs cF I :=
    { hA := rfl
      hC' := hC1
      args := hargs
      reg := hreg'
      addr := hι
      card := hcard
      cW := fun s => ⟨(hch s).1.1, (hch s).1.2.1,
        hcFw n hn2 (Ws s) (lg n) cW5 (Or.inl rfl) hlg0 (by linarith) (hch s).1.2.2⟩
      cFits := fun s => (hch s).2.1
      cWords := fun s => (hch s).2.2.1
      cTog := fun s ρ => togglesWithin_floor ((hch s).2.2.2.2.2.1 ρ)
      cDec := fun s ρ y J hJ hJd => by
        obtain ⟨s', h⟩ := (hch s).2.2.2.2.2.2.1 ρ y J hJ hJd
        exact ⟨s', haltsWithin_floor h le_rfl⟩
      pW := fun i hi => by
        have h := hpin i
        rw [Nat.min_eq_left hi] at h
        exact ⟨h.1.1, hcFw n hn2 (Wp i) P.w cW21 (Or.inr (Or.inl rfl)) (Nat.cast_nonneg _)
          hwlg h.1.2.2⟩
      pWords := fun i hi => by
        have h := hpin i
        rw [Nat.min_eq_left hi] at h
        exact h.2.1
      pDec := fun i hi y => by
        have h := hpin i
        rw [Nat.min_eq_left hi] at h
        obtain ⟨s', hH, h1, h2⟩ := h.2.2 y
        refine ⟨s', haltsWithin_floor hH ?_, h1, h2⟩
        have hiB : (i : ℝ) + P.w + 1 ≤ (P.B : ℝ) + P.w + 1 := by
          have : (i : ℝ) ≤ P.B := by exact_mod_cast hi
          linarith
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hiB _) hK21.le
      rW := ⟨hcrW.1, hcrW.2.1, hcFw n hn2 Wcr (lg ((n : ℝ) + 2)) cW23 (Or.inr (Or.inr rfl))
        (lg_nonneg (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))
        (lg_add_two_le (by omega)) hcrW.2.2⟩
      rWords := hcrWords
      rTog := togglesWithin_floor hcrTog
      fuels := hcFf n d P.B P.w P.resid hn2 hdn (le_trans hBN hNn) hwlg hresn }
  obtain ⟨W, det, hWid, hFits, hWords, hW8, hmode, hVB, hfC, hfP, hfRup, hfRdec, hok⟩ :=
    hdet I hyps
  refine ⟨W, I.Mtot, I.topSpec, det,
    fun r => (linOfCols (I.D r).togDelta : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin I.Mtot → ZMod 2)),
    hWid, hFits, hWords.le, ?_, ?_, ?_, ?_, ?_⟩
  · 
    exact hlen n d lam hargs hreg' Ms R (fun s => (hch s).2.2.2.1)
      ((h63 C' hC03 n d lam hargs hreg' (GF P.w) b ι hι).2.2.2) hcrR
  · 
    intro r
    have h1 := colWeight_lin (I.D r) (Cu5 * lg n ^ pu5) (K23 * lg ((n : ℝ) + 2) ^ 2)
      (mul_nonneg hCu5.le (pow_nonneg hlg0 _)) (fun s => (hch s).2.2.2.2.1 (I.cseed r s)) hcrCol
    refine colWeight_mono h1 ?_
    have h2 := comp_col_bound P.ell n hn2 C' Cu5 K23 _ pu5 hell rfl hCu5.le hK23.le
    have h3 := cpow_mono (n := n) hn2 hCu2pos.le
      (show 9 * (4 * (C' : ℝ) + 1) * Cu5 + 9 * K23 ≤
        Cu1 + (9 * (4 * (C' : ℝ) + 1) * Cu5 + 9 * K23) by linarith)
      (show pu5 + 2 ≤ pu1 + (pu5 + 2) by omega)
    exact le_trans h2 h3
  · 
    intro r
    obtain ⟨hM2, hR2⟩ := hok r
    refine asm_toggles hG.1 hW8 (k := 2) le_rfl hmode (linOfCols (I.D r).togDelta)
      ((Cu1 + (9 * (4 * (C' : ℝ) + 1) * Cu5 + 9 * K23)) * lg n ^ (pu1 + (pu5 + 2)))
      (fun y i => ?_)
    refine wp_mono (htog (I.topSpec.env W det r) (I.D r) hG hM2 hR2 y i) ?_
    intro c m' hcm
    obtain ⟨hc, hm⟩ := hcm
    refine ⟨?_, fun addr ha => ?_⟩
    · have hT := htogn (I.topSpec.env W det r) (I.D r) rfl rfl hargs hreg'
        (fun s => (hfC s).1) hfRup
      have hc' := (Nat.cast_le (α := ℝ)).mpr hc
      have h3 := cpow_mono (n := n) hn2 hCu1.le
        (show Cu1 ≤ Cu1 + (9 * (4 * (C' : ℝ) + 1) * Cu5 + 9 * K23) by linarith)
        (show pu1 ≤ pu1 + (pu5 + 2) by omega)
      exact le_trans (le_trans (add_le_add hc' le_rfl) hT) h3
    · rw [linOfCols_single]
      exact hm addr ha
  · 
    intro r y
    obtain ⟨hM2, hR2⟩ := hok r
    refine asm_halts hG.1 hW8 (k := 2) le_rfl hmode _ y ?_
    refine wp_mono (htime (I.topSpec.env W det r) (I.D r) hG hM2 hR2 y) ?_
    intro c _ hc
    have hT := htimen (I.topSpec.env W det r) (I.D r) rfl rfl hargs hreg' hfC hfP hfRup hfRdec
    have hc' := (Nat.cast_le (α := ℝ)).mpr hc
    exact le_trans (add_le_add hc' le_rfl) hT
  · 
    intro x hx
    obtain ⟨xs, hxsdef⟩ : ∃ xs : Finset ℕ, xs = suppN x := ⟨_, rfl⟩
    have hxs : xs ⊆ range n := hxsdef ▸ suppN_subset x
    have hxd : xs.card ≤ d := by rw [hxsdef, card_suppN]; exact hx
    have hvec : vecOf n xs = x := hxsdef ▸ vecOf_suppN x
    have h63x := (h63 C' hC03 n d lam hargs hreg' (GF P.w) b ι hι).1 xs hxs hxd
    let CRd : CRFamily := ⟨fun _ _ => 0, fun _ _ _ => ∅, fun _ _ _ => none⟩
    have hCRd : ∀ N' t : ℕ, t ≤ N' →
        (CRd.rows N' t : ℝ) ≤ K23 * ((t : ℝ) * lg ((N' : ℝ) + 2) ^ 2) := by
      intro N' t _
      show ((0 : ℕ) : ℝ) ≤ _
      rw [Nat.cast_zero]
      exact mul_nonneg hK23.le (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    have h64x := (h64 C' hC04 n d lam CRd hCRd hargs hreg' (GF P.w) b ι hι).1 xs hxs hxd
    refine good_prob (β := I.topSpec.Seed) hε rfl hell1 (harith2 P rfl hC10 hargs hreg')
      (fun s r => P.capX (P.wordIdx s).val < (P.scheme b ι).U (I.lrOf r) xs ∅ s)
      (fun s r => P.capY (P.wordIdx s).val (P.bitIdx s).val < (P.scheme b ι).V (I.lrOf r) xs ∅ s)
      (fun r => P.resid < (P.scheme b ι).Z (I.lrOf r) xs ∅)
      (fun s r => ¬ childOK progs I xs s (I.lrOf r) (I.cseed r s))
      (fun s => ?_) (fun s => ?_) ?_ (fun s => ?_) _ ?_
    · exact (prU_lrOf I hcard
        (fun lr => P.capX (P.wordIdx s).val < (P.scheme b ι).U lr xs ∅ s)).trans_le (h63x s).1
    · exact (prU_lrOf I hcard (fun lr => P.capY (P.wordIdx s).val (P.bitIdx s).val <
        (P.scheme b ι).V lr xs ∅ s)).trans_le (h63x s).2
    · exact (prU_lrOf I hcard (fun lr => P.resid < (P.scheme b ι).Z lr xs ∅)).trans_le h64x
    · refine prU_lrOf_child I hcard s
        (fun lr => ¬ P.capX (P.wordIdx s).val < (P.scheme b ι).U lr xs ∅ s ∧
          ¬ P.capY (P.wordIdx s).val (P.bitIdx s).val < (P.scheme b ι).V lr xs ∅ s)
        (fun lr ρ => ¬ childOK progs I xs s lr ρ) _ ?_ (by positivity)
      intro lr hlr
      obtain ⟨hU', hV'⟩ := hlr
      have hfail := (hch s).2.2.2.2.2.2.2
        (vecOf d ((P.scheme b ι).exactChildInput lr xs ∅ s)) (hintL P b ι lr xs s)
        (hintL_nodup P b ι lr xs s) (hintL_lt P b ι lr xs s)
        (by rw [hintL_length]; exact not_lt.mp hU')
        (le_trans (outside_le_V P b ι lr xs s) (not_lt.mp hV'))
      refine le_trans (prU_mono ?_) hfail
      intro ρ hρ hex
      apply hρ
      obtain ⟨s', hH, hO⟩ := hex
      unfold childOK
      exact ⟨s', haltsWithin_floor hH le_rfl, hO⟩
    · intro r hU hV hZ hC
      obtain ⟨hM2, hR2⟩ := hok r
      have hvec' : vecOf (I.D r).P.n xs = x := hvec
      have hVB' : (I.topSpec.env W det r).det dVB % 2 ^ W + 1 < 2 ^ W := by
        show det dVB % 2 ^ W + 1 < 2 ^ W
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have hfC' : ∀ s : Fin P.ell,
          (tplAt (I.topSpec.env W det r).det (kapChild s.val)).fuelDec = I.cFuelDec :=
        fun s => (hfC s).2
      have hfRdec' : (tplAt (I.topSpec.env W det r).det
          (kapCR (I.D r).P.ell (I.D r).P.B)).fuelDec = I.crFuelDec := hfRdec
      refine asm_recovers hG.1 hW8 (k := 2) le_rfl hmode _ (linOfCols (I.D r).togDelta x) x
        hVB' hWords ?_ ?_
      · refine wp_mono (htime (I.topSpec.env W det r) (I.D r) hG hM2 hR2 _) ?_
        intro c _ hc
        have hT := htimen (I.topSpec.env W det r) (I.D r) rfl rfl hargs hreg' hfC hfP hfRup
          hfRdec
        have hc' := (Nat.cast_le (α := ℝ)).mpr hc
        exact le_trans (add_le_add hc' le_rfl) hT
      · have hW := hcorr (I.topSpec.env W det r) (I.D r) hG hM2 hR2 xs
          (linOfCols (I.D r).togDelta x) hxs
          (fun s => by rw [← hvec']; exact blockOf_child (I.D r) xs s)
          (by rw [← hvec']; exact blockOf_cr (I.D r) xs)
          (fun s => by rw [hfC' s]; exact not_not.mp (hC s))
          (not_lt.mp hZ)
          (by
            obtain ⟨s', hH, hO⟩ := hcrDec
              (vecOf n (symmDiff xs ((P.scheme b ι).exactEstimate (I.lrOf r) xs ∅)))
              (le_trans (card_vecOf_le _ _) (not_lt.mp hZ))
            rw [hfRdec']
            exact ⟨s', haltsWithin_floor hH le_rfl, hO⟩)
        refine wp_mono hW (fun c m' h => ?_)
        rw [hvec'] at h
        exact h
theorem final_6_5 (G : EmuGen) (hG : EmuOK G) (tog0 tog1 tog2 dec0 dec1 dec2 : St)
    (h0 : ∀ progs, Tog0Spec G progs tog0) (h1 : ∀ progs, Tog1Spec G progs tog1)
    (h2 : ∀ progs, Tog2Spec G progs tog2) (hd0 : ∀ progs, Dec0Spec G progs dec0)
    (hd1t : ∀ progs, Dec1TimeSpec G progs dec1) (hd1c : ∀ progs, Dec1CorrectSpec G progs dec1)
    (hd2t : ∀ progs, Dec2TimeSpec G progs dec2)
    (hd2c : ∀ progs, Dec2CorrectSpecT G progs dec2) :
    ∃ (progUp progDec : Program) (cW Cl Cu Cd : ℝ) (pl pu : ℕ),
      0 < cW ∧ 0 ≤ Cl ∧ 0 < Cu ∧ 0 < Cd ∧
      ∀ (n d : ℕ) (ε : ℝ), 2 ≤ d → d ≤ n → 0 < ε → ε ≤ 1 / 2 →
        let lam : ℕ := ⌈lg (1 / ε)⌉₊
        ∃ (W M : ℕ) (spec : TableSpec) (det : ℕ → ℕ)
          (H : spec.Seed → (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2)),
          WidthOK W n cW (lg n) ∧ spec.Fits W ∧ wordsOf W M ≤ 2 ^ W ∧
          (M : ℝ) ≤ L n d + Cl * d + Cl * (lam : ℝ) * lg n ^ pl ∧
          (∀ r, ColumnWeightLE (H r) (Cu * lg n ^ pu)) ∧
          (∀ r, TogglesWithin progUp (spec.env W det r) (H r) (Cu * lg n ^ pu)) ∧
          (∀ (r : spec.Seed) (y : Fin M → ZMod 2), ∃ s' : RAMState,
            HaltsWithin progDec (spec.env W det r)
              (Cd * (d : ℝ) * Real.exp (Cd * lg (lg n) ^ 2)) (decoderStart W y []) s') ∧
          (∀ x : Fin n → ZMod 2, (univ.filter fun i => x i = 1).card ≤ d →
            1 - ε ≤ prU (fun r : spec.Seed => ∃ s' : RAMState,
              HaltsWithin progDec (spec.env W det r)
                (Cd * (d : ℝ) * Real.exp (Cd * lg (lg n) ^ 2)) (decoderStart W (H r x) []) s' ∧
              OutputsSupport s' x)) := by
  obtain ⟨hup, hdec, cW5, α, C₁, C₂, C₃, Cu5, Cd5, p₁, pu5, h51⟩ := theorem_5_1
  obtain ⟨pdec, K21, cW21, p21, h21⟩ := proposition_2_1
  obtain ⟨cup, cdec, K23, cW23, h23⟩ := proposition_2_3
  let progs : List Program := [hdec, hup, pdec, cup, cdec]
  have h51' : T51 (progs.getD kHup []) (progs.getD kHdec []) cW5 α C₁ C₂ C₃ Cu5 Cd5 p₁ pu5 := h51
  have h21' : P21 (progs.getD kPdec []) K21 cW21 p21 := h21
  have h23' : P23 (progs.getD kCup []) (progs.getD kCdec []) K23 cW23 := h23
  obtain ⟨cW0, Cl0, Cu0, Cd0, pl0, pu0, hcW0, hCl0, hCu0, hCd0, hm0⟩ :=
    mode0_concl G hG progs tog0 tog1 tog2 dec0 dec1 dec2 (h0 progs) (hd0 progs)
  obtain ⟨C₀, hm2⟩ := mode2_concl G hG progs tog0 tog1 tog2 dec0 dec1 dec2 (h2 progs)
    (hd2t progs) (hd2c progs) h51' h21' h23'
  obtain ⟨cW1, Cl1, Cu1, Cd1, pl1, pu1, hcW1, hCl1, hCu1, hCd1, hm1⟩ :=
    mode1_concl G hG progs tog0 tog1 tog2 dec0 dec1 dec2 (h1 progs) (hd1t progs) (hd1c progs)
      h23' (max C₀ 1) (le_max_right _ _)
  obtain ⟨cW2, Cl2, Cu2, Cd2, pl2, pu2, hcW2, hCl2, hCu2, hCd2, hm2'⟩ :=
    hm2 (max C₀ 1) (le_max_left _ _)
  refine ⟨upProg G progs tog0 tog1 tog2, decProg G progs dec0 dec1 dec2,
    max cW0 (max cW1 cW2), max Cl0 (max Cl1 Cl2), max Cu0 (max Cu1 Cu2), max Cd0 (max Cd1 Cd2),
    max pl0 (max pl1 pl2), max pu0 (max pu1 pu2),
    lt_max_of_lt_left hcW0, le_max_of_le_left hCl0, lt_max_of_lt_left hCu0,
    lt_max_of_lt_left hCd0, ?_⟩
  intro n d ε hd hdn hε hε2
  have hn : 2 ≤ n := le_trans hd hdn
  show Concl (upProg G progs tog0 tog1 tog2) (decProg G progs dec0 dec1 dec2)
    (max cW0 (max cW1 cW2)) (max Cl0 (max Cl1 Cl2)) (max Cu0 (max Cu1 Cu2))
    (max Cd0 (max Cd1 Cd2)) (max pl0 (max pl1 pl2)) (max pu0 (max pu1 pu2)) n d ε
  by_cases hA : n ≤ 2 * d
  · exact concl_mono (hm0 n d ε hd hdn hε hε2 hA) hn hCl0 hCu0.le hCd0.le
      (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
      (le_max_left _ _) (le_max_left _ _)
  · by_cases hR : (⟨10, max C₀ 1, n, d, ⌈lg (1 / ε)⌉₊⟩ : TopParams).RowColumnRegime
    · exact concl_mono (hm2' n d ε hd hdn hε hε2 hR) hn hCl2 hCu2.le hCd2.le
        (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact concl_mono (hm1 n d ε hd hdn hε hε2 (by omega) hR) hn hCl1 hCu1.le hCd1.le
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
theorem theorem_6_5_of_units (G : EmuGen) (hG : EmuOK G) (tog0 tog1 tog2 dec0 dec1 dec2 : St)
    (h0 : ∀ progs, Tog0Spec G progs tog0) (h1 : ∀ progs, Tog1Spec G progs tog1)
    (h2 : ∀ progs, Tog2Spec G progs tog2) (hd0 : ∀ progs, Dec0Spec G progs dec0)
    (hd1t : ∀ progs, Dec1TimeSpec G progs dec1) (hd1c : ∀ progs, Dec1CorrectSpec G progs dec1)
    (hd2t : ∀ progs, Dec2TimeSpec G progs dec2)
    (hd2c : ∀ progs, Dec2CorrectSpecT G progs dec2) :
    ∃ (progUp progDec : Program) (cW Cl Cu Cd : ℝ) (pl pu : ℕ),
      0 < cW ∧ 0 ≤ Cl ∧ 0 < Cu ∧ 0 < Cd ∧
      ∀ (n d : ℕ) (ε : ℝ), 2 ≤ d → d ≤ n → 0 < ε → ε ≤ 1 / 2 →
        Concl progUp progDec cW Cl Cu Cd pl pu n d ε :=
  final_6_5 G hG tog0 tog1 tog2 dec0 dec1 dec2 h0 h1 h2 hd0 hd1t hd1c hd2t hd2c
end LinearSetReconciliation327.Main.Z
end


