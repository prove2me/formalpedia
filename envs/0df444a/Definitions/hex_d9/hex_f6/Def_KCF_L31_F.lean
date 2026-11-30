-- Prove2me | Definitions.hex_d9.hex_f6.Def_KCF_L31_F
-- name    : KCF_L31_F
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:03:39.878666+00:00
-- url     : https://prove2.me/theorems/d9f6c920-44e7-5351-ae54-489baad7f025
-- title:
--   Majority test
-- statement:
--   One majority test of Lemma 3.1: $R$ independent trials of the decision algorithm on $I[v\mapsto\{c\}]$, accepting $c$ when more than half answer yes. With error at most $e$ per trial, the test errs with probability at most $(1/2)^R(1+3e)^R$, which is expressed by a potential that does not decrease in expectation.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Definitions.hex_ef.hex_db.Def_KCF_L31_E
open Classical

namespace KColoringFaster.ListBootstrap.L31
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

theorem tpre_ht (cx : Ctx) (v k : ℕ) (hk : k < szN cx.I v) (σ0 : ℕ → ℤ) (hci : CI cx v k σ0)
    (h46 : σ0 46 = k) (hRoom : Room cx) :
    SHT cx.W TPRE (· = σ0) (· = Function.update (Function.update (Function.update σ0 50
      (colN cx.I v k)) 77 (σ0 77 + 1)) 52 0) TPRE.cost := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hnL, hSTL⟩ := OB_ge cx
  have hv := hci.hv
  have ho := offN_succ_le_len cx.I v hv
  obtain ⟨TD, m, h77, hTD, -, -⟩ := hci.hTD
  have hsS := sumS_le cx.I (v + 1) (by omega)
  rw [sumS_succ] at hsS
  have hL : cx.L = (encList cx.I).length := rfl
  have hcol : σ0 (cx.inB + (offN cx.I v + 1 + k)) = colN cx.I v k := by
    rw [hci.sb.hin _ (by show _ < (encList cx.I).length; omega)]
    exact encList_col cx.I v k hv hk
  have hE1 := Nat.one_le_two_pow (n := cx.E)
  have hW : cx.NB0 + 4 * cx.L + 200 < 2 ^ cx.W := by unfold Room at hRoom; omega
  have hW0 : cx.W ≠ 0 := by rintro h; rw [h] at hW; simp at hW
  apply SHT.of_wp (by simp [TPRE, St.dok, Ex.depth]) _ le_rfl
  rintro σ rfl
  have e1 : ((σ 47 + 1 + σ 46 : ℤ)).toNat = cx.inB + (offN cx.I v + 1 + k) := by
    rw [hci.h47, h46]; omega
  simp only [TPRE, wp, Ex.ok, Ex.eval, e1, hcol, Function.update_of_ne (show (77:ℕ) ≠ 50 by norm_num)]
  refine ⟨by norm_num, ⟨⟨⟨by norm_num, by simp [hW0], ?_⟩, by norm_num, ?_⟩, ?_⟩, by norm_num,
    ⟨by norm_num, by simp [hW0], ?_⟩, by norm_num, by simp, trivial⟩
  · rw [hci.h47, show (cx.inB : ℤ) + (offN cx.I v : ℤ) + 1 = ((cx.inB + offN cx.I v + 1 : ℕ) : ℤ) by
      push_cast; ring, Int.natAbs_natCast]; omega
  · rw [hci.h47, h46, show (cx.inB : ℤ) + (offN cx.I v : ℤ) + 1 + k = ((cx.inB + offN cx.I v + 1 + k : ℕ) : ℤ) by
      push_cast; ring, Int.natAbs_natCast]; omega
  · rw [hci.h47, h46]; omega
  · rw [h77, show (TD : ℤ) + 1 = ((TD + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    have := sumS_le cx.I v (by omega); omega

noncomputable def snapT (σ0 : ℕ → ℤ) (c : ℕ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update σ0 50 c) 77 (σ0 77 + 1)) 52 0

structure TPre (cx : Ctx) (v k : ℕ) (σ0 : ℕ → ℤ) (TD m CUR : ℕ) : Prop where
  ci : CI cx v k σ0
  hk : k < szN cx.I v
  h46 : σ0 46 = k
  h49 : σ0 49 = 0
  h78 : σ0 78 = 0
  h77 : σ0 77 = TD
  hTD : TD ≤ sumS cx.I v + k
  h43 : σ0 43 = (cx.NB0 + m * cx.ST : ℕ)
  hm : m ≤ TD * (cx.R + 1)
  h44 : σ0 44 = CUR
  hcur : 100 ≤ CUR
  hreg : JReg cx v (fOf cx σ0) CUR σ0
  hLN : ∀ u < v, 0 ≤ σ0 (cx.OB + 1 + u) ∧ fOf cx σ0 u ∈ LN cx.I u

theorem tpre_of (cx : Ctx) (v k : ℕ) (hk : k < szN cx.I v) (σ0 : ℕ → ℤ) (hci : CI cx v k σ0)
    (h46 : σ0 46 = k) (h49 : σ0 49 = 0) (h78 : σ0 78 = 0) : ∃ TD m CUR, TPre cx v k σ0 TD m CUR := by
  obtain ⟨TD, m, h77, hTD, h43, hm⟩ := hci.hTD
  obtain ⟨hLN, -, CUR, h44, hcur, hreg⟩ := hci.hJ h78
  rw [if_pos h49] at hreg
  exact ⟨TD, m, CUR, hci, hk, h46, h49, h78, h77, hTD, h43, hm, h44, hcur, hreg, hLN⟩

theorem TPre.room {cx : Ctx} {v k : ℕ} {σ0 : ℕ → ℤ} {TD m CUR : ℕ} (hp : TPre cx v k σ0 TD m CUR) :
    m + cx.R + 2 ≤ (cx.L + 1) * (cx.R + 1) ∧ TD + 1 ≤ cx.L := by
  have hv := hp.ci.hv
  have hs := sumS_le cx.I (v + 1) (by omega)
  rw [sumS_succ] at hs
  have hk := hp.hk
  have hTD := hp.hTD
  have hL : cx.L = (encList cx.I).length := rfl
  have h1 : TD + 1 ≤ cx.L := by omega
  have hm := hp.hm
  refine ⟨?_, h1⟩
  nlinarith

theorem TPre.snap {cx : Ctx} {v k : ℕ} {σ0 : ℕ → ℤ} {TD m CUR : ℕ} (hp : TPre cx v k σ0 TD m CUR)
    (hRoom : Room cx) :
    TSnap cx (snapT σ0 (colN cx.I v k)) v k (fOf cx σ0) (cx.NB0 + m * cx.ST) CUR := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hnL, hSTL⟩ := OB_ge cx
  obtain ⟨h1, h2⟩ := hp.room
  have hE1 := Nat.one_le_two_pow (n := cx.E)
  have hL3 : 3 ≤ cx.L := by
    have h := offN_succ_le_len cx.I v hp.ci.hv
    have : 1 ≤ cx.I.n * cx.I.n := Nat.mul_pos (by have := hp.ci.hv; omega) (by have := hp.ci.hv; omega)
    unfold offN at h; show 3 ≤ (encList cx.I).length; omega
  have h3 := Nat.mul_le_mul_right cx.ST h1
  have e3 : (m + cx.R + 2) * cx.ST = m * cx.ST + (cx.R + 1) * cx.ST + cx.ST := by ring
  have hci := hp.ci
  obtain ⟨hJ, ⟨NB, hNB, hcNB⟩, -⟩ := hp.hreg
  rw [hp.h43] at hNB
  have hNBe : NB = cx.NB0 + m * cx.ST := by exact_mod_cast hNB.symm
  have hlen := (fixI_le cx.I (fOf cx σ0) v (fun u hu _ => (hp.hLN u hu).2)).1
  unfold Room at hRoom
  unfold snapT
  refine ⟨hci.hv, hp.hk, ?_, ?_, ?_, ?_, ?_, hp.hcur, fun j hj => ?_, by omega, hlen, by omega, by omega⟩
  · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
      Function.update_of_ne (by norm_num)]; exact hci.sb.h40
  · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
      Function.update_of_ne (by norm_num)]; exact hci.sb.h42
  · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
      Function.update_of_ne (by norm_num)]; exact hp.h44
  · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
      Function.update_of_ne (by norm_num)]; exact hci.h45
  · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
      Function.update_self]
  · have := hp.hcur
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]; exact hJ j hj

noncomputable def TBc (cx : Ctx) (Bi : ℕ) : ℕ :=
  (2 + 4 + 2 + 2 + 2 + 2 + (CREPL cx.I.n cx.L + 2)) + ((3 + (3 * cx.P.length + 40) * (Bi + 1)) + TRPOST.cost)

theorem psi_inv16 (R L : ℕ) (ρ δ : ℝ) (G b : Prop) (t TD : ℕ) :
    Inv16 (fun σ : ℕ → ℤ => Ψ R L ρ δ G b t (σ 52).toNat TD) :=
  fun r r' h => by simp only [h 52 (by norm_num)]

theorem tloop_ht (cx : Ctx) (v k : ℕ) (σ0 : ℕ → ℤ) (TD m CUR : ℕ) (hp : TPre cx v k σ0 TD m CUR)
    (hRoom : Room cx) (Bi : ℕ) (e δ : ℝ) (he : 0 ≤ e) (hO : OracleOK cx Bi e) (G : Prop) :
    PSHT cx.W (PS.forL 51 (.v 41) (TRIAL cx.P)) (· = snapT σ0 (colN cx.I v k))
      (fun σ => TL cx (snapT σ0 (colN cx.I v k)) (cx.NB0 + m * cx.ST) cx.R σ ∧ σ 51 = cx.R)
      (fun σ => Ψ cx.R cx.L (1 + 3 * e) δ G
        (ListColorable (fixI cx.I (v + 1) (Function.update (fOf cx σ0) v (colN cx.I v k))))
        cx.R (σ 52).toNat (TD + 1))
      (fun σ => Ψ cx.R cx.L (1 + 3 * e) δ G
        (ListColorable (fixI cx.I (v + 1) (Function.update (fOf cx σ0) v (colN cx.I v k))))
        0 (σ 52).toNat (TD + 1))
      (cx.R * Bi) (forCost cx.R (Ex.size (.v 41)) (TBc cx Bi)) := by
  have hS := hp.snap hRoom
  set σT := snapT σ0 (colN cx.I v k) with hσT
  set NBT := cx.NB0 + m * cx.ST with hNBT
  set f := fOf cx σ0 with hf
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hnL, hSTL⟩ := OB_ge cx
  have hci := hp.ci
  have hv := hci.hv
  have hR1 : cx.R + 2 < 2 ^ cx.W := by
    have := hS.hroom
    have := Nat.one_le_two_pow (n := cx.E)
    have : cx.R + 1 ≤ (cx.R + 1) * cx.ST := Nat.le_mul_of_pos_right _ (by omega)
    omega

  set f' := Function.update f v (colN cx.I v k) with hf'
  obtain ⟨By, hBy, hRB, hyes, hno, hqE⟩ := hO (v + 1) f' (by omega) (fun u hu => by
    by_cases huv : u = v
    · subst huv; rw [hf', Function.update_self]; exact colN_mem _ _ _ hp.hk
    · rw [hf', Function.update_of_ne huv]; exact (hp.hLN u (by omega)).2)
  have hy : rInst (fixI cx.I v f) v (colN cx.I v k) = fixI cx.I (v + 1) f' := rInst_fixI _ _ _ _
  have h41 : σT 41 = cx.R := by
    rw [hσT, snapT, Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
      Function.update_of_ne (by norm_num)]; exact hci.sb.h41
  have hNBT100 := hS.hNB0
  refine PSHT.forL (Inv := fun j => TL cx σT NBT j)
    (g := fun j σ => Ψ cx.R cx.L (1 + 3 * e) δ G (ListColorable (fixI cx.I (v + 1) f')) j (σ 52).toNat (TD + 1))
    cx.R (by norm_num) (by simp [Ex.depth]) hR1 ?_ ?_ ?_ (fun j => psi_inv16 _ _ _ _ _ _ _ _) ?_ ?_
  · rintro σ rfl
    refine ⟨fun a ha ha' hT => ?_, ?_, fun a ha => ?_, 0, le_rfl, ?_⟩
    · rw [Function.update_of_ne (by simp only [TX] at hT; omega)]
    · rw [Function.update_of_ne (by norm_num), hσT, snapT, Function.update_of_ne (by norm_num),
        Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), hp.h43, hNBT]; simp
    · obtain ⟨NB, hNB, -, hz⟩ := hci.sb.hNB
      rw [hp.h43] at hNB
      have hNBe : NB = cx.NB0 + m * cx.ST := by exact_mod_cast hNB.symm
      rw [Function.update_of_ne (by omega), hσT, snapT, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hz a (by omega)
    · rw [Function.update_of_ne (by norm_num), hσT, snapT, Function.update_self]; simp
  · intro j σ hj hI
    have := hI.1 41 (by norm_num) (by omega) (by simp [TX])
    refine ⟨by simp [Ex.ok], ?_⟩
    simp only [Ex.eval]; rw [this, h41]
  · intro j σ z hI
    obtain ⟨hfr, h43, hz, Y, hY, h52⟩ := hI
    refine ⟨fun a ha ha' hT => ?_, ?_, fun a ha => ?_, Y, hY, ?_⟩
    · rw [Function.update_of_ne (by simp only [TX] at hT; omega)]; exact hfr a ha ha' hT
    · rw [Function.update_of_ne (by norm_num)]; exact h43
    · rw [Function.update_of_ne (by omega)]; exact hz a ha
    · rw [Function.update_of_ne (by norm_num)]; exact h52
  · intro j σ z
    simp only [Function.update_of_ne (show (52 : ℕ) ≠ 51 by norm_num)]
  · intro j hj
    have ht := trial_ht cx σT v k f NBT CUR hS j hj By Bi hBy e δ he G
      (ListColorable (fixI cx.I (v + 1) f')) (TD + 1) (by rw [hy]; exact hRB) (by rw [hy]; exact hyes)
      (by rw [hy]; exact hno) (by rw [hy]; exact hqE)
    refine ht.mono (fun _ h => h) (fun _ h => h) (psi_inv16 _ _ _ _ _ _ _ _) (psi_inv16 _ _ _ _ _ _ _ _)
      (psi_inv16 _ _ _ _ _ _ _ _) (psi_inv16 _ _ _ _ _ _ _ _) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      le_rfl ?_
    have := CREPL_mono cx.I.n hS.hlen
    unfold TBc
    omega

noncomputable def TPc (cx : Ctx) : ℕ :=
  3 + 3 + ((2 + 7 + 2 + 4 + 2 + 2 + 2 + 2 + (CREPL cx.I.n cx.L + 4)) + 0 + 2)

set_option maxHeartbeats 4000000 in
theorem tpost_ht (cx : Ctx) (v k : ℕ) (σ0 : ℕ → ℤ) (TD m CUR : ℕ) (hp : TPre cx v k σ0 TD m CUR)
    (hRoom : Room cx) (σ1 : ℕ → ℤ)
    (hTL : TL cx (snapT σ0 (colN cx.I v k)) (cx.NB0 + m * cx.ST) cx.R σ1) :
    SHT cx.W TPOST (· = σ1) (fun σ => (CI cx v (k + 1) σ ∧ σ 46 = k) ∧ σ 77 = (TD + 1 : ℕ) ∧
      (GoodC cx v k σ0 ∧ (ListColorable (fixI cx.I (v + 1) (Function.update (fOf cx σ0) v (colN cx.I v k)))
        ↔ cx.R + 1 ≤ 2 * (σ1 52).toNat) → GoodC cx v (k + 1) σ)) (TPc cx) := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hnL, hSTL⟩ := OB_ge cx
  obtain ⟨hr1, hr2⟩ := hp.room
  have hE1 := Nat.one_le_two_pow (n := cx.E)
  have hS := hp.snap hRoom
  have hroomS := hS.hroom
  set col := colN cx.I v k with hcol
  set NBT := cx.NB0 + m * cx.ST with hNBT
  set f := fOf cx σ0 with hf
  have hci := hp.ci
  have hv := hci.hv
  have hk := hp.hk
  have hcolm : col ∈ LN cx.I v := colN_mem _ _ _ hk
  obtain ⟨hfr1, h431, hz1, Y, hY, h52⟩ := hTL
  have hF : ∀ a, 16 ≤ a → a < NBT → ¬ TX a → a ≠ 50 → a ≠ 77 → σ1 a = σ0 a := by
    intro a h1 h2 h3 h4 h5
    rw [hfr1 a h1 h2 h3, snapT, Function.update_of_ne (by simp only [TX] at h3; omega),
      Function.update_of_ne h5, Function.update_of_ne h4]
  have h150 : σ1 50 = col := by
    rw [hfr1 50 (by norm_num) (by omega) (by simp [TX]), snapT, Function.update_of_ne (by norm_num),
      Function.update_of_ne (by norm_num), Function.update_self]
  have h177 : σ1 77 = (TD + 1 : ℕ) := by
    rw [hfr1 77 (by norm_num) (by omega) (by simp [TX]), snapT, Function.update_of_ne (by norm_num),
      Function.update_self, hp.h77]; push_cast; ring
  have hlen : (encList (fixI cx.I v f)).length ≤ cx.L := (fixI_le cx.I f v (fun u hu _ => (hp.hLN u hu).2)).1
  have hNBT100 := hS.hNB0
  have hNB0le : cx.NB0 ≤ NBT := by rw [hNBT]; omega
  obtain ⟨hJ0, ⟨NB', hNB', hcNB'⟩, hsep⟩ := hp.hreg
  rw [hp.h43] at hNB'
  rw [← hf] at hJ0 hcNB' hsep
  have hNBe : NB' = NBT := by exact_mod_cast hNB'.symm
  subst hNBe
  have hW0 : cx.W ≠ 0 := by rintro h; rw [h] at hroomS; simp at hroomS
  have hRST : cx.R * cx.ST + cx.ST = (cx.R + 1) * cx.ST := by ring
  have hRle : cx.R ≤ cx.R * cx.ST := Nat.le_mul_of_pos_right _ (by omega)
  have hY' : (σ1 52).toNat = Y := by rw [h52]; simp
  have h141 : σ1 41 = cx.R := by rw [hF 41 (by norm_num) (by omega) (by simp [TX]) (by norm_num) (by norm_num)]; exact hci.sb.h41
  have hTX : ∀ a, (a = 16 ∨ a = 17 ∨ a = 18 ∨ a = 40 ∨ a = 41 ∨ a = 42 ∨ (cx.inB ≤ a ∧ a ≤ cx.OB)) → ¬ TX a :=
    fun a ha => by simp only [TX]; omega
  have hm2 : m + cx.R ≤ (TD + 1) * (cx.R + 1) := by have := hp.hm; nlinarith
  have hm3 : m + cx.R + 1 ≤ (TD + 1) * (cx.R + 1) := by have := hp.hm; nlinarith
  have hTDs := hp.hTD

  unfold TPOST
  refine (SHT.ifLe (s := ACCEPT) (T := 2 + 7 + 2 + 4 + 2 + 2 + 2 + 2 + (CREPL cx.I.n (encList (fixI cx.I v f)).length + 4)) (by simp [Ex.depth]) (by simp [Ex.depth]) ?_ ?_ ?_).mono (fun _ h => h) (fun _ h => h) ?_
  · intro σ hσ; subst σ
    refine ⟨⟨by simp [Ex.ok], by simp [Ex.ok, hW0], ?_⟩, ⟨by show (2 : ℕ) < 2 ^ cx.W; omega, by simp [Ex.ok], ?_⟩⟩
    · simp only [Ex.eval, h141]
      rw [show (cx.R : ℤ) + 1 = ((cx.R + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; omega
    · simp only [Ex.eval, h52]
      rw [show (2 : ℤ) * Y = ((2 * Y : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; omega
  ·
    apply SHT.of_forall'
    rintro σ1' ⟨hσ, hle⟩; subst σ1'
    simp only [Ex.eval, h141, h52] at hle
    have hle' : cx.R + 1 ≤ 2 * Y := by exact_mod_cast hle
    have a1 : CUR + (encList (fixI cx.I v f)).length ≤ NBT + cx.R * cx.ST := by omega
    have a2 : cx.OB + 1 + v < NBT + cx.R * cx.ST := by omega
    have a3 : NBT + cx.R * cx.ST + cx.ST + 2 * cx.L + 100 < 2 ^ cx.W := by omega
    have hA := accept_ht cx v col f (NBT + cx.R * cx.ST) CUR σ1
      (by rw [hF 18 (by norm_num) (by omega) (by simp [TX]) (by norm_num) (by norm_num)]; exact hci.sb.h18)
      (by rw [hF 40 (by norm_num) (by omega) (by simp [TX]) (by norm_num) (by norm_num)]; exact hci.sb.h40)
      (by rw [hF 42 (by norm_num) (by omega) (by simp [TX]) (by norm_num) (by norm_num)]; exact hci.sb.h42)
      h431
      (by rw [hF 44 (by norm_num) (by omega) (by simp [TX]) (by norm_num) (by norm_num)]; exact hp.h44)
      (by rw [hF 45 (by norm_num) (by omega) (by simp [TX]) (by norm_num) (by norm_num)]; exact hci.h45)
      h150 hz1 hp.hcur
      (fun j hj => by
        have := hp.hcur
        rw [hF (CUR + j) (by omega) (by omega) (by simp only [TX]; omega) (by omega) (by omega)]; exact hJ0 j hj)
      a1 hsep hcolm hv a2 hlen a3 hSTL
    refine hA.mono (fun _ h => h) ?_ le_rfl
    rintro σ ⟨hfr2, h49, hobv, h43, h44, hreg, hz⟩
    have hF2 : ∀ a, 16 ≤ a → a < NBT → ¬ TX a → ¬ AX cx v a → a ≠ 50 → a ≠ 77 → σ a = σ0 a := by
      intro a h1 h2 h3 h4 h5 h6
      rw [hfr2 a h1 (by omega) h4]; exact hF a h1 h2 h3 h5 h6
    have hlen' : (encList (fixI cx.I (v + 1) (Function.update f v col))).length ≤ cx.L := (fixI_le cx.I (Function.update f v col) (v + 1) (fun u hu _ => by
      by_cases huv : u = v
      · subst huv; rw [Function.update_self]; exact hcolm
      · rw [Function.update_of_ne huv]; exact (hp.hLN u (by omega)).2)).1
    have hfu : ∀ u < v, fOf cx σ u = f u := fun u hu => fOf_congr cx σ σ0 u
      (hF2 _ (by omega) (by omega) (by simp only [TX]; omega) (by simp only [AX]; omega) (by omega) (by omega))
    have hfv : fOf cx σ v = col := by simp [fOf, hobv]
    have hfix : fixI cx.I (v + 1) (fOf cx σ) = fixI cx.I (v + 1) (Function.update f v col) := by
      apply fixI_congr; intro u hu
      by_cases huv : u = v
      · subst huv; rw [Function.update_self, hfv]
      · rw [Function.update_of_ne huv, hfu u (by omega)]
    have h77 : σ 77 = (TD + 1 : ℕ) := by
      rw [hfr2 77 (by norm_num) (by omega) (by simp only [AX]; omega)]; exact h177
    have h78 : σ 78 = 0 := by
      rw [hF2 78 (by norm_num) (by omega) (by simp [TX]) (by simp only [AX]; omega) (by norm_num)
        (by norm_num)]; exact hp.h78
    have hLNσ : ∀ u < v, 0 ≤ σ (cx.OB + 1 + u) ∧ fOf cx σ u ∈ LN cx.I u := fun u hu => by
      rw [hF2 (cx.OB + 1 + u) (by omega) (by omega) (by simp only [TX]; omega) (by simp only [AX]; omega) (by omega)
        (by omega), hfu u hu]
      exact hp.hLN u hu
    have hci' : CI cx v (k + 1) σ := by
      refine ⟨SB.transfer hci.sb (fun a ha => hF2 a (by omega) (by omega) (hTX a ha)
        (by simp only [AX]; omega) (by omega) (by omega))
        ⟨NBT + cx.R * cx.ST + cx.ST, h43, by omega, fun a ha => hz a (by omega)⟩, hv, by omega,
        ?_, ?_, ?_, Or.inl h78, Or.inr h49, fun h => absurd (h.symm.trans h78) (by norm_num),
        ⟨TD + 1, m + cx.R + 1, h77, by omega, ?_, hm3⟩, fun _ => ⟨hLNσ, fun _ => ⟨by rw [hobv]; positivity,
          by rw [hfv]; exact hcolm⟩, NBT + cx.R * cx.ST + 1, h44, by omega, ?_⟩⟩
      · rw [hF2 45 (by norm_num) (by omega) (by simp [TX]) (by simp only [AX]; omega) (by norm_num)
          (by norm_num)]; exact hci.h45
      · rw [hF2 47 (by norm_num) (by omega) (by simp [TX]) (by simp only [AX]; omega) (by norm_num)
          (by norm_num)]; exact hci.h47
      · rw [hF2 48 (by norm_num) (by omega) (by simp [TX]) (by simp only [AX]; omega) (by norm_num)
          (by norm_num)]; exact hci.h48
      · rw [h43, hNBT]; push_cast; ring
      · rw [if_neg (by rw [h49]; norm_num)]; unfold JReg; rw [hfix]
        exact ⟨hreg, ⟨NBT + cx.R * cx.ST + cx.ST, h43, by omega⟩, Or.inr (by omega)⟩
    refine ⟨⟨hci', ?_⟩, h77, fun ⟨_, hb⟩ => ?_⟩
    · rw [hF2 46 (by norm_num) (by omega) (by simp [TX]) (by simp only [AX]; omega) (by norm_num)
        (by norm_num)]; exact hp.h46
    · have hb' := hb.mpr (by rw [hY']; exact hle')
      refine ⟨h78, fun u hu => (hLNσ u hu).2, ?_⟩
      rw [if_neg (by rw [h49]; norm_num), hfv, hfix]
      exact ⟨hcolm, hb'⟩
  ·
    intro σ hσ hle; subst σ
    simp only [Ex.eval, h141, h52] at hle
    have hle' : ¬ cx.R + 1 ≤ 2 * Y := fun h => hle (by exact_mod_cast h)
    have h49 : σ1 49 = 0 := by
      rw [hF 49 (by norm_num) (by omega) (by simp [TX]) (by norm_num) (by norm_num)]; exact hp.h49
    have h78 : σ1 78 = 0 := by
      rw [hF 78 (by norm_num) (by omega) (by simp [TX]) (by norm_num) (by norm_num)]; exact hp.h78
    have hfu : ∀ u ≤ v, fOf cx σ1 u = f u := fun u hu => fOf_congr cx σ1 σ0 u
      (hF _ (by omega) (by omega) (by simp only [TX]; omega) (by omega) (by omega))
    have hfix : fixI cx.I v (fOf cx σ1) = fixI cx.I v f :=
      fixI_congr _ _ _ _ (fun u hu => hfu u (by omega))
    have hLNσ : ∀ u < v, 0 ≤ σ1 (cx.OB + 1 + u) ∧ fOf cx σ1 u ∈ LN cx.I u := fun u hu => by
      rw [hF (cx.OB + 1 + u) (by omega) (by omega) (by simp only [TX]; omega) (by omega) (by omega), hfu u (by omega)]
      exact hp.hLN u hu
    have hci' : CI cx v (k + 1) σ1 := by
      refine ⟨SB.transfer hci.sb (fun a ha => hF a (by omega) (by omega) (hTX a ha) (by omega) (by omega))
        ⟨NBT + cx.R * cx.ST, h431, by omega, hz1⟩, hv, by omega,
        ?_, ?_, ?_, Or.inl h78, Or.inl h49, fun h => absurd (h.symm.trans h78) (by norm_num),
        ⟨TD + 1, m + cx.R, h177, by omega, ?_, hm2⟩, fun _ => ⟨hLNσ, fun h => absurd (h.symm.trans h49)
          (by norm_num), CUR, ?_, hp.hcur, ?_⟩⟩
      · rw [hF 45 (by norm_num) (by omega) (by simp [TX]) (by norm_num) (by norm_num)]; exact hci.h45
      · rw [hF 47 (by norm_num) (by omega) (by simp [TX]) (by norm_num) (by norm_num)]; exact hci.h47
      · rw [hF 48 (by norm_num) (by omega) (by simp [TX]) (by norm_num) (by norm_num)]; exact hci.h48
      · rw [h431, hNBT]; push_cast; ring
      · rw [hF 44 (by norm_num) (by omega) (by simp [TX]) (by norm_num) (by norm_num)]; exact hp.h44
      · rw [if_pos h49]; unfold JReg; rw [hfix]
        refine ⟨fun j hj => ?_, ⟨NBT + cx.R * cx.ST, h431, by omega⟩, hsep⟩
        have := hp.hcur
        rw [hF (CUR + j) (by omega) (by omega) (by simp only [TX]; omega) (by omega) (by omega)]; exact hJ0 j hj
    refine ⟨⟨hci', ?_⟩, h177, fun ⟨hG, hb⟩ => ?_⟩
    · rw [hF 46 (by norm_num) (by omega) (by simp [TX]) (by norm_num) (by norm_num)]; exact hp.h46
    · have hnb : ¬ ListColorable (fixI cx.I (v + 1) (Function.update f v col)) :=
        fun h => hle' (by rw [← hY']; exact hb.mp h)
      obtain ⟨-, hGL, hG3⟩ := hG
      rw [if_pos hp.h49] at hG3
      obtain ⟨hc0, j, hkj, hjs, hcj⟩ := hG3
      refine ⟨h78, fun u hu => (hLNσ u hu).2, ?_⟩
      rw [if_pos h49, hfix]
      refine ⟨hc0, j, ?_, hjs, ?_⟩
      · rcases Nat.lt_or_ge k j with h | h
        · omega
        · exact absurd (by rw [show j = k by omega] at hcj; exact hcj) hnb
      · rwa [fixI_congr cx.I (v + 1) _ (Function.update f v (colN cx.I v j)) (fun u hu => by
          by_cases huv : u = v
          · subst huv; simp
          · rw [Function.update_of_ne huv, Function.update_of_ne huv, hfu u (by omega)])]
  · have := CREPL_mono cx.I.n hlen
    unfold TPc; simp only [Ex.size]; omega

noncomputable def CTEST (cx : Ctx) (Bi : ℕ) : ℕ :=
  TPRE.cost + (forCost cx.R (Ex.size (.v 41)) (TBc cx Bi) + TPc cx)

theorem test_ht (cx : Ctx) (v k : ℕ) (hk : k < szN cx.I v) (Bi : ℕ) (e δ : ℝ) (he : 0 ≤ e)
    (hδ : (1 / 2 : ℝ) ^ cx.R * (1 + 3 * e) ^ cx.R ≤ δ) (hO : OracleOK cx Bi e) (hRoom : Room cx) :
    PSHT cx.W (TEST cx.P) (fun σ => (CI cx v k σ ∧ σ 46 = k) ∧ σ 49 = 0 ∧ σ 78 = 0)
      (fun σ => CI cx v (k + 1) σ ∧ σ 46 = k) (hC cx δ v (k + 1)) (hC cx δ v k)
      (0 + (cx.R * Bi + 0)) (CTEST cx Bi) := by
  apply PSHT.of_forall
  rintro σ0 ⟨⟨hci, h46⟩, h49, h78⟩
  obtain ⟨TD, m, CUR, hp⟩ := tpre_of cx v k hk σ0 hci h46 h49 h78
  have hρ : (0 : ℝ) ≤ 1 + 3 * e := by linarith
  refine PSHT.seq ?_ (PSHT.seq (tloop_ht cx v k σ0 TD m CUR hp hRoom Bi e δ he hO (GoodC cx v k σ0)) ?_)
  · apply PSHT.st _ (psi_inv16 _ _ _ _ _ _ _ _) (hC_inv16 _ _ _ _)
    intro σ0' hσ0'; subst σ0'
    refine (tpre_ht cx v k hk σ0 hci h46 hRoom).mono (fun _ h => h) ?_ le_rfl
    intro σ hσ
    refine ⟨hσ, ?_⟩
    rw [hσ]
    have h52 : (snapT σ0 (colN cx.I v k) 52).toNat = 0 := by simp [snapT]
    unfold snapT at h52
    simp only [h52]
    unfold hC
    rw [hp.h77]
    simpa using psi_start cx.R cx.L (1 + 3 * e) δ hρ hδ (GoodC cx v k σ0) _ TD
  · apply PSHT.st _ (hC_inv16 _ _ _ _) (psi_inv16 _ _ _ _ _ _ _ _)
    rintro σ1 ⟨hTL, -⟩
    refine (tpost_ht cx v k σ0 TD m CUR hp hRoom σ1 hTL).mono (fun _ h => h) ?_ le_rfl
    rintro σ ⟨hci', h77, hgood⟩
    refine ⟨hci', ?_⟩
    obtain ⟨-, -, -, Y, hY, h52⟩ := hTL
    have hY' : (σ1 52).toNat = Y := by rw [h52]; simp
    have he1 := psi_end cx.R cx.L (1 + 3 * e) δ (GoodC cx v k σ0)
      (ListColorable (fixI cx.I (v + 1) (Function.update (fOf cx σ0) v (colN cx.I v k)))) Y (TD + 1) hY
    rw [hY']
    refine he1.trans ?_
    unfold hC
    rw [h77, Int.toNat_natCast]
    rw [hY'] at hgood
    gcongr
    split_ifs with h1 h2 <;> first | exact absurd (hgood h1) h2 | norm_num

end KColoringFaster.ListBootstrap.L31


