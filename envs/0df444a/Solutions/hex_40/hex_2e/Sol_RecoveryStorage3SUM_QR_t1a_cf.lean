-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.t1a_cf
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:58:46.339864+00:00
-- url     : https://prove2.me/submissions/7c40f80f-f2fc-48ae-b71e-962449fc3767

import Mathlib
import Definitions.hex_0d.hex_6d.Def_RecoveryStorage3SUM_I1U3

set_option autoImplicit false

namespace RS3_RR.N.A.QTcf

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

theorem ostep_cf {w : ℕ} (N : ℕ) (f : ℕ → ℕ) (ω : Coins) (Pg : List OInstr) (hcf : OCoinFree Pg)
    (pc g : ℕ) (m : ℤ → BitVec w) {pc' g2 : ℕ} {m' : ℤ → BitVec w}
    (h : ostep N f ω Pg pc g m = some (pc', g2, m')) : g2 = g := by
  unfold ostep at h
  rcases hI : Pg.getD pc (.base .halt) with I | ⟨i, j⟩
  · rw [hI] at h
    cases I with
    | coin i j =>
      exfalso
      by_cases hp : pc < Pg.length
      · rw [List.getD_eq_getElem _ _ hp] at hI
        exact hcf i j (hI ▸ List.getElem_mem hp)
      · rw [List.getD_eq_default _ _ (by omega)] at hI
        cases hI
    | _ => simp only [ostepI, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;> omega
  · rw [hI] at h
    simp only [ostepI, Option.some.injEq, Prod.mk.injEq] at h; omega

theorem oexecC_cf {w : ℕ} (N : ℕ) (f : ℕ → ℕ) (ω : Coins) (Pg : List OInstr) (hcf : OCoinFree Pg) :
    ∀ (t pc g : ℕ) (m : ℤ → BitVec w) {m' : ℤ → BitVec w} {gf : ℕ},
      oexecC N f ω Pg t pc g m = some (m', gf) → gf = g := by
  intro t
  induction t with
  | zero => intro pc g m m' gf h; simp [oexecC] at h
  | succ t ih =>
    intro pc g m m' gf h
    simp only [oexecC] at h
    rcases hs : ostep N f ω Pg pc g m with _ | ⟨pc', g2, m2⟩
    · rw [hs] at h; simp at h; omega
    · rw [hs] at h
      have := ih pc' g2 m2 h
      have := ostep_cf N f ω Pg hcf pc g m hs
      omega

theorem loop_run_cf (K : ICtx) (Pg : List OInstr) (hops : ∀ I ∈ Pg, OpsOK K.wa I)
    (hwin : Win K.wh Pg.length) (hcf : OCoinFree Pg) :
    ∀ (t pc : ℕ) (mg mg' : ℤ → BitVec K.wg) (Zs : ZS) (c : ℕ),
      IState K Pg 0 Zs pc mg (-1) → oexecC K.Ng K.fg K.ωc Pg t pc 0 mg = some (mg', 0) →
      ZRC K.E K.wh (interpLoop K) Zs c (t * (Kc K + 205) + 5)
        (fun Z' c' => ∃ pcf, IState K Pg 0 Z' pcf mg' 0 ∧ c' = c) := by
  have hw2 : 2 ≤ K.wh := by have := K.hW; have := K.hwg; omega
  have hpos : (0 : ℤ) < 2 ^ (K.wh - 2) := by positivity
  intro t
  induction t with
  | zero => intro pc mg mg' Zs c _ hex; simp [oexecC] at hex
  | succ t ih =>
    intro pc mg mg' Zs c h hex
    have hb := body_run K hops hwin (c := c) h (by push_cast; exact hpos) Zs (Agr.refl _)
    have hneg : ((Zs.emb K.wh).v RUN).toInt < 0 := by
      show (iv K.wh (Zs.v RUN)).toInt < 0
      rw [h.hrun, toInt_run hw2 _ (Or.inl rfl)]; norm_num
    obtain ⟨t1, A1, c1, E1, ⟨Z1, rfl, Zs1, hP, hA⟩, ht1⟩ := hb
    simp only [oexecC] at hex
    unfold StepPost at hP
    rcases hs : ostep K.Ng K.fg K.ωc Pg pc 0 mg with _ | ⟨pc', g2, mg2⟩
    · rw [hs] at hex hP
      obtain ⟨rfl, -⟩ : mg = mg' ∧ (0 : ℕ) = 0 := by simpa using hex
      obtain ⟨h1, rfl⟩ := hP
      have h1' := h1.agr hA
      have hnn : ¬ ((Z1.emb K.wh).v RUN).toInt < 0 := by
        show ¬ (iv K.wh (Z1.v RUN)).toInt < 0
        rw [h1'.hrun, toInt_run hw2 _ (Or.inr rfl)]; norm_num
      refine ⟨t1 + 5 + 5, _, _, HExec.loopT _ _ _ _ _ _ _ _ _ _ hneg E1 (HExec.loopF _ _ _ _ hnn),
        ⟨Z1, rfl, pc, h1', rfl⟩, ?_⟩
      have : t1 + 5 + 5 ≤ (Kc K + 205) + 5 := by omega
      calc t1 + 5 + 5 ≤ (Kc K + 205) + 5 := this
        _ ≤ (t + 1) * (Kc K + 205) + 5 := by nlinarith
    · rw [hs] at hex hP
      obtain ⟨h1, rfl⟩ := hP
      have hg2 : g2 = 0 := ostep_cf K.Ng K.fg K.ωc Pg hcf pc 0 mg hs
      subst hg2
      obtain ⟨t2, A2, c3, E2, hp2, ht2⟩ := ih pc' mg2 mg' Z1 c1 (h1.agr hA) hex
      refine ⟨t1 + 5 + t2, A2, c3, HExec.loopT _ _ _ _ _ _ _ _ _ _ hneg E1 E2, hp2, ?_⟩
      have : (t + 1) * (Kc K + 205) + 5 = (Kc K + 205) + (t * (Kc K + 205) + 5) := by ring
      omega

end RS3_RR.N.A.QTcf

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RS3_RR.N RS3_RR.N.A RS3_RR.N.A.QTcf in
theorem solution (K : RS3_RR.N.A.ICtx) (Pg : List OInstr) (hops : ∀ I ∈ Pg, OpsOK K.wa I)
    (hwin : Win K.wh Pg.length) (hcf : OCoinFree Pg) {t : ℕ} {mg mg' : ℤ → BitVec K.wg}
    (hrun : oexec K.Ng K.fg Pg K.ωc t 0 0 mg = some mg') {Zs : ZS} (hJ : K.J Zs)
    (hG : ∀ z, InGr K.wa z → K.img Zs z = ((mg z).toNat : ℤ)) (hWG : Zs.v WGV = K.wg) (c : ℕ) :
    ZRC K.E K.wh (interpA K Pg) Zs c
      (setupNCost K.wg Pg + (t * (3 * K.cT + K.cE + K.cN + 245) + 5))
      (fun Z' c' => c' = c ∧ (∀ z, InGr K.wa z → K.img Z' z = ((mg' z).toNat : ℤ)) ∧ K.J Z') := by
  obtain ⟨gf, hcx⟩ := oexecC_of_oexec K.Ng K.fg K.ωc Pg t 0 0 mg mg' hrun
  have hgf : gf = 0 := oexecC_cf K.Ng K.fg K.ωc Pg hcf t 0 0 mg hcx
  subst hgf
  have hk : RS3_RR.N.A.Kc K + 205 = 3 * K.cT + K.cE + K.cN + 245 := by unfold RS3_RR.N.A.Kc; omega
  rw [← hk]
  refine RS3_RR.N.A.ZRC.seq (RS3_RR.N.A.setupA_run K Pg hwin hJ hG hWG (c := c)) ?_
  rintro Z1 c1 ⟨h1, rfl⟩
  refine (loop_run_cf K Pg hops hwin hcf t 0 mg mg' Z1 c1 h1 hcx).mono le_rfl ?_
  rintro Z' c' ⟨pcf, hI, rfl⟩
  exact ⟨rfl, hI.hG, hI.hJ⟩
