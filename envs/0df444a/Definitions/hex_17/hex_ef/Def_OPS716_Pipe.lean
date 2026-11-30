-- Prove2me | Definitions.hex_17.hex_ef.Def_OPS716_Pipe
-- name    : OPS716_Pipe
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T07:21:09.795129+00:00
-- url     : https://prove2.me/theorems/17efd454-459d-5ae6-a0c0-74a17919b5ae
-- title:
--   Invertible value and gradient pipeline: Φ = Δ(S+T), G = Δ·BCB + (Φ+Δ)B in O(m^ω)
-- statement:
--   Library unit for the proof of Theorem 1.1 of *Fast Odd Permutation Sums in Characteristic Two*. It defines and verifies the invertible value-and-gradient pipeline: for an invertible $m\times m$ matrix $A$ ($m\ge1$) stored in memory, the program computes the value $\Phi(A)$ of the odd permutation sum and the whole transposed formal gradient $G=\nabla\Phi(A)^\top$, at cost at most $K\,m^\omega$ for an explicit constant $K$.
--
--   The program follows Section 4. It pads $A$ to dyadic size, obtains $B=A^{-1}$ and $\Delta=\det A$ from the rank-minor program, and computes the uncrossed sum $S$ by triangular products and the crossed sum $T$ by the binary interval decomposition with rectangular products. It then forms
--   $$\Phi=\Delta\,(S+T),\qquad G=\Delta\,BCB+(\Phi+\Delta)\,B$$
--   (Lemma 3.4, Proposition 4.2), where $C$ is the gradient-coefficient matrix with entries $C_{pj}=A_{pj}^2B_{jp}$.
-- source:
--   Fast Odd Permutation Sums in Characteristic Two (mission 716 paper), Sections 3-4 and Theorem 1.1

import Definitions.hex_7d.hex_27.Def_OPS716_Rank
import Definitions.hex_b9.hex_df.Def_OPS716_Cross

section
set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

noncomputable def plK (ω Cₘ : ℝ) (nₘ : ℕ) : ℝ :=
  8 * rkK ω Cₘ nₘ + 8 * ctK ω Cₘ nₘ + 4 * rmK Cₘ nₘ + 11

namespace PL

def L (v : ℕ) : IndexExpr := .literal v
def R (k : ℕ) : IndexExpr := IE.ri (.literal k) (.literal 0)

def iM (w : ℕ) : ℕ := w
def iH (w : ℕ) : ℕ := w + 1
def iP (w : ℕ) : ℕ := w + 2
def iWS (w : ℕ) : ℕ := w + 4
def iR (w : ℕ) : ℕ := w + 8
def iRows (w : ℕ) : ℕ := w + 9
def iCols (w : ℕ) : ℕ := w + 10
def iRI (w : ℕ) : ℕ := w + 11
def iCI (w : ℕ) : ℕ := w + 12
def iBig (w : ℕ) : ℕ := w + 20

def fA (sf : ℕ) : ℕ := sf
def fAI (sf : ℕ) : ℕ := sf + 1
def fINV (sf : ℕ) : ℕ := sf + 2
def fDET (sf : ℕ) : ℕ := sf + 3
def fB (sf : ℕ) : ℕ := sf + 4
def fBI (sf : ℕ) : ℕ := sf + 5
def fX (sf : ℕ) : ℕ := sf + 6
def fXt (sf : ℕ) : ℕ := sf + 7
def fU (sf : ℕ) : ℕ := sf + 8
def fQ (sf : ℕ) : ℕ := sf + 9
def fP (sf : ℕ) : ℕ := sf + 10
def fPt (sf : ℕ) : ℕ := sf + 11
def fY (sf : ℕ) : ℕ := sf + 12
def fS (sf : ℕ) : ℕ := sf + 13
def fT (sf : ℕ) : ℕ := sf + 14
def fBt (sf : ℕ) : ℕ := sf + 15
def fZ1 (sf : ℕ) : ℕ := sf + 16
def fA2 (sf : ℕ) : ℕ := sf + 17
def fC (sf : ℕ) : ℕ := sf + 18
def fP1 (sf : ℕ) : ℕ := sf + 19
def fP2 (sf : ℕ) : ℕ := sf + 20
def fG1 (sf : ℕ) : ℕ := sf + 21
def fG2 (sf : ℕ) : ℕ := sf + 22
def fSUM (sf : ℕ) : ℕ := sf + 23
def fPD (sf : ℕ) : ℕ := sf + 24
def fA0 (sf : ℕ) : ℕ := sf + 25
def fBig (sf : ℕ) : ℕ := sf + 40

section Progs
variable {F : Type*} [Field F]

def hloop (w : ℕ) : AlgebraicProgram F :=
  .sequence (.setIndex (IE.ia (L (iH w)) (L 0)) (L 0))
   (.sequence (.setIndex (IE.ia (L (iP w)) (L 0)) (L 1))
    (.loop (.less (R (iP w)) (R (iM w)))
      (.sequence (.setIndex (IE.ia (L (iH w)) (L 0)) (.add (R (iH w)) (L 1)))
        (.setIndex (IE.ia (L (iP w)) (L 0)) (.mul (R (iP w)) (L 2))))))

def invLoop (ws kdst ksrc : ℕ) (len : IndexExpr) : AlgebraicProgram F :=
  forLoop ws len (.setIndex (IE.ia (L kdst) (IE.ri (L ksrc) (ci ws))) (ci ws))

def mupper (ws : ℕ) (κZ a : IndexExpr) : AlgebraicProgram F :=
  loop2 ws a a (.branch (.less (ci ws) (cj ws)) (.constant (IE.fa κZ (ci ws) (cj ws)) 1)
    (.constant (IE.fa κZ (ci ws) (cj ws)) 0))

variable [DecidableEq F]

def progA1 (w sf : ℕ) (κA me : IndexExpr) : AlgebraicProgram F :=
  .sequence (.setIndex (IE.ia (L (iM w)) (L 0)) me)
  (.sequence (mcopy (iWS w) (L (fA0 sf)) κA (R (iM w)) (R (iM w)) (L 0) (L 0) (L 0) (L 0))
  (.sequence (hloop w)
  (.sequence (mfill (iWS w) (L (fA sf)) (R (iP w)) (R (iP w)) 0)
  (.sequence (mcopy (iWS w) (L (fA sf)) (L (fA0 sf)) (R (iM w)) (R (iM w)) (L 0) (L 0) (L 0) (L 0))
  (.sequence (mdiag (iWS w) (L (fAI sf)) (R (iP w)))
   (mcopy (iWS w) (L (fAI sf)) (L (fA0 sf)) (R (iM w)) (R (iM w)) (L 0) (L 0) (L 0) (L 0)))))))

noncomputable def progA2 (M : AlgebraicProgram F) (nₘ : ℕ) (w sf : ℕ) : AlgebraicProgram F :=
  .sequence (rankMinor M nₘ (iBig w) (fBig sf) (L (fA sf)) (R (iH w)) (R (iM w))
      (iR w) (iRows w) (iCols w) (fINV sf) (fDET sf))
  (.sequence (invLoop (iWS w) (iRI w) (iRows w) (R (iM w)))
  (.sequence (invLoop (iWS w) (iCI w) (iCols w) (R (iM w)))
  (.sequence (mselR (iWS w) (L (fZ1 sf)) (L (fINV sf)) (L (iCI w)) (R (iM w)) (R (iM w)) (L 0))
   (mselC (iWS w) (L (fB sf)) (L (fZ1 sf)) (L (iRI w)) (R (iM w)) (R (iM w)) (L 0)))))

noncomputable def progS (M : AlgebraicProgram F) (nₘ : ℕ) (w sf : ℕ) : AlgebraicProgram F :=
  let m := R (iM w)
  .sequence (mtrans (iWS w) (L (fBt sf)) (L (fB sf)) m m)
  (.sequence (mzip .mul (iWS w) (L (fX sf)) (L (fA sf)) (L (fBt sf)) m m)
  (.sequence (mtrans (iWS w) (L (fXt sf)) (L (fX sf)) m m)
  (.sequence (mupper (iWS w) (L (fU sf)) m)
  (.sequence (rectMul M nₘ (iBig w) (fBig sf) (L (fQ sf)) (L (fXt sf)) (L (fU sf)) m m m)
  (.sequence (rectMul M nₘ (iBig w) (fBig sf) (L (fP sf)) (L (fU sf)) (L (fQ sf)) m m m)
  (.sequence (mtrans (iWS w) (L (fPt sf)) (L (fP sf)) m m)
  (.sequence (mzip .mul (iWS w) (L (fY sf)) (L (fX sf)) (L (fPt sf)) m m)
  (.sequence (mfill (iWS w) (L (fS sf)) (L 1) (L 1) 0)
   (maccum (iWS w) (L (fS sf)) (L (fY sf)) m m)))))))))

noncomputable def progT (M : AlgebraicProgram F) (nₘ : ℕ) (w sf : ℕ) : AlgebraicProgram F :=
  .sequence (mdiag (iWS w) (L (fBI sf)) (R (iP w)))
  (.sequence (mcopy (iWS w) (L (fBI sf)) (L (fB sf)) (R (iM w)) (R (iM w)) (L 0) (L 0) (L 0) (L 0))
   (crossT M nₘ (iBig w) (fBig sf) (L (fAI sf)) (L (fBI sf)) (R (iH w)) (fT sf)))

noncomputable def progG (M : AlgebraicProgram F) (nₘ : ℕ) (w sf : ℕ) (kphi kG : ℕ) :
    AlgebraicProgram F :=
  let m := R (iM w)
  .sequence (mzip .add (iWS w) (L (fSUM sf)) (L (fS sf)) (L (fT sf)) (L 1) (L 1))
  (.sequence (mzip .mul (iWS w) (L kphi) (L (fDET sf)) (L (fSUM sf)) (L 1) (L 1))
  (.sequence (mzip .mul (iWS w) (L (fA2 sf)) (L (fA sf)) (L (fA sf)) m m)
  (.sequence (mzip .mul (iWS w) (L (fC sf)) (L (fA2 sf)) (L (fBt sf)) m m)
  (.sequence (rectMul M nₘ (iBig w) (fBig sf) (L (fP1 sf)) (L (fB sf)) (L (fC sf)) m m m)
  (.sequence (rectMul M nₘ (iBig w) (fBig sf) (L (fP2 sf)) (L (fP1 sf)) (L (fB sf)) m m m)
  (.sequence (mscale (iWS w) (L (fG1 sf)) (L (fP2 sf)) (L (fDET sf)) m m)
  (.sequence (mzip .add (iWS w) (L (fPD sf)) (L kphi) (L (fDET sf)) (L 1) (L 1))
  (.sequence (mscale (iWS w) (L (fG2 sf)) (L (fB sf)) (L (fPD sf)) m m)
   (mzip .add (iWS w) (L kG) (L (fG1 sf)) (L (fG2 sf)) m m)))))))))
end Progs
end PL

section
variable {F : Type*} [Field F] [DecidableEq F]

noncomputable def pipeline (M : AlgebraicProgram F) (nₘ : ℕ) (w sf : ℕ) (κA me : IndexExpr)
    (kphi kG : ℕ) : AlgebraicProgram F :=
  .sequence (PL.progA1 w sf κA me)
  (.sequence (PL.progA2 M nₘ w sf)
  (.sequence (PL.progS M nₘ w sf)
  (.sequence (PL.progT M nₘ w sf)
   (PL.progG M nₘ w sf kphi kG))))

namespace PL

theorem eval_R (n k : ℕ) (r : ℕ → ℕ) : (R k).eval n r = r (iaddr k 0) := by
  simp [R, IE.eval_ri, IndexExpr.eval]
theorem eval_R_arr (n k : ℕ) (u : MachineState F) : (R k).eval n u.indices = arr u k 0 := by
  rw [eval_R]; rfl
theorem eval_L (n v : ℕ) (r : ℕ → ℕ) : (L v).eval n r = v := rfl

theorem stabR {K : ℕ → Prop} {n : ℕ} {r0 : ℕ → ℕ} {k : ℕ} (hk : ¬ K k) : Stab K n r0 (R k) :=
  Stab.ri hk (Stab.lit 0)
theorem stabL {K : ℕ → Prop} {n : ℕ} {r0 : ℕ → ℕ} (v : ℕ) : Stab K n r0 (L v) := Stab.lit v

theorem Eff.trans' [Zero F] {KF KI : ℕ → Prop} {s t u : MachineState F}
    (h1 : Eff KF KI s t) (h2 : Eff KF KI t u) : Eff KF KI s u :=
  (h1.trans h2).mono (fun _ h => h.elim id id) (fun _ h => h.elim id id)

theorem Eff.mat_eq [Zero F] {KF KI : ℕ → Prop} {s t : MachineState F} (h : Eff KF KI s t)
    {κ : ℕ} (hκ : ¬ KF κ) : mat t κ = mat s κ := funext fun i => funext fun j => h.frF κ hκ i j
theorem Eff.arr_eq [Zero F] {KF KI : ℕ → Prop} {s t : MachineState F} (h : Eff KF KI s t)
    {κ : ℕ} (hκ : ¬ KI κ) : arr t κ = arr s κ := funext fun i => h.frI κ hκ i

theorem RMValid.congr {A A' : ℕ → ℕ → F} {m c : ℕ} {Rr : RMRes F} (h : RMValid A m c Rr)
    (hA : ∀ i < m, ∀ j < c, A i j = A' i j) : RMValid A' m c Rr where
  r_le_m := h.r_le_m
  r_le_c := h.r_le_c
  rows_lt := h.rows_lt
  cols_lt := h.cols_lt
  rows_inj := h.rows_inj
  cols_inj := h.cols_inj
  mul_inv a ha b hb := by
    rw [← h.mul_inv a ha b hb]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [hA _ (h.rows_lt a ha) _ (h.cols_lt k (Finset.mem_range.1 hk))]
  inv_mul a ha b hb := by
    rw [← h.inv_mul a ha b hb]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [hA _ (h.rows_lt k (Finset.mem_range.1 hk)) _ (h.cols_lt b hb)]
  det_eq := by
    rw [← h.det_eq]; congr 1; funext a b
    rw [hA _ (h.rows_lt a a.2) _ (h.cols_lt b b.2)]
  span i hi := by
    obtain ⟨coef, hc⟩ := h.span i hi
    refine ⟨coef, fun j hj => ?_⟩
    rw [← hA i hi j hj, hc j hj]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [hA _ (h.rows_lt a (Finset.mem_range.1 ha)) j hj]

theorem hloop_spec {n : ℕ} {inp : List F} (w : ℕ) (s : MachineState F) (m : ℕ)
    (hm : arr s (iM w) 0 = m) :
    ∃ t, Runs n inp (hloop w) s t ∧ arr t (iH w) 0 = Nat.clog 2 m ∧
      arr t (iP w) 0 = 2 ^ Nat.clog 2 m ∧
      AgreeI (fun κ => κ = iH w ∨ κ = iP w) t.indices s.indices ∧ t.registers = s.registers ∧
      t.outputs = s.outputs ∧ t.cost = s.cost := by
  have hHP : iH w ≠ iP w := by simp [iH, iP]
  have hMH : iM w ≠ iH w := by simp [iM, iH]
  have hMP : iM w ≠ iP w := by simp [iM, iP]
  set K : ℕ → Prop := fun κ => κ = iH w ∨ κ = iP w
  have r1 := runs_setI (n := n) (inp := inp) (L (iH w)) (L 0) (L 0) s
  set s1 := setArr s (iH w) 0 0
  have r2 := runs_setI (n := n) (inp := inp) (L (iP w)) (L 0) (L 1) s1
  set s2 := setArr s1 (iP w) 0 1
  let P : MachineState F → Prop := fun u => AgreeI K u.indices s.indices ∧ u.registers = s.registers ∧
    u.outputs = s.outputs ∧ u.cost = s.cost ∧
    ∃ h, arr u (iH w) 0 = h ∧ arr u (iP w) 0 = 2 ^ h ∧ (h = 0 ∨ 2 ^ (h - 1) < m)
  have hP2 : P s2 := by
    refine ⟨(agreeI_setArr _ _ _ _ K (Or.inr rfl)).trans (agreeI_setArr _ _ _ _ K (Or.inl rfl))
      (fun _ h => h), rfl, rfl, rfl, 0, ?_, ?_, Or.inl rfl⟩
    · simp [s2, s1, hHP]
    · simp [s2, s1]
  obtain ⟨t, ht, ⟨hI, hreg, hout, hcost, h, hh, hp, hlow⟩, hc⟩ := Runs.loop_of (n := n) (inp := inp)
    (c := .less (R (iP w)) (R (iM w)))
    (a := .sequence (.setIndex (IE.ia (L (iH w)) (L 0)) (.add (R (iH w)) (L 1)))
        (.setIndex (IE.ia (L (iP w)) (L 0)) (.mul (R (iP w)) (L 2)))) P
    (fun u => m - arr u (iP w) 0) (by
      rintro u ⟨hI, hreg, hout, hcost, h, hh, hp, hlow⟩ hc
      have hum : arr u (iM w) 0 = m := by rw [hI.arr _ (by simp [K, hMH, hMP])]; exact hm
      have hlt : 2 ^ h < m := by
        simp only [IndexExpr.eval, eval_R_arr, hp, hum] at hc
        by_contra hcon; simp [hcon] at hc
      have q1 := runs_setI (n := n) (inp := inp) (L (iH w)) (L 0) (.add (R (iH w)) (L 1)) u
      have e1 : (IndexExpr.add (R (iH w)) (L 1)).eval n u.indices = h + 1 := by
        rw [IndexExpr.eval, eval_R_arr, hh]; rfl
      rw [e1] at q1
      have q2 := runs_setI (n := n) (inp := inp) (L (iP w)) (L 0) (.mul (R (iP w)) (L 2))
        (setArr u (iH w) 0 (h + 1))
      have e2 : (IndexExpr.mul (R (iP w)) (L 2)).eval n (setArr u (iH w) 0 (h + 1)).indices
          = 2 ^ (h + 1) := by
        rw [IndexExpr.eval, eval_R_arr, arr_setArr, if_neg (by tauto), hp]; simp [L, IndexExpr.eval, pow_succ]
      rw [e2] at q2
      simp only [eval_L] at q1 q2
      refine ⟨_, Runs.seq q1 q2, ⟨?_, ?_, ?_, ?_, h + 1, ?_, ?_, Or.inr ?_⟩, ?_⟩
      · exact (agreeI_setArr _ _ _ _ K (Or.inr rfl)).trans
          ((agreeI_setArr _ _ _ _ K (Or.inl rfl)).trans hI (fun _ h => h)) (fun _ h => h)
      · exact hreg
      · exact hout
      · exact hcost
      · rw [arr_setArr, if_neg (by tauto), arr_setArr, if_pos ⟨rfl, rfl⟩]
      · rw [arr_setArr, if_pos ⟨rfl, rfl⟩]
      · simpa using hlt
      · show m - arr (setArr (setArr u (iH w) 0 (h + 1)) (iP w) 0 (2 ^ (h + 1))) (iP w) 0 < m - arr u (iP w) 0
        rw [arr_setArr, if_pos ⟨rfl, rfl⟩, hp, pow_succ]
        have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
        exact Nat.sub_lt_sub_left hlt (by omega)) s2 hP2
  have hum : arr t (iM w) 0 = m := by rw [hI.arr _ (by simp [K, hMH, hMP])]; exact hm
  have hge : m ≤ 2 ^ h := by
    simp only [IndexExpr.eval, eval_R_arr, hp, hum] at hc
    by_contra hcon; simp [show 2 ^ h < m by omega] at hc
  have hclog : h = Nat.clog 2 m := by
    apply le_antisymm
    · rcases hlow with h0 | hl
      · omega
      · have := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num) (x := m) (y := h - 1)).2 hl
        omega
    · exact Nat.clog_le_of_le_pow hge
  subst hclog
  exact ⟨t, Runs.seq r1 (Runs.seq r2 ht), hh, hp, hI, hreg, hout, hcost⟩

theorem invLoop_spec {n : ℕ} {inp : List F} (ws kdst ksrc : ℕ) (len : IndexExpr)
    (s : MachineState F) (h1 : kdst ≠ ws) (h2 : ksrc ≠ ws) (h3 : kdst ≠ ksrc)
    (hinj : ∀ a < len.eval n s.indices, ∀ b < len.eval n s.indices,
      arr s ksrc a = arr s ksrc b → a = b) :
    ∃ t, Runs n inp (invLoop ws kdst ksrc len) s t ∧
      (∀ a < len.eval n s.indices, arr t kdst (arr s ksrc a) = a) ∧
      AgreeI (fun κ => κ = kdst ∨ κ = ws) t.indices s.indices ∧ t.registers = s.registers ∧
      t.outputs = s.outputs ∧ t.cost = s.cost := by
  set K : ℕ → Prop := fun κ => κ = kdst ∨ κ = ws
  obtain ⟨t, ht, hI⟩ := for1_gen (n := n) (inp := inp) ws len _ s
    (fun k u => (∀ a < k, arr u kdst (arr s ksrc a) = a) ∧ AgreeI K u.indices s.indices ∧
      u.registers = s.registers ∧ u.outputs = s.outputs ∧ u.cost = s.cost)
    (by
      rintro k u x v ⟨ha, hI, hr, ho, hc⟩
      refine ⟨fun a hak => ?_, (agreeI_setArr _ _ _ _ K (Or.inr rfl)).trans hI (fun _ h => h),
        hr, ho, hc⟩
      simp only [arr_setArr]; rw [if_neg (by tauto)]; exact ha a hak)
    ⟨fun a ha => absurd ha (Nat.not_lt_zero _), AgreeI.refl _ _, rfl, rfl, rfl⟩
    (by
      rintro k hk u ⟨ha, hI, hr, ho, hc⟩ hk0 hk1
      have hsrc : arr u ksrc k = arr s ksrc k := hI.arr _ (by simp [K, h2, Ne.symm h3]) k
      have q := runs_setI (n := n) (inp := inp) (L kdst) (IE.ri (L ksrc) (ci ws)) (ci ws) u
      have e1 : (ci ws).eval n u.indices = k := by
        simp only [ci, IE.eval_ri, IndexExpr.eval]; exact hk0
      have e2 : (IE.ri (L ksrc) (ci ws)).eval n u.indices = arr s ksrc k := by
        rw [IE.eval_ri, e1]; exact hsrc
      rw [e1, e2] at q
      refine ⟨_, q, ⟨fun a hak => ?_, ?_, hr, ho, hc⟩, ?_, ?_⟩
      · simp only [arr_setArr, eval_L]
        by_cases hak' : a = k
        · subst hak'; simp
        · have hne : arr s ksrc a ≠ arr s ksrc k := fun he => hak' (hinj a (by omega) k hk he)
          rw [if_neg (by tauto)]; exact ha a (by omega)
      · exact (agreeI_setArr _ _ _ _ K (Or.inl rfl)).trans hI (fun _ h => h)
      · simp only [arr_setArr, eval_L]; rw [if_neg (by tauto)]; exact hk0
      · simp only [arr_setArr, eval_L]; rw [if_neg (by tauto)]; exact hk1)
  exact ⟨t, ht, hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2⟩

theorem mupper_spec {n : ℕ} {inp : List F} (w : ℕ) (κZ a : IndexExpr) (s : MachineState F)
    (hw : 10 ≤ w) (hs : ∀ e ∈ [κZ, a], Stab (Kw w) n s.indices e) :
    ∃ t, Runs n inp (mupper w κZ a) s t ∧
      (∀ p q, mat t (κZ.eval n s.indices) p q =
        if p < a.eval n s.indices ∧ q < a.eval n s.indices then (if p < q then 1 else 0)
        else mat s (κZ.eval n s.indices) p q) ∧
      Eff (· = κZ.eval n s.indices) (Kw w) s t ∧ t.cost = s.cost := by
  obtain ⟨t, ht, hZ, hE, hc⟩ := MAC.loop2_one (inp := inp) w hw a a
    (.branch (.less (ci w) (cj w)) (.constant (IE.fa κZ (ci w) (cj w)) 1)
      (.constant (IE.fa κZ (ci w) (cj w)) 0)) s (κZ.eval n s.indices) 0 0
    (fun i j => if i < j then 1 else 0) 0
    (hs a (by simp)) (hs a (by simp)) (by
      intro i hi j hj u hI hR h0 h1
      unfold arr at h0 h1
      have hc : (IndexExpr.less (ci w) (cj w)).eval n u.indices = if i < j then 1 else 0 := by
        simp only [IndexExpr.eval, MAC.eval_ci, MAC.eval_cj, h0, h1]
      have e := MAC.stab_eq (hs κZ (by simp)) hI
      by_cases hij : i < j
      · refine Runs.branch_pos (by rw [hc, if_pos hij]; simp) ?_
        have := runs_const (n := n) (inp := inp) κZ (ci w) (cj w) (1 : F) u
        rw [e, MAC.eval_ci, MAC.eval_cj, h0, h1] at this
        simpa only [Nat.add_zero, MAC.charge_zero, if_pos hij] using this
      · refine Runs.branch_neg (by rw [hc, if_neg hij]) ?_
        have := runs_const (n := n) (inp := inp) κZ (ci w) (cj w) (0 : F) u
        rw [e, MAC.eval_ci, MAC.eval_cj, h0, h1] at this
        simpa only [Nat.add_zero, MAC.charge_zero, if_neg hij] using this)
  refine ⟨t, ht, fun p q => by rw [hZ p q]; simp, hE, by simp [hc]⟩

theorem inj_surj (f : ℕ → ℕ) (m : ℕ) (hlt : ∀ a < m, f a < m)
    (hinj : ∀ a < m, ∀ b < m, f a = f b → a = b) : ∀ j < m, ∃ a < m, f a = j := by
  have himg : (range m).image f = range m := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
      obtain ⟨a, ha, rfl⟩ := hx; exact hlt a ha
    · rw [Finset.card_image_of_injOn (fun a ha b hb hab =>
        hinj a (by simpa using ha) b (by simpa using hb) hab)]
  intro j hj
  have : j ∈ (range m).image f := by rw [himg]; simpa using hj
  simpa using this

theorem tr_idx {h a x i : ℕ} (ha : a < h) (hx : x < 2 ^ a) (hi : i < 2 ^ (h - a - 1)) :
    2 * x * 2 ^ (h - a - 1) + i < 2 ^ h ∧ (2 * x + 1) * 2 ^ (h - a - 1) + i < 2 ^ h := by
  have h1 : 2 ^ (h - a - 1) * 2 = 2 ^ (h - a) := by rw [← pow_succ]; congr 1; omega
  have h2 : 2 ^ a * 2 ^ (h - a) = 2 ^ h := by rw [← pow_add]; congr 1; omega
  have h3 : (x + 1) * 2 ^ (h - a) ≤ 2 ^ a * 2 ^ (h - a) := Nat.mul_le_mul_right _ hx
  have h4 : (x + 1) * (2 ^ (h - a - 1) * 2) ≤ 2 ^ h := by rw [h1, ← h2]; exact h3
  constructor <;> nlinarith

theorem trTerm_congr {A A' B B' : ℕ → ℕ → F} {h a x b y : ℕ} (ha : a < h) (hx : x < 2 ^ a)
    (hb : b < h) (hy : y < 2 ^ b) (hA : ∀ i < 2 ^ h, ∀ j < 2 ^ h, A i j = A' i j)
    (hB : ∀ i < 2 ^ h, ∀ j < 2 ^ h, B i j = B' i j) :
    trTerm A B h a x b y = trTerm A' B' h a x b y := by
  unfold trTerm
  dsimp only
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun l hl =>
    sum_congr rfl fun k hk => ?_
  simp only [mem_range] at hi hj hl hk
  obtain ⟨i1, -⟩ := tr_idx ha hx hi
  obtain ⟨-, j2⟩ := tr_idx ha hx hj
  obtain ⟨l1, -⟩ := tr_idx hb hy hl
  obtain ⟨-, k2⟩ := tr_idx hb hy hk
  rw [hA _ i1 _ k2, hB _ k2 _ j2, hA _ j2 _ l1, hB _ l1 _ i1]

def KF0 (sf kphi kG : ℕ) : ℕ → Prop := fun κ => κ = kphi ∨ κ = kG ∨ sf ≤ κ ∨ κ = KBUF ∨ κ = KOBUF
def KI0 (w : ℕ) : ℕ → Prop := fun κ => w ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT

structure Inv (w sf kphi kG m : ℕ) (s u : MachineState F) : Prop where
  eff : Eff (KF0 sf kphi kG) (KI0 w) s u
  aM : arr u (iM w) 0 = m
  aH : arr u (iH w) 0 = Nat.clog 2 m
  aP : arr u (iP w) 0 = 2 ^ Nat.clog 2 m
  fresh : Fresh u

theorem Inv.step {w sf kphi kG m : ℕ} {s u v : MachineState F} (hI : Inv w sf kphi kG m s u)
    {KF KI : ℕ → Prop} (he : Eff KF KI u v) (hF : ∀ κ, KF κ → KF0 sf kphi kG κ)
    (hK : ∀ κ, KI κ → KI0 w κ ∧ κ ≠ iM w ∧ κ ≠ iH w ∧ κ ≠ iP w) : Inv w sf kphi kG m s v where
  eff := PL.Eff.trans' hI.eff (he.mono hF (fun κ h => (hK κ h).1))
  aM := by rw [he.frI _ (fun h => (hK _ h).2.1 rfl)]; exact hI.aM
  aH := by rw [he.frI _ (fun h => (hK _ h).2.2.1 rfl)]; exact hI.aH
  aP := by rw [he.frI _ (fun h => (hK _ h).2.2.2 rfl)]; exact hI.aP
  fresh := he.fresh hI.fresh

theorem rm_cost (Cₘ ω : ℝ) (nₘ m : ℕ) (hm : 1 ≤ m) :
    rmK Cₘ nₘ * ((m * m * m : ℕ) : ℝ) * ((min (min m m) m : ℕ) : ℝ) ^ (ω - 3) =
      rmK Cₘ nₘ * (m : ℝ) ^ ω := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have e : (m:ℝ) ^ ω = (m:ℝ) ^ ((3:ℕ):ℝ) * (m:ℝ) ^ (ω - 3) := by
    rw [← Real.rpow_add hm']; congr 1; push_cast; ring
  rw [Real.rpow_natCast] at e
  simp only [min_self]; rw [e]; push_cast; ring

theorem pow_cost (ω : ℝ) (c : ℕ) :
    ((2 ^ c : ℕ) : ℝ) ^ (ω - 1) * ((2 ^ c : ℕ) : ℝ) = ((2 ^ c : ℕ) : ℝ) ^ ω := by
  have hpos : ((2 ^ c : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Real.rpow_sub_one hpos]; field_simp

theorem clog_le (m : ℕ) (hm : 1 ≤ m) : m ≤ 2 ^ Nat.clog 2 m ∧ 2 ^ Nat.clog 2 m ≤ 2 * m := by
  refine ⟨Nat.le_pow_clog (by norm_num) m, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.clog 2 m) with h0 | hpos
  · rw [h0]; omega
  · have := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num) (x := m) (y := Nat.clog 2 m - 1)).1 (by omega)
    have e : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

theorem big_cost (ω : ℝ) (hω : 2 < ω) (hω3 : ω ≤ 3) (m : ℕ) (hm : 1 ≤ m) :
    ((2 ^ Nat.clog 2 m : ℕ) : ℝ) ^ ω ≤ 8 * (m : ℝ) ^ ω := by
  have h2 := (clog_le m hm).2
  have h2' : ((2 ^ Nat.clog 2 m : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h2
  calc ((2 ^ Nat.clog 2 m : ℕ) : ℝ) ^ ω ≤ (2 * (m : ℝ)) ^ ω :=
        Real.rpow_le_rpow (by positivity) h2' (by linarith)
    _ = (2:ℝ) ^ ω * (m : ℝ) ^ ω := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ (2:ℝ) ^ (3:ℝ) * (m : ℝ) ^ ω := by
        gcongr
        · norm_num
    _ = 8 * (m : ℝ) ^ ω := by norm_num

theorem small_cost (ω : ℝ) (hω : 2 < ω) (m : ℕ) (hm : 1 ≤ m) :
    ((m * m : ℕ) : ℝ) ≤ (m : ℝ) ^ ω ∧ (1 : ℝ) ≤ (m : ℝ) ^ ω := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨?_, Real.one_le_rpow hm1 (by linarith)⟩
  have : (m : ℝ) ^ ((2:ℕ):ℝ) ≤ (m : ℝ) ^ ω :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by push_cast; linarith)
  rw [Real.rpow_natCast] at this; push_cast; nlinarith

theorem kf_small {sf kphi kG k : ℕ} {n : ℕ} {r : ℕ → ℕ} (hk : sf ≤ k) :
    ∀ κ, κ = (L k).eval n r → KF0 sf kphi kG κ :=
  fun κ h => Or.inr (Or.inr (Or.inl (by rw [h]; exact hk)))
theorem kf_phi {sf kphi kG : ℕ} {n : ℕ} {r : ℕ → ℕ} :
    ∀ κ, κ = (L kphi).eval n r → KF0 sf kphi kG κ := fun κ h => Or.inl h
theorem kf_G {sf kphi kG : ℕ} {n : ℕ} {r : ℕ → ℕ} :
    ∀ κ, κ = (L kG).eval n r → KF0 sf kphi kG κ := fun κ h => Or.inr (Or.inl h)
theorem ki_ws {w : ℕ} : ∀ κ, Kw (iWS w) κ → KI0 w κ ∧ κ ≠ iM w ∧ κ ≠ iH w ∧ κ ≠ iP w := by
  intro κ h; simp only [Kw, iWS, KI0, iM, iH, iP] at h ⊢; omega
theorem kf_big {sf kphi kG k : ℕ} {n : ℕ} {r : ℕ → ℕ} (hk : sf ≤ k) :
    ∀ κ, (κ = (L k).eval n r ∨ fBig sf ≤ κ ∨ κ = KBUF ∨ κ = KOBUF) → KF0 sf kphi kG κ := by
  intro κ h; simp only [KF0, eval_L, fBig, KBUF, KOBUF] at h ⊢; omega
theorem ki_big {w : ℕ} (hw : 10 ≤ w) : ∀ κ, (iBig w ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT) →
    KI0 w κ ∧ κ ≠ iM w ∧ κ ≠ iH w ∧ κ ≠ iP w := by
  intro κ h; simp only [KI0, iBig, iM, iH, iP, KCTR, KDIM, KOCT] at h ⊢; omega

theorem stab_shift {K K' : ℕ → Prop} {n : ℕ} {r0 r1 : ℕ → ℕ} {e : IndexExpr} (h : Stab K n r0 e)
    (h1 : AgreeI K r1 r0) (hK : ∀ κ, K' κ → K κ) : Stab K' n r1 e :=
  fun r hr => (h r (hr.trans h1 hK)).trans (h r1 h1).symm

theorem phaseA1 {n : ℕ} {inp : List F} (w sf kphi kG : ℕ) (κA me : IndexExpr) (m kA : ℕ)
    (s : MachineState F) (hw : 10 ≤ w) (hsf : 10 ≤ sf)
    (hs : ∀ e ∈ [κA, me], Stab (fun κ => w ≤ κ) n s.indices e)
    (hmE : me.eval n s.indices = m) (hkE : κA.eval n s.indices = kA) (hkA : kA < sf)
    (hm : 1 ≤ m) (hfresh : Fresh s) :
    ∃ u, Runs n inp (progA1 w sf κA me) s u ∧ Inv w sf kphi kG m s u ∧
      (∀ i < 2 ^ Nat.clog 2 m, ∀ j < 2 ^ Nat.clog 2 m,
        mat u (fA sf) i j = if i < m ∧ j < m then mat s kA i j else 0) ∧
      (∀ i < 2 ^ Nat.clog 2 m, ∀ j < 2 ^ Nat.clog 2 m,
        mat u (fAI sf) i j = if i < m ∧ j < m then mat s kA i j else if i = j then 1 else 0) ∧
      u.cost = s.cost := by
  have hsA := hs κA (by simp)

  have r1 := runs_setI (n := n) (inp := inp) (L (iM w)) (L 0) me s
  rw [hmE] at r1
  simp only [eval_L] at r1
  set s1 := setArr s (iM w) 0 m with hs1
  have E1 := Eff.setArr s (iM w) 0 m (by simp [iM, KCTR]; omega)
  have A1 : AgreeI (fun κ => w ≤ κ) s1.indices s.indices :=
    agreeI_setArr s (iM w) 0 m _ (by simp [iM])
  have aM1 : arr s1 (iM w) 0 = m := by simp [s1]
  have kA1 : κA.eval n s1.indices = kA := (hsA _ A1).trans hkE

  obtain ⟨t2, r2, hZ2, E2, c2⟩ := mcopy_spec (n := n) (inp := inp) (iWS w) (L (fA0 sf)) κA
    (R (iM w)) (R (iM w)) (L 0) (L 0) (L 0) (L 0) s1 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact stabL _
      · exact stab_shift hsA A1 (fun κ h => by simp only [Kw, iWS] at h; omega)
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
    (by rw [kA1]; simp only [eval_L, fA0]; omega)
  simp only [eval_L, eval_R_arr, aM1, kA1, zero_le, true_and, zero_add, Nat.sub_zero, add_zero,
    mat_setArr] at hZ2 c2
  simp only [eval_L] at E2

  have aM2 : arr t2 (iM w) 0 = m := by
    rw [E2.frI (iM w) (by simp [Kw, iWS, iM]) 0]; exact aM1
  obtain ⟨t3, r3, aH3, aP3, AI3, reg3, out3, cost3⟩ := hloop_spec (n := n) (inp := inp) w t2 m aM2
  have E3 : Eff (fun _ => False) (fun κ => κ = iH w ∨ κ = iP w) t2 t3 :=
    Eff.of_agree (by rw [reg3]; exact AgreeR.refl _ _) AI3 out3 (by simp [iH, iP, KCTR]; omega)
  have E13 := (E1.trans (E2.trans E3)).mono (KF' := KF0 sf kphi kG) (KI' := KI0 w)
    (fun κ h => by simp only [KF0, fA0, false_or, or_false] at h ⊢; omega)
    (fun κ h => by simp only [KI0, Kw, iWS, iM, iH, iP, false_or, or_false] at h ⊢; omega)
  have aM3 : arr t3 (iM w) 0 = m := by
    rw [AI3.arr (iM w) (by simp [iM, iH, iP]) 0]; exact aM2
  have I3 : Inv w sf kphi kG m s t3 := ⟨E13, aM3, aH3, aP3, E13.fresh hfresh⟩
  set N := 2 ^ Nat.clog 2 m with hN

  obtain ⟨t4, r4, hZ4, E4, c4⟩ := mfill_spec (n := n) (inp := inp) (iWS w) (L (fA sf)) (R (iP w))
    (R (iP w)) (0 : F) t3 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iP]; omega))
  have I4 := I3.step E4 (kf_small (by simp [fA])) ki_ws
  simp only [eval_L, eval_R_arr, I3.aP] at hZ4 E4

  obtain ⟨t5, r5, hZ5, E5, c5⟩ := mcopy_spec (n := n) (inp := inp) (iWS w) (L (fA sf)) (L (fA0 sf))
    (R (iM w)) (R (iM w)) (L 0) (L 0) (L 0) (L 0) t4 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
    (by simp only [eval_L, fA, fA0]; omega)
  have I5 := I4.step E5 (kf_small (by simp [fA])) ki_ws
  simp only [eval_L, eval_R_arr, I4.aM, zero_le, true_and, zero_add, Nat.sub_zero, add_zero] at hZ5 E5

  obtain ⟨t6, r6, hZ6, E6, c6⟩ := mdiag_spec (n := n) (inp := inp) (iWS w) (L (fAI sf)) (R (iP w))
    t5 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iP]; omega))
  have I6 := I5.step E6 (kf_small (by simp [fAI])) ki_ws
  simp only [eval_L, eval_R_arr, I5.aP] at hZ6 E6

  obtain ⟨t7, r7, hZ7, E7, c7⟩ := mcopy_spec (n := n) (inp := inp) (iWS w) (L (fAI sf)) (L (fA0 sf))
    (R (iM w)) (R (iM w)) (L 0) (L 0) (L 0) (L 0) t6 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
    (by simp only [eval_L, fAI, fA0]; omega)
  have I7 := I6.step E7 (kf_small (by simp [fAI])) ki_ws
  simp only [eval_L, eval_R_arr, I6.aM, zero_le, true_and, zero_add, Nat.sub_zero, add_zero] at hZ7 E7

  have f0 : mat t6 (fA0 sf) = mat t2 (fA0 sf) := by
    rw [PL.Eff.mat_eq E6 (by simp [fAI, fA0]), PL.Eff.mat_eq E5 (by simp [fA, fA0]), PL.Eff.mat_eq E4 (by simp [fA, fA0]),
      PL.Eff.mat_eq E3 (by simp)]
  have f0' : mat t4 (fA0 sf) = mat t2 (fA0 sf) := by
    rw [PL.Eff.mat_eq E4 (by simp [fA, fA0]), PL.Eff.mat_eq E3 (by simp)]
  refine ⟨t7, Runs.seq r1 (Runs.seq r2 (Runs.seq r3 (Runs.seq r4 (Runs.seq r5 (Runs.seq r6 r7))))),
    I7, fun i hi j hj => ?_, fun i hi j hj => ?_, ?_⟩
  · rw [PL.Eff.mat_eq E7 (by simp [fAI, fA]), PL.Eff.mat_eq E6 (by simp [fAI, fA]), hZ5, f0', hZ4, hZ2]
    have hi' : i < 2 ^ Nat.clog 2 m := hi
    have hj' : j < 2 ^ Nat.clog 2 m := hj
    by_cases h : i < m ∧ j < m
    · simp [h, hs1]
    · simp [h, hi', hj']
  · rw [hZ7, f0, hZ6, hZ2]
    have hi' : i < 2 ^ Nat.clog 2 m := hi
    have hj' : j < 2 ^ Nat.clog 2 m := hj
    by_cases h : i < m ∧ j < m
    · simp [h, hs1]
    · simp [h, hi', hj']
  · rw [c7, c6, c5, c4, cost3, c2]; rfl

theorem phaseA2 [CharP F 2] {n : ℕ} {inp : List F} (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (w sf kphi kG m : ℕ) (A : Matrix (Fin m) (Fin m) F) (hA : IsUnit A.det)
    (s u : MachineState F) (hw : 10 ≤ w) (hsf : 10 ≤ sf) (hm : 1 ≤ m)
    (hI : Inv w sf kphi kG m s u)
    (hfA : ∀ i < 2 ^ Nat.clog 2 m, ∀ j < 2 ^ Nat.clog 2 m, mat u (fA sf) i j = nat2 A i j) :
    ∃ v, Runs n inp (progA2 M nₘ w sf) u v ∧ Inv w sf kphi kG m s v ∧
      Eff (fun κ => κ = fINV sf ∨ κ = fDET sf ∨ κ = fZ1 sf ∨ κ = fB sf ∨ fBig sf ≤ κ ∨
        κ = KBUF ∨ κ = KOBUF) (KI0 w) u v ∧
      (∀ i j : Fin m, mat v (fB sf) i j = A⁻¹ i j) ∧ mat v (fDET sf) 0 0 = A.det ∧
      (v.cost : ℝ) ≤ u.cost + rkK ω Cₘ nₘ * ((2 ^ Nat.clog 2 m : ℕ) : ℝ) ^ ω := by
  have hmN := (clog_le m hm).1

  obtain ⟨t1, r1, hRM, E1, c1⟩ := rankMinor_spec (n := n) (inp := inp) M hM hω hω3 (iBig w) (fBig sf)
    (L (fA sf)) (R (iH w)) (R (iM w)) (iR w) (iRows w) (iCols w) (fINV sf) (fDET sf) u
    (by simp [iBig] <;> omega) (by simp [fBig] <;> omega)
    (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [iBig, iH, iM]; omega))
    (by
      intro k hk
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> simp only [iR, iRows, iCols, iBig] <;> omega)
    (by
      intro k hk
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> simp only [eval_L, fINV, fDET, fA, fBig] <;> omega)
    (by simp only [eval_L, fINV, fDET, fA] <;> omega) (by simp only [iR, iRows, iCols] <;> omega)
    hI.fresh
  simp only [eval_L, eval_R_arr, hI.aH, hI.aM] at hRM c1
  have I1 := hI.step E1
    (fun κ h => by simp only [KF0, fINV, fDET, fBig, KBUF, KOBUF] at h ⊢; omega)
    (fun κ h => by simp only [KI0, iR, iRows, iCols, iBig, KCTR, KDIM, KOCT, iM, iH, iP] at h ⊢; omega)
  set Rr : RMRes F := ⟨arr t1 (iR w) 0, arr t1 (iRows w), arr t1 (iCols w), mat t1 (fINV sf),
    mat t1 (fDET sf) 0 0⟩ with hRr
  have hR' : RMValid (nat2 A) (2 ^ Nat.clog 2 m) m Rr :=
    PL.RMValid.congr hRM (fun i hi j hj => hfA i hi j (lt_of_lt_of_le hj hmN))
  obtain ⟨hr, hrows⟩ := rm_top_rank A hmN Rr hR'
  have hrm : Rr.r = m := by
    rw [hr, Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det A).mpr hA)]; simp

  obtain ⟨t2, r2, hinv2, AI2, reg2, out2, cost2⟩ := invLoop_spec (n := n) (inp := inp) (iWS w) (iRI w)
    (iRows w) (R (iM w)) t1 (by simp [iRI, iWS]) (by simp [iRows, iWS]) (by simp [iRI, iRows])
    (by
      rw [eval_R_arr, I1.aM]
      intro a ha b hb hab
      exact hR'.rows_inj a (by rw [hrm]; exact ha) b (by rw [hrm]; exact hb) hab)
  rw [eval_R_arr, I1.aM] at hinv2
  have E2 : Eff (fun _ => False) (fun κ => κ = iRI w ∨ κ = iWS w) t1 t2 :=
    Eff.of_agree (by rw [reg2]; exact AgreeR.refl _ _) AI2 out2 (by simp [iRI, iWS, KCTR] <;> omega)
  have I2 := I1.step E2 (fun κ h => h.elim)
    (fun κ h => by simp only [KI0, iRI, iWS, iM, iH, iP] at h ⊢; omega)

  have hcols2 : arr t2 (iCols w) = arr t1 (iCols w) := PL.Eff.arr_eq E2 (by simp [iRI, iWS, iCols])
  obtain ⟨t3, r3, hinv3, AI3, reg3, out3, cost3⟩ := invLoop_spec (n := n) (inp := inp) (iWS w) (iCI w)
    (iCols w) (R (iM w)) t2 (by simp [iCI, iWS]) (by simp [iCols, iWS]) (by simp [iCI, iCols])
    (by
      rw [eval_R_arr, I2.aM, hcols2]
      intro a ha b hb hab
      exact hR'.cols_inj a (by rw [hrm]; exact ha) b (by rw [hrm]; exact hb) hab)
  rw [eval_R_arr, I2.aM, hcols2] at hinv3
  have E3 : Eff (fun _ => False) (fun κ => κ = iCI w ∨ κ = iWS w) t2 t3 :=
    Eff.of_agree (by rw [reg3]; exact AgreeR.refl _ _) AI3 out3 (by simp [iCI, iWS, KCTR] <;> omega)
  have I3 := I2.step E3 (fun κ h => h.elim)
    (fun κ h => by simp only [KI0, iCI, iWS, iM, iH, iP] at h ⊢; omega)

  obtain ⟨t4, r4, hZ4, E4, c4⟩ := mselR_spec (n := n) (inp := inp) (iWS w) (L (fZ1 sf)) (L (fINV sf))
    (L (iCI w)) (R (iM w)) (R (iM w)) (L 0) t3 (by simp [iWS]; omega)
    (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
    (by simp only [eval_L, fZ1, fINV]; omega) (by simp only [eval_L, Kw, iWS, iCI]; omega)
  have I4 := I3.step E4 (kf_small (by simp [fZ1])) ki_ws
  simp only [eval_L, eval_R_arr, I3.aM, add_zero] at hZ4 E4

  obtain ⟨t5, r5, hZ5, E5, c5⟩ := mselC_spec (n := n) (inp := inp) (iWS w) (L (fB sf)) (L (fZ1 sf))
    (L (iRI w)) (R (iM w)) (R (iM w)) (L 0) t4 (by simp [iWS]; omega)
    (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
    (by simp only [eval_L, fZ1, fB]; omega) (by simp only [eval_L, Kw, iWS, iRI]; omega)
  have I5 := I4.step E5 (kf_small (by simp [fB])) ki_ws
  simp only [eval_L, eval_R_arr, I4.aM, add_zero] at hZ5 E5

  set ri := arr t4 (iRI w) with hri_def
  set ci := arr t4 (iCI w) with hci_def
  have hri4 : ri = arr t2 (iRI w) := by
    rw [hri_def, PL.Eff.arr_eq E4 (by simp [Kw, iWS, iRI]), PL.Eff.arr_eq E3 (by simp [iCI, iWS, iRI])]
  have hci4 : ci = arr t3 (iCI w) := by
    rw [hci_def, PL.Eff.arr_eq E4 (by simp [Kw, iWS, iCI])]
  have hri : ∀ j < m, ri j < m ∧ Rr.rows (ri j) = j := by
    intro j hj
    obtain ⟨a, ha, hfa⟩ := inj_surj (arr t1 (iRows w)) m (fun a ha => hrows a (by rw [hrm]; exact ha))
      (fun a ha b hb hab => hR'.rows_inj a (by rw [hrm]; exact ha) b (by rw [hrm]; exact hb) hab) j hj
    have : ri j = a := by rw [hri4, ← hfa, hinv2 a ha]
    rw [this]; exact ⟨ha, hfa⟩
  have hci : ∀ i < m, ci i < m ∧ Rr.cols (ci i) = i := by
    intro i hi
    obtain ⟨a, ha, hfa⟩ := inj_surj (arr t1 (iCols w)) m
      (fun a ha => by have := hR'.cols_lt a (by rw [hrm]; exact ha); exact this)
      (fun a ha b hb hab => hR'.cols_inj a (by rw [hrm]; exact ha) b (by rw [hrm]; exact hb) hab) i hi
    have : ci i = a := by rw [hci4, ← hfa, hinv3 a ha]
    rw [this]; exact ⟨ha, hfa⟩
  obtain ⟨-, hdet, hinv⟩ := rm_top_inverse A Rr hR' hrm ri ci hri hci
  have hINV3 : mat t3 (fINV sf) = mat t1 (fINV sf) := by
    rw [PL.Eff.mat_eq E3 (by simp), PL.Eff.mat_eq E2 (by simp)]
  have hRun := Runs.seq r1 (Runs.seq r2 (Runs.seq r3 (Runs.seq r4 r5)))
  refine ⟨t5, hRun, I5, ?_, fun i j => ?_, ?_, ?_⟩
  · exact ((E1.trans (E2.trans (E3.trans (E4.trans E5))))).mono
      (fun κ h => by simp only [fZ1, fB, false_or, or_false] at h ⊢; omega)
      (fun κ h => by
        simp only [KI0, Kw, iWS, iRI, iCI, iR, iRows, iCols, iBig, KCTR, KDIM, KOCT] at h ⊢; omega)
  · rw [hZ5, if_pos ⟨i.2, j.2⟩, hZ4, if_pos ⟨i.2, (hri j j.2).1⟩, ← hci4, hINV3, hinv i j]
  · rw [PL.Eff.mat_eq E5 (by simp [fB, fDET]), PL.Eff.mat_eq E4 (by simp [fZ1, fDET]),
      PL.Eff.mat_eq E3 (by simp), PL.Eff.mat_eq E2 (by simp), hdet]
  · rw [c5, c4, cost3, cost2]
    rw [max_eq_left hmN, mul_assoc, pow_cost] at c1
    exact c1

theorem phaseS {n : ℕ} {inp : List F} (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (w sf kphi kG m : ℕ) (A B : Matrix (Fin m) (Fin m) F)
    (s u : MachineState F) (hw : 10 ≤ w) (hsf : 10 ≤ sf) (hm : 1 ≤ m)
    (hI : Inv w sf kphi kG m s u)
    (hfA : ∀ i j : Fin m, mat u (fA sf) i j = A i j) (hfB : ∀ i j : Fin m, mat u (fB sf) i j = B i j) :
    ∃ v, Runs n inp (progS M nₘ w sf) u v ∧ Inv w sf kphi kG m s v ∧
      Eff (fun κ => (fX sf ≤ κ ∧ κ ≤ fY sf) ∨ κ = fS sf ∨ κ = fBt sf ∨ fBig sf ≤ κ ∨
        κ = KBUF ∨ κ = KOBUF) (KI0 w) u v ∧
      mat v (fS sf) 0 0 = uncrossedSum A B ∧ (∀ i j : Fin m, mat v (fBt sf) i j = B j i) ∧
      (v.cost : ℝ) ≤ u.cost + 2 * (rmK Cₘ nₘ * (m:ℝ) ^ ω) + 3 * ((m * m : ℕ) : ℝ) := by
  let X : Matrix (Fin m) (Fin m) F := fun i k => A i k * B k i
  let U : Matrix (Fin m) (Fin m) F := fun i j => if i < j then 1 else 0

  obtain ⟨t1, r1, hZ1, E1, c1⟩ := mtrans_spec (n := n) (inp := inp) (iWS w) (L (fBt sf)) (L (fB sf))
    (R (iM w)) (R (iM w)) u (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega)) (by simp only [eval_L, fBt, fB]; omega)
  have I1 := hI.step E1 (kf_small (by simp [fBt])) ki_ws
  simp only [eval_L, eval_R_arr, hI.aM] at hZ1 E1
  have vBt : ∀ i j : Fin m, mat t1 (fBt sf) i j = B j i := fun i j => by
    rw [hZ1, if_pos ⟨i.2, j.2⟩, hfB]

  obtain ⟨t2, r2, hZ2, E2, c2⟩ := mzip_spec (n := n) (inp := inp) .mul (iWS w) (L (fX sf)) (L (fA sf))
    (L (fBt sf)) (R (iM w)) (R (iM w)) t1 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
    (by simp only [eval_L, fX, fA, fBt]; omega)
  have I2 := I1.step E2 (kf_small (by simp [fX])) ki_ws
  simp only [eval_L, eval_R_arr, I1.aM, ZOp.eval] at hZ2 E2 c2
  have vX : ∀ i j : Fin m, mat t2 (fX sf) i j = X i j := fun i j => by
    rw [hZ2, if_pos ⟨i.2, j.2⟩, vBt, PL.Eff.mat_eq E1 (by simp [fBt, fA]), hfA]

  obtain ⟨t3, r3, hZ3, E3, c3⟩ := mtrans_spec (n := n) (inp := inp) (iWS w) (L (fXt sf)) (L (fX sf))
    (R (iM w)) (R (iM w)) t2 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega)) (by simp only [eval_L, fXt, fX]; omega)
  have I3 := I2.step E3 (kf_small (by simp [fXt])) ki_ws
  simp only [eval_L, eval_R_arr, I2.aM] at hZ3 E3
  have vXt : ∀ i j : Fin m, mat t3 (fXt sf) i j = X j i := fun i j => by
    rw [hZ3, if_pos ⟨i.2, j.2⟩, vX]

  obtain ⟨t4, r4, hZ4, E4, c4⟩ := mupper_spec (n := n) (inp := inp) (iWS w) (L (fU sf)) (R (iM w)) t3
    (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
  have I4 := I3.step E4 (kf_small (by simp [fU])) ki_ws
  simp only [eval_L, eval_R_arr, I3.aM] at hZ4 E4
  have vU : ∀ i j : Fin m, mat t4 (fU sf) i j = U i j := fun i j => by
    rw [hZ4, if_pos ⟨i.2, j.2⟩]; simp only [U, Fin.lt_def]
  have vXt4 : ∀ i j : Fin m, mat t4 (fXt sf) i j = X j i := fun i j => by
    rw [PL.Eff.mat_eq E4 (by simp [fU, fXt]), vXt]

  obtain ⟨t5, r5, hZ5, E5, c5⟩ := rectMul_spec (n := n) (inp := inp) M hM hω hω3 (iBig w) (fBig sf)
    (L (fQ sf)) (L (fXt sf)) (L (fU sf)) (R (iM w)) (R (iM w)) (R (iM w)) t4
    (by simp [iBig] <;> omega) (by simp [fBig] <;> omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [iBig, iM]; omega))
    (by simp only [eval_L, fQ, fXt]; omega) (by simp only [eval_L, fQ, fU]; omega)
    (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp only [eval_L, fBig, KBUF, KOBUF, fQ, fXt, fU] <;> omega) I4.fresh
  have I5 := I4.step E5 (kf_big (by simp [fQ])) (ki_big hw)
  simp only [eval_L, eval_R_arr, I4.aM] at hZ5 E5 c5
  rw [rm_cost Cₘ ω nₘ m hm] at c5
  have vQ : ∀ i j : Fin m, mat t5 (fQ sf) i j = (X.transpose * U) i j := fun i j => by
    rw [hZ5, if_pos ⟨i.2, j.2⟩, Matrix.mul_apply,
      ← Fin.sum_univ_eq_sum_range (fun k => mat t4 (fXt sf) i k * mat t4 (fU sf) k j) m]
    refine sum_congr rfl (fun k _ => ?_)
    rw [vXt4, vU]; rfl
  have vU5 : ∀ i j : Fin m, mat t5 (fU sf) i j = U i j := fun i j => by
    rw [PL.Eff.mat_eq E5 (by simp [fU, fQ, fBig, KBUF, KOBUF]), vU]

  obtain ⟨t6, r6, hZ6, E6, c6⟩ := rectMul_spec (n := n) (inp := inp) M hM hω hω3 (iBig w) (fBig sf)
    (L (fP sf)) (L (fU sf)) (L (fQ sf)) (R (iM w)) (R (iM w)) (R (iM w)) t5
    (by simp [iBig] <;> omega) (by simp [fBig] <;> omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [iBig, iM]; omega))
    (by simp only [eval_L, fP, fU]; omega) (by simp only [eval_L, fP, fQ]; omega)
    (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp only [eval_L, fBig, KBUF, KOBUF, fP, fU, fQ] <;> omega) I5.fresh
  have I6 := I5.step E6 (kf_big (by simp [fP])) (ki_big hw)
  simp only [eval_L, eval_R_arr, I5.aM] at hZ6 E6 c6
  rw [rm_cost Cₘ ω nₘ m hm] at c6
  have vP : ∀ i j : Fin m, mat t6 (fP sf) i j = (U * (X.transpose * U)) i j := fun i j => by
    rw [hZ6, if_pos ⟨i.2, j.2⟩, Matrix.mul_apply,
      ← Fin.sum_univ_eq_sum_range (fun k => mat t5 (fU sf) i k * mat t5 (fQ sf) k j) m]
    refine sum_congr rfl (fun k _ => ?_)
    rw [vU5, vQ]

  obtain ⟨t7, r7, hZ7, E7, c7⟩ := mtrans_spec (n := n) (inp := inp) (iWS w) (L (fPt sf)) (L (fP sf))
    (R (iM w)) (R (iM w)) t6 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega)) (by simp only [eval_L, fPt, fP]; omega)
  have I7 := I6.step E7 (kf_small (by simp [fPt])) ki_ws
  simp only [eval_L, eval_R_arr, I6.aM] at hZ7 E7

  obtain ⟨t8, r8, hZ8, E8, c8⟩ := mzip_spec (n := n) (inp := inp) .mul (iWS w) (L (fY sf)) (L (fX sf))
    (L (fPt sf)) (R (iM w)) (R (iM w)) t7 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
    (by simp only [eval_L, fY, fX, fPt]; omega)
  have I8 := I7.step E8 (kf_small (by simp [fY])) ki_ws
  simp only [eval_L, eval_R_arr, I7.aM, ZOp.eval] at hZ8 E8 c8
  have hX7 : mat t7 (fX sf) = mat t2 (fX sf) := by
    rw [PL.Eff.mat_eq E7 (by simp [fPt, fX]), PL.Eff.mat_eq E6 (by simp [fP, fX, fBig, KBUF, KOBUF]),
      PL.Eff.mat_eq E5 (by simp [fQ, fX, fBig, KBUF, KOBUF]), PL.Eff.mat_eq E4 (by simp [fU, fX]),
      PL.Eff.mat_eq E3 (by simp [fXt, fX])]
  have vY : ∀ i j : Fin m, mat t8 (fY sf) i j = X i j * (U * (X.transpose * U)) j i := fun i j => by
    rw [hZ8, if_pos ⟨i.2, j.2⟩, hX7, vX, hZ7, if_pos ⟨i.2, j.2⟩, vP]

  obtain ⟨t9, r9, hZ9, E9, c9⟩ := mfill_spec (n := n) (inp := inp) (iWS w) (L (fS sf)) (L 1) (L 1)
    (0 : F) t8 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
  have I9 := I8.step E9 (kf_small (by simp [fS])) ki_ws
  simp only [eval_L] at hZ9 E9

  obtain ⟨t10, r10, hZ10, -, E10, c10⟩ := maccum_spec (n := n) (inp := inp) (iWS w) (L (fS sf))
    (L (fY sf)) (R (iM w)) (R (iM w)) t9 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
    (by simp only [eval_L, fS, fY]; omega)
  have I10 := I9.step E10 (kf_small (by simp [fS])) ki_ws
  simp only [eval_L, eval_R_arr, I9.aM] at hZ10 E10 c10
  have hRun := Runs.seq r1 (Runs.seq r2 (Runs.seq r3 (Runs.seq r4 (Runs.seq r5 (Runs.seq r6
    (Runs.seq r7 (Runs.seq r8 (Runs.seq r9 r10))))))))
  refine ⟨t10, hRun, I10, ?_, ?_, fun i j => ?_, ?_⟩
  · exact (E1.trans (E2.trans (E3.trans (E4.trans (E5.trans (E6.trans (E7.trans (E8.trans
      (E9.trans E10))))))))).mono
      (fun κ h => by
        simp only [fX, fY, fS, fBt, fXt, fU, fQ, fP, fPt, fBig, KBUF, KOBUF] at h ⊢; omega)
      (fun κ h => by simp only [KI0, Kw, iWS, iBig, KCTR, KDIM, KOCT] at h ⊢; omega)
  · have h0 : mat t9 (fS sf) 0 0 = 0 := by
      rw [hZ9]; split_ifs with h
      · rfl
      · exact absurd ⟨Nat.one_pos, Nat.one_pos⟩ h
    rw [hZ10, h0, zero_add, uncrossedSum_eq_products]
    show _ = ∑ j, ∑ l, X j l * (U * (X.transpose * U)) l j
    have h9 : mat t9 (fY sf) = mat t8 (fY sf) := PL.Eff.mat_eq E9 (by simp [fS, fY])
    rw [h9, ← Fin.sum_univ_eq_sum_range (fun p => ∑ q ∈ range m, mat t8 (fY sf) p q) m]
    refine sum_congr rfl (fun p _ => ?_)
    rw [← Fin.sum_univ_eq_sum_range (fun q => mat t8 (fY sf) p q) m]
    refine sum_congr rfl (fun q _ => ?_)
    rw [vY]
  · rw [PL.Eff.mat_eq E10 (by simp [fS, fBt]), PL.Eff.mat_eq E9 (by simp [fS, fBt]),
      PL.Eff.mat_eq E8 (by simp [fY, fBt]), PL.Eff.mat_eq E7 (by simp [fPt, fBt]),
      PL.Eff.mat_eq E6 (by simp [fP, fBt, fBig, KBUF, KOBUF]),
      PL.Eff.mat_eq E5 (by simp [fQ, fBt, fBig, KBUF, KOBUF]), PL.Eff.mat_eq E4 (by simp [fU, fBt]),
      PL.Eff.mat_eq E3 (by simp [fXt, fBt]), PL.Eff.mat_eq E2 (by simp [fX, fBt]), vBt]
  · rw [c10, c9, c8, c7, c4, c3, c2, c1] at *
    have c6' := c6; have c5' := c5
    push_cast at c6' c5' ⊢
    linarith

theorem nat2_dP {m : ℕ} (X : Matrix (Fin m) (Fin m) F) (Y : ℕ → ℕ → F)
    (hY : ∀ i j : Fin m, Y i j = X i j) {i j : ℕ} (hi : i < 2 ^ Nat.clog 2 m)
    (hj : j < 2 ^ Nat.clog 2 m) :
    nat2 (dyadicPadding X) i j = if i < m ∧ j < m then Y i j else if i = j then 1 else 0 := by
  have e : nat2 (dyadicPadding X) i j = dyadicPadding X ⟨i, hi⟩ ⟨j, hj⟩ := dif_pos ⟨hi, hj⟩
  rw [e]; unfold dyadicPadding; dsimp only
  by_cases h1 : i < m <;> by_cases h2 : j < m
  · rw [dif_pos h1, dif_pos h2, if_pos ⟨h1, h2⟩, hY ⟨i, h1⟩ ⟨j, h2⟩]
  · rw [dif_pos h1, dif_neg h2, if_neg (by tauto), if_neg (by omega)]
  · rw [dif_neg h1, if_pos h2, if_neg (by tauto), if_neg (by omega)]
  · rw [dif_neg h1, if_neg h2, if_neg (show ¬(i < m ∧ j < m) by tauto)]
    by_cases h3 : i = j
    · subst h3; simp
    · rw [if_neg h3, if_neg (fun h => h3 (by simpa using congrArg Fin.val h))]

theorem phaseT {n : ℕ} {inp : List F} (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (w sf kphi kG m : ℕ) (A B : Matrix (Fin m) (Fin m) F)
    (s u : MachineState F) (hw : 10 ≤ w) (hsf : 10 ≤ sf) (hm : 1 ≤ m)
    (hI : Inv w sf kphi kG m s u)
    (hfAI : ∀ i < 2 ^ Nat.clog 2 m, ∀ j < 2 ^ Nat.clog 2 m,
      mat u (fAI sf) i j = nat2 (dyadicPadding A) i j)
    (hfB : ∀ i j : Fin m, mat u (fB sf) i j = B i j) :
    ∃ v, Runs n inp (progT M nₘ w sf) u v ∧ Inv w sf kphi kG m s v ∧
      Eff (fun κ => κ = fBI sf ∨ κ = fT sf ∨ fBig sf ≤ κ ∨ κ = KBUF ∨ κ = KOBUF) (KI0 w) u v ∧
      mat v (fT sf) 0 0 = crossedSum A B ∧
      (v.cost : ℝ) ≤ u.cost + ctK ω Cₘ nₘ * ((2 ^ Nat.clog 2 m : ℕ) : ℝ) ^ ω := by

  obtain ⟨t1, r1, hZ1, E1, c1⟩ := mdiag_spec (n := n) (inp := inp) (iWS w) (L (fBI sf)) (R (iP w))
    u (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iP]; omega))
  have I1 := hI.step E1 (kf_small (by simp [fBI])) ki_ws
  simp only [eval_L, eval_R_arr, hI.aP] at hZ1 E1

  obtain ⟨t2, r2, hZ2, E2, c2⟩ := mcopy_spec (n := n) (inp := inp) (iWS w) (L (fBI sf)) (L (fB sf))
    (R (iM w)) (R (iM w)) (L 0) (L 0) (L 0) (L 0) t1 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
    (by simp only [eval_L, fBI, fB]; omega)
  have I2 := I1.step E2 (kf_small (by simp [fBI])) ki_ws
  simp only [eval_L, eval_R_arr, I1.aM, zero_le, true_and, zero_add, Nat.sub_zero, add_zero] at hZ2 E2
  have vBI : ∀ i < 2 ^ Nat.clog 2 m, ∀ j < 2 ^ Nat.clog 2 m,
      mat t2 (fBI sf) i j = nat2 (dyadicPadding B) i j := by
    intro i hi j hj
    rw [nat2_dP B (mat u (fB sf)) hfB hi hj, hZ2, PL.Eff.mat_eq E1 (by simp [fBI, fB]), hZ1,
      if_pos (show i < 2 ^ Nat.clog 2 m ∧ j < 2 ^ Nat.clog 2 m from ⟨hi, hj⟩)]
  have vAI : ∀ i < 2 ^ Nat.clog 2 m, ∀ j < 2 ^ Nat.clog 2 m,
      mat t2 (fAI sf) i j = nat2 (dyadicPadding A) i j := by
    intro i hi j hj
    rw [PL.Eff.mat_eq E2 (by simp [fBI, fAI]), PL.Eff.mat_eq E1 (by simp [fBI, fAI]), hfAI i hi j hj]

  obtain ⟨t3, r3, hT3, E3, c3⟩ := crossT_spec (n := n) (inp := inp) M hM hω hω3 (iBig w) (fBig sf)
    (L (fAI sf)) (L (fBI sf)) (R (iH w)) (fT sf) t2 (by simp [iBig] <;> omega)
    (by simp [fBig] <;> omega)
    (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [iBig, iH]; omega))
    (by
      intro k hk
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> simp only [eval_L, fT, fAI, fBI, fBig] <;> omega)
    (by simp only [eval_L, fT, fAI, fBI] <;> omega) I2.fresh
  have I3 := I2.step E3 (fun κ h => by simp only [KF0, fT, fBig, KBUF, KOBUF] at h ⊢; omega)
    (ki_big hw)
  simp only [eval_L, eval_R_arr, I2.aH] at hT3 E3 c3
  refine ⟨t3, Runs.seq r1 (Runs.seq r2 r3), I3, ?_, ?_, ?_⟩
  · exact (E1.trans (E2.trans E3)).mono
      (fun κ h => by simp only [fBI, fT, fBig, KBUF, KOBUF] at h ⊢; omega)
      (fun κ h => by simp only [KI0, Kw, iWS, iBig, KCTR, KDIM, KOCT] at h ⊢; omega)
  · refine Eq.trans ?_ (crossedSum_dyadicPadding A B)
    refine Eq.trans ?_ (crossedSum_eq_levels (Nat.clog 2 m) (dyadicPadding A) (dyadicPadding B)).symm
    rw [hT3]
    refine sum_congr rfl fun a ha => sum_congr rfl fun x hx => sum_congr rfl fun b hb =>
      sum_congr rfl fun y hy => ?_
    simp only [mem_range] at ha hx hb hy
    exact trTerm_congr ha hx hb hy vAI vBI
  · rw [c2, c1] at c3; exact c3

theorem phaseG {n : ℕ} {inp : List F} (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (w sf kphi kG m : ℕ) (A B : Matrix (Fin m) (Fin m) F)
    (s u : MachineState F) (hw : 10 ≤ w) (hsf : 10 ≤ sf) (hm : 1 ≤ m)
    (hI : Inv w sf kphi kG m s u) (hkphi : 10 ≤ kphi ∧ kphi < sf) (hkG : 10 ≤ kG ∧ kG < sf)
    (hkd : kphi ≠ kG)
    (hfA : ∀ i j : Fin m, mat u (fA sf) i j = A i j) (hfB : ∀ i j : Fin m, mat u (fB sf) i j = B i j)
    (hfBt : ∀ i j : Fin m, mat u (fBt sf) i j = B j i) (Δ Sv Tv : F)
    (hDET : mat u (fDET sf) 0 0 = Δ) (hS : mat u (fS sf) 0 0 = Sv) (hT : mat u (fT sf) 0 0 = Tv) :
    ∃ v, Runs n inp (progG M nₘ w sf kphi kG) u v ∧ Inv w sf kphi kG m s v ∧
      mat v kphi 0 0 = Δ * (Sv + Tv) ∧
      (∀ i j : Fin m, mat v kG i j =
        Δ * (B * gradientCoefficient A B * B) i j + (Δ * (Sv + Tv) + Δ) * B i j) ∧
      (v.cost : ℝ) ≤ u.cost + 2 * (rmK Cₘ nₘ * (m:ℝ) ^ ω) + 5 * ((m * m : ℕ) : ℝ) + 3 := by
  have hk1 := hkphi; have hk2 := hkG

  obtain ⟨t1, r1, hZ1, E1, c1⟩ := mzip_spec (n := n) (inp := inp) .add (iWS w) (L (fSUM sf)) (L (fS sf))
    (L (fT sf)) (L 1) (L 1) u (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
    (by simp only [eval_L, fSUM, fS, fT]; omega)
  have I1 := hI.step E1 (kf_small (by simp [fSUM])) ki_ws
  simp only [eval_L, ZOp.eval] at hZ1 E1 c1
  have v1 : mat t1 (fSUM sf) 0 0 = Sv + Tv := by
    rw [hZ1]; split_ifs with h
    · rw [hS, hT]; exact if_pos h
    · exact absurd ⟨Nat.one_pos, Nat.one_pos⟩ h

  obtain ⟨t2, r2, hZ2, E2, c2⟩ := mzip_spec (n := n) (inp := inp) .mul (iWS w) (L kphi) (L (fDET sf))
    (L (fSUM sf)) (L 1) (L 1) t1 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
    (by simp only [eval_L, fSUM, fDET]; omega)
  have I2 := I1.step E2 kf_phi ki_ws
  simp only [eval_L, ZOp.eval] at hZ2 E2 c2
  have P2 := E1.trans E2
  have v2 : mat t2 kphi 0 0 = Δ * (Sv + Tv) := by
    rw [hZ2]; split_ifs with h
    · rw [v1, PL.Eff.mat_eq E1 (by simp only [eval_L, fSUM, fS, fT, fDET, fA, fA2, fBt, fC, fB, fP1, fP2, fG1, fPD, fG2, fBig, KBUF, KOBUF, false_or, or_false] <;> omega), hDET]; exact if_pos h
    · exact absurd ⟨Nat.one_pos, Nat.one_pos⟩ h

  obtain ⟨t3, r3, hZ3, E3, c3⟩ := mzip_spec (n := n) (inp := inp) .mul (iWS w) (L (fA2 sf)) (L (fA sf))
    (L (fA sf)) (R (iM w)) (R (iM w)) t2 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
    (by simp only [eval_L, fA2, fA]; omega)
  have I3 := I2.step E3 (kf_small (by simp [fA2])) ki_ws
  simp only [eval_L, eval_R_arr, I2.aM, ZOp.eval] at hZ3 E3 c3
  have P3 := P2.trans E3

  obtain ⟨t4, r4, hZ4, E4, c4⟩ := mzip_spec (n := n) (inp := inp) .mul (iWS w) (L (fC sf)) (L (fA2 sf))
    (L (fBt sf)) (R (iM w)) (R (iM w)) t3 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
    (by simp only [eval_L, fA2, fC, fBt]; omega)
  have I4 := I3.step E4 (kf_small (by simp [fC])) ki_ws
  simp only [eval_L, eval_R_arr, I3.aM, ZOp.eval] at hZ4 E4 c4
  have P4 := P3.trans E4
  have v4 : ∀ i j : Fin m, mat t4 (fC sf) i j = gradientCoefficient A B i j := fun i j => by
    rw [hZ4, if_pos ⟨i.2, j.2⟩, hZ3, if_pos ⟨i.2, j.2⟩, PL.Eff.mat_eq P2 (by simp only [eval_L, fSUM, fS, fT, fDET, fA, fA2, fBt, fC, fB, fP1, fP2, fG1, fPD, fG2, fBig, KBUF, KOBUF, false_or, or_false] <;> omega), hfA,
      PL.Eff.mat_eq P3 (by simp only [eval_L, fSUM, fS, fT, fDET, fA, fA2, fBt, fC, fB, fP1, fP2, fG1, fPD, fG2, fBig, KBUF, KOBUF, false_or, or_false] <;> omega), hfBt]
    show _ = (A i j) ^ 2 * B j i
    ring

  obtain ⟨t5, r5, hZ5, E5, c5⟩ := rectMul_spec (n := n) (inp := inp) M hM hω hω3 (iBig w) (fBig sf)
    (L (fP1 sf)) (L (fB sf)) (L (fC sf)) (R (iM w)) (R (iM w)) (R (iM w)) t4
    (by simp [iBig] <;> omega) (by simp [fBig] <;> omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [iBig, iM]; omega))
    (by simp only [eval_L, fP1, fB]; omega) (by simp only [eval_L, fP1, fC]; omega)
    (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp only [eval_L, fBig, KBUF, KOBUF, fP1, fB, fC] <;> omega) I4.fresh
  have I5 := I4.step E5 (kf_big (by simp [fP1])) (ki_big hw)
  simp only [eval_L, eval_R_arr, I4.aM] at hZ5 E5 c5
  rw [rm_cost Cₘ ω nₘ m hm] at c5
  have P5 := P4.trans E5
  have v5 : ∀ i j : Fin m, mat t5 (fP1 sf) i j = (B * gradientCoefficient A B) i j := fun i j => by
    rw [hZ5, if_pos ⟨i.2, j.2⟩, Matrix.mul_apply,
      ← Fin.sum_univ_eq_sum_range (fun k => mat t4 (fB sf) i k * mat t4 (fC sf) k j) m]
    refine sum_congr rfl (fun k _ => ?_)
    rw [v4, PL.Eff.mat_eq P4 (by simp only [eval_L, fSUM, fS, fT, fDET, fA, fA2, fBt, fC, fB, fP1, fP2, fG1, fPD, fG2, fBig, KBUF, KOBUF, false_or, or_false] <;> omega), hfB]

  obtain ⟨t6, r6, hZ6, E6, c6⟩ := rectMul_spec (n := n) (inp := inp) M hM hω hω3 (iBig w) (fBig sf)
    (L (fP2 sf)) (L (fP1 sf)) (L (fB sf)) (R (iM w)) (R (iM w)) (R (iM w)) t5
    (by simp [iBig] <;> omega) (by simp [fBig] <;> omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [iBig, iM]; omega))
    (by simp only [eval_L, fP1, fP2]; omega) (by simp only [eval_L, fP2, fB]; omega)
    (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp only [eval_L, fBig, KBUF, KOBUF, fP2, fP1, fB] <;> omega) I5.fresh
  have I6 := I5.step E6 (kf_big (by simp [fP2])) (ki_big hw)
  simp only [eval_L, eval_R_arr, I5.aM] at hZ6 E6 c6
  rw [rm_cost Cₘ ω nₘ m hm] at c6
  have P6 := P5.trans E6
  have v6 : ∀ i j : Fin m, mat t6 (fP2 sf) i j = (B * gradientCoefficient A B * B) i j := fun i j => by
    rw [hZ6, if_pos ⟨i.2, j.2⟩, Matrix.mul_apply,
      ← Fin.sum_univ_eq_sum_range (fun k => mat t5 (fP1 sf) i k * mat t5 (fB sf) k j) m]
    refine sum_congr rfl (fun k _ => ?_)
    rw [v5, PL.Eff.mat_eq P5 (by simp only [eval_L, fSUM, fS, fT, fDET, fA, fA2, fBt, fC, fB, fP1, fP2, fG1, fPD, fG2, fBig, KBUF, KOBUF, false_or, or_false] <;> omega), hfB]

  obtain ⟨t7, r7, hZ7, E7, c7⟩ := mscale_spec (n := n) (inp := inp) (iWS w) (L (fG1 sf)) (L (fP2 sf))
    (L (fDET sf)) (R (iM w)) (R (iM w)) t6 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
    (by simp only [eval_L, fG1, fP2, fDET]; omega)
  have I7 := I6.step E7 (kf_small (by simp [fG1])) ki_ws
  simp only [eval_L, eval_R_arr, I6.aM] at hZ7 E7 c7
  have P7 := P6.trans E7

  obtain ⟨t8, r8, hZ8, E8, c8⟩ := mzip_spec (n := n) (inp := inp) .add (iWS w) (L (fPD sf)) (L kphi)
    (L (fDET sf)) (L 1) (L 1) t7 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
    (by simp only [eval_L, fPD, fDET]; omega)
  have I8 := I7.step E8 (kf_small (by simp [fPD])) ki_ws
  simp only [eval_L, ZOp.eval] at hZ8 E8 c8
  have Q7 := E3.trans (E4.trans (E5.trans (E6.trans E7)))
  have v8 : mat t8 (fPD sf) 0 0 = Δ * (Sv + Tv) + Δ := by
    rw [hZ8]; split_ifs with h
    · rw [PL.Eff.mat_eq Q7 (by simp only [eval_L, fSUM, fS, fT, fDET, fA, fA2, fBt, fC, fB, fP1, fP2, fG1, fPD, fG2, fBig, KBUF, KOBUF, false_or, or_false] <;> omega), v2, PL.Eff.mat_eq P7 (by simp only [eval_L, fSUM, fS, fT, fDET, fA, fA2, fBt, fC, fB, fP1, fP2, fG1, fPD, fG2, fBig, KBUF, KOBUF, false_or, or_false] <;> omega), hDET]; exact if_pos h
    · exact absurd ⟨Nat.one_pos, Nat.one_pos⟩ h

  obtain ⟨t9, r9, hZ9, E9, c9⟩ := mscale_spec (n := n) (inp := inp) (iWS w) (L (fG2 sf)) (L (fB sf))
    (L (fPD sf)) (R (iM w)) (R (iM w)) t8 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
    (by simp only [eval_L, fG2, fB, fPD]; omega)
  have I9 := I8.step E9 (kf_small (by simp [fG2])) ki_ws
  simp only [eval_L, eval_R_arr, I8.aM] at hZ9 E9 c9
  have P8 := P7.trans E8

  obtain ⟨t10, r10, hZ10, E10, c10⟩ := mzip_spec (n := n) (inp := inp) .add (iWS w) (L kG) (L (fG1 sf))
    (L (fG2 sf)) (R (iM w)) (R (iM w)) t9 (by simp [iWS]; omega) (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact stabL _ | exact stabR (by simp only [Kw, iWS, iM]; omega))
    (by simp only [eval_L, fG1, fG2]; omega)
  have I10 := I9.step E10 kf_G ki_ws
  simp only [eval_L, eval_R_arr, I9.aM, ZOp.eval] at hZ10 E10 c10
  have hRun := Runs.seq r1 (Runs.seq r2 (Runs.seq r3 (Runs.seq r4 (Runs.seq r5 (Runs.seq r6
    (Runs.seq r7 (Runs.seq r8 (Runs.seq r9 r10))))))))
  refine ⟨t10, hRun, I10, ?_, fun i j => ?_, ?_⟩
  · have Q10 := E3.trans (E4.trans (E5.trans (E6.trans (E7.trans (E8.trans (E9.trans E10))))))
    rw [PL.Eff.mat_eq Q10 (by simp only [eval_L, fSUM, fS, fT, fDET, fA, fA2, fBt, fC, fB, fP1, fP2, fG1, fPD, fG2, fBig, KBUF, KOBUF, false_or, or_false] <;> omega), v2]
  · rw [hZ10, if_pos ⟨i.2, j.2⟩, hZ9, if_pos ⟨i.2, j.2⟩, PL.Eff.mat_eq E9 (by simp only [eval_L, fSUM, fS, fT, fDET, fA, fA2, fBt, fC, fB, fP1, fP2, fG1, fPD, fG2, fBig, KBUF, KOBUF, false_or, or_false] <;> omega), PL.Eff.mat_eq E8 (by simp only [eval_L, fSUM, fS, fT, fDET, fA, fA2, fBt, fC, fB, fP1, fP2, fG1, fPD, fG2, fBig, KBUF, KOBUF, false_or, or_false] <;> omega),
      hZ7, if_pos ⟨i.2, j.2⟩, v6, PL.Eff.mat_eq P6 (by simp only [eval_L, fSUM, fS, fT, fDET, fA, fA2, fBt, fC, fB, fP1, fP2, fG1, fPD, fG2, fBig, KBUF, KOBUF, false_or, or_false] <;> omega), hDET, v8, PL.Eff.mat_eq P8 (by simp only [eval_L, fSUM, fS, fT, fDET, fA, fA2, fBt, fC, fB, fP1, fP2, fG1, fPD, fG2, fBig, KBUF, KOBUF, false_or, or_false] <;> omega), hfB]
  · rw [c10, c9, c8, c7, c4, c3, c2, c1] at *
    have c6' := c6; have c5' := c5
    push_cast at c6' c5' ⊢
    linarith

end PL

theorem pipeline_spec [CharP F 2] (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (w sf : ℕ) (κA me : IndexExpr) (kphi kG : ℕ) {n : ℕ} {inp : List F}
    (s : MachineState F) (hw : 10 ≤ w) (hsf : 10 ≤ sf)
    (hs : ∀ e ∈ [κA, me], Stab (fun κ => w ≤ κ) n s.indices e)
    (hkF : ∀ k ∈ [kphi, kG, κA.eval n s.indices], 10 ≤ k ∧ k < sf)
    (hkd : kphi ≠ kG ∧ kphi ≠ κA.eval n s.indices ∧ kG ≠ κA.eval n s.indices)
    (hm : 1 ≤ me.eval n s.indices)
    (hA : IsUnit (toMat (me.eval n s.indices) (mat s (κA.eval n s.indices))).det)
    (hfresh : Fresh s) :
    ∃ t, Runs n inp (pipeline M nₘ w sf κA me kphi kG) s t ∧
      mat t kphi 0 0 = phi (toMat (me.eval n s.indices) (mat s (κA.eval n s.indices))) ∧
      (∀ (i j : Fin (me.eval n s.indices)), mat t kG i j =
        gradient (toMat (me.eval n s.indices) (mat s (κA.eval n s.indices))) i j) ∧
      Eff (fun κ => κ = kphi ∨ κ = kG ∨ sf ≤ κ ∨ κ = KBUF ∨ κ = KOBUF)
        (fun κ => w ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT) s t ∧
      (t.cost : ℝ) ≤ s.cost + plK ω Cₘ nₘ * ((me.eval n s.indices : ℕ) : ℝ) ^ ω := by
  have hC : 0 < Cₘ := hM.1
  set m := me.eval n s.indices with hmdef
  set kA := κA.eval n s.indices with hkAdef
  set A : Matrix (Fin m) (Fin m) F := toMat m (mat s kA) with hAdef
  have hkA := hkF kA (by simp)
  have hkphi := hkF kphi (by simp)
  have hkG := hkF kG (by simp)
  have hmN := PL.clog_le m hm
  obtain ⟨u1, r1, I1, hA1, hAI1, c1⟩ := PL.phaseA1 (n := n) (inp := inp) w sf kphi kG κA me m kA s
    hw hsf hs rfl rfl hkA.2 hm hfresh
  have hfA1 : ∀ i < 2 ^ Nat.clog 2 m, ∀ j < 2 ^ Nat.clog 2 m, mat u1 (PL.fA sf) i j = nat2 A i j := by
    intro i hi j hj
    rw [hA1 i hi j hj]
    unfold nat2
    by_cases h : i < m ∧ j < m
    · rw [if_pos h, dif_pos h]; rfl
    · rw [if_neg h, dif_neg h]
  obtain ⟨u2, r2, I2, E2, hB2, hD2, c2⟩ := PL.phaseA2 (n := n) (inp := inp) M hM hω hω3 w sf kphi kG m A
    hA s u1 hw hsf hm I1 hfA1
  have hfA2 : ∀ i j : Fin m, mat u2 (PL.fA sf) i j = A i j := fun i j => by
    rw [PL.Eff.mat_eq E2 (by simp only [PL.fA, PL.fAI, PL.fB, PL.fBt, PL.fDET, PL.fS, PL.fT, PL.fINV, PL.fZ1, PL.fX, PL.fY, PL.fBI, PL.fBig, KBUF, KOBUF] <;> omega), hA1 i (lt_of_lt_of_le i.2 hmN.1) j (lt_of_lt_of_le j.2 hmN.1),
      if_pos ⟨i.2, j.2⟩]; rfl
  obtain ⟨u3, r3, I3, E3, hS3, hBt3, c3⟩ := PL.phaseS (n := n) (inp := inp) M hM hω hω3 w sf kphi kG m
    A A⁻¹ s u2 hw hsf hm I2 hfA2 hB2
  have hfAI3 : ∀ i < 2 ^ Nat.clog 2 m, ∀ j < 2 ^ Nat.clog 2 m,
      mat u3 (PL.fAI sf) i j = nat2 (dyadicPadding A) i j := by
    intro i hi j hj
    rw [PL.Eff.mat_eq E3 (by simp only [PL.fA, PL.fAI, PL.fB, PL.fBt, PL.fDET, PL.fS, PL.fT, PL.fINV, PL.fZ1, PL.fX, PL.fY, PL.fBI, PL.fBig, KBUF, KOBUF] <;> omega), PL.Eff.mat_eq E2 (by simp only [PL.fA, PL.fAI, PL.fB, PL.fBt, PL.fDET, PL.fS, PL.fT, PL.fINV, PL.fZ1, PL.fX, PL.fY, PL.fBI, PL.fBig, KBUF, KOBUF] <;> omega), hAI1 i hi j hj,
      PL.nat2_dP A (mat s kA) (fun i j => rfl) hi hj]
  have hfB3 : ∀ i j : Fin m, mat u3 (PL.fB sf) i j = A⁻¹ i j := fun i j => by
    rw [PL.Eff.mat_eq E3 (by simp only [PL.fA, PL.fAI, PL.fB, PL.fBt, PL.fDET, PL.fS, PL.fT, PL.fINV, PL.fZ1, PL.fX, PL.fY, PL.fBI, PL.fBig, KBUF, KOBUF] <;> omega), hB2]
  obtain ⟨u4, r4, I4, E4, hT4, c4⟩ := PL.phaseT (n := n) (inp := inp) M hM hω hω3 w sf kphi kG m
    A A⁻¹ s u3 hw hsf hm I3 hfAI3 hfB3
  have hfA4 : ∀ i j : Fin m, mat u4 (PL.fA sf) i j = A i j := fun i j => by
    rw [PL.Eff.mat_eq E4 (by simp only [PL.fA, PL.fAI, PL.fB, PL.fBt, PL.fDET, PL.fS, PL.fT, PL.fINV, PL.fZ1, PL.fX, PL.fY, PL.fBI, PL.fBig, KBUF, KOBUF] <;> omega), PL.Eff.mat_eq E3 (by simp only [PL.fA, PL.fAI, PL.fB, PL.fBt, PL.fDET, PL.fS, PL.fT, PL.fINV, PL.fZ1, PL.fX, PL.fY, PL.fBI, PL.fBig, KBUF, KOBUF] <;> omega), hfA2]
  have hfB4 : ∀ i j : Fin m, mat u4 (PL.fB sf) i j = A⁻¹ i j := fun i j => by
    rw [PL.Eff.mat_eq E4 (by simp only [PL.fA, PL.fAI, PL.fB, PL.fBt, PL.fDET, PL.fS, PL.fT, PL.fINV, PL.fZ1, PL.fX, PL.fY, PL.fBI, PL.fBig, KBUF, KOBUF] <;> omega), hfB3]
  have hfBt4 : ∀ i j : Fin m, mat u4 (PL.fBt sf) i j = A⁻¹ j i := fun i j => by
    rw [PL.Eff.mat_eq E4 (by simp only [PL.fA, PL.fAI, PL.fB, PL.fBt, PL.fDET, PL.fS, PL.fT, PL.fINV, PL.fZ1, PL.fX, PL.fY, PL.fBI, PL.fBig, KBUF, KOBUF] <;> omega), hBt3]
  have hD4 : mat u4 (PL.fDET sf) 0 0 = A.det := by
    rw [PL.Eff.mat_eq E4 (by simp only [PL.fA, PL.fAI, PL.fB, PL.fBt, PL.fDET, PL.fS, PL.fT, PL.fINV, PL.fZ1, PL.fX, PL.fY, PL.fBI, PL.fBig, KBUF, KOBUF] <;> omega), PL.Eff.mat_eq E3 (by simp only [PL.fA, PL.fAI, PL.fB, PL.fBt, PL.fDET, PL.fS, PL.fT, PL.fINV, PL.fZ1, PL.fX, PL.fY, PL.fBI, PL.fBig, KBUF, KOBUF] <;> omega), hD2]
  have hS4 : mat u4 (PL.fS sf) 0 0 = uncrossedSum A A⁻¹ := by
    rw [PL.Eff.mat_eq E4 (by simp only [PL.fA, PL.fAI, PL.fB, PL.fBt, PL.fDET, PL.fS, PL.fT, PL.fINV, PL.fZ1, PL.fX, PL.fY, PL.fBI, PL.fBig, KBUF, KOBUF] <;> omega), hS3]
  obtain ⟨u5, r5, I5, hphi5, hG5, c5⟩ := PL.phaseG (n := n) (inp := inp) M hM hω hω3 w sf kphi kG m
    A A⁻¹ s u4 hw hsf hm I4 hkphi hkG hkd.1 hfA4 hfB4 hfBt4 A.det (uncrossedSum A A⁻¹)
    (crossedSum A A⁻¹) hD4 hS4 hT4
  refine ⟨u5, Runs.seq r1 (Runs.seq r2 (Runs.seq r3 (Runs.seq r4 r5))), ?_, fun i j => ?_, I5.eff, ?_⟩
  · rw [hphi5, phi_eq_det_mul A hA]
  · rw [hG5, invertible_gradient_formula m A hA]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [phi_eq_det_mul A hA]
  · have hrk := rkK_pos (nₘ := nₘ) hω hC
    have hct := ctK_pos (nₘ := nₘ) hω hC
    have hbig := PL.big_cost ω hω hω3 m hm
    obtain ⟨hsm1, hsm2⟩ := PL.small_cost ω hω m hm
    have h1 : rkK ω Cₘ nₘ * ((2 ^ Nat.clog 2 m : ℕ) : ℝ) ^ ω ≤ rkK ω Cₘ nₘ * (8 * (m : ℝ) ^ ω) :=
      mul_le_mul_of_nonneg_left hbig hrk.le
    have h2 : ctK ω Cₘ nₘ * ((2 ^ Nat.clog 2 m : ℕ) : ℝ) ^ ω ≤ ctK ω Cₘ nₘ * (8 * (m : ℝ) ^ ω) :=
      mul_le_mul_of_nonneg_left hbig hct.le
    rw [c1] at c2
    unfold plK
    nlinarith

theorem plK_pos {ω Cₘ : ℝ} {nₘ : ℕ} (hω : 2 < ω) (hC : 0 < Cₘ) : 0 < plK ω Cₘ nₘ := by
  have h1 := rkK_pos (nₘ := nₘ) hω hC
  have h2 := ctK_pos (nₘ := nₘ) hω hC
  have h3 : (0:ℝ) ≤ ((max 1 nₘ : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold plK rmK
  linarith

end
end OPS
end


