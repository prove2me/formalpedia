-- Prove2me | Definitions.hex_5d.hex_8f.Def_ZI581_PRO
-- name    : ZI581_PRO
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T05:47:48.884534+00:00
-- url     : https://prove2.me/theorems/5d8fb125-906f-4b11-a87a-33eb5f850534
-- title:
--   Zamir reduction library: PRO
-- statement:
--   Library chunk: deterministic prologues that compute, from the input integers $n$, $E=\lceil 1/\varepsilon\rceil$, $K=\lceil 1/\kappa\rceil$, all parameters of the algorithm (number of amplification trials $s=120E$, rank $r$, number of test vectors $d$, number of attempts $A=\lfloor\log_4 2K\rfloor+1$, region sizes), with exact operation counts; plus the generic assembly lemma turning a prologue and a structured body into a bound on the machine's running time and output distribution.
-- source:
--   Or Zamir, Worst-Case to Average-Case Reductions for Basic Linear Algebra (STOC 2027 submission #581), Section 2 (Proposition 2.1, Lemmas 2.2-2.5, Theorem 1.1)

import Definitions.hex_75.hex_e7.Def_ZI581_HL

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def Rn (s : Stmt F) (g g' : ℕ → ℤ) (B : ℕ) : Prop :=
  ∃ k ≤ B, ∀ (I : InversionOracle F) (st : St F), st.ireg = g →
    eval I s st = PMF.pure { st with ireg := g', ops := st.ops + k }
theorem Rn.weak {s : Stmt F} {g g' : ℕ → ℤ} {B' : ℕ} (B : ℕ) (h : Rn s g g' B) (hB : B ≤ B') :
    Rn s g g' B' := by
  obtain ⟨k, hk, h⟩ := h; exact ⟨k, hk.trans hB, h⟩
theorem Rn.congr {s : Stmt F} {g g1 g2 : ℕ → ℤ} {B : ℕ} (h : Rn s g g1 B) (e : g1 = g2) :
    Rn s g g2 B := e ▸ h
theorem Rn.pre {s : Stmt F} {g g0 g' : ℕ → ℤ} {B : ℕ} (e : g = g0) (h : Rn s g0 g' B) :
    Rn s g g' B := e ▸ h
theorem Rn_seq {s t : Stmt F} {g g1 g2 : ℕ → ℤ} {B1 B2 : ℕ} (h1 : Rn s g g1 B1)
    (h2 : Rn t g1 g2 B2) : Rn (.seq s t) g g2 (B1 + B2) := by
  obtain ⟨k1, hk1, h1⟩ := h1
  obtain ⟨k2, hk2, h2⟩ := h2
  refine ⟨k1 + k2, by omega, fun I st hst => ?_⟩
  simp only [eval]
  rw [h1 I st hst, PMF.pure_bind, h2 I _ rfl]
  congr 1
  cases st; simp [add_assoc]
theorem Rn_skip (g : ℕ → ℤ) : Rn (F := F) .skip g g 0 := by
  refine ⟨0, le_rfl, fun I st hst => ?_⟩
  simp only [eval]; congr 1; cases st; simp_all
theorem Rn_iinc (d : ℕ) (g : ℕ → ℤ) :
    Rn (F := F) (.ins (.iinc d)) g (Function.update g d (g d + 1)) 1 := by
  refine ⟨1, le_rfl, fun I st hst => ?_⟩
  subst hst
  simp only [eval, basicS, basicA, PMF.pure_map]
  congr 1; cases st; simp [St.ofAS, St.toAS, opsInc, callsInc]
theorem Rn_iset0 (d : ℕ) (g : ℕ → ℤ) :
    Rn (F := F) (.ins (.iset0 d)) g (Function.update g d 0) 1 := by
  refine ⟨1, le_rfl, fun I st hst => ?_⟩
  subst hst
  simp only [eval, basicS, basicA, PMF.pure_map]
  congr 1; cases st; simp [St.ofAS, St.toAS, opsInc, callsInc]
theorem Rn_icopy (d a : ℕ) (g : ℕ → ℤ) :
    Rn (F := F) (.ins (.icopy d a)) g (Function.update g d (g a)) 1 := by
  refine ⟨1, le_rfl, fun I st hst => ?_⟩
  subst hst
  simp only [eval, basicS, basicA, PMF.pure_map]
  congr 1; cases st; simp [St.ofAS, St.toAS, opsInc, callsInc]
theorem Rn_iadd (d a b : ℕ) (g : ℕ → ℤ) :
    Rn (F := F) (.ins (.iadd d a b)) g (Function.update g d (g a + g b)) 1 := by
  refine ⟨1, le_rfl, fun I st hst => ?_⟩
  subst hst
  simp only [eval, basicS, basicA, PMF.pure_map]
  congr 1; cases st; simp [St.ofAS, St.toAS, opsInc, callsInc]
theorem Rn_forUp {i lim : ℕ} {body : Stmt F} {g : ℕ → ℤ} (G : ℕ → ℕ → ℤ) (N Bb : ℕ)
    (hN : g lim = (N : ℤ)) (hG0 : G 0 = Function.update g i 0)
    (hbody : ∀ j < N, ∃ g', Rn body (G j) g' Bb ∧ G (j + 1) = Function.update g' i (g' i + 1)) :
    Rn (.forUp i lim body) g (G N) (2 + N * (Bb + 3)) := by
  have key : ∀ m j, j + m = N → ∃ k ≤ 1 + m * (Bb + 3), ∀ (I : InversionOracle F) (st : St F),
      st.ireg = G j →
        loopS (eval I body) i m st = PMF.pure { st with ireg := G N, ops := st.ops + k } := by
    intro m
    induction m with
    | zero =>
      intro j hj
      obtain rfl : j = N := by omega
      refine ⟨1, by omega, fun I st hst => ?_⟩
      simp only [loopS]; congr 1; cases st; simp only [St.addOps] at hst ⊢; rw [hst]
    | succ m ih =>
      intro j hj
      obtain ⟨g', ⟨k1, hk1, hb⟩, hG⟩ := hbody j (by omega)
      obtain ⟨k2, hk2, hl⟩ := ih (j + 1) (by omega)
      refine ⟨1 + k1 + 2 + k2, ?_, fun I st hst => ?_⟩
      · rw [Nat.succ_mul]; omega
      simp only [loopS]
      rw [hb I _ (by simp [St.addOps, hst]), PMF.pure_bind, hl I _ (by simp [hG])]
      congr 1; cases st; simp only [St.addOps, St.mk.injEq, true_and, and_true]; omega
  obtain ⟨k, hk, h⟩ := key N 0 (by omega)
  refine ⟨k + 1, by omega, fun I st hst => ?_⟩
  simp only [eval]
  rw [hst, hN, Int.toNat_natCast]
  rw [h I _ (by simp [hG0])]
  congr 1; cases st; simp only [St.mk.injEq, true_and, and_true]; omega
theorem Rn_whileF {x y fuel c : ℕ} {body : Stmt F} {g : ℕ → ℤ} (G : ℕ → ℕ → ℤ) (J Bb : ℕ)
    (hfuel : J ≤ (g fuel).toNat) (hG0 : G 0 = Function.update g c 0)
    (hcond : ∀ j < J, G j x ≤ G j y) (hstop : ¬ G J x ≤ G J y)
    (hbody : ∀ j < J, ∃ g', Rn body (G j) g' Bb ∧ G (j + 1) = Function.update g' c (g' c + 1)) :
    Rn (.whileF x y fuel c body) g (G J) (4 + J * (Bb + 4)) := by
  have key : ∀ m j, j ≤ J → J ≤ j + m → ∃ k ≤ 3 + (J - j) * (Bb + 4),
      ∀ (I : InversionOracle F) (st : St F), st.ireg = G j →
        loopW (eval I body) x y c m st = PMF.pure { st with ireg := G J, ops := st.ops + k } := by
    intro m
    induction m with
    | zero =>
      intro j hj1 hj2
      obtain rfl : j = J := by omega
      refine ⟨1, by omega, fun I st hst => ?_⟩
      simp only [loopW]; congr 1; cases st; simp only [St.addOps] at hst ⊢; rw [hst]
    | succ m ih =>
      intro j hj1 hj2
      by_cases hjJ : j = J
      · subst hjJ
        refine ⟨3, by omega, fun I st hst => ?_⟩
        simp only [loopW]; rw [if_neg (by rw [hst]; exact hstop)]
        congr 1; cases st; simp only [St.addOps] at hst ⊢; rw [hst]
      · obtain ⟨g', ⟨k1, hk1, hb⟩, hG⟩ := hbody j (by omega)
        obtain ⟨k2, hk2, hl⟩ := ih (j + 1) (by omega) (by omega)
        refine ⟨2 + k1 + 2 + k2, ?_, fun I st hst => ?_⟩
        · have e : J - j = (J - (j + 1)) + 1 := by omega
          rw [e, Nat.succ_mul]; omega
        simp only [loopW]; rw [if_pos (by rw [hst]; exact hcond j (by omega))]
        rw [hb I _ (by simp [St.addOps, hst]), PMF.pure_bind, hl I _ (by simp [hG])]
        congr 1; cases st; simp only [St.addOps, St.mk.injEq, true_and, and_true]; omega
  obtain ⟨k, hk, h⟩ := key (g fuel).toNat 0 (by omega) (by omega)
  refine ⟨k + 1, by simp at hk; omega, fun I st hst => ?_⟩
  simp only [eval]
  rw [hst]
  rw [h I _ (by simp [hG0])]
  congr 1; cases st; simp only [St.mk.injEq, true_and, and_true]; omega
def dbl (x : ℕ) : ℕ → Stmt F
  | 0 => .skip
  | m + 1 => .seq (dbl x m) (.ins (.iadd x x x))
theorem Rn_dbl (x : ℕ) (g : ℕ → ℤ) :
    ∀ m, Rn (F := F) (dbl x m) g (Function.update g x (2 ^ m * g x)) m
  | 0 => by
    refine Rn.congr (Rn_skip g) ?_
    simp
  | m + 1 => by
    refine Rn.congr (Rn_seq (Rn_dbl x g m) (Rn_iadd x x x _)) ?_
    funext z; by_cases hz : z = x
    · subst hz; simp; ring
    · simp [hz]
theorem dbl_wf (x : ℕ) : ∀ m, (dbl (F := F) x m).WF
  | 0 => trivial
  | m + 1 => ⟨dbl_wf x m, rfl⟩
theorem wI_dbl (x : ℕ) : ∀ m, (dbl (F := F) x m).wI ⊆ {x}
  | 0 => by simp [dbl, Stmt.wI]
  | m + 1 => by
    simp only [dbl, Stmt.wI, insWI]
    exact Finset.union_subset (wI_dbl x m) (by simp)
def rbChain : ℕ → Stmt F
  | 0 => .skip
  | m + 1 => .seq (rbChain m) (.ins (.iadd (31 + m) (30 + m) rZ))
theorem rbChain_wf : ∀ m, (rbChain (F := F) m).WF
  | 0 => trivial
  | m + 1 => ⟨rbChain_wf m, rfl⟩
theorem Rn_rbChain (Z : ℤ) (g : ℕ → ℤ) (h30 : g 30 = 0) (hZ : g rZ = Z) :
    ∀ m, m ≤ 39 → Rn (F := F) (rbChain m) g
      (fun z => if 31 ≤ z ∧ z < 31 + m then ((z : ℤ) - 30) * Z else g z) m
  | 0, _ => by
    refine Rn.congr (Rn_skip g) ?_
    funext z; simp
  | m + 1, hm => by
    refine Rn.congr (Rn_seq (Rn_rbChain Z g h30 hZ m (by omega)) (Rn_iadd _ _ _ _)) ?_
    funext z
    by_cases hz : z = 31 + m
    · subst hz
      simp only [Function.update_self]
      have h20 : ¬ (31 ≤ rZ ∧ rZ < 31 + m) := by simp [rZ]
      have e1 : (31 ≤ 31 + m ∧ 31 + m < 31 + (m + 1)) := by omega
      rw [if_neg h20, hZ, if_pos e1]
      by_cases hm0 : m = 0
      · subst hm0; simp [h30]
      · rw [if_pos (by omega)]; push_cast; ring
    · rw [Function.update_apply, if_neg hz]
      by_cases h1 : 31 ≤ z ∧ z < 31 + m
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
def mulLoop (i lim acc src : ℕ) : Stmt F :=
  .seq (.forUp i lim (.ins (.iadd acc acc src))) (.ins (.iset0 i))
theorem mulLoop_wf (i lim acc src : ℕ) (h1 : i ≠ lim) (h2 : i ≠ acc) (h4 : lim ≠ acc) :
    (mulLoop (F := F) i lim acc src).WF := by
  exact ⟨⟨h1, by simpa [Stmt.wI, insWI] using h2, by simpa [Stmt.wI, insWI] using h4, rfl⟩, rfl⟩
theorem Rn_mulLoop (i lim acc src : ℕ) (h1 : i ≠ lim) (h2 : i ≠ acc) (h3 : i ≠ src)
    (h4 : lim ≠ acc) (h5 : acc ≠ src) (g : ℕ → ℤ) (a b : ℕ) (ha : g lim = a) (hb : g src = b)
    (hacc : g acc = 0) (hi : g i = 0) :
    Rn (F := F) (mulLoop i lim acc src) g (Function.update g acc ((a * b : ℕ) : ℤ)) (3 + a * 4) := by
  let G : ℕ → ℕ → ℤ := fun j z => if z = i then (j : ℤ) else if z = acc then ((j * b : ℕ) : ℤ)
    else g z
  have hL := Rn_forUp (F := F) (i := i) (body := .ins (.iadd acc acc src)) G a 1 ha ?_ ?_
  · refine Rn.weak _ (Rn.congr (Rn_seq hL (Rn_iset0 i _)) ?_) (by omega)
    funext z
    by_cases hzi : z = i
    · subst hzi; simp [h2, hi]
    · by_cases hza : z = acc
      · subst hza; simp [G, Ne.symm h2]
      · simp [G, hzi, hza]
  · funext z
    by_cases hzi : z = i
    · subst hzi; simp [G]
    · by_cases hza : z = acc
      · subst hza; simp [G, Ne.symm h2, hacc]
      · simp [G, hzi, hza]
  · intro j _
    refine ⟨_, Rn_iadd acc acc src (G j), ?_⟩
    funext z
    by_cases hzi : z = i
    · subst hzi; simp [G, h2]
    · by_cases hza : z = acc
      · subst hza; simp [G, Ne.symm h2, Ne.symm h5, Ne.symm h3, hb]; ring
      · simp [G, hzi, hza]
def ovr (S : Finset ℕ) (ly : Lay) (g : ℕ → ℤ) : ℕ → ℤ :=
  fun z => if z ∈ S then (ly.env z : ℤ) else g z
theorem ovr_apply (S : Finset ℕ) (ly : Lay) (g : ℕ → ℤ) (z : ℕ) :
    ovr S ly g z = if z ∈ S then (ly.env z : ℤ) else g z := rfl
theorem ovr_ovr (S T : Finset ℕ) (ly : Lay) (g : ℕ → ℤ) :
    ovr S ly (ovr T ly g) = ovr (S ∪ T) ly g := by
  funext z; simp only [ovr, Finset.mem_union]; by_cases h : z ∈ S <;> simp [h]
theorem ovr_full (S C : Finset ℕ) (ly : Lay) (g : ℕ → ℤ) (hS : S ⊆ C)
    (h : ∀ x ∈ C, x ∉ S → g x = ly.env x) : ovr S ly g = ovr C ly g := by
  funext z; simp only [ovr]
  by_cases hz : z ∈ S
  · rw [if_pos hz, if_pos (hS hz)]
  · rw [if_neg hz]; by_cases hc : z ∈ C
    · rw [if_pos hc, h z hc hz]
    · rw [if_neg hc]
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def logProg (m p v c t : ℕ) : Stmt F :=
  .seq (.ins (.iinc v)) (.seq (dbl v m) (.seq (.ins (.iinc t))
    (.seq (.whileF v p p c (.seq (dbl v m) (.ins (.iinc t))))
      (.seq (.ins (.iset0 v)) (.ins (.iset0 c))))))
theorem logProg_wf (m p v c t : ℕ) (hpv : p ≠ v) (hpc : p ≠ c) (hpt : p ≠ t) (hvc : v ≠ c)
    (hct : c ≠ t) : (logProg (F := F) m p v c t).WF := by
  have hw := wI_dbl (F := F) v m
  refine ⟨rfl, dbl_wf v m, rfl, ⟨Ne.symm hpc, ?_, ?_, dbl_wf v m, rfl⟩, rfl, rfl⟩
  · simp only [Stmt.wI, insWI, Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨fun h => hvc (Finset.mem_singleton.1 (hw h)).symm, hct⟩
  · simp only [Stmt.wI, insWI, Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨fun h => hpv (Finset.mem_singleton.1 (hw h)), hpt⟩
theorem Rn_logProg (m p v c t : ℕ) (hm : 1 ≤ m) (hpv : p ≠ v) (hpc : p ≠ c) (hpt : p ≠ t)
    (hvc : v ≠ c) (hvt : v ≠ t) (hct : c ≠ t)
    (g : ℕ → ℤ) (P : ℕ) (hp : g p = P) (hv : g v = 0) (hc : g c = 0) (ht : g t = 0) :
    Rn (F := F) (logProg m p v c t) g (Function.update g t ((Nat.log (2 ^ m) P + 1 : ℕ) : ℤ))
      (m + 8 + Nat.log (2 ^ m) P * (m + 5)) := by
  set J := Nat.log (2 ^ m) P with hJ
  have hb1 : 1 < 2 ^ m := Nat.one_lt_two_pow (by omega)
  let g1 : ℕ → ℤ := Function.update (Function.update g v ((2 ^ m : ℕ) : ℤ)) t 1
  let G : ℕ → ℕ → ℤ := fun j z => if z = v then (((2 ^ m) ^ (j + 1) : ℕ) : ℤ)
    else if z = t then ((j + 1 : ℕ) : ℤ) else if z = c then (j : ℤ) else g z
  have hGv : ∀ j, G j v = (((2 ^ m) ^ (j + 1) : ℕ) : ℤ) := fun j => by simp [G]
  have hGp : ∀ j, G j p = P := fun j => by simp [G, hpv, hpt, hpc, hp]
  have hL : Rn (F := F) (.whileF v p p c (.seq (dbl v m) (.ins (.iinc t)))) g1 (G J)
      (4 + J * (m + 1 + 4)) := by
    refine Rn_whileF G J (m + 1) ?_ ?_ ?_ ?_ ?_
    · have : g1 p = P := by simp [g1, hpv, hpt, hp]
      rw [this, Int.toNat_natCast]; exact Nat.log_le_self _ _
    · funext z
      by_cases hzv : z = v
      · subst hzv; simp [G, g1, hvt, hvc]
      · by_cases hzt : z = t
        · subst hzt; simp [G, g1, hct.symm, hzv]
        · by_cases hzc : z = c
          · subst hzc; simp [G, hzv, hzt]
          · simp [G, g1, hzv, hzt, hzc]
    · intro j hj
      rw [hGv, hGp]
      have hP : P ≠ 0 := by
        rintro rfl; simp [hJ] at hj
      exact_mod_cast (Nat.pow_le_pow_right (by omega) (by omega : j + 1 ≤ J)).trans
        (Nat.pow_log_le_self _ hP)
    · rw [hGv, hGp]
      have := Nat.lt_pow_succ_log_self hb1 P
      push Not
      exact_mod_cast this
    · intro j _
      refine ⟨_, Rn_seq (Rn_dbl v (G j) m) (Rn_iinc t _), ?_⟩
      funext z
      by_cases hzv : z = v
      · subst hzv; simp [G, hvt, hvc]; ring
      · by_cases hzt : z = t
        · subst hzt; simp [G, hct.symm, hzv]
        · by_cases hzc : z = c
          · subst hzc; simp [G, hzv, hzt]
          · simp [G, hzv, hzt, hzc]
  refine Rn.weak _ (Rn.congr (Rn_seq (Rn_iinc v g) (Rn_seq (Rn_dbl v _ m) (Rn_seq (Rn_iinc t _)
    (Rn_seq (Rn.pre ?_ hL) (Rn_seq (Rn_iset0 v _) (Rn_iset0 c _)))))) ?_) ?_
  · funext z
    by_cases hzv : z = v
    · subst hzv; simp [g1, hvt, hv]
    · by_cases hzt : z = t
      · rw [hzt]; simp [g1, hvt.symm, ht]
      · simp [g1, hzv, hzt]
  · funext z
    by_cases hzv : z = v
    · subst hzv; simp [hvt, hvc, hv]
    · by_cases hzt : z = t
      · subst hzt; simp [G, hct.symm, hzv]
      · by_cases hzc : z = c
        · rw [hzc]; simp [hct, hc]
        · simp [G, hzv, hzt, hzc]
  · have : J * (m + 1 + 4) = J * (m + 5) := by ring
    omega
def phLog (m src dbls t : ℕ) : Stmt F :=
  .seq (.ins (.icopy 102 src)) (.seq (dbl 102 dbls) (.seq (logProg m 102 103 104 t)
    (.ins (.iset0 102))))
theorem phLog_wf (m src dbls t : ℕ) (ht : t < 100) : (phLog (F := F) m src dbls t).WF :=
  ⟨rfl, dbl_wf _ _, logProg_wf m 102 103 104 t (by omega) (by omega) (by omega) (by omega)
    (by omega), rfl⟩
theorem Rn_phLog (m src dbls t : ℕ) (hm : 1 ≤ m) (ht : t < 100) (g : ℕ → ℤ) (E : ℕ)
    (hE : g src = E) (h102 : g 102 = 0) (h103 : g 103 = 0) (h104 : g 104 = 0) (hgt : g t = 0) :
    Rn (F := F) (phLog m src dbls t) g
      (Function.update g t ((Nat.log (2 ^ m) (2 ^ dbls * E) + 1 : ℕ) : ℤ))
      (dbls + 10 + m + Nat.log (2 ^ m) (2 ^ dbls * E) * (m + 5)) := by
  have hL := Rn_logProg (F := F) m 102 103 104 t hm (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (Function.update g 102 ((2 ^ dbls * E : ℕ) : ℤ)) (2 ^ dbls * E)
    (by simp) (by simp [h103]) (by simp [h104]) (by simp [show t ≠ 102 by omega, hgt])
  refine Rn.weak _ (Rn.congr (Rn_seq (Rn_icopy 102 src g) (Rn_seq (Rn_dbl 102 _ dbls)
    (Rn_seq (Rn.pre ?_ hL) (Rn_iset0 102 _)))) ?_) (by omega)
  · funext z
    by_cases hz : z = 102
    · subst hz; simp [hE]
    · simp [hz]
  · funext z
    by_cases hz : z = 102
    · subst hz; simp [show (102 : ℕ) ≠ t by omega, h102]
    · by_cases hzt : z = t
      · rw [hzt, Function.update_of_ne (by omega : t ≠ 102), Function.update_self,
          Function.update_self]
      · simp [hz, hzt]
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def phS : Stmt F :=
  .seq (.ins (.icopy 100 1)) <| .seq (.ins (.iadd 100 100 100)) <| .seq (.ins (.icopy 13 1)) <|
  .seq (.ins (.iadd 13 13 100)) <| .seq (.ins (.iadd 100 100 100)) <|
  .seq (.ins (.iadd 13 13 100)) <| .seq (.ins (.iadd 100 100 100)) <|
  .seq (.ins (.iadd 13 13 100)) <| .seq (.ins (.iadd 13 13 13)) <| .seq (.ins (.iadd 13 13 13)) <|
  .seq (.ins (.iadd 13 13 13)) (.ins (.iset0 100))
theorem phS_wf : (phS (F := F)).WF := by
  simp only [phS, Stmt.WF, insBasic, and_self]
theorem Rn_phS (g : ℕ → ℤ) (E : ℕ) (hE : g 1 = E) (h100 : g 100 = 0) :
    Rn (F := F) phS g (Function.update g 13 ((120 * E : ℕ) : ℤ)) 12 := by
  refine Rn.weak _ (Rn.congr (Rn_seq (Rn_icopy 100 1 g) <| Rn_seq (Rn_iadd 100 100 100 _) <|
    Rn_seq (Rn_icopy 13 1 _) <| Rn_seq (Rn_iadd 13 13 100 _) <| Rn_seq (Rn_iadd 100 100 100 _) <|
    Rn_seq (Rn_iadd 13 13 100 _) <| Rn_seq (Rn_iadd 100 100 100 _) <|
    Rn_seq (Rn_iadd 13 13 100 _) <| Rn_seq (Rn_iadd 13 13 13 _) <| Rn_seq (Rn_iadd 13 13 13 _) <|
    Rn_seq (Rn_iadd 13 13 13 _) (Rn_iset0 100 _)) ?_) (by norm_num)
  funext z
  by_cases h1 : z = 100
  · subst h1; simp [h100]
  · by_cases h2 : z = 13
    · subst h2; simp [hE]; ring
    · simp [h1, h2]
def phLD : Stmt F :=
  .seq (.ins (.iinc 16)) <| .seq (.ins (.iadd 16 16 16)) <| .seq (.ins (.iinc 16)) <|
  .seq (.ins (.iadd 16 16 16)) <| .seq (.ins (.iinc 16)) <|
  .seq (.ins (.iadd 16 16 16)) <| .seq (.ins (.iadd 16 16 16)) <| .seq (.ins (.iadd 16 16 16)) <|
  .seq (.ins (.iadd 16 16 16)) <| .seq (.ins (.iadd 16 16 16)) <| .seq (.ins (.iinc 16)) <|
  .seq (.ins (.iadd 16 16 16)) <| .seq (.ins (.iadd 16 16 16)) <| .seq (.ins (.iadd 16 16 16)) <|
  .seq (.ins (.iinc 17)) <| .seq (.ins (.iadd 17 17 17)) <| .seq (.ins (.iadd 17 17 17)) <|
  .seq (.ins (.iinc 17)) <| .seq (.ins (.iadd 17 17 17)) (.ins (.iadd 17 17 17))
theorem phLD_wf : (phLD (F := F)).WF := by
  simp only [phLD, Stmt.WF, insBasic, and_self]
theorem Rn_phLD (g : ℕ → ℤ) (h16 : g 16 = 0) (h17 : g 17 = 0) :
    Rn (F := F) phLD g (Function.update (Function.update g 16 1800) 17 20) 20 := by
  refine Rn.weak _ (Rn.congr (Rn_seq (Rn_iinc 16 g) <| Rn_seq (Rn_iadd 16 16 16 _) <|
    Rn_seq (Rn_iinc 16 _) <| Rn_seq (Rn_iadd 16 16 16 _) <| Rn_seq (Rn_iinc 16 _) <|
    Rn_seq (Rn_iadd 16 16 16 _) <| Rn_seq (Rn_iadd 16 16 16 _) <| Rn_seq (Rn_iadd 16 16 16 _) <|
    Rn_seq (Rn_iadd 16 16 16 _) <| Rn_seq (Rn_iadd 16 16 16 _) <| Rn_seq (Rn_iinc 16 _) <|
    Rn_seq (Rn_iadd 16 16 16 _) <| Rn_seq (Rn_iadd 16 16 16 _) <| Rn_seq (Rn_iadd 16 16 16 _) <|
    Rn_seq (Rn_iinc 17 _) <| Rn_seq (Rn_iadd 17 17 17 _) <| Rn_seq (Rn_iadd 17 17 17 _) <|
    Rn_seq (Rn_iinc 17 _) <| Rn_seq (Rn_iadd 17 17 17 _) (Rn_iadd 17 17 17 _)) ?_) (by norm_num)
  funext z
  by_cases h1 : z = 16
  · subst h1; simp [h16]
  · by_cases h2 : z = 17
    · subst h2; simp [h17]
    · simp [h1, h2]
def phDF : Stmt F :=
  .seq (.ins (.iadd 19 18 18)) <| .seq (.ins (.iadd 19 19 18)) <| .seq (.ins (.iinc 19)) <|
  .seq (.ins (.iinc 19)) (.ins (.iinc 19))
theorem phDF_wf : (phDF (F := F)).WF := by
  simp only [phDF, Stmt.WF, insBasic, and_self]
theorem Rn_phDF (g : ℕ → ℤ) (A : ℕ) (h18 : g 18 = A) :
    Rn (F := F) phDF g (Function.update g 19 ((3 * A + 3 : ℕ) : ℤ)) 5 := by
  refine Rn.weak _ (Rn.congr (Rn_seq (Rn_iadd 19 18 18 g) <| Rn_seq (Rn_iadd 19 19 18 _) <|
    Rn_seq (Rn_iinc 19 _) <| Rn_seq (Rn_iinc 19 _) (Rn_iinc 19 _)) ?_) (by norm_num)
  funext z
  by_cases h1 : z = 19
  · subst h1; simp [h18]; ring
  · simp [h1]
def phTail : Stmt F :=
  .seq (.ins (.iadd 12 11 11)) <| .seq (.ins (.iinc 21)) <| .seq (mulLoop 100 11 22 11) <|
  .seq (.ins (.iadd 101 12 14)) <| .seq (mulLoop 100 101 20 101) <| .seq (.ins (.iset0 101))
  (rbChain 39)
theorem phTail_wf : (phTail (F := F)).WF :=
  ⟨rfl, rfl, mulLoop_wf _ _ _ _ (by omega) (by omega) (by omega), rfl,
    mulLoop_wf _ _ _ _ (by omega) (by omega) (by omega), rfl, rbChain_wf 39⟩
def tailS : Finset ℕ := {12, 20, 21, 22} ∪ Finset.Ico 31 70
theorem Rn_phTail (ly : Lay) (g : ℕ → ℤ) (hN : g 11 = ly.n) (hR : g 14 = ly.r)
    (h20 : g 20 = 0) (h21 : g 21 = 0) (h22 : g 22 = 0) (h30 : g 30 = 0)
    (h100 : g 100 = 0) (h101 : g 101 = 0) :
    Rn (F := F) phTail g (ovr tailS ly g)
      (50 + ly.n * 4 + (2 * ly.n + ly.r) * 4) := by
  refine Rn.weak _ (Rn.congr (Rn_seq (Rn_iadd 12 11 11 g) <| Rn_seq (Rn_iinc 21 _) <|
    Rn_seq (Rn_mulLoop 100 11 22 11 (by omega) (by omega) (by omega) (by omega) (by omega) _
      ly.n ly.n (by simp [hN]) (by simp [hN]) (by simp [h22]) (by simp [h100])) <|
    Rn_seq (Rn_iadd 101 12 14 _) <|
    Rn_seq (Rn_mulLoop 100 101 20 101 (by omega) (by omega) (by omega) (by omega) (by omega) _
      (2 * ly.n + ly.r) (2 * ly.n + ly.r) (by simp [hN, hR]; ring) (by simp [hN, hR]; ring)
      (by simp [h20]) (by simp [h100])) <|
    Rn_seq (Rn_iset0 101 _) <|
    Rn_rbChain (((2 * ly.n + ly.r) * (2 * ly.n + ly.r) : ℕ) : ℤ) _ (by simp [h30]) (by simp)
      39 le_rfl) ?_) (by omega)
  funext z
  rw [ovr_apply]
  by_cases h31 : 31 ≤ z ∧ z < 70
  · rw [if_pos (by omega), if_pos (by simp [tailS]; omega)]
    unfold Lay.env; rw [if_pos (by omega), Lay.Z]
    push_cast [Nat.cast_sub (by omega : 30 ≤ z)]; ring
  · rw [if_neg (by omega)]
    by_cases e12 : z = 12
    · subst e12; simp [tailS, Lay.env, hN]; ring
    by_cases e20 : z = 20
    · subst e20; simp [tailS, Lay.env, Lay.Z]; ring
    by_cases e21 : z = 21
    · subst e21; simp [tailS, Lay.env, h21]
    by_cases e22 : z = 22
    · subst e22; simp [tailS, Lay.env]
    by_cases e101 : z = 101
    · subst e101; simp [tailS, h101]
    rw [if_neg (by simp [tailS]; omega)]
    simp [e12, e20, e21, e22, e101]
theorem Rn_copy_ovr (ly : Lay) (t src : ℕ) (g : ℕ → ℤ) (h : g src = ly.env t) :
    Rn (F := F) (.ins (.icopy t src)) g (ovr {t} ly g) 1 := by
  refine Rn.congr (Rn_icopy t src g) ?_
  funext z; by_cases hz : z = t
  · subst hz; simp [ovr, h]
  · simp [ovr, hz]
theorem update_ovr (ly : Lay) (t : ℕ) (v : ℤ) (g : ℕ → ℤ) (h : v = ly.env t) :
    Function.update g t v = ovr {t} ly g := by
  funext z; by_cases hz : z = t
  · subst hz; simp [ovr, h]
  · simp [ovr, hz]
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def aOf (K : ℕ) : ℕ := Nat.log 4 (2 * K) + 1
def mainLay (n E K : ℕ) : Lay :=
  { n := n, s := 120 * E, r := Nat.log 4 (2 ^ 28 * E) + 1, d := Nat.log 2 (2 ^ 29 * E) + 1,
    L := 1800, dO := 20, A := aOf K, dF := 3 * aOf K + 3 }
def lay21 (n K : ℕ) : Lay :=
  { n := n, s := 0, r := 0, d := 0, L := 1800, dO := 20, A := aOf K, dF := 3 * aOf K + 3 }
def lay25 (n s r d : ℕ) : Lay :=
  { n := n, s := s, r := r, d := d, L := 0, dO := 0, A := 0, dF := 0 }
def setC (ly : Lay) (st : St F) (k : ℕ) : St F :=
  { st with ireg := fun x => if x ∈ constRegs then (ly.env x : ℤ) else st.ireg x, ops := st.ops + k }
noncomputable def prolMain : Stmt F :=
  .seq (.ins (.icopy 11 0)) <| .seq phS <| .seq (phLog 2 1 28 14) <| .seq (phLog 1 1 29 15) <|
  .seq phLD <| .seq (phLog 2 2 1 18) <| .seq phDF phTail
noncomputable def prol21 : Stmt F :=
  .seq (.ins (.icopy 11 0)) <| .seq phLD <| .seq (phLog 2 1 1 18) <| .seq phDF phTail
noncomputable def prol25 : Stmt F :=
  .seq (.ins (.icopy 11 0)) <| .seq (.ins (.icopy 13 1)) <| .seq (.ins (.icopy 14 2)) <|
  .seq (.ins (.icopy 15 3)) phTail
theorem prolMain_spec (I : InversionOracle F) (st : St F) (n E K : ℕ)
    (h0 : st.ireg 0 = n) (h1 : st.ireg 1 = E) (h2 : st.ireg 2 = K)
    (hz : ∀ x ∈ constRegs, st.ireg x = 0) (hT : TZ 100 150 st.toAS) :
    ∃ k : ℕ, (k : ℝ) ≤ 100000 * ((n : ℝ) + (mainLay n E K).r + (mainLay n E K).d + aOf K + 1) ∧
      eval I prolMain st = PMF.pure (setC (mainLay n E K) st k) := by
  have hc : ∀ x ∈ constRegs, st.ireg x = 0 := hz
  have ht : ∀ x, 100 ≤ x → x < 150 → st.ireg x = 0 := fun x h1 h2 => (hT x h1 h2).1
  have H := Rn_seq (Rn_copy_ovr (F := F) (mainLay n E K) 11 0 st.ireg (by simp [mainLay, h0])) <|
    Rn_seq ((Rn_phS _ E (by simp [ovr_apply, h1]) (by simp [ovr_apply, ht])).congr
      (update_ovr (mainLay n E K) 13 _ _ (by simp [mainLay]))) <|
    Rn_seq (Rn.weak _ ((Rn_phLog 2 1 28 14 (by norm_num) (by norm_num) _ E (by simp [ovr_apply, h1])
      (by simp [ovr_apply, ht]) (by simp [ovr_apply, ht]) (by simp [ovr_apply, ht])
      (by simp [ovr_apply, hc 14 (by simp [constRegs])])).congr
      (update_ovr (mainLay n E K) 14 _ _ (by simp only [env_rR]; rfl)))
      (by rw [show (2:ℕ) ^ 2 = 4 from rfl] : _ ≤ 40 + Nat.log 4 (2 ^ 28 * E) * 7)) <|
    Rn_seq (Rn.weak _ ((Rn_phLog 1 1 29 15 (by norm_num) (by norm_num) _ E (by simp [ovr_apply, h1])
      (by simp [ovr_apply, ht]) (by simp [ovr_apply, ht]) (by simp [ovr_apply, ht])
      (by simp [ovr_apply, hc 15 (by simp [constRegs])])).congr
      (update_ovr (mainLay n E K) 15 _ _ (by simp only [env_rD]; rfl)))
      (by rw [show (2:ℕ) ^ 1 = 2 from rfl] : _ ≤ 40 + Nat.log 2 (2 ^ 29 * E) * 6)) <|
    Rn_seq ((Rn_phLD _ (by simp [ovr_apply, hc 16 (by simp [constRegs])])
      (by simp [ovr_apply, hc 17 (by simp [constRegs])])).congr
      (by rw [update_ovr (mainLay n E K) 16 _ _ (by simp [mainLay]),
        update_ovr (mainLay n E K) 17 _ _ (by simp [mainLay])])) <|
    Rn_seq (Rn.weak _ ((Rn_phLog 2 2 1 18 (by norm_num) (by norm_num) _ K (by simp [ovr_apply, h2])
      (by simp [ovr_apply, ht]) (by simp [ovr_apply, ht]) (by simp [ovr_apply, ht])
      (by simp [ovr_apply, hc 18 (by simp [constRegs])])).congr
      (update_ovr (mainLay n E K) 18 _ _ (by simp only [env_rA]; rfl)))
      (by rw [show (2:ℕ) ^ 2 = 4 from rfl, show (2:ℕ) ^ 1 = 2 from rfl]; omega :
        _ ≤ 20 + Nat.log 4 (2 * K) * 7)) <|
    Rn_seq ((Rn_phDF _ (aOf K) (by simp [ovr_apply, mainLay])).congr
      (update_ovr (mainLay n E K) 19 _ _ (by simp [mainLay]))) <|
    Rn_phTail (mainLay n E K) _ (by simp [ovr_apply]) (by simp [ovr_apply])
      (by simp [ovr_apply, hc 20 (by simp [constRegs])]) (by simp [ovr_apply, hc 21 (by simp [constRegs])])
      (by simp [ovr_apply, hc 22 (by simp [constRegs])]) (by simp [ovr_apply, hc 30 (by simp [constRegs])])
      (by simp [ovr_apply, ht]) (by simp [ovr_apply, ht])
  obtain ⟨k, hk, hrun⟩ := H
  refine ⟨k, ?_, ?_⟩
  · have : k ≤ 100000 * (n + (mainLay n E K).r + (mainLay n E K).d + aOf K + 1) := by
      simp only [mainLay, aOf] at hk ⊢; omega
    exact_mod_cast this
  · rw [prolMain, hrun I st rfl, setC]
    congr 2
    simp only [ovr_ovr]
    refine ovr_full _ _ _ _ ?_ ?_
    · intro x hx; simp [tailS, constRegs] at hx ⊢; omega
    · intro x hx hS
      have hx' := hx
      simp [tailS, constRegs] at hx hS
      rcases (show x = 10 ∨ x = 30 by omega) with rfl | rfl <;> simp [hc _ hx', Lay.env]
theorem prol21_spec (I : InversionOracle F) (st : St F) (n K : ℕ)
    (h0 : st.ireg 0 = n) (h1 : st.ireg 1 = K)
    (hz : ∀ x ∈ constRegs, st.ireg x = 0) (hT : TZ 100 150 st.toAS) :
    ∃ k : ℕ, (k : ℝ) ≤ 100000 * ((n : ℝ) + aOf K + 1) ∧
      eval I prol21 st = PMF.pure (setC (lay21 n K) st k) := by
  have hc : ∀ x ∈ constRegs, st.ireg x = 0 := hz
  have ht : ∀ x, 100 ≤ x → x < 150 → st.ireg x = 0 := fun x h1 h2 => (hT x h1 h2).1
  have H := Rn_seq (Rn_copy_ovr (F := F) (lay21 n K) 11 0 st.ireg (by simp [lay21, h0])) <|
    Rn_seq ((Rn_phLD _ (by simp [ovr_apply, hc 16 (by simp [constRegs])])
      (by simp [ovr_apply, hc 17 (by simp [constRegs])])).congr
      (by rw [update_ovr (lay21 n K) 16 _ _ (by simp [lay21]),
        update_ovr (lay21 n K) 17 _ _ (by simp [lay21])])) <|
    Rn_seq (Rn.weak _ ((Rn_phLog 2 1 1 18 (by norm_num) (by norm_num) _ K (by simp [ovr_apply, h1])
      (by simp [ovr_apply, ht]) (by simp [ovr_apply, ht]) (by simp [ovr_apply, ht])
      (by simp [ovr_apply, hc 18 (by simp [constRegs])])).congr
      (update_ovr (lay21 n K) 18 _ _ (by simp only [env_rA]; rfl)))
      (by rw [show (2:ℕ) ^ 2 = 4 from rfl, show (2:ℕ) ^ 1 = 2 from rfl]; omega :
        _ ≤ 20 + Nat.log 4 (2 * K) * 7)) <|
    Rn_seq ((Rn_phDF _ (aOf K) (by simp [ovr_apply, lay21])).congr
      (update_ovr (lay21 n K) 19 _ _ (by simp [lay21]))) <|
    Rn_phTail (lay21 n K) _ (by simp [ovr_apply])
      (by simp [ovr_apply, lay21, hc 14 (by simp [constRegs])])
      (by simp [ovr_apply, hc 20 (by simp [constRegs])]) (by simp [ovr_apply, hc 21 (by simp [constRegs])])
      (by simp [ovr_apply, hc 22 (by simp [constRegs])]) (by simp [ovr_apply, hc 30 (by simp [constRegs])])
      (by simp [ovr_apply, ht]) (by simp [ovr_apply, ht])
  obtain ⟨k, hk, hrun⟩ := H
  refine ⟨k, ?_, ?_⟩
  · have : k ≤ 100000 * (n + aOf K + 1) := by
      simp only [lay21, aOf] at hk ⊢; omega
    exact_mod_cast this
  · rw [prol21, hrun I st rfl, setC]
    congr 2
    simp only [ovr_ovr]
    refine ovr_full _ _ _ _ ?_ ?_
    · intro x hx; simp [tailS, constRegs] at hx ⊢; omega
    · intro x hx hS
      have hx' := hx
      simp [tailS, constRegs] at hx hS
      rcases (show x = 10 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 30 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> simp [hc _ hx', Lay.env, lay21]
theorem prol25_spec (I : InversionOracle F) (st : St F) (n s r d : ℕ)
    (h0 : st.ireg 0 = n) (h1 : st.ireg 1 = s) (h2 : st.ireg 2 = r) (h3 : st.ireg 3 = d)
    (hz : ∀ x ∈ constRegs, st.ireg x = 0) (hT : TZ 100 150 st.toAS) :
    ∃ k : ℕ, (k : ℝ) ≤ 100000 * ((n : ℝ) + r + 1) ∧
      eval I prol25 st = PMF.pure (setC (lay25 n s r d) st k) := by
  have hc : ∀ x ∈ constRegs, st.ireg x = 0 := hz
  have ht : ∀ x, 100 ≤ x → x < 150 → st.ireg x = 0 := fun x h1 h2 => (hT x h1 h2).1
  have H := Rn_seq (Rn_copy_ovr (F := F) (lay25 n s r d) 11 0 st.ireg (by simp [lay25, h0])) <|
    Rn_seq (Rn_copy_ovr (F := F) (lay25 n s r d) 13 1 _ (by simp [ovr_apply, lay25, h1])) <|
    Rn_seq (Rn_copy_ovr (F := F) (lay25 n s r d) 14 2 _ (by simp [ovr_apply, lay25, h2])) <|
    Rn_seq (Rn_copy_ovr (F := F) (lay25 n s r d) 15 3 _ (by simp [ovr_apply, lay25, h3])) <|
    Rn_phTail (lay25 n s r d) _ (by simp [ovr_apply]) (by simp [ovr_apply])
      (by simp [ovr_apply, hc 20 (by simp [constRegs])]) (by simp [ovr_apply, hc 21 (by simp [constRegs])])
      (by simp [ovr_apply, hc 22 (by simp [constRegs])]) (by simp [ovr_apply, hc 30 (by simp [constRegs])])
      (by simp [ovr_apply, ht]) (by simp [ovr_apply, ht])
  obtain ⟨k, hk, hrun⟩ := H
  refine ⟨k, ?_, ?_⟩
  · have : k ≤ 100000 * (n + r + 1) := by
      simp only [lay25] at hk ⊢; omega
    exact_mod_cast this
  · rw [prol25, hrun I st rfl, setC]
    congr 2
    simp only [ovr_ovr]
    refine ovr_full _ _ _ _ ?_ ?_
    · intro x hx; simp [tailS, constRegs] at hx ⊢; omega
    · intro x hx hS
      have hx' := hx
      simp [tailS, constRegs] at hx hS
      rcases (show x = 10 ∨ x = 16 ∨ x = 17 ∨ x = 18 ∨ x = 19 ∨ x = 30 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hc _ hx', Lay.env, lay25]
theorem prolMain_wf : (prolMain (F := F)).WF :=
  ⟨rfl, phS_wf, phLog_wf _ _ _ _ (by norm_num), phLog_wf _ _ _ _ (by norm_num), phLD_wf,
    phLog_wf _ _ _ _ (by norm_num), phDF_wf, phTail_wf⟩
theorem prol21_wf : (prol21 (F := F)).WF :=
  ⟨rfl, phLD_wf, phLog_wf _ _ _ _ (by norm_num), phDF_wf, phTail_wf⟩
theorem prol25_wf : (prol25 (F := F)).WF :=
  ⟨rfl, rfl, rfl, rfl, phTail_wf⟩
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem tt_setC (T : ℕ → ℝ) (ly : Lay) (st : St F) (k : ℕ) :
    tt T (setC ly st k) = tt T st + k := by
  simp [tt, setC]; ring
theorem setC_const (ly : Lay) (st : St F) (k : ℕ) :
    ∀ r ∈ constRegs, (setC ly st k).ireg r = (ly.env r : ℤ) := by
  intro r hr; simp [setC, hr]
theorem assemble (n : ℕ) (I : InversionOracle F) (prol body : Stmt F) (out : ℕ) (σ0 : Config n F)
    (hpc : σ0.pc = 0) (hst : σ0.status = .running) (ly : Lay) (k : ℕ)
    (hwp : prol.WF) (hwb : body.WF)
    (hprol : eval I prol (cfgSt σ0) = PMF.pure (setC ly (cfgSt σ0) k))
    (hok : body.OkC constRegs) (bt : (ℕ → ℝ) → ℝ) (hbt : ∀ T : ℕ → ℝ, (∀ x, 0 ≤ T x) → body.tub T ly.env ≤ bt T) :
    ∃ N : ℕ, (∀ T : ℕ → NNReal, AllRunsHaltWithin n I (mkProg (Stmt.seq prol body) out) σ0 N T
        (totalTime T σ0 + k + bt (fun m => (T m : ℝ)) + 1)) ∧
      ∀ x, outputProb n I (mkProg (Stmt.seq prol body) out) σ0 N x =
        ((evalA I body (setC ly (cfgSt σ0) k).toAS).map
          (fun a => readMat n a.mem (a.ireg out)) x).toReal := by
  have hsupp : ∀ τ ∈ (eval I (Stmt.seq prol body) (cfgSt σ0)).support,
      τ ∈ (eval I body (setC ly (cfgSt σ0) k)).support := by
    intro τ hτ
    simp only [eval, hprol, PMF.pure_bind] at hτ
    exact hτ
  have hcost : ∀ (T : ℕ → ℝ), (∀ x, 0 ≤ T x) → ∀ τ ∈ (eval I (Stmt.seq prol body) (cfgSt σ0)).support,
      tt T τ ≤ tt T (cfgSt σ0) + k + bt T := by
    intro T hT0 τ hτ
    have h := cost_le I T ly.env constRegs body hwb hok (setC ly (cfgSt σ0) k)
      (setC_const ly _ k) τ (hsupp τ hτ)
    rw [tt_setC] at h
    linarith [hbt T hT0]
  obtain ⟨h1, h2⟩ := top' n I (Stmt.seq prol body) out ⟨hwp, hwb⟩ σ0 hpc hst
    (k + ⌈bt (fun _ => (1 : ℝ))⌉₊)
    (by
      intro τ hτ
      have h := hcost (fun _ => 1) (fun _ => zero_le_one) τ hτ
      rw [tt_one, tt_one] at h
      have hc := Nat.le_ceil (bt (fun _ => (1 : ℝ)))
      have : (cnt τ : ℝ) ≤ (cnt (cfgSt σ0) + (k + ⌈bt (fun _ => (1 : ℝ))⌉₊) : ℕ) := by
        push_cast; linarith
      exact_mod_cast this)
    (fun T => (k : ℝ) + bt (fun m => (T m : ℝ)))
    (by
      intro T τ hτ
      have h := hcost (fun m => (T m : ℝ)) (fun m => (T m).2) τ hτ
      linarith)
  refine ⟨(Stmt.seq prol body).nb (k + ⌈bt (fun _ => (1 : ℝ))⌉₊) + 1, fun T => ?_, fun x => ?_⟩
  · have := h1 T
    intro σ hσ
    obtain ⟨a, b⟩ := this σ hσ
    exact ⟨a, by linarith⟩
  · rw [h2 x]
    congr 2
    have he : evalA I prol (cfgSt σ0).toAS = PMF.pure (setC ly (cfgSt σ0) k).toAS := by
      rw [← eval_erase, hprol, PMF.pure_map]
    simp only [evalA, he, PMF.pure_bind]
noncomputable def asmN (prol body : Stmt F) (kb : ℕ) (b : ℝ) : ℕ := (Stmt.seq prol body).nb (kb + ⌈b⌉₊) + 1
theorem assemble2 (n : ℕ) (I : InversionOracle F) (prol body : Stmt F) (out : ℕ) (σ0 : Config n F)
    (hpc : σ0.pc = 0) (hst : σ0.status = .running) (ly : Lay) (k kb : ℕ) (hkb : k ≤ kb)
    (hwp : prol.WF) (hwb : body.WF)
    (hprol : eval I prol (cfgSt σ0) = PMF.pure (setC ly (cfgSt σ0) k))
    (bt : (ℕ → ℝ) → ℝ)
    (hcost : ∀ T : ℕ → ℝ, (∀ x, 0 ≤ T x) → ∀ τ ∈ (eval I body (setC ly (cfgSt σ0) k)).support,
      tt T τ ≤ tt T (setC ly (cfgSt σ0) k) + bt T) :
    (∀ T : ℕ → NNReal, AllRunsHaltWithin n I (mkProg (Stmt.seq prol body) out) σ0
        (asmN prol body kb (bt (fun _ => 1))) T (totalTime T σ0 + k + bt (fun m => (T m : ℝ)) + 1)) ∧
      ∀ x, outputProb n I (mkProg (Stmt.seq prol body) out) σ0 (asmN prol body kb (bt (fun _ => 1))) x =
        ((evalA I body (setC ly (cfgSt σ0) k).toAS).map
          (fun a => readMat n a.mem (a.ireg out)) x).toReal := by
  have hsupp : ∀ τ ∈ (eval I (Stmt.seq prol body) (cfgSt σ0)).support,
      τ ∈ (eval I body (setC ly (cfgSt σ0) k)).support := by
    intro τ hτ
    simp only [eval, hprol, PMF.pure_bind] at hτ
    exact hτ
  have hcost' : ∀ (T : ℕ → ℝ), (∀ x, 0 ≤ T x) → ∀ τ ∈ (eval I (Stmt.seq prol body) (cfgSt σ0)).support,
      tt T τ ≤ tt T (cfgSt σ0) + k + bt T := by
    intro T hT0 τ hτ
    have h := hcost T hT0 τ (hsupp τ hτ)
    rw [tt_setC] at h
    linarith
  obtain ⟨h1, h2⟩ := top' n I (Stmt.seq prol body) out ⟨hwp, hwb⟩ σ0 hpc hst
    (kb + ⌈bt (fun _ => (1 : ℝ))⌉₊)
    (by
      intro τ hτ
      have h := hcost' (fun _ => 1) (fun _ => zero_le_one) τ hτ
      rw [tt_one, tt_one] at h
      have hc := Nat.le_ceil (bt (fun _ => (1 : ℝ)))
      have hk : (k : ℝ) ≤ kb := by exact_mod_cast hkb
      have : (cnt τ : ℝ) ≤ (cnt (cfgSt σ0) + (kb + ⌈bt (fun _ => (1 : ℝ))⌉₊) : ℕ) := by
        push_cast; linarith
      exact_mod_cast this)
    (fun T => (k : ℝ) + bt (fun m => (T m : ℝ)))
    (by
      intro T τ hτ
      have h := hcost' (fun m => (T m : ℝ)) (fun m => (T m).2) τ hτ
      linarith)
  refine ⟨fun T => ?_, fun x => ?_⟩
  · intro σ hσ
    obtain ⟨a, b⟩ := h1 T σ hσ
    exact ⟨a, by linarith⟩
  · rw [asmN, h2 x]
    congr 2
    have he : evalA I prol (cfgSt σ0).toAS = PMF.pure (setC ly (cfgSt σ0) k).toAS := by
      rw [← eval_erase, hprol, PMF.pure_map]
    simp only [evalA, he, PMF.pure_bind]
theorem struct_cost (I : InversionOracle F) (body : Stmt F) (ly : Lay) (st : St F)
    (hC : ∀ r ∈ constRegs, st.ireg r = (ly.env r : ℤ)) (hwb : body.WF) (hok : body.OkC constRegs)
    (bt : (ℕ → ℝ) → ℝ) (hbt : ∀ T : ℕ → ℝ, (∀ x, 0 ≤ T x) → body.tub T ly.env ≤ bt T) :
    ∀ T : ℕ → ℝ, (∀ x, 0 ≤ T x) → ∀ τ ∈ (eval I body st).support, tt T τ ≤ tt T st + bt T := by
  intro T hT τ hτ
  have h := cost_le I T ly.env constRegs body hwb hok st hC τ hτ
  linarith [hbt T hT]
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem multInput_mem (n : ℕ) (args : List ℕ) (B C : Matrix (Fin n) (Fin n) F) :
    (multInput n args B C).mem = wr n n (wr n n (fun _ => 0) ((n : ℤ) * n) C) 0 B := by
  simp [multInput, initConfig, writeMat_eq]
theorem multInput_rdB (n : ℕ) (args : List ℕ) (B C : Matrix (Fin n) (Fin n) F) :
    rd n n (multInput n args B C).mem 0 = B := by
  rw [multInput_mem, rd_wr_same]
theorem multInput_rdC (n : ℕ) (args : List ℕ) (B C : Matrix (Fin n) (Fin n) F) :
    rd n n (multInput n args B C).mem ((n : ℤ) * n) = C := by
  rw [multInput_mem, rd_wr_disj, rd_wr_same]
  right; simp
theorem multInput_zero (n : ℕ) (args : List ℕ) (B C : Matrix (Fin n) (Fin n) F) (x : ℤ)
    (hx : x < 0 ∨ 2 * ((n : ℤ) * n) ≤ x) : (multInput n args B C).mem x = 0 := by
  rw [multInput_mem]
  rcases hx with hx | hx
  · rw [wr_out _ _ _ _ _ _ (Or.inl hx), wr_out _ _ _ _ _ _ (Or.inl (by nlinarith))]
  · rw [wr_out _ _ _ _ _ _ (Or.inr (by push_cast; nlinarith)), wr_out _ _ _ _ _ _ (Or.inr (by nlinarith))]
theorem invInput_mem (n : ℕ) (args : List ℕ) (X : Matrix (Fin n) (Fin n) F) :
    (invInput n args X).mem = wr n n (fun _ => 0) 0 X := by
  simp [invInput, initConfig, writeMat_eq]
theorem invInput_rd (n : ℕ) (args : List ℕ) (X : Matrix (Fin n) (Fin n) F) :
    rd n n (invInput n args X).mem 0 = X := by
  rw [invInput_mem, rd_wr_same]
theorem invInput_zero (n : ℕ) (args : List ℕ) (X : Matrix (Fin n) (Fin n) F) (x : ℤ)
    (hx : x < 0 ∨ (n : ℤ) * n ≤ x) : (invInput n args X).mem x = 0 := by
  rw [invInput_mem, wr_out _ _ _ _ _ _ (by rcases hx with h | h; exact Or.inl h; right; simpa using h)]
theorem Z_ge (ly : Lay) : 4 * ((ly.n : ℤ) * ly.n) ≤ ly.Z := by
  unfold Lay.Z; push_cast; nlinarith [Int.natCast_nonneg ly.r, Int.natCast_nonneg ly.n]
theorem RZ_of (ly : Lay) (st : AS F) (h : ∀ x : ℤ, 2 * ((ly.n : ℤ) * ly.n) ≤ x → st.mem x = 0)
    (k : ℕ) (hk : 1 ≤ k) : RZ ly k st := by
  intro x hx _
  apply h
  have h1 := Z_ge ly
  have h2 : (ly.Z : ℤ) ≤ (k : ℤ) * ly.Z := by
    have : (1 : ℤ) ≤ k := by exact_mod_cast hk
    nlinarith [Int.natCast_nonneg ly.Z]
  nlinarith [Int.natCast_nonneg ly.n]
theorem initConfig_ireg_zero (n : ℕ) (args : List ℕ) (mem : ℤ → F) (x : ℕ) (hx : args.length ≤ x) :
    (initConfig n args mem).ireg x = 0 := by
  simp [initConfig, List.getD_eq_getElem?_getD, List.getElem?_eq_none hx]
theorem setC_LayOK (ly : Lay) (st : St F) (k : ℕ) : LayOK ly (setC ly st k).toAS := by
  intro x hx; simp [setC, St.toAS, hx]
theorem setC_TZ (ly : Lay) (st : St F) (k : ℕ) (h : TZ 100 150 st.toAS) :
    TZ 100 150 (setC ly st k).toAS := by
  intro x h1 h2
  have hx : x ∉ constRegs := by simp [constRegs]; omega
  have := h x h1 h2
  simpa [setC, St.toAS, hx] using this
theorem cfgSt_TZ {n : ℕ} (args : List ℕ) (mem : ℤ → F) (hl : args.length ≤ 100) :
    TZ 100 150 (cfgSt (initConfig n args mem)).toAS := by
  intro x h1 _
  refine ⟨initConfig_ireg_zero n args mem x (by omega), ?_⟩
  simp [cfgSt, St.toAS, initConfig]
theorem cfgSt_constZero {n : ℕ} (args : List ℕ) (mem : ℤ → F) (hl : args.length ≤ 10) :
    ∀ x ∈ constRegs, (cfgSt (initConfig n args mem)).ireg x = 0 := by
  intro x hx
  have : 10 ≤ x := by simp [constRegs] at hx; omega
  exact initConfig_ireg_zero n args mem x (by omega)
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
namespace ZamirInversion581.Mult.ZI
theorem natlog2_le (x : ℕ) (hx : 1 ≤ x) : (Nat.log 2 x : ℝ) ≤ 2 * Real.log x := by
  have h1 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ Nat.log 2 x) ≤ (x : ℝ) := by exact_mod_cast h1
  have h3 : Real.log ((2 : ℝ) ^ Nat.log 2 x) ≤ Real.log x :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have := Real.log_two_gt_d9
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 x)]
theorem natlog_le_log2 (b x : ℕ) (hb : 2 ≤ b) : Nat.log b x ≤ Nat.log 2 x :=
  Nat.log_anti_left (by norm_num) hb
theorem natlog_le (b x : ℕ) (hb : 2 ≤ b) (hx : 1 ≤ x) : (Nat.log b x : ℝ) ≤ 2 * Real.log x :=
  le_trans (by exact_mod_cast natlog_le_log2 b x hb) (natlog2_le x hx)
theorem kappa_bound (κ : ℝ) (hκ : 0 < κ) (hκ2 : κ ≤ 1 / 2) :
    (1 / 4 : ℝ) ^ aOf ⌈1 / κ⌉₊ + (aOf ⌈1 / κ⌉₊ : ℝ) * (1 / 2 : ℝ) ^ (3 * aOf ⌈1 / κ⌉₊ + 3) ≤ κ := by
  set K := ⌈1 / κ⌉₊ with hK
  set A := aOf K with hA
  have hKge : 1 / κ ≤ (K : ℝ) := Nat.le_ceil _
  have h4 : 2 * K < 4 ^ A := by
    have := Nat.lt_pow_succ_log_self (b := 4) (by norm_num) (2 * K)
    simpa [hA, aOf] using this
  have h4r : (2 : ℝ) * K < (4 : ℝ) ^ A := by exact_mod_cast h4
  have hA2 : A < 2 ^ A := Nat.lt_two_pow_self
  have hA2r : (A : ℝ) ≤ (2 : ℝ) ^ A := by exact_mod_cast hA2.le
  have hpos4 : (0 : ℝ) < 4 ^ A := by positivity
  have e1 : (1 / 4 : ℝ) ^ A = 1 / 4 ^ A := by rw [div_pow, one_pow]
  have e2 : (1 / 2 : ℝ) ^ (3 * A + 3) = 1 / (8 * (4 ^ A * 2 ^ A)) := by
    rw [div_pow, one_pow]; congr 1
    rw [pow_add, pow_mul, mul_comm]; norm_num
    rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
  rw [e1, e2]
  have hk1 : 2 / κ < 4 ^ A := by
    calc 2 / κ = 2 * (1 / κ) := by ring
      _ ≤ 2 * K := by linarith
      _ < 4 ^ A := h4r
  have hq : 1 / (4 : ℝ) ^ A < κ / 2 := by
    rw [div_lt_iff₀ hpos4]
    have : 2 < κ * 4 ^ A := by
      have := (div_lt_iff₀ hκ).mp hk1
      linarith
    linarith
  have hpos2 : (0 : ℝ) < 2 ^ A := by positivity
  have h3 : (A : ℝ) * (1 / (8 * (4 ^ A * 2 ^ A))) ≤ 1 / 8 * (1 / 4 ^ A) := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have : (1 / 8 * (1 / (4 : ℝ) ^ A)) * (8 * (4 ^ A * 2 ^ A)) = 2 ^ A := by
      field_simp
    rw [this]; exact hA2r
  nlinarith
theorem log_3e6 : Real.log (3 / (1 / 10 ^ 6)) ≤ 15 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 15 = Real.exp 1 ^ 15 := by rw [Real.exp_one_pow]; norm_num
  rw [this]
  calc (3 : ℝ) / (1 / 10 ^ 6) ≤ 2.7182818283 ^ 15 := by norm_num
    _ ≤ Real.exp 1 ^ 15 := by gcongr
end ZamirInversion581.Mult.ZI
end


