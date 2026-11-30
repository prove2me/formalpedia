-- Prove2me | Definitions.hex_c4.hex_e5.Def_ZI581_PT
-- name    : ZI581_PT
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:25:30.79612+00:00
-- url     : https://prove2.me/theorems/c4e52dd8-9994-46fb-ae96-70a56e9a958a
-- title:
--   Zamir reduction library: PT
-- statement:
--   Library chunk: verified machine implementation of the complementary Schur complement procedure of Section 2.1, of the average-case multiplication procedure (repeated verified Schur complement trials) and of the worst-case multiplication algorithm (self-correction with four average-case products and a final Freivalds check, repeated $A$ times).
-- source:
--   Or Zamir, Worst-Case to Average-Case Reductions for Basic Linear Algebra (STOC 2027 submission #581), Section 2 (Proposition 2.1, Lemmas 2.2-2.5, Theorem 1.1)

import Definitions.hex_5d.hex_bf.Def_ZI581_BLK34

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI.FOP
open ZamirInversion581.Mult ZamirInversion581.Mult.HL ZamirInversion581.Mult.ZI Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def bs (ly : Lay) (g : ℕ) : ℤ := (g : ℤ) * ly.Z
theorem evalA_seq (I : InversionOracle F) (s t : Stmt F) (a : AS F) :
    evalA I (Stmt.seq s t) a = (evalA I s a).bind (evalA I t) := rfl
theorem step_rand {α : Type*} (I : InversionOracle F) (b rest : Stmt F) (S : AS F) (d : PMF α)
    (f : α → AS F) {β : Type*} (g : α → PMF β) (X : AS F → PMF β)
    (hb : evalA I b S = d.map f) (hr : ∀ v, (evalA I rest (f v)).bind X = g v) :
    (evalA I (Stmt.seq b rest) S).bind X = d.bind g := by
  rw [evalA_seq, PMF.bind_bind, hb, PMF.bind_map]
  congr 1; funext v; exact hr v
theorem step_rand0 {α : Type*} (I : InversionOracle F) (b rest : Stmt F) (S : AS F) (d : PMF α)
    (f : α → AS F) (g : α → PMF (AS F))
    (hb : evalA I b S = d.map f) (hr : ∀ v, evalA I rest (f v) = g v) :
    evalA I (Stmt.seq b rest) S = d.bind g := by
  rw [evalA_seq, hb, PMF.bind_map]
  congr 1; funext v; exact hr v
theorem step_pure (I : InversionOracle F) (b rest : Stmt F) (S S' : AS F) (X : PMF (AS F))
    (hb : evalA I b S = PMF.pure S') (hr : evalA I rest S' = X) :
    evalA I (Stmt.seq b rest) S = X := by
  rw [evalA_seq, hb, PMF.pure_bind, hr]
theorem fop_cr_lt {x : ℕ} (h : x ∈ constRegs) : x < 100 := by
  simp [constRegs] at h; omega
theorem ireg_rB {ly : Lay} {s : AS F} (hL : LayOK ly s) (g : ℕ) (hg : g < 40) :
    s.ireg (rB g) = bs ly g := by
  rw [hL.get _ (mem_constRegs_rB g hg), env_rB ly g hg, bs]; push_cast; ring
theorem ireg_rN {ly : Lay} {s : AS F} (hL : LayOK ly s) : s.ireg rN = (ly.n : ℤ) := by
  rw [hL.get _ (by simp [constRegs, rN]), env_rN]
theorem ireg_rN2 {ly : Lay} {s : AS F} (hL : LayOK ly s) : s.ireg rN2 = ((2 * ly.n : ℕ) : ℤ) := by
  rw [hL.get _ (by simp [constRegs, rN2]), env_rN2]
theorem ireg_rDO {ly : Lay} {s : AS F} (hL : LayOK ly s) : s.ireg rDO = (ly.dO : ℤ) := by
  rw [hL.get _ (by simp [constRegs, rDO]), env_rDO]
theorem ireg_rL {ly : Lay} {s : AS F} (hL : LayOK ly s) : s.ireg rL = (ly.L : ℤ) := by
  rw [hL.get _ (by simp [constRegs, rL]), env_rL]
theorem ireg_rOne {ly : Lay} {s : AS F} (hL : LayOK ly s) : s.ireg rOne = 1 := by
  rw [hL.get _ (by simp [constRegs, rOne]), env_rOne]; simp
theorem ireg_rZero {ly : Lay} {s : AS F} (hL : LayOK ly s) : s.ireg rZero = 0 := by
  rw [hL.get _ (by simp [constRegs, rZero]), env_rZero]; simp
theorem nn_le_Z (ly : Lay) : ly.n * ly.n ≤ ly.Z := by
  unfold Lay.Z
  have h := Nat.mul_le_mul (Nat.le_add_right (2 * ly.n) ly.r) (Nat.le_add_right (2 * ly.n) ly.r)
  rw [sq]; nlinarith
theorem nn2_le_Z (ly : Lay) : 2 * ly.n * (2 * ly.n) ≤ ly.Z := by
  unfold Lay.Z
  have h := Nat.mul_le_mul (Nat.le_add_right (2 * ly.n) ly.r) (Nat.le_add_right (2 * ly.n) ly.r)
  rw [sq]; exact h
theorem disj_bs (ly : Lay) {g g' : ℕ} {s1 s2 : ℕ} (h : g ≠ g') (h1 : s1 ≤ ly.Z) (h2 : s2 ≤ ly.Z) :
    Disj (bs ly g) s1 (bs ly g') s2 := by
  unfold Disj bs
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left
    have : (g + 1) * ly.Z ≤ g' * ly.Z := Nat.mul_le_mul_right _ h
    have : ((g + 1 : ℕ) : ℤ) * ly.Z ≤ (g' : ℤ) * ly.Z := by exact_mod_cast this
    push_cast at this; nlinarith
  · right
    have : (g' + 1) * ly.Z ≤ g * ly.Z := Nat.mul_le_mul_right _ h
    have : ((g' + 1 : ℕ) : ℤ) * ly.Z ≤ (g : ℤ) * ly.Z := by exact_mod_cast this
    push_cast at this; nlinarith
theorem disj_mono {x y : ℤ} {lx ly' lx' ly'' : ℕ} (h : Disj x lx y ly') (h1 : lx' ≤ lx) (h2 : ly'' ≤ ly') :
    Disj x lx' y ly'' := by
  unfold Disj at *; omega
theorem disj_symm {x y : ℤ} {lx ly' : ℕ} (h : Disj x lx y ly') : Disj y ly' x lx := by
  unfold Disj at *; omega
theorem rd_wr_bs (ly : Lay) {g g' : ℕ} {a b a' b' : ℕ} (mem : ℤ → F) (M : Matrix (Fin a) (Fin b) F)
    (h : g ≠ g') (h1 : a * b ≤ ly.Z) (h2 : a' * b' ≤ ly.Z) :
    rd a' b' (wr a b mem (bs ly g) M) (bs ly g') = rd a' b' mem (bs ly g') :=
  rd_wr_disj _ _ _ _ _ _ _ _ (disj_bs ly (Ne.symm h) h2 h1)
theorem rd_wr_inp (ly : Lay) {g : ℕ} {a b n : ℕ} (mem : ℤ → F) (M : Matrix (Fin a) (Fin b) F)
    {x : ℤ} (ho : ∀ k : ℕ, 1 ≤ k → k < 28 → Disj x (n * n) ((k : ℤ) * ly.Z) ly.Z)
    (hg : 1 ≤ g ∧ g < 28) (h1 : a * b ≤ ly.Z) :
    rd n n (wr a b mem (bs ly g) M) x = rd n n mem x :=
  rd_wr_disj _ _ _ _ _ _ _ _ (disj_mono (ho g hg.1 hg.2) le_rfl h1)
theorem wr_zero_in (a b : ℕ) (mem : ℤ → F) (base x : ℤ) (h : base ≤ x ∧ x < base + (a : ℤ) * b) :
    wr a b mem base 0 x = 0 := by
  classical
  have hex : ∃ p : Fin a × Fin b, base + (b : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = x := by
    have hb : (0 : ℤ) < b := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb; simp at h; omega
      · exact_mod_cast hb
    set y := x - base with hy
    have hy0 : 0 ≤ y := by omega
    have hya : y < (a : ℤ) * b := by omega
    refine ⟨(⟨(y / b).toNat, ?_⟩, ⟨(y % b).toNat, ?_⟩), ?_⟩
    · have : y / b < a := by
        rw [Int.ediv_lt_iff_lt_mul hb]; linarith
      have : 0 ≤ y / b := Int.ediv_nonneg hy0 hb.le
      omega
    · have := Int.emod_lt_of_pos y hb
      have := Int.emod_nonneg y hb.ne'
      omega
    · simp only
      have h1 : 0 ≤ y / b := Int.ediv_nonneg hy0 hb.le
      have h2 := Int.emod_nonneg y hb.ne'
      rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
      have := Int.mul_ediv_add_emod y b
      linarith
  simp only [wr, dif_pos hex, Matrix.zero_apply]
theorem wr_congr_apply (a b : ℕ) (mem mem' : ℤ → F) (base x : ℤ) (M : Matrix (Fin a) (Fin b) F)
    (h : mem x = mem' x) : wr a b mem base M x = wr a b mem' base M x := by
  classical
  simp only [wr]; split_ifs <;> simp [h]
theorem wr_wr_same (a b : ℕ) (mem : ℤ → F) (base : ℤ) (M M' : Matrix (Fin a) (Fin b) F) :
    wr a b (wr a b mem base M') base M = wr a b mem base M := by
  classical
  funext x; simp only [wr]; split_ifs <;> rfl
theorem wr_comm (a b a' b' : ℕ) (mem : ℤ → F) (base base' : ℤ) (M : Matrix (Fin a) (Fin b) F)
    (M' : Matrix (Fin a') (Fin b') F) (h : Disj base (a * b) base' (a' * b')) :
    wr a b (wr a' b' mem base' M') base M = wr a' b' (wr a b mem base M) base' M' := by
  funext x
  by_cases hx : x < base ∨ base + (a : ℤ) * b ≤ x
  · rw [wr_out _ _ _ _ _ _ hx]
    by_cases hx' : x < base' ∨ base' + (a' : ℤ) * b' ≤ x
    · rw [wr_out _ _ _ _ _ _ hx', wr_out _ _ _ _ _ _ hx', wr_out _ _ _ _ _ _ hx]
    · exact wr_congr_apply _ _ _ _ _ _ _ (wr_out _ _ _ _ _ _ hx).symm
  · have hx' : x < base' ∨ base' + (a' : ℤ) * b' ≤ x := by
      unfold Disj at h; push_cast at h; omega
    rw [wr_out _ _ _ _ _ _ hx']
    exact wr_congr_apply _ _ _ _ _ _ _ (wr_out _ _ _ _ _ _ hx')
theorem wr_zero_self (a b : ℕ) (mem : ℤ → F) (base : ℤ)
    (h : ∀ x, base ≤ x → x < base + (a : ℤ) * b → mem x = 0) : wr a b mem base 0 = mem := by
  funext x
  by_cases hx : x < base ∨ base + (a : ℤ) * b ≤ x
  · exact wr_out _ _ _ _ _ _ hx
  · push Not at hx
    rw [wr_zero_in _ _ _ _ _ ⟨hx.1, hx.2⟩, h x hx.1 hx.2]
theorem wr_out_frame (ly : Lay) {g a b : ℕ} (mem : ℤ → F) (M : Matrix (Fin a) (Fin b) F) {x : ℤ}
    (hx : x < bs ly 16 ∨ bs ly 28 ≤ x) (hg : 16 ≤ g ∧ g < 28) (hs : a * b ≤ ly.Z) :
    wr a b mem (bs ly g) M x = mem x := by
  apply wr_out
  unfold bs at *
  have h1 : (16 : ℤ) * ly.Z ≤ (g : ℤ) * ly.Z := by
    apply mul_le_mul_of_nonneg_right _ (by positivity); exact_mod_cast hg.1
  have h2 : ((g : ℤ) + 1) * ly.Z ≤ (28 : ℤ) * ly.Z := by
    apply mul_le_mul_of_nonneg_right _ (by positivity); exact_mod_cast hg.2
  have h3 : ((a : ℤ) * b) ≤ ly.Z := by exact_mod_cast hs
  push_cast at hx
  rcases hx with hx | hx
  · left; linarith
  · right; nlinarith
theorem RZ_frame (ly : Lay) (s : AS F) (m : ℤ → F) (k : ℕ) (hk : k < 16 ∨ 28 ≤ k)
    (hR : RZ ly k s) (hfr : ∀ x : ℤ, x < bs ly 16 ∨ bs ly 28 ≤ x → m x = s.mem x) :
    RZ ly k { s with mem := m } := by
  intro x h1 h2
  show m x = 0
  rw [hfr x]
  · exact hR x h1 h2
  · unfold bs
    rcases hk with hk | hk
    · left
      have : ((k : ℤ) + 1) * ly.Z ≤ (16 : ℤ) * ly.Z := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); exact_mod_cast hk
      push_cast; linarith
    · right
      have : (28 : ℤ) * ly.Z ≤ (k : ℤ) * ly.Z := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); exact_mod_cast hk
      push_cast; linarith
theorem amp_of_frame (ly : Lay) (s : AS F) (m : ℤ → F)
    (hR : ∀ k ∈ ampRegions, RZ ly k s) (hfr : ∀ x : ℤ, x < bs ly 16 ∨ bs ly 28 ≤ x → m x = s.mem x) :
    ∀ k ∈ ampRegions, RZ ly k { s with mem := m } := by
  intro k hk
  refine RZ_frame ly s m k ?_ (hR k hk) hfr
  simp [ampRegions] at hk; omega
theorem outside_bs (ly : Lay) (g m : ℕ) (hm : m * m ≤ ly.Z)
    (ks : List ℕ) (hks : g ∉ ks) : Outside ly (bs ly g) (m * m) ks := by
  intro k hk
  have hne : g ≠ k := fun h => hks (h ▸ hk)
  exact disj_bs ly hne hm le_rfl
end ZamirInversion581.Mult.ZI.FOP
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI.FOP
open ZamirInversion581.Mult ZamirInversion581.Mult.HL ZamirInversion581.Mult.ZI Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem step_rand1 {α : Type*} (I : InversionOracle F) (b rest : Stmt F) (S : AS F) (d d' : PMF α)
    (f : α → AS F) (g : α → PMF (AS F))
    (hb : evalA I b S = d'.map f) (hd : d' = d) (hr : ∀ v, evalA I rest (f v) = g v) :
    evalA I (Stmt.seq b rest) S = d.bind g := by
  subst hd; exact step_rand0 I b rest S d' f g hb hr
theorem last_rand1 {α : Type*} (I : InversionOracle F) (b : Stmt F) (S : AS F) (d d' : PMF α)
    (f f' : α → AS F)
    (hb : evalA I b S = d'.map f) (hd : d' = d) (hr : ∀ v, f v = f' v) :
    evalA I b S = d.map f' := by
  subst hd; rw [hb]; congr 1; funext v; exact hr v
structure SCtx (ly : Lay) (s : AS F) (sB sC : ℕ) (bB bC : ℤ) : Prop where
  hL : LayOK ly s
  hT : TZ 100 130 s
  hR : ∀ k : ℕ, 1 ≤ k → k < 28 → RZ ly k s
  hA : RZ ly 38 s ∧ RZ ly 39 s
  hsB : sB ∈ constRegs
  hsC : sC ∈ constRegs
  hB : s.ireg sB = bB
  hC : s.ireg sC = bC
  oB : ∀ k : ℕ, 1 ≤ k → k < 28 → Disj bB (ly.n * ly.n) ((k : ℤ) * ly.Z) ly.Z
  oC : ∀ k : ℕ, 1 ≤ k → k < 28 → Disj bC (ly.n * ly.n) ((k : ℤ) * ly.Z) ly.Z
theorem SCtx.amp {ly : Lay} {s : AS F} {sB sC : ℕ} {bB bC : ℤ} (c : SCtx ly s sB sC bB bC) :
    ∀ k ∈ ampRegions, RZ ly k s := by
  intro k hk
  simp only [ampRegions, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    first | exact c.hA.1 | exact c.hA.2 | exact c.hR _ (by norm_num) (by norm_num)
noncomputable def schurP1 (inv : ℕ → ℕ → ℕ → Stmt F) (sB sC : ℕ) : Stmt F :=
  .seq (sampleB rN rN (rB 16)) <|
  .seq (inv rN (rB 16) (rB 17)) <|
  .seq (idSubB rN (rB 16) (rB 18)) <|
  .seq (inv rN (rB 18) (rB 19)) <|
  .seq (sampleB rN rN (rB 20)) <|
  .seq (sampleB rN rN (rB 21)) <|
  blockB rN (rB 20) sB sC (rB 17) (rB 22)
noncomputable def schurP2 (inv : ℕ → ℕ → ℕ → Stmt F) (sB sC : ℕ) : Stmt F :=
  .seq (inv rN2 (rB 22) (rB 23)) <|
  .seq (ulB rN (rB 23) (rB 24)) <|
  .seq (inv rN (rB 24) (rB 25)) <|
  .seq (blockB rN (rB 21) sB sC (rB 19) (rB 22)) <|
  .seq (inv rN2 (rB 22) (rB 23)) <|
  .seq (ulB rN (rB 23) (rB 24)) <|
  inv rN (rB 24) (rB 26)
noncomputable def schurZ : Stmt F :=
  .seq (zeroB rN rN (rB 16)) <|
  .seq (zeroB rN rN (rB 17)) <|
  .seq (zeroB rN rN (rB 18)) <|
  .seq (zeroB rN rN (rB 19)) <|
  .seq (zeroB rN rN (rB 20)) <|
  .seq (zeroB rN rN (rB 21)) <|
  .seq (zeroB rN2 rN2 (rB 22)) <|
  .seq (zeroB rN2 rN2 (rB 23)) <|
  .seq (zeroB rN rN (rB 24)) <|
  .seq (zeroB rN rN (rB 25)) <|
  zeroB rN rN (rB 26)
noncomputable def schurP3 : Stmt F :=
  .seq (addB rN rN (rB 20) (rB 21) (rB 18)) <|
  .seq (subB rN rN (rB 18) (rB 25) (rB 24)) <|
  .seq (subB rN rN (rB 24) (rB 26) (rB 27)) <|
  schurZ
noncomputable def schurB (inv : ℕ → ℕ → ℕ → Stmt F) (sB sC : ℕ) : Stmt F :=
  .seq (schurP1 inv sB sC) (.seq (schurP2 inv sB sC) schurP3)
noncomputable def mem7 (ly : Lay) (m0 : ℤ → F) (B C R D D' A A' : Matrix (Fin ly.n) (Fin ly.n) F) :
    ℤ → F :=
  wr (2 * ly.n) (2 * ly.n)
    (wr ly.n ly.n (wr ly.n ly.n (wr ly.n ly.n (wr ly.n ly.n (wr ly.n ly.n (wr ly.n ly.n m0
      (bs ly 16) R) (bs ly 17) D) (bs ly 18) (1 - R)) (bs ly 19) D') (bs ly 20) A) (bs ly 21) A')
    (bs ly 22) (blockMat A B C D)
noncomputable def mem14 (ly : Lay) (m0 : ℤ → F) (B C R D D' A A' : Matrix (Fin ly.n) (Fin ly.n) F)
    (G G' : Matrix (Fin (2 * ly.n)) (Fin (2 * ly.n)) F) (Hi Hi' : Matrix (Fin ly.n) (Fin ly.n) F) :
    ℤ → F :=
  wr ly.n ly.n (wr ly.n ly.n (wr (2 * ly.n) (2 * ly.n) (wr (2 * ly.n) (2 * ly.n)
    (wr ly.n ly.n (wr ly.n ly.n (wr (2 * ly.n) (2 * ly.n) (mem7 ly m0 B C R D D' A A')
      (bs ly 23) G) (bs ly 24) (upperLeft G)) (bs ly 25) Hi)
      (bs ly 22) (blockMat A' B C D')) (bs ly 23) G') (bs ly 24) (upperLeft G')) (bs ly 26) Hi'
end ZamirInversion581.Mult.ZI.FOP
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace ZamirInversion581.Mult.ZI.FOP
open ZamirInversion581.Mult ZamirInversion581.Mult.HL ZamirInversion581.Mult.ZI Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem schurP1_spec (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (s : AS F) (sB sC : ℕ) (bB bC : ℤ)
    (c : SCtx ly s sB sC bB bC) :
    evalA I (schurP1 inv sB sC) s =
      (unifM ly.n ly.n).bind fun R => (J ly.n R).bind fun D => (J ly.n (1 - R)).bind fun D' =>
      (unifM ly.n ly.n).bind fun A => (unifM ly.n ly.n).bind fun A' =>
        PMF.pure { s with mem := (mem7 ly s.mem (rd ly.n ly.n s.mem bB) (rd ly.n ly.n s.mem bC)
          R D D' A A') } := by
  have hN := nn_le_Z ly
  have h2N := nn2_le_Z ly
  have oB := c.oB
  have oC := c.oC
  have hL : ∀ w : ℤ → F, LayOK ly { s with mem := w } := fun _ => c.hL
  have hT : ∀ w : ℤ → F, TZ 100 130 { s with mem := w } := fun _ => c.hT
  have hTb : ∀ w : ℤ → F, TZ 100 120 { s with mem := w } := fun _ x h1 h2 => c.hT x h1 (by omega)
  have hn : ∀ w : ℤ → F, ({ s with mem := w } : AS F).ireg rN = (ly.n : ℤ) := fun _ => ireg_rN c.hL
  have hb : ∀ (w : ℤ → F) (g : ℕ), g < 40 → ({ s with mem := w } : AS F).ireg (rB g) = bs ly g :=
    fun _ g hg => ireg_rB c.hL g hg
  have hsB : ∀ w : ℤ → F, ({ s with mem := w } : AS F).ireg sB = bB := fun _ => c.hB
  have hsC : ∀ w : ℤ → F, ({ s with mem := w } : AS F).ireg sC = bC := fun _ => c.hC
  have hamp := c.amp
  have hpB := fop_cr_lt c.hsB
  have hpC := fop_cr_lt c.hsC
  have hrN : rN ∈ constRegs := by simp [constRegs, rN]
  unfold schurP1
  refine step_rand1 I _ _ _ _ _ _ _ (sampleB_spec I rN rN (rB 16) ⟨by decide, by decide, by decide⟩
    _ ly.n ly.n (bs ly 16) (hn _) (hn _) (hb _ 16 (by decide)) (hTb _)) rfl (fun R => ?_)
  try dsimp only
  refine step_rand1 I _ _ _ _ _ _ _ (hinv.spec rN (rB 16) (rB 17) hrN (mem_constRegs_rB 16 (by decide))
    (mem_constRegs_rB 17 (by decide)) _ ly.n (bs ly 16) (bs ly 17) (hL _) (hT _)
    (amp_of_frame ly s _ hamp (fun x hx => by
      simp (disch := first | decide | assumption) only [wr_out_frame]))
    (hn _) (by omega) (hb _ 16 (by decide)) (hb _ 17 (by decide))
    (outside_bs ly 16 _ hN _ (by decide)) (outside_bs ly 17 _ hN _ (by decide))
    (disj_bs ly (by decide) hN hN))
    (by simp (disch := first | decide | assumption) only [rd_wr_same, rd_wr_bs, rd_wr_inp])
    (fun D => ?_)
  try dsimp only
  refine step_pure I _ _ _ _ _ (idSubB_spec I rN (rB 16) (rB 18) ⟨by decide, by decide, by decide⟩ _ ly.n
    (bs ly 16) (bs ly 18) (hn _) (hb _ 16 (by decide)) (hb _ 18 (by decide)) (hTb _)
    (disj_bs ly (by decide) hN hN)) ?_
  try simp (disch := first | decide | assumption) only [rd_wr_same, rd_wr_bs, rd_wr_inp]
  refine step_rand1 I _ _ _ _ _ _ _ (hinv.spec rN (rB 18) (rB 19) hrN (mem_constRegs_rB 18 (by decide))
    (mem_constRegs_rB 19 (by decide)) _ ly.n (bs ly 18) (bs ly 19) (hL _) (hT _)
    (amp_of_frame ly s _ hamp (fun x hx => by
      simp (disch := first | decide | assumption) only [wr_out_frame]))
    (hn _) (by omega) (hb _ 18 (by decide)) (hb _ 19 (by decide))
    (outside_bs ly 18 _ hN _ (by decide)) (outside_bs ly 19 _ hN _ (by decide))
    (disj_bs ly (by decide) hN hN))
    (by simp (disch := first | decide | assumption) only [rd_wr_same, rd_wr_bs, rd_wr_inp])
    (fun D' => ?_)
  try dsimp only
  refine step_rand1 I _ _ _ _ _ _ _ (sampleB_spec I rN rN (rB 20) ⟨by decide, by decide, by decide⟩
    _ ly.n ly.n (bs ly 20) (hn _) (hn _) (hb _ 20 (by decide)) (hTb _)) rfl (fun A => ?_)
  try dsimp only
  refine step_rand1 I _ _ _ _ _ _ _ (sampleB_spec I rN rN (rB 21) ⟨by decide, by decide, by decide⟩
    _ ly.n ly.n (bs ly 21) (hn _) (hn _) (hb _ 21 (by decide)) (hTb _)) rfl (fun A' => ?_)
  try dsimp only
  rw [blockB_spec I rN (rB 20) sB sC (rB 17) (rB 22)
    ⟨by decide, by decide, hpB, hpC, by decide, by decide⟩ _ ly.n (bs ly 20) bB bC (bs ly 17) (bs ly 22)
    (hn _) (hb _ 20 (by decide)) (hsB _) (hsC _) (hb _ 17 (by decide)) (hb _ 22 (by decide)) (hTb _)
    (disj_bs ly (by decide) hN h2N) (disj_mono (oB 22 (by decide) (by decide)) le_rfl h2N)
    (disj_mono (oC 22 (by decide) (by decide)) le_rfl h2N) (disj_bs ly (by decide) hN h2N)]
  simp (disch := first | decide | assumption) only [rd_wr_same, rd_wr_bs, rd_wr_inp]
  rfl
end ZamirInversion581.Mult.ZI.FOP
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace ZamirInversion581.Mult.ZI.FOP
open ZamirInversion581.Mult ZamirInversion581.Mult.HL ZamirInversion581.Mult.ZI Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem schurP2_spec (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (s : AS F) (sB sC : ℕ) (bB bC : ℤ)
    (c : SCtx ly s sB sC bB bC) (R D D' A A' : Matrix (Fin ly.n) (Fin ly.n) F) :
    evalA I (schurP2 inv sB sC)
        { s with mem := (mem7 ly s.mem (rd ly.n ly.n s.mem bB) (rd ly.n ly.n s.mem bC) R D D' A A') } =
      (J (2 * ly.n) (blockMat A (rd ly.n ly.n s.mem bB) (rd ly.n ly.n s.mem bC) D)).bind fun G =>
      (J ly.n (upperLeft G)).bind fun Hi =>
      (J (2 * ly.n) (blockMat A' (rd ly.n ly.n s.mem bB) (rd ly.n ly.n s.mem bC) D')).bind fun G' =>
      (J ly.n (upperLeft G')).map fun Hi' =>
        { s with mem := (mem14 ly s.mem (rd ly.n ly.n s.mem bB) (rd ly.n ly.n s.mem bC)
          R D D' A A' G G' Hi Hi') } := by
  have hN := nn_le_Z ly
  have h2N := nn2_le_Z ly
  have oB := c.oB
  have oC := c.oC
  have hL : ∀ w : ℤ → F, LayOK ly { s with mem := w } := fun _ => c.hL
  have hT : ∀ w : ℤ → F, TZ 100 130 { s with mem := w } := fun _ => c.hT
  have hTb : ∀ w : ℤ → F, TZ 100 120 { s with mem := w } := fun _ x h1 h2 => c.hT x h1 (by omega)
  have hn : ∀ w : ℤ → F, ({ s with mem := w } : AS F).ireg rN = (ly.n : ℤ) := fun _ => ireg_rN c.hL
  have hn2 : ∀ w : ℤ → F, ({ s with mem := w } : AS F).ireg rN2 = ((2 * ly.n : ℕ) : ℤ) :=
    fun _ => ireg_rN2 c.hL
  have hb : ∀ (w : ℤ → F) (g : ℕ), g < 40 → ({ s with mem := w } : AS F).ireg (rB g) = bs ly g :=
    fun _ g hg => ireg_rB c.hL g hg
  have hsB : ∀ w : ℤ → F, ({ s with mem := w } : AS F).ireg sB = bB := fun _ => c.hB
  have hsC : ∀ w : ℤ → F, ({ s with mem := w } : AS F).ireg sC = bC := fun _ => c.hC
  have hamp := c.amp
  have hpB := fop_cr_lt c.hsB
  have hpC := fop_cr_lt c.hsC
  have hrN : rN ∈ constRegs := by simp [constRegs, rN]
  have hrN2 : rN2 ∈ constRegs := by simp [constRegs, rN2]
  unfold schurP2 mem7
  refine step_rand1 I _ _ _ _ _ _ _ (hinv.spec rN2 (rB 22) (rB 23) hrN2 (mem_constRegs_rB 22 (by decide))
    (mem_constRegs_rB 23 (by decide)) _ (2 * ly.n) (bs ly 22) (bs ly 23) (hL _) (hT _)
    (amp_of_frame ly s _ hamp (fun x hx => by
      simp (disch := first | decide | assumption) only [wr_out_frame]))
    (hn2 _) le_rfl (hb _ 22 (by decide)) (hb _ 23 (by decide))
    (outside_bs ly 22 _ h2N _ (by decide)) (outside_bs ly 23 _ h2N _ (by decide))
    (disj_bs ly (by decide) h2N h2N))
    (by simp (disch := first | decide | assumption) only [rd_wr_same, rd_wr_bs, rd_wr_inp])
    (fun G => ?_)
  try dsimp only
  refine step_pure I _ _ _ _ _ (ulB_spec I rN (rB 23) (rB 24) ⟨by decide, by decide, by decide⟩ _ ly.n
    (bs ly 23) (bs ly 24) (hn _) (hb _ 23 (by decide)) (hb _ 24 (by decide)) (hTb _)
    (disj_bs ly (by decide) h2N hN)) ?_
  try simp (disch := first | decide | assumption) only [rd_wr_same, rd_wr_bs, rd_wr_inp]
  refine step_rand1 I _ _ _ _ _ _ _ (hinv.spec rN (rB 24) (rB 25) hrN (mem_constRegs_rB 24 (by decide))
    (mem_constRegs_rB 25 (by decide)) _ ly.n (bs ly 24) (bs ly 25) (hL _) (hT _)
    (amp_of_frame ly s _ hamp (fun x hx => by
      simp (disch := first | decide | assumption) only [wr_out_frame]))
    (hn _) (by omega) (hb _ 24 (by decide)) (hb _ 25 (by decide))
    (outside_bs ly 24 _ hN _ (by decide)) (outside_bs ly 25 _ hN _ (by decide))
    (disj_bs ly (by decide) hN hN))
    (by simp (disch := first | decide | assumption) only [rd_wr_same, rd_wr_bs, rd_wr_inp])
    (fun Hi => ?_)
  try dsimp only
  refine step_pure I _ _ _ _ _ (blockB_spec I rN (rB 21) sB sC (rB 19) (rB 22)
    ⟨by decide, by decide, hpB, hpC, by decide, by decide⟩ _ ly.n (bs ly 21) bB bC (bs ly 19) (bs ly 22)
    (hn _) (hb _ 21 (by decide)) (hsB _) (hsC _) (hb _ 19 (by decide)) (hb _ 22 (by decide)) (hTb _)
    (disj_bs ly (by decide) hN h2N) (disj_mono (oB 22 (by decide) (by decide)) le_rfl h2N)
    (disj_mono (oC 22 (by decide) (by decide)) le_rfl h2N) (disj_bs ly (by decide) hN h2N)) ?_
  try simp (disch := first | decide | assumption) only [rd_wr_same, rd_wr_bs, rd_wr_inp]
  refine step_rand1 I _ _ _ _ _ _ _ (hinv.spec rN2 (rB 22) (rB 23) hrN2 (mem_constRegs_rB 22 (by decide))
    (mem_constRegs_rB 23 (by decide)) _ (2 * ly.n) (bs ly 22) (bs ly 23) (hL _) (hT _)
    (amp_of_frame ly s _ hamp (fun x hx => by
      simp (disch := first | decide | assumption) only [wr_out_frame]))
    (hn2 _) le_rfl (hb _ 22 (by decide)) (hb _ 23 (by decide))
    (outside_bs ly 22 _ h2N _ (by decide)) (outside_bs ly 23 _ h2N _ (by decide))
    (disj_bs ly (by decide) h2N h2N))
    (by simp (disch := first | decide | assumption) only [rd_wr_same, rd_wr_bs, rd_wr_inp])
    (fun G' => ?_)
  try dsimp only
  refine step_pure I _ _ _ _ _ (ulB_spec I rN (rB 23) (rB 24) ⟨by decide, by decide, by decide⟩ _ ly.n
    (bs ly 23) (bs ly 24) (hn _) (hb _ 23 (by decide)) (hb _ 24 (by decide)) (hTb _)
    (disj_bs ly (by decide) h2N hN)) ?_
  try simp (disch := first | decide | assumption) only [rd_wr_same, rd_wr_bs, rd_wr_inp]
  refine last_rand1 I _ _ _ _ _ _ (hinv.spec rN (rB 24) (rB 26) hrN (mem_constRegs_rB 24 (by decide))
    (mem_constRegs_rB 26 (by decide)) _ ly.n (bs ly 24) (bs ly 26) (hL _) (hT _)
    (amp_of_frame ly s _ hamp (fun x hx => by
      simp (disch := first | decide | assumption) only [wr_out_frame]))
    (hn _) (by omega) (hb _ 24 (by decide)) (hb _ 26 (by decide))
    (outside_bs ly 24 _ hN _ (by decide)) (outside_bs ly 26 _ hN _ (by decide))
    (disj_bs ly (by decide) hN hN))
    (by simp (disch := first | decide | assumption) only [rd_wr_same, rd_wr_bs, rd_wr_inp])
    (fun Hi' => ?_)
  rfl
end ZamirInversion581.Mult.ZI.FOP
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace ZamirInversion581.Mult.ZI.FOP
open ZamirInversion581.Mult ZamirInversion581.Mult.HL ZamirInversion581.Mult.ZI Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem pure_mem_eq (s : AS F) (m m' : ℤ → F) (h : m = m') :
    PMF.pure ({ s with mem := m } : AS F) = PMF.pure { s with mem := m' } := by rw [h]
theorem schurP3_spec (I : InversionOracle F) (ly : Lay) (s : AS F) (sB sC : ℕ) (bB bC : ℤ)
    (c : SCtx ly s sB sC bB bC) (B C R D D' A A' : Matrix (Fin ly.n) (Fin ly.n) F)
    (G G' : Matrix (Fin (2 * ly.n)) (Fin (2 * ly.n)) F) (Hi Hi' : Matrix (Fin ly.n) (Fin ly.n) F) :
    evalA I (schurP3 (F := F))
        { s with mem := (mem14 ly s.mem B C R D D' A A' G G' Hi Hi') } =
      PMF.pure { s with mem := wr ly.n ly.n s.mem (bs ly 27) (A + A' - Hi - Hi') } := by
  have hN := nn_le_Z ly
  have h2N := nn2_le_Z ly
  have hTb : ∀ w : ℤ → F, TZ 100 120 { s with mem := w } := fun _ x h1 h2 => c.hT x h1 (by omega)
  have hn : ∀ w : ℤ → F, ({ s with mem := w } : AS F).ireg rN = (ly.n : ℤ) := fun _ => ireg_rN c.hL
  have hn2 : ∀ w : ℤ → F, ({ s with mem := w } : AS F).ireg rN2 = ((2 * ly.n : ℕ) : ℤ) :=
    fun _ => ireg_rN2 c.hL
  have hb : ∀ (w : ℤ → F) (g : ℕ), g < 40 → ({ s with mem := w } : AS F).ireg (rB g) = bs ly g :=
    fun _ g hg => ireg_rB c.hL g hg
  unfold schurP3 schurZ mem14 mem7
  refine step_pure I _ _ _ _ _ (addB_spec I rN rN (rB 20) (rB 21) (rB 18)
    ⟨by decide, by decide, by decide, by decide, by decide⟩ _ ly.n ly.n (bs ly 20) (bs ly 21) (bs ly 18)
    (hn _) (hn _) (hb _ 20 (by decide)) (hb _ 21 (by decide)) (hb _ 18 (by decide)) (hTb _)
    (disj_bs ly (by decide) hN hN) (disj_bs ly (by decide) hN hN)) ?_
  try simp (disch := first | decide | assumption) only [rd_wr_same, rd_wr_bs, rd_wr_inp]
  refine step_pure I _ _ _ _ _ (subB_spec I rN rN (rB 18) (rB 25) (rB 24)
    ⟨by decide, by decide, by decide, by decide, by decide⟩ _ ly.n ly.n (bs ly 18) (bs ly 25) (bs ly 24)
    (hn _) (hn _) (hb _ 18 (by decide)) (hb _ 25 (by decide)) (hb _ 24 (by decide)) (hTb _)
    (disj_bs ly (by decide) hN hN) (disj_bs ly (by decide) hN hN)) ?_
  try simp (disch := first | decide | assumption) only [rd_wr_same, rd_wr_bs, rd_wr_inp]
  refine step_pure I _ _ _ _ _ (subB_spec I rN rN (rB 24) (rB 26) (rB 27)
    ⟨by decide, by decide, by decide, by decide, by decide⟩ _ ly.n ly.n (bs ly 24) (bs ly 26) (bs ly 27)
    (hn _) (hn _) (hb _ 24 (by decide)) (hb _ 26 (by decide)) (hb _ 27 (by decide)) (hTb _)
    (disj_bs ly (by decide) hN hN) (disj_bs ly (by decide) hN hN)) ?_
  try simp (disch := first | decide | assumption) only [rd_wr_same, rd_wr_bs, rd_wr_inp]
  refine step_pure I _ _ _ _ _ (zeroB_spec I rN rN (rB 16) ⟨by decide, by decide, by decide⟩ _ ly.n ly.n
    (bs ly 16) (hn _) (hn _) (hb _ 16 (by decide)) (hTb _)) ?_
  try dsimp only
  refine step_pure I _ _ _ _ _ (zeroB_spec I rN rN (rB 17) ⟨by decide, by decide, by decide⟩ _ ly.n ly.n
    (bs ly 17) (hn _) (hn _) (hb _ 17 (by decide)) (hTb _)) ?_
  try dsimp only
  refine step_pure I _ _ _ _ _ (zeroB_spec I rN rN (rB 18) ⟨by decide, by decide, by decide⟩ _ ly.n ly.n
    (bs ly 18) (hn _) (hn _) (hb _ 18 (by decide)) (hTb _)) ?_
  try dsimp only
  refine step_pure I _ _ _ _ _ (zeroB_spec I rN rN (rB 19) ⟨by decide, by decide, by decide⟩ _ ly.n ly.n
    (bs ly 19) (hn _) (hn _) (hb _ 19 (by decide)) (hTb _)) ?_
  try dsimp only
  refine step_pure I _ _ _ _ _ (zeroB_spec I rN rN (rB 20) ⟨by decide, by decide, by decide⟩ _ ly.n ly.n
    (bs ly 20) (hn _) (hn _) (hb _ 20 (by decide)) (hTb _)) ?_
  try dsimp only
  refine step_pure I _ _ _ _ _ (zeroB_spec I rN rN (rB 21) ⟨by decide, by decide, by decide⟩ _ ly.n ly.n
    (bs ly 21) (hn _) (hn _) (hb _ 21 (by decide)) (hTb _)) ?_
  try dsimp only
  refine step_pure I _ _ _ _ _ (zeroB_spec I rN2 rN2 (rB 22) ⟨by decide, by decide, by decide⟩ _
    (2 * ly.n) (2 * ly.n) (bs ly 22) (hn2 _) (hn2 _) (hb _ 22 (by decide)) (hTb _)) ?_
  try dsimp only
  refine step_pure I _ _ _ _ _ (zeroB_spec I rN2 rN2 (rB 23) ⟨by decide, by decide, by decide⟩ _
    (2 * ly.n) (2 * ly.n) (bs ly 23) (hn2 _) (hn2 _) (hb _ 23 (by decide)) (hTb _)) ?_
  try dsimp only
  refine step_pure I _ _ _ _ _ (zeroB_spec I rN rN (rB 24) ⟨by decide, by decide, by decide⟩ _ ly.n ly.n
    (bs ly 24) (hn _) (hn _) (hb _ 24 (by decide)) (hTb _)) ?_
  try dsimp only
  refine step_pure I _ _ _ _ _ (zeroB_spec I rN rN (rB 25) ⟨by decide, by decide, by decide⟩ _ ly.n ly.n
    (bs ly 25) (hn _) (hn _) (hb _ 25 (by decide)) (hTb _)) ?_
  try dsimp only
  rw [zeroB_spec I rN rN (rB 26) ⟨by decide, by decide, by decide⟩ _ ly.n ly.n
    (bs ly 26) (hn _) (hn _) (hb _ 26 (by decide)) (hTb _)]
  apply pure_mem_eq
  generalize A + A' - Hi - Hi' = Q
  generalize A + A' - Hi = Q2
  generalize A + A' = Q1
  generalize (1 : Matrix (Fin ly.n) (Fin ly.n) F) - R = R1
  generalize blockMat A B C D = M1
  generalize blockMat A' B C D' = M2
  generalize upperLeft G = U1
  generalize upperLeft G' = U2
  funext x
  have hNz : (ly.n : ℤ) * ly.n ≤ ly.Z := by exact_mod_cast hN
  have h2Nz : ((2 * ly.n : ℕ) : ℤ) * ((2 * ly.n : ℕ) : ℤ) ≤ ly.Z := by exact_mod_cast h2N
  by_cases hfr : x < bs ly 16 ∨ bs ly 28 ≤ x
  · simp (disch := first | decide | assumption) only [wr_out_frame]
  · have hZ : 0 < (ly.Z : ℤ) := by unfold bs at hfr; push_cast at hfr; omega
    obtain ⟨k, hk1, hk2, hx1, hx2⟩ : ∃ k : ℕ, 16 ≤ k ∧ k < 28 ∧ (k : ℤ) * ly.Z ≤ x ∧
        x < ((k : ℤ) + 1) * ly.Z := by
      unfold bs at hfr; push_cast at hfr
      refine ⟨(x / ly.Z).toNat, ?_, ?_, ?_, ?_⟩
      · have : 16 ≤ x / ly.Z := by rw [Int.le_ediv_iff_mul_le hZ]; omega
        omega
      · have : x / ly.Z < 28 := by rw [Int.ediv_lt_iff_lt_mul hZ]; omega
        omega
      · have h0 : 0 ≤ x / ly.Z := Int.ediv_nonneg (by omega) hZ.le
        rw [Int.toNat_of_nonneg h0]
        have := Int.mul_ediv_add_emod x ly.Z
        have := Int.emod_nonneg x hZ.ne'
        nlinarith
      · have h0 : 0 ≤ x / ly.Z := Int.ediv_nonneg (by omega) hZ.le
        rw [Int.toNat_of_nonneg h0]
        have := Int.mul_ediv_add_emod x ly.Z
        have := Int.emod_lt_of_pos x hZ
        nlinarith
    have hz : s.mem x = 0 := c.hR k (by omega) (by omega) x hx1 hx2
    by_cases h1 : x < (k : ℤ) * ly.Z + (ly.n : ℤ) * ly.n
    · by_cases h2 : x < (k : ℤ) * ly.Z + ((2 * ly.n : ℕ) : ℤ) * ((2 * ly.n : ℕ) : ℤ)
      · unfold bs
        interval_cases k <;> simp (disch := omega) only [wr_out, wr_zero_in, hz]
        apply wr_congr_apply
        simp (disch := omega) only [wr_out]
      · exfalso; push_cast at h1 h2; nlinarith
    · by_cases h2 : x < (k : ℤ) * ly.Z + ((2 * ly.n : ℕ) : ℤ) * ((2 * ly.n : ℕ) : ℤ)
      · unfold bs
        interval_cases k <;> simp (disch := omega) only [wr_out, wr_zero_in, hz]
      · unfold bs
        interval_cases k <;> simp (disch := omega) only [wr_out, wr_zero_in, hz]
end ZamirInversion581.Mult.ZI.FOP
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI.FOP
open ZamirInversion581.Mult ZamirInversion581.Mult.HL ZamirInversion581.Mult.ZI Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem schurB_spec (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (s : AS F) (sB sC : ℕ) (bB bC : ℤ)
    (c : SCtx ly s sB sC bB bC) :
    evalA I (schurB inv sB sC) s =
      (schurTrial J ly.n (rd ly.n ly.n s.mem bB) (rd ly.n ly.n s.mem bC)).map
        fun Q => { s with mem := wr ly.n ly.n s.mem (bs ly 27) Q } := by
  unfold schurB schurTrial
  rw [evalA_seq, schurP1_spec I J ly T inv cost hinv s sB sC bB bC c]
  simp only [PMF.bind_bind, PMF.pure_bind, evalA_seq, schurP2_spec I J ly T inv cost hinv s sB sC bB bC c,
    PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
    schurP3_spec I ly s sB sC bB bC c]
  rfl
end ZamirInversion581.Mult.ZI.FOP
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace ZamirInversion581.Mult.ZI.FOP
open ZamirInversion581.Mult ZamirInversion581.Mult.HL ZamirInversion581.Mult.ZI Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def trialChk (inv : ℕ → ℕ → ℕ → Stmt F) (sB sC sD : ℕ) : Stmt F :=
  .seq (schurB inv sB sC) <|
  .seq (checkB rN rDO sB sC (rB 27) 137) <|
  .seq (.ifLe rOne 137 (.seq (copyB rN rN (rB 27) sD) (.ins (Instr.iinc 135))) .skip) <|
  .seq (.ins (Instr.iset0 137)) <|
  zeroB rN rN (rB 27)
noncomputable def bodyP (inv : ℕ → ℕ → ℕ → Stmt F) (sB sC sD : ℕ) : Stmt F :=
  .ifLe 135 rZero (trialChk inv sB sC sD) .skip
noncomputable def pairP (inv : ℕ → ℕ → ℕ → Stmt F) (sB sC sD : ℕ) : Stmt F :=
  .seq (.forUp 136 rL (bodyP inv sB sC sD)) <|
  .seq (.ins (Instr.iset0 136)) <|
  .seq (.ifLe 135 rZero (zeroB rN rN sD) .skip) <|
  .ins (Instr.iset0 135)
noncomputable def memO (n : ℕ) (m : ℤ → F) (bD : ℤ) : Option (Matrix (Fin n) (Fin n) F) → ℤ → F
  | none => m
  | some Q => wr n n m bD Q
noncomputable def phi (n : ℕ) (st : AS F) (bD : ℤ) (o : Option (Matrix (Fin n) (Fin n) F)) (j : ℕ) :
    AS F :=
  { st with ireg := Function.update (Function.update st.ireg 135 (if o.isSome then 1 else 0)) 136 j,
            mem := memO n st.mem bD o }
structure PCtx (ly : Lay) (st : AS F) (sB sC sD : ℕ) (bB bC bD : ℤ) : Prop where
  hL : LayOK ly st
  hT : TZ 100 140 st
  hR : ∀ k : ℕ, 1 ≤ k → k < 28 → RZ ly k st
  hA : RZ ly 38 st ∧ RZ ly 39 st
  hsB : sB ∈ constRegs
  hsC : sC ∈ constRegs
  hsD : sD ∈ constRegs
  hB : st.ireg sB = bB
  hC : st.ireg sC = bC
  hD : st.ireg sD = bD
  oB : ∀ k : ℕ, 1 ≤ k → k < 28 → Disj bB (ly.n * ly.n) ((k : ℤ) * ly.Z) ly.Z
  oC : ∀ k : ℕ, 1 ≤ k → k < 28 → Disj bC (ly.n * ly.n) ((k : ℤ) * ly.Z) ly.Z
  oD : ∀ k : ℕ, 1 ≤ k → k < 28 → Disj bD (ly.n * ly.n) ((k : ℤ) * ly.Z) ly.Z
theorem evalA_ifLe (I : InversionOracle F) (x y : ℕ) (s t : Stmt F) (a : AS F) :
    evalA I (Stmt.ifLe x y s t) a = if a.ireg x ≤ a.ireg y then evalA I s a else evalA I t a := rfl
theorem evalA_skip (I : InversionOracle F) (a : AS F) : evalA I (Stmt.skip) a = PMF.pure a := rfl
theorem evalA_iset0 (I : InversionOracle F) (d : ℕ) (a : AS F) :
    evalA I (Stmt.ins (Instr.iset0 d)) a = PMF.pure { a with ireg := Function.update a.ireg d 0 } := rfl
theorem evalA_iinc (I : InversionOracle F) (d : ℕ) (a : AS F) :
    evalA I (Stmt.ins (Instr.iinc d)) a =
      PMF.pure { a with ireg := Function.update a.ireg d (a.ireg d + 1) } := rfl
theorem step_map {α : Type*} (I : InversionOracle F) (b rest : Stmt F) (S : AS F) (d d' : PMF α)
    (f : α → AS F) (g : α → AS F)
    (hb : evalA I b S = d'.map f) (hd : d' = d) (hr : ∀ v, evalA I rest (f v) = PMF.pure (g v)) :
    evalA I (Stmt.seq b rest) S = d.map g := by
  subst hd
  rw [evalA_seq, hb, PMF.bind_map]
  rw [PMF.map]; congr 1; funext v; exact hr v
theorem PCtx.sctx {ly : Lay} {st : AS F} {sB sC sD : ℕ} {bB bC bD : ℤ}
    (c : PCtx ly st sB sC sD bB bC bD) (j : ℕ) :
    SCtx ly (phi ly.n st bD none j) sB sC bB bC where
  hL := by
    intro x hx
    have h1 : x ≠ 135 := by intro h; subst h; simp [constRegs] at hx
    have h2 : x ≠ 136 := by intro h; subst h; simp [constRegs] at hx
    simp only [phi, Function.update_of_ne h1, Function.update_of_ne h2]
    exact c.hL x hx
  hT := by
    intro x h1 h2
    have e1 : x ≠ 135 := by omega
    have e2 : x ≠ 136 := by omega
    simp only [phi, Function.update_of_ne e1, Function.update_of_ne e2]
    exact c.hT x h1 (by omega)
  hR := c.hR
  hA := c.hA
  hsB := c.hsB
  hsC := c.hsC
  hB := by
    have h1 : sB ≠ 135 := by have := fop_cr_lt c.hsB; omega
    have h2 : sB ≠ 136 := by have := fop_cr_lt c.hsB; omega
    simp only [phi, Function.update_of_ne h1, Function.update_of_ne h2]; exact c.hB
  hC := by
    have h1 : sC ≠ 135 := by have := fop_cr_lt c.hsC; omega
    have h2 : sC ≠ 136 := by have := fop_cr_lt c.hsC; omega
    simp only [phi, Function.update_of_ne h1, Function.update_of_ne h2]; exact c.hC
  oB := c.oB
  oC := c.oC
end ZamirInversion581.Mult.ZI.FOP
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace ZamirInversion581.Mult.ZI.FOP
open ZamirInversion581.Mult ZamirInversion581.Mult.HL ZamirInversion581.Mult.ZI Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem cr_rN : rN ∈ constRegs := by simp [constRegs, rN]
theorem cr_rN2 : rN2 ∈ constRegs := by simp [constRegs, rN2]
theorem cr_rDO : rDO ∈ constRegs := by simp [constRegs, rDO]
theorem cr_rL : rL ∈ constRegs := by simp [constRegs, rL]
theorem cr_rB (g : ℕ) (hg : g < 40) : rB g ∈ constRegs := mem_constRegs_rB g hg
theorem cr_lt' : ∀ x ∈ constRegs, x < 100 := fun _ h => fop_cr_lt h
theorem I12 : Finset.Ico 100 120 ⊆ Finset.Ico 100 130 := Finset.Ico_subset_Ico le_rfl (by norm_num)
theorem I23 : Finset.Ico 100 130 ⊆ Finset.Ico 100 140 := Finset.Ico_subset_Ico le_rfl (by norm_num)
theorem schurB_wI (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (sB sC : ℕ) :
    (schurB inv sB sC).wI ⊆ Finset.Ico 100 130 := by
  simp only [schurB, schurP1, schurP2, schurP3, schurZ, Stmt.wI, Finset.union_subset_iff]
  repeat' with_reducible apply And.intro
  all_goals first
    | with_reducible exact hinv.wI _ _ _
    | with_reducible exact (sampleB_wI _ _ _).trans I12
    | with_reducible exact (idSubB_wI _ _ _).trans I12
    | with_reducible exact (blockB_wI _ _ _ _ _ _).trans I12
    | with_reducible exact (ulB_wI _ _ _).trans I12
    | with_reducible exact (addB_wI _ _ _ _ _).trans I12
    | with_reducible exact (subB_wI _ _ _ _ _).trans I12
    | with_reducible exact (zeroB_wI _ _ _).trans I12
theorem schurB_wf (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (sB sC : ℕ) (hsB : sB ∈ constRegs)
    (hsC : sC ∈ constRegs) : (schurB inv sB sC).WF := by
  have hpB := fop_cr_lt hsB
  have hpC := fop_cr_lt hsC
  simp only [schurB, schurP1, schurP2, schurP3, schurZ, Stmt.WF]
  repeat' with_reducible apply And.intro
  all_goals first
    | (with_reducible apply hinv.wf <;> first | exact cr_rN | exact cr_rN2 | simp [constRegs, rB])
    | with_reducible exact sampleB_wf _ _ _ ⟨by decide, by decide, by decide⟩
    | with_reducible exact idSubB_wf _ _ _ ⟨by decide, by decide, by decide⟩
    | with_reducible exact blockB_wf _ _ _ _ _ _ ⟨by decide, by decide, hpB, hpC, by decide, by decide⟩
    | with_reducible exact ulB_wf _ _ _ ⟨by decide, by decide, by decide⟩
    | with_reducible exact addB_wf _ _ _ _ _ ⟨by decide, by decide, by decide, by decide, by decide⟩
    | with_reducible exact subB_wf _ _ _ _ _ ⟨by decide, by decide, by decide, by decide, by decide⟩
    | with_reducible exact zeroB_wf _ _ _ ⟨by decide, by decide, by decide⟩
theorem schurB_okC (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (sB sC : ℕ) :
    (schurB inv sB sC).OkC constRegs := by
  simp only [schurB, schurP1, schurP2, schurP3, schurZ, Stmt.OkC]
  repeat' with_reducible apply And.intro
  all_goals first
    | (with_reducible apply hinv.okC <;> first | exact cr_rN | exact cr_rN2 | simp [constRegs, rB])
    | with_reducible exact sampleB_okC _ _ _ _ cr_lt' cr_rN cr_rN
    | with_reducible exact idSubB_okC _ _ _ _ cr_lt' cr_rN
    | with_reducible exact blockB_okC _ _ _ _ _ _ _ cr_lt' cr_rN
    | with_reducible exact ulB_okC _ _ _ _ cr_lt' cr_rN
    | with_reducible exact addB_okC _ _ _ _ _ _ cr_lt' cr_rN cr_rN
    | with_reducible exact subB_okC _ _ _ _ _ _ cr_lt' cr_rN cr_rN
    | with_reducible exact zeroB_okC _ _ _ _ cr_lt' cr_rN cr_rN
    | with_reducible exact zeroB_okC _ _ _ _ cr_lt' cr_rN2 cr_rN2
theorem schurB_tub (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (sB sC : ℕ) :
    (schurB inv sB sC).tub T ly.env ≤
      4 * cost ly.n + 2 * cost (2 * ly.n) + 1000 * ((ly.n : ℝ) + 1) ^ 2 := by
  have i1 := fun a b (ha : a < 40) (hb : b < 40) =>
    hinv.tub rN (rB a) (rB b) cr_rN (cr_rB a ha) (cr_rB b hb)
  have i2 := fun a b (ha : a < 40) (hb : b < 40) =>
    hinv.tub rN2 (rB a) (rB b) cr_rN2 (cr_rB a ha) (cr_rB b hb)
  simp only [env_rN, env_rN2] at i1 i2
  have s1 := fun g => sampleB_tub (F := F) rN rN (rB g) T ly.env
  have s2 := idSubB_tub (F := F) rN (rB 16) (rB 18) T ly.env
  have s3 := fun a b c d e => blockB_tub (F := F) rN a b c d e T ly.env
  have s4 := fun a b => ulB_tub (F := F) rN a b T ly.env
  have s5 := addB_tub (F := F) rN rN (rB 20) (rB 21) (rB 18) T ly.env
  have s6 := fun a b c => subB_tub (F := F) rN rN a b c T ly.env
  have s7 := fun g => zeroB_tub (F := F) rN rN (rB g) T ly.env
  have s8 := fun g => zeroB_tub (F := F) rN2 rN2 (rB g) T ly.env
  simp only [env_rN, env_rN2] at s1 s2 s3 s4 s5 s6 s7 s8
  have hn0 : (0 : ℝ) ≤ ly.n := by positivity
  have hs8 : ∀ g, (zeroB (F := F) rN2 rN2 (rB g)).tub T ly.env ≤ 80 * ((ly.n : ℝ) + 1) ^ 2 := by
    intro g; refine (s8 g).trans ?_; push_cast; nlinarith
  simp only [schurB, schurP1, schurP2, schurP3, schurZ, Stmt.tub]
  have := i1 16 17 (by norm_num) (by norm_num)
  have := i1 18 19 (by norm_num) (by norm_num)
  have := i1 24 25 (by norm_num) (by norm_num)
  have := i1 24 26 (by norm_num) (by norm_num)
  have := i2 22 23 (by norm_num) (by norm_num)
  have := s1 16
  have := s1 20
  have := s1 21
  have := s3 (rB 20) sB sC (rB 17) (rB 22)
  have := s3 (rB 21) sB sC (rB 19) (rB 22)
  have := s4 (rB 23) (rB 24)
  have := s6 (rB 18) (rB 25) (rB 24)
  have := s6 (rB 24) (rB 26) (rB 27)
  have := s7 16
  have := s7 17
  have := s7 18
  have := s7 19
  have := s7 20
  have := s7 21
  have := s7 24
  have := s7 25
  have := s7 26
  have := hs8 22
  have := hs8 23
  nlinarith
end ZamirInversion581.Mult.ZI.FOP
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace ZamirInversion581.Mult.ZI.FOP
open ZamirInversion581.Mult ZamirInversion581.Mult.HL ZamirInversion581.Mult.ZI Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem AS_eq (a b : AS F) (h1 : a.reg = b.reg) (h2 : a.ireg = b.ireg) (h3 : a.mem = b.mem) : a = b := by
  cases a; cases b; simp_all
theorem trialChk_spec (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (st : AS F) (sB sC sD : ℕ) (bB bC bD : ℤ)
    (c : PCtx ly st sB sC sD bB bC bD) (j : ℕ) :
    evalA I (trialChk inv sB sC sD) (phi ly.n st bD none j) =
      (pairTrial J ly.n ly.dO (rd ly.n ly.n st.mem bB) (rd ly.n ly.n st.mem bC)).map
        fun o => phi ly.n st bD o j := by
  have sc := c.sctx j
  have hN := nn_le_Z ly
  have oB := c.oB
  have oC := c.oC
  have hpB := fop_cr_lt c.hsB
  have hpC := fop_cr_lt c.hsC
  have hpD := fop_cr_lt c.hsD
  have h135 := (c.hT 135 (by norm_num) (by norm_num)).1
  have h136 := (c.hT 136 (by norm_num) (by norm_num)).1
  have h137 := (c.hT 137 (by norm_num) (by norm_num)).1
  set U := Function.update (Function.update st.ireg 135 0) 136 (j : ℤ) with hU
  have hUL : ∀ x ∈ constRegs, U x = st.ireg x := by
    intro x hx
    have := fop_cr_lt hx
    rw [hU, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hL : ∀ (V : ℕ → ℤ) (w : ℤ → F), (∀ x ∈ constRegs, V x = st.ireg x) →
      LayOK ly ({ reg := st.reg, ireg := V, mem := w } : AS F) := by
    intro V w hV x hx; show V x = _; rw [hV x hx]; exact c.hL x hx
  have hTU : ∀ (w : ℤ → F), TZ 100 125 ({ reg := st.reg, ireg := U, mem := w } : AS F) := by
    intro w x h1 h2
    show U x = 0 ∧ st.reg x = 0
    rw [hU, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact c.hT x h1 (by omega)
  have hTV : ∀ (w : ℤ → F) (v : ℤ), TZ 100 120
      ({ reg := st.reg, ireg := Function.update U 137 v, mem := w } : AS F) := by
    intro w v x h1 h2
    show Function.update U 137 v x = 0 ∧ st.reg x = 0
    rw [Function.update_of_ne (by omega)]
    exact hTU w x h1 (by omega)
  unfold trialChk pairTrial
  rw [PMF.map_bind]
  refine step_rand1 I _ _ _ _ _ _ _ (schurB_spec I J ly T inv cost hinv _ sB sC bB bC sc) rfl
    (fun Q => ?_)
  simp only [phi, memO, Option.isSome_none, Bool.false_eq_true, if_false]
  rw [← hU]
  rw [PMF.map_comp]
  have hchk : ∀ g ∈ chkRegions, RZ ly g
      ({ reg := st.reg, ireg := U, mem := wr ly.n ly.n st.mem (bs ly 27) Q } : AS F) := by
    intro g hg
    have hg' : g < 16 := by simp [chkRegions] at hg; omega
    have := RZ_frame ly (phi ly.n st bD none j) (wr ly.n ly.n st.mem (bs ly 27) Q) g (Or.inl hg')
      (c.hR g (by simp [chkRegions] at hg; omega) (by omega)) (fun x hx => by
        simp (disch := first | decide | assumption) only [wr_out_frame]; rfl)
    exact this
  refine step_map I _ _ _ _ _ _ _ (checkB_spec I ly rN rDO sB sC (rB 27) 137
    ⟨by decide, by decide, hpB, hpC, by decide⟩ ⟨by norm_num, by norm_num⟩ _ ly.n ly.dO bB bC (bs ly 27)
    (hL U _ hUL) (hTU _) hchk (by dsimp only; rw [hUL _ (by simp [constRegs, rN])]; exact ireg_rN c.hL) (by omega)
    (by dsimp only; rw [hUL _ (by simp [constRegs, rDO])]; exact ireg_rDO c.hL)
    (by dsimp only; rw [hUL _ c.hsB]; exact c.hB) (by dsimp only; rw [hUL _ c.hsC]; exact c.hC)
    (by dsimp only; rw [hUL _ (mem_constRegs_rB 27 (by decide))]; exact ireg_rB c.hL 27 (by decide))
    (fun g hg => oB g (by simp [chkRegions] at hg; omega) (by simp [chkRegions] at hg; omega))
    (fun g hg => oC g (by simp [chkRegions] at hg; omega) (by simp [chkRegions] at hg; omega))
    (outside_bs ly 27 _ hN _ (by decide)))
    (by simp (disch := first | decide | assumption) only [rd_wr_same, rd_wr_bs, rd_wr_inp])
    (fun b => ?_)
  dsimp only
  have hUV : ∀ (v : ℤ) x, x ∈ constRegs → Function.update U 137 v x = st.ireg x := by
    intro v x hx
    have := fop_cr_lt hx
    rw [Function.update_of_ne (by omega), hUL x hx]
  have hUV' : ∀ (v w : ℤ) x, x ∈ constRegs →
      Function.update (Function.update U 137 v) 135 w x = st.ireg x := by
    intro v w x hx
    have := fop_cr_lt hx
    rw [Function.update_of_ne (by omega), hUV v x hx]
  have hdisj : Disj (bs ly 27) (ly.n * ly.n) bD (ly.n * ly.n) :=
    disj_symm (disj_mono (c.oD 27 (by norm_num) (by norm_num)) le_rfl hN)
  have hz27 : ∀ x, bs ly 27 ≤ x → x < bs ly 27 + ((ly.n : ℤ) * (ly.n : ℤ)) → st.mem x = 0 := by
    intro x h1 h2
    have hNz : ((ly.n : ℤ) * ly.n) ≤ ly.Z := by exact_mod_cast hN
    refine c.hR 27 (by norm_num) (by norm_num) x h1 ?_
    unfold bs at h2; push_cast at h2 ⊢; linarith
  simp only [Option.isSome_none, Bool.false_eq_true, if_false, Function.comp_apply]
  change evalA I _ { reg := st.reg, ireg := (Function.update U 137 (if b = true then 1 else 0)),
                     mem := (wr ly.n ly.n st.mem (bs ly 27) Q) } = _
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [evalA_seq, evalA_ifLe, if_neg (by
      dsimp only; rw [Function.update_self, hUV _ _ (by simp [constRegs, rOne]), ireg_rOne c.hL]; norm_num),
      evalA_skip, PMF.pure_bind, evalA_seq, evalA_iset0, PMF.pure_bind]
    dsimp only
    rw [zeroB_spec I rN rN (rB 27) ⟨by decide, by decide, by decide⟩ _ ly.n ly.n (bs ly 27)
      (by dsimp only; simp (disch := decide) only [Function.update_of_ne]; rw [hUL _ cr_rN]; exact ireg_rN c.hL)
      (by dsimp only; simp (disch := decide) only [Function.update_of_ne]; rw [hUL _ cr_rN]; exact ireg_rN c.hL)
      (by dsimp only; simp (disch := decide) only [Function.update_of_ne]; rw [hUL _ (cr_rB 27 (by norm_num))];
          exact ireg_rB c.hL 27 (by norm_num))
      (by intro x h1 h2; show Function.update (Function.update U 137 0) 137 0 x = 0 ∧ _;
          rw [Function.update_idem]; exact hTV _ 0 x h1 h2)]
    congr 1
    apply AS_eq
    · rfl
    · funext r
      simp only [hU, Function.update_apply]
      split_ifs <;> simp_all
    · show wr ly.n ly.n (wr ly.n ly.n st.mem (bs ly 27) Q) (bs ly 27) 0 = st.mem
      rw [wr_wr_same, wr_zero_self _ _ _ _ hz27]
  · simp only [if_true]
    rw [evalA_seq, evalA_ifLe, if_pos (by
      dsimp only; rw [Function.update_self, hUV _ _ (by simp [constRegs, rOne]), ireg_rOne c.hL]),
      evalA_seq]
    rw [copyB_spec I rN rN (rB 27) sD ⟨by decide, by decide, by decide, hpD⟩ _ ly.n ly.n (bs ly 27) bD
      (by dsimp only; simp (disch := decide) only [Function.update_of_ne]; rw [hUL _ cr_rN]; exact ireg_rN c.hL)
      (by dsimp only; simp (disch := decide) only [Function.update_of_ne]; rw [hUL _ cr_rN]; exact ireg_rN c.hL)
      (by dsimp only; simp (disch := decide) only [Function.update_of_ne]; rw [hUL _ (cr_rB 27 (by norm_num))]; exact ireg_rB c.hL 27 (by norm_num))
      (by dsimp only; rw [Function.update_of_ne (by omega), hUL _ c.hsD]; exact c.hD)
      (hTV _ 1) hdisj, PMF.pure_bind, evalA_iinc, PMF.pure_bind, evalA_seq, evalA_iset0, PMF.pure_bind]
    dsimp only
    rw [zeroB_spec I rN rN (rB 27) ⟨by decide, by decide, by decide⟩ _ ly.n ly.n (bs ly 27)
      (by dsimp only; simp (disch := decide) only [Function.update_of_ne]; rw [hUL _ cr_rN]; exact ireg_rN c.hL)
      (by dsimp only; simp (disch := decide) only [Function.update_of_ne]; rw [hUL _ cr_rN]; exact ireg_rN c.hL)
      (by dsimp only; simp (disch := decide) only [Function.update_of_ne]; rw [hUL _ (cr_rB 27 (by norm_num))];
          exact ireg_rB c.hL 27 (by norm_num))
      (by intro x h1 h2
          show Function.update (Function.update (Function.update U 137 1) 135 _) 137 0 x = 0 ∧ _
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hTU st.mem x h1 (by omega))]
    congr 1
    apply AS_eq
    · rfl
    · funext r
      simp only [hU, Function.update_apply]
      split_ifs <;> simp_all
    · simp only [rd_wr_same]
      show wr ly.n ly.n (wr ly.n ly.n (wr ly.n ly.n st.mem (bs ly 27) Q) bD Q) (bs ly 27) 0 =
        wr ly.n ly.n st.mem bD Q
      rw [wr_comm _ _ _ _ _ _ _ _ _ hdisj, wr_wr_same, wr_zero_self _ _ _ _ hz27]
end ZamirInversion581.Mult.ZI.FOP
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace ZamirInversion581.Mult.ZI.FOP
open ZamirInversion581.Mult ZamirInversion581.Mult.HL ZamirInversion581.Mult.ZI Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem evalA_forUp (I : InversionOracle F) (i lim : ℕ) (body : Stmt F) (a : AS F) :
    evalA I (Stmt.forUp i lim body) a =
      loopA (evalA I body) i (a.ireg lim).toNat { a with ireg := Function.update a.ireg i 0 } := rfl
theorem bodyP_spec (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (st : AS F) (sB sC sD : ℕ) (bB bC bD : ℤ)
    (c : PCtx ly st sB sC sD bB bC bD) (o : Option (Matrix (Fin ly.n) (Fin ly.n) F)) (j : ℕ) :
    evalA I (bodyP inv sB sC sD) (phi ly.n st bD o j) =
      (if o.isSome then PMF.pure o
        else pairTrial J ly.n ly.dO (rd ly.n ly.n st.mem bB) (rd ly.n ly.n st.mem bC)).map
        fun o' => phi ly.n st bD o' j := by
  have h0 : st.ireg rZero = 0 := ireg_rZero c.hL
  unfold bodyP
  rw [evalA_ifLe]
  cases o with
  | none =>
    rw [if_pos, trialChk_spec I J ly T inv cost hinv st sB sC sD bB bC bD c j]
    · simp
    · simp only [phi, Option.isSome_none, Bool.false_eq_true, if_false]
      rw [Function.update_of_ne (by decide), Function.update_self,
        Function.update_of_ne (by decide), Function.update_of_ne (by decide), h0]
  | some Q =>
    rw [if_neg, evalA_skip]
    · simp [PMF.pure_map]
    · simp only [phi, Option.isSome_some, if_true]
      rw [Function.update_of_ne (by decide), Function.update_self,
        Function.update_of_ne (by decide), Function.update_of_ne (by decide), h0]
      norm_num
theorem phi_incr (n : ℕ) (st : AS F) (bD : ℤ) (o : Option (Matrix (Fin n) (Fin n) F)) (j : ℕ) :
    ({ phi n st bD o j with
        ireg := Function.update (phi n st bD o j).ireg 136 ((phi n st bD o j).ireg 136 + 1) } : AS F) =
      phi n st bD o (j + 1) := by
  simp only [phi, Function.update_self, Function.update_idem]
  push_cast; rfl
theorem loop_spec (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (st : AS F) (sB sC sD : ℕ) (bB bC bD : ℤ)
    (c : PCtx ly st sB sC sD bB bC bD) :
    ∀ (k : ℕ) (o : Option (Matrix (Fin ly.n) (Fin ly.n) F)) (j : ℕ),
      loopA (evalA I (bodyP inv sB sC sD)) 136 k (phi ly.n st bD o j) =
        (pairIter J ly.n ly.dO (rd ly.n ly.n st.mem bB) (rd ly.n ly.n st.mem bC) k o).map
          fun o' => phi ly.n st bD o' (j + k) := by
  intro k
  induction k with
  | zero => intro o j; simp [loopA, pairIter, PMF.pure_map]
  | succ k ih =>
    intro o j
    rw [loopA, bodyP_spec I J ly T inv cost hinv st sB sC sD bB bC bD c o j, PMF.bind_map, pairIter,
      PMF.map_bind]
    congr 1; funext o'
    rw [Function.comp_apply, phi_incr, ih o' (j + 1), show j + 1 + k = j + (k + 1) by omega]
theorem pairP_spec (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (st : AS F) (sB sC sD : ℕ) (bB bC bD : ℤ)
    (c : PCtx ly st sB sC sD bB bC bD) :
    evalA I (pairP inv sB sC sD) st =
      (pairProc J ly.n ly.L ly.dO (rd ly.n ly.n st.mem bB) (rd ly.n ly.n st.mem bC)).map
        fun Q => { st with mem := wr ly.n ly.n st.mem bD Q } := by
  have h135 := (c.hT 135 (by norm_num) (by norm_num)).1
  have h136 := (c.hT 136 (by norm_num) (by norm_num)).1
  have h0 : st.ireg rZero = 0 := ireg_rZero c.hL
  have hpD := fop_cr_lt c.hsD
  have hinit : ({ st with ireg := Function.update st.ireg 136 0 } : AS F) = phi ly.n st bD none 0 := by
    apply AS_eq
    · rfl
    · simp only [phi, Option.isSome_none, Bool.false_eq_true, if_false]
      funext r; simp only [Function.update_apply]; split_ifs <;> simp_all
    · rfl
  simp only [pairP, evalA_seq, evalA_forUp]
  rw [show (st.ireg rL).toNat = ly.L by rw [ireg_rL c.hL]; simp]
  rw [hinit,
    loop_spec I J ly T inv cost hinv st sB sC sD bB bC bD c, PMF.bind_map, pairProc, PMF.map_comp]
  rw [PMF.map]
  congr 1; funext o
  rw [Function.comp_apply, Function.comp_apply, evalA_seq, evalA_iset0, PMF.pure_bind, evalA_seq,
    evalA_ifLe]
  cases o with
  | none =>
    rw [if_pos (by
      simp only [phi, Option.isSome_none, Bool.false_eq_true, if_false]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self,
        Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), h0])]
    have hreg : ∀ x ∈ constRegs, Function.update (phi ly.n st bD none (0 + ly.L)).ireg 136 0 x =
        st.ireg x := by
      intro x hx
      have := fop_cr_lt hx
      simp only [phi]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    rw [zeroB_spec I rN rN sD ⟨by decide, by decide, hpD⟩ _ ly.n ly.n bD
      (by dsimp only; rw [hreg _ cr_rN]; exact ireg_rN c.hL)
      (by dsimp only; rw [hreg _ cr_rN]; exact ireg_rN c.hL)
      (by dsimp only; rw [hreg _ c.hsD]; exact c.hD)
      (by
        intro x h1 h2
        show Function.update (phi ly.n st bD none (0 + ly.L)).ireg 136 0 x = 0 ∧ st.reg x = 0
        simp only [phi]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact c.hT x h1 (by omega)),
      PMF.pure_bind, evalA_iset0]
    congr 1
    apply AS_eq
    · rfl
    · funext r
      simp only [phi, Function.update_apply]
      split_ifs <;> simp_all
    · rfl
  | some Q =>
    rw [if_neg (by
      simp only [phi, Option.isSome_some, if_true]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self,
        Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), h0]
      norm_num), evalA_skip, PMF.pure_bind, evalA_iset0]
    congr 1
    apply AS_eq
    · rfl
    · funext r
      simp only [phi, Function.update_apply]
      split_ifs <;> simp_all
    · rfl
end ZamirInversion581.Mult.ZI.FOP
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace ZamirInversion581.Mult.ZI.FOP
open ZamirInversion581.Mult ZamirInversion581.Mult.HL ZamirInversion581.Mult.ZI Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem bodyP_wI (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (sB sC sD : ℕ) :
    (bodyP inv sB sC sD).wI ⊆ Finset.Ico 100 130 ∪ {135, 137} := by
  have hS1 : Finset.Ico 100 130 ⊆ Finset.Ico 100 130 ∪ {135, 137} := Finset.subset_union_left
  have hS3 : Finset.Ico 100 120 ⊆ Finset.Ico 100 130 ∪ {135, 137} := I12.trans hS1
  have hS2 : insert 137 (Finset.Ico 100 125) ⊆ Finset.Ico 100 130 ∪ {135, 137} := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_Ico] at hy
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
  simp only [bodyP, trialChk, Stmt.wI, insWI, Finset.union_subset_iff]
  repeat' with_reducible apply And.intro
  all_goals first
    | with_reducible exact (schurB_wI I J ly T inv cost hinv sB sC).trans hS1
    | with_reducible exact (checkB_wI _ _ _ _ _ _).trans hS2
    | with_reducible exact (copyB_wI _ _ _ _).trans hS3
    | with_reducible exact (zeroB_wI _ _ _).trans hS3
    | exact Finset.empty_subset _
    | (intro y hy; simp only [Finset.mem_singleton] at hy; subst hy; decide)
theorem bodyP_notin (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (sB sC sD : ℕ) (x : ℕ)
    (hx : x < 100 ∨ (130 ≤ x ∧ x ≠ 135 ∧ x ≠ 137)) : x ∉ (bodyP inv sB sC sD).wI := by
  intro h
  have := bodyP_wI I J ly T inv cost hinv sB sC sD h
  simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at this
  omega
theorem pairP_wI (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (sB sC sD : ℕ) :
    (pairP inv sB sC sD).wI ⊆ Finset.Ico 100 140 := by
  have hb := bodyP_wI I J ly T inv cost hinv sB sC sD
  have hz := zeroB_wI (F := F) rN rN sD
  intro x hx
  simp only [pairP, Stmt.wI, insWI, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty, or_false] at hx
  simp only [Finset.mem_Ico]
  rcases hx with (h | h) | h | h | h
  · omega
  · have := hb h
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at this
    omega
  · omega
  · have := hz h; simp only [Finset.mem_Ico] at this; omega
  · omega
theorem pairP_wf (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (sB sC sD : ℕ) (hsB : sB ∈ constRegs)
    (hsC : sC ∈ constRegs) (hsD : sD ∈ constRegs) : (pairP inv sB sC sD).WF := by
  have hpB := fop_cr_lt hsB
  have hpC := fop_cr_lt hsC
  have hpD := fop_cr_lt hsD
  refine ⟨⟨by decide, bodyP_notin I J ly T inv cost hinv sB sC sD 136 (by omega),
    bodyP_notin I J ly T inv cost hinv sB sC sD rL (by decide), ?_⟩, rfl, ⟨zeroB_wf _ _ _ ⟨by decide,
    by decide, hpD⟩, trivial⟩, rfl⟩
  refine ⟨⟨schurB_wf I J ly T inv cost hinv sB sC hsB hsC,
    checkB_wf _ _ _ _ _ _ ⟨by decide, by decide, hpB, hpC, by decide⟩ ⟨by norm_num, by norm_num⟩,
    ⟨⟨copyB_wf _ _ _ _ ⟨by decide, by decide, by decide, hpD⟩, rfl⟩, trivial⟩, rfl,
    zeroB_wf _ _ _ ⟨by decide, by decide, by decide⟩⟩, trivial⟩
theorem pairP_okC (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (sB sC sD : ℕ) :
    (pairP inv sB sC sD).OkC constRegs := by
  have n135 : (135 : ℕ) ∉ constRegs := by simp [constRegs]
  have n136 : (136 : ℕ) ∉ constRegs := by simp [constRegs]
  have n137 : (137 : ℕ) ∉ constRegs := by simp [constRegs]
  have hins : ∀ d : ℕ, d ∉ constRegs → (Stmt.ins (F := F) (Instr.iset0 d)).OkC constRegs := by
    intro d hd
    refine ⟨?_, ?_⟩
    · intro r hr; simp only [insWI, Finset.mem_singleton] at hr; subst hr; exact hd
    · intro r a c h; cases h
  have hinc : (Stmt.ins (F := F) (Instr.iinc 135)).OkC constRegs := by
    refine ⟨?_, ?_⟩
    · intro r hr; simp only [insWI, Finset.mem_singleton] at hr; subst hr; exact n135
    · intro r a c h; cases h
  refine ⟨⟨cr_rL, n136, ?_⟩, hins 136 n136, ⟨zeroB_okC _ _ _ _ cr_lt' cr_rN cr_rN, trivial⟩,
    hins 135 n135⟩
  refine ⟨⟨schurB_okC I J ly T inv cost hinv sB sC,
    checkB_okC _ _ _ _ _ _ cr_rN cr_rDO ⟨by norm_num, by norm_num⟩,
    ⟨⟨copyB_okC _ _ _ _ _ cr_lt' cr_rN cr_rN, hinc⟩, trivial⟩, hins 137 n137,
    zeroB_okC _ _ _ _ cr_lt' cr_rN cr_rN⟩, trivial⟩
theorem pairP_tub (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (hc : ∀ m, 0 ≤ cost m) (sB sC sD : ℕ) :
    (pairP inv sB sC sD).tub T ly.env ≤
      ((ly.L : ℝ) + 1) * (4 * cost ly.n + 2 * cost (2 * ly.n) +
        100000 * ((ly.dO : ℝ) + 1) * ((ly.n : ℝ) + 1) ^ 2) := by
  have hS := schurB_tub I J ly T inv cost hinv sB sC
  have hK := checkB_tub (F := F) ly rN rDO sB sC (rB 27) 137 T cr_rN cr_rDO
  have hcp := copyB_tub (F := F) rN rN (rB 27) sD T ly.env
  have hz := zeroB_tub (F := F) rN rN (rB 27) T ly.env
  have hz' := zeroB_tub (F := F) rN rN sD T ly.env
  simp only [env_rN, env_rDO] at hK hcp hz hz'
  have c1 := hc ly.n
  have c2 := hc (2 * ly.n)
  have hn0 : (0 : ℝ) ≤ ly.n := by positivity
  have hd0 : (0 : ℝ) ≤ ly.dO := by positivity
  have hL0 : (0 : ℝ) ≤ ly.L := by positivity
  set K : ℝ := 4 * cost ly.n + 2 * cost (2 * ly.n) + 100000 * ((ly.dO : ℝ) + 1) * ((ly.n : ℝ) + 1) ^ 2
    with hKdef
  have hP : ((ly.n : ℝ) + 1) ^ 2 ≤ ((ly.dO : ℝ) + 1) * ((ly.n : ℝ) + 1) ^ 2 := by
    nlinarith [sq_nonneg ((ly.n : ℝ) + 1)]
  have hone : (1 : ℝ) ≤ ((ly.n : ℝ) + 1) ^ 2 := by nlinarith
  have htr : (trialChk inv sB sC sD).tub T ly.env + 5 ≤ K := by
    simp only [trialChk, Stmt.tub]
    have : max ((copyB (F := F) rN rN (rB 27) sD).tub T ly.env + 1) 0 ≤
        20 * ((ly.n : ℝ) + 1) * ((ly.n : ℝ) + 1) + 1 := by
      apply max_le (by linarith) (by positivity)
    nlinarith
  have hbody : (bodyP inv sB sC sD).tub T ly.env + 3 ≤ K := by
    simp only [bodyP, Stmt.tub]
    have : max ((trialChk inv sB sC sD).tub T ly.env) 0 ≤ K - 5 := by
      apply max_le (by linarith); nlinarith
    linarith
  simp only [pairP, Stmt.tub, env_rL]
  have hzm : max ((zeroB (F := F) rN rN sD).tub T ly.env) 0 ≤ 20 * ((ly.n : ℝ) + 1) * ((ly.n : ℝ) + 1) :=
    max_le hz' (by positivity)
  have hK0 : 20 * ((ly.n : ℝ) + 1) * ((ly.n : ℝ) + 1) + 10 ≤ K := by nlinarith
  have := mul_le_mul_of_nonneg_left hbody hL0
  nlinarith
end ZamirInversion581.Mult.ZI.FOP
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def pairRegions : List ℕ := List.range' 1 27
noncomputable def pairCost (ly : Lay) (cost : ℕ → ℝ) : ℝ :=
  ((ly.L : ℝ) + 1) * (4 * cost ly.n + 2 * cost (2 * ly.n) + 100000 * ((ly.dO : ℝ) + 1) * ((ly.n : ℝ) + 1) ^ 2)
noncomputable def pairB (inv : ℕ → ℕ → ℕ → Stmt F) (sB sC sD : ℕ) : Stmt F := FOP.pairP inv sB sC sD
theorem mem_pairRegions {k : ℕ} : k ∈ pairRegions ↔ 1 ≤ k ∧ k < 28 := by
  simp only [pairRegions, List.mem_range'_1] <;> omega
theorem pairB_spec_amp (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost)
    (sB sC sD : ℕ) (hsB : sB ∈ constRegs) (hsC : sC ∈ constRegs) (hsD : sD ∈ constRegs)
    (st : AS F) (bB bC bD : ℤ) (hL : LayOK ly st) (hT : TZ 100 140 st)
    (hR : ∀ k ∈ pairRegions, RZ ly k st) (hA : RZ ly 38 st ∧ RZ ly 39 st)
    (hB : st.ireg sB = bB) (hC : st.ireg sC = bC) (hD : st.ireg sD = bD)
    (hoB : Outside ly bB (ly.n * ly.n) pairRegions) (hoC : Outside ly bC (ly.n * ly.n) pairRegions)
    (hoD : Outside ly bD (ly.n * ly.n) pairRegions) :
    evalA I (pairB inv sB sC sD) st =
      (pairProc J ly.n ly.L ly.dO (rd ly.n ly.n st.mem bB) (rd ly.n ly.n st.mem bC)).map
        fun Q => { st with mem := wr ly.n ly.n st.mem bD Q } :=
  FOP.pairP_spec I J ly T inv cost hinv st sB sC sD bB bC bD
    { hL := hL, hT := hT, hR := fun k h1 h2 => hR k (mem_pairRegions.2 ⟨h1, h2⟩), hA := hA,
      hsB := hsB, hsC := hsC, hsD := hsD, hB := hB, hC := hC, hD := hD,
      oB := fun k h1 h2 => hoB k (mem_pairRegions.2 ⟨h1, h2⟩),
      oC := fun k h1 h2 => hoC k (mem_pairRegions.2 ⟨h1, h2⟩),
      oD := fun k h1 h2 => hoD k (mem_pairRegions.2 ⟨h1, h2⟩) }
theorem pairB_spec (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (hn : 1 ≤ ly.n)
    (sB sC sD : ℕ) (hsB : sB ∈ constRegs) (hsC : sC ∈ constRegs) (hsD : sD ∈ constRegs)
    (st : AS F) (bB bC bD : ℤ) (hL : LayOK ly st) (hT : TZ 100 140 st)
    (hR : ∀ k ∈ pairRegions, RZ ly k st) (hA : RZ ly 38 st ∧ RZ ly 39 st)
    (hB : st.ireg sB = bB) (hC : st.ireg sC = bC) (hD : st.ireg sD = bD)
    (hoB : Outside ly bB (ly.n * ly.n) pairRegions) (hoC : Outside ly bC (ly.n * ly.n) pairRegions)
    (hoD : Outside ly bD (ly.n * ly.n) pairRegions)
    (hdB : Disj bB (ly.n * ly.n) bD (ly.n * ly.n)) (hdC : Disj bC (ly.n * ly.n) bD (ly.n * ly.n)) :
    evalA I (pairB inv sB sC sD) st =
      (pairProc J ly.n ly.L ly.dO (rd ly.n ly.n st.mem bB) (rd ly.n ly.n st.mem bC)).map
        fun Q => { st with mem := wr ly.n ly.n st.mem bD Q } := by
  exact pairB_spec_amp I J ly T inv cost hinv sB sC sD hsB hsC hsD st bB bC bD hL hT hR hA hB hC hD
    hoB hoC hoD
theorem pairB_wf (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost)
    (sB sC sD : ℕ) (hsB : sB ∈ constRegs) (hsC : sC ∈ constRegs) (hsD : sD ∈ constRegs) :
    (pairB inv sB sC sD).WF :=
  FOP.pairP_wf I J ly T inv cost hinv sB sC sD hsB hsC hsD
theorem pairB_wI (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (sB sC sD : ℕ) :
    (pairB inv sB sC sD).wI ⊆ Finset.Ico 100 140 :=
  FOP.pairP_wI I J ly T inv cost hinv sB sC sD
theorem pairB_okC (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost)
    (sB sC sD : ℕ) (hsB : sB ∈ constRegs) (hsC : sC ∈ constRegs) (hsD : sD ∈ constRegs) :
    (pairB inv sB sC sD).OkC constRegs :=
  FOP.pairP_okC I J ly T inv cost hinv sB sC sD
theorem pairB_tub (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (hc : ∀ m, 0 ≤ cost m)
    (sB sC sD : ℕ) (hsB : sB ∈ constRegs) (hsC : sC ∈ constRegs) (hsD : sD ∈ constRegs) :
    (pairB inv sB sC sD).tub T ly.env ≤ pairCost ly cost :=
  FOP.pairP_tub I J ly T inv cost hinv hc sB sC sD
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI.FOT
open ZamirInversion581.Mult ZamirInversion581.Mult.HL
variable {F : Type*}
def blk (ly : Lay) (g : ℕ) : ℤ := (g : ℤ) * (ly.Z : ℤ)
def InB (a b : ℕ) (base x : ℤ) : Prop := ∃ p : Fin a × Fin b, base + (b : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = x
theorem wr_notInB (a b : ℕ) (mem : ℤ → F) (base : ℤ) (M : Matrix (Fin a) (Fin b) F) (x : ℤ)
    (h : ¬ InB a b base x) : wr a b mem base M x = mem x := by
  have h' : ¬ ∃ p : Fin a × Fin b, base + (b : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = x := h
  simp only [wr, dif_neg h']
theorem InB_range {a b : ℕ} {base x : ℤ} (h : InB a b base x) : base ≤ x ∧ x < base + (a : ℤ) * b := by
  obtain ⟨p, rfl⟩ := h; exact addr_range base p.1 p.2
theorem wr_congr_pt (a b : ℕ) (m m' : ℤ → F) (base : ℤ) (M : Matrix (Fin a) (Fin b) F) (x : ℤ)
    (h : m x = m' x) : wr a b m base M x = wr a b m' base M x := by
  by_cases hx : InB a b base x
  · obtain ⟨p, rfl⟩ := hx; rw [wr_addr, wr_addr]
  · rw [wr_notInB _ _ _ _ _ _ hx, wr_notInB _ _ _ _ _ _ hx, h]
theorem Z_nonneg (ly : Lay) : (0 : ℤ) ≤ ly.Z := by positivity
theorem nn_le_Z (ly : Lay) : ((ly.n : ℤ) * ly.n) + ((ly.n : ℤ) * ly.n) ≤ ly.Z := by
  have : ((ly.Z : ℕ) : ℤ) = (2 * (ly.n : ℤ) + ly.r) ^ 2 := by simp [Lay.Z]
  rw [this]; have : (0 : ℤ) ≤ ly.r := by positivity
  have : (0 : ℤ) ≤ ly.n := by positivity
  nlinarith
theorem nn_nonneg (ly : Lay) : (0 : ℤ) ≤ (ly.n : ℤ) * ly.n := by positivity
theorem blk_mono (ly : Lay) {g g' : ℕ} (h : g + 1 ≤ g') : blk ly g + ly.Z ≤ blk ly g' := by
  unfold blk
  have h' : ((g : ℤ) + 1) ≤ g' := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_right h' (Z_nonneg ly)
  linarith
theorem blk_nonneg (ly : Lay) (g : ℕ) : 0 ≤ blk ly g := by unfold blk; positivity
theorem disj_blk (ly : Lay) {g g' : ℕ} (h : g ≠ g') :
    Disj (blk ly g) (ly.n * ly.n) (blk ly g') (ly.n * ly.n) := by
  have hz := nn_le_Z ly
  have hn := nn_nonneg ly
  unfold Disj; push_cast
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left; have := blk_mono ly h; linarith
  · right; have := blk_mono ly h; linarith
theorem disj_lo (ly : Lay) {b : ℤ} (hb : b + (ly.n : ℤ) * ly.n ≤ ly.Z) {g : ℕ} (hg : 1 ≤ g) :
    Disj b (ly.n * ly.n) (blk ly g) (ly.n * ly.n) := by
  unfold Disj; push_cast; left
  have := blk_mono ly (g := 0) hg; simp [blk] at this; unfold blk; linarith
theorem disj_lo' (ly : Lay) {b : ℤ} (hb : b + (ly.n : ℤ) * ly.n ≤ ly.Z) {g : ℕ} (hg : 1 ≤ g) :
    Disj (blk ly g) (ly.n * ly.n) b (ly.n * ly.n) := by
  have := disj_lo ly hb hg; unfold Disj at *; omega
theorem outside_hi (ly : Lay) (g : ℕ) (ks : List ℕ) (hks : ∀ k ∈ ks, k < g) :
    Outside ly (blk ly g) (ly.n * ly.n) ks := by
  intro k hk
  unfold Disj; right
  have := blk_mono ly (hks k hk)
  unfold blk at *; linarith
theorem outside_lo (ly : Lay) {b : ℤ} (hb : b + (ly.n : ℤ) * ly.n ≤ ly.Z) (ks : List ℕ)
    (hks : ∀ k ∈ ks, 1 ≤ k) : Outside ly b (ly.n * ly.n) ks := by
  intro k hk
  unfold Disj; left; push_cast
  have := blk_mono ly (g := 0) (hks k hk); simp [blk] at this; linarith
def myRegs : List ℕ := [28, 29, 30, 31, 32, 33, 34, 35, 36, 37]
theorem myRegs_ge {g : ℕ} (hg : g ∈ myRegs) : 28 ≤ g ∧ g < 38 := by
  simp only [myRegs, List.mem_cons, List.not_mem_nil, or_false] at hg; omega
def MS (ly : Lay) (m0 m : ℤ → F) (v : ℕ → Matrix (Fin ly.n) (Fin ly.n) F) : Prop :=
  (∀ x, (∀ g ∈ myRegs, ¬ InB ly.n ly.n (blk ly g) x) → m x = m0 x) ∧
  ∀ g ∈ myRegs, rd ly.n ly.n m (blk ly g) = v g
theorem MS_wr {ly : Lay} {m0 m : ℤ → F} {v : ℕ → Matrix (Fin ly.n) (Fin ly.n) F} (h : MS ly m0 m v)
    {g : ℕ} (hg : g ∈ myRegs) (M : Matrix (Fin ly.n) (Fin ly.n) F) :
    MS ly m0 (wr ly.n ly.n m (blk ly g) M) (Function.update v g M) := by
  constructor
  · intro x hx
    rw [wr_notInB _ _ _ _ _ _ (hx g hg)]; exact h.1 x hx
  · intro g' hg'
    by_cases e : g' = g
    · subst e; rw [rd_wr_same, Function.update_self]
    · rw [rd_wr_disj _ _ _ _ _ _ _ _ (disj_blk ly e), Function.update_of_ne e]; exact h.2 g' hg'
theorem MS_init {ly : Lay} (σ : AS F) [Zero F] (hR : ∀ g ∈ myRegs, RZ ly g σ) :
    MS ly σ.mem σ.mem (fun _ => 0) := by
  refine ⟨fun _ _ => rfl, fun g hg => ?_⟩
  funext i j
  have hr := addr_range (blk ly g) i j
  have hm := blk_mono ly (g := g) (le_refl _)
  have hz := nn_le_Z ly
  have hn := nn_nonneg ly
  apply hR g hg
  · unfold blk at *; push_cast at *; linarith
  · unfold blk at *; push_cast at *; linarith
theorem MS_low {ly : Lay} {m0 m : ℤ → F} {v : ℕ → Matrix (Fin ly.n) (Fin ly.n) F} (h : MS ly m0 m v)
    {b : ℤ} (hb0 : 0 ≤ b) (hb : b + (ly.n : ℤ) * ly.n ≤ ly.Z) :
    rd ly.n ly.n m b = rd ly.n ly.n m0 b := by
  apply rd_congr
  intro x h1 h2
  apply h.1 x
  intro g hg hin
  have := InB_range hin
  have h28 := (myRegs_ge hg).1
  have hm := blk_mono ly (g := 0) (g' := g) (by omega)
  simp [blk] at hm
  unfold blk at this; push_cast at this h2; linarith
theorem MS_RZ {ly : Lay} [Zero F] {σ : AS F} {m : ℤ → F} {v : ℕ → Matrix (Fin ly.n) (Fin ly.n) F}
    (h : MS ly σ.mem m v) {k : ℕ} (hk : k < 28) (hR : RZ ly k σ) : RZ ly k { σ with mem := m } := by
  intro x h1 h2
  show m x = 0
  rw [h.1 x]
  · exact hR x h1 h2
  intro g hg hin
  have := InB_range hin
  have h28 := (myRegs_ge hg).1
  have hm := blk_mono ly (g := k) (g' := g) (by omega)
  unfold blk at this hm; push_cast at this hm; linarith
theorem MS_RZ_hi {ly : Lay} [Zero F] {σ : AS F} {m : ℤ → F} {v : ℕ → Matrix (Fin ly.n) (Fin ly.n) F}
    (h : MS ly σ.mem m v) {k : ℕ} (hk : 38 ≤ k) (hR : RZ ly k σ) : RZ ly k { σ with mem := m } := by
  intro x h1 h2
  show m x = 0
  rw [h.1 x]
  · exact hR x h1 h2
  intro g hg hin
  have := InB_range hin
  have h38 := (myRegs_ge hg).2
  have hm := blk_mono ly (g := g) (g' := k) (by omega)
  have hz := nn_le_Z ly
  have hn : (0 : ℤ) ≤ (ly.n : ℤ) * ly.n := by positivity
  unfold blk at this hm; push_cast at this hm; linarith
theorem MS_final {ly : Lay} [Zero F] {σ : AS F} {m : ℤ → F} {v : ℕ → Matrix (Fin ly.n) (Fin ly.n) F}
    (h : MS ly σ.mem m v) (hv : ∀ g ∈ myRegs, g ≠ 37 → v g = 0) (hR : ∀ g ∈ myRegs, RZ ly g σ) :
    m = wr ly.n ly.n σ.mem (blk ly 37) (v 37) := by
  funext x
  by_cases hx : ∃ g ∈ myRegs, InB ly.n ly.n (blk ly g) x
  · obtain ⟨g, hg, p, rfl⟩ := hx
    have hv' := congrFun (congrFun (h.2 g hg) p.1) p.2
    simp only [rd] at hv'
    rw [hv']
    by_cases e : g = 37
    · subst e; rw [wr_addr]
    · rw [hv g hg e, wr_out]
      · have hr := addr_range (blk ly g) p.1 p.2
        have hm := blk_mono ly (g := g) (le_refl _)
        have hz := nn_le_Z ly
        have hn := nn_nonneg ly
        symm
        apply hR g hg
        · unfold blk at *; push_cast at *; linarith
        · unfold blk at *; push_cast at *; linarith
      · have hr := addr_range (blk ly g) p.1 p.2
        have hd := disj_blk ly e
        unfold Disj at hd; push_cast at hd hr
        rcases hd with hd | hd
        · left; linarith
        · right
          have := nn_nonneg ly
          linarith
  · push Not at hx
    rw [h.1 x hx, wr_notInB _ _ _ _ _ _ (hx 37 (by simp [myRegs]))]
theorem wr_zero_self {ly : Lay} [Zero F] {σ : AS F} (hR : ∀ g ∈ myRegs, RZ ly g σ) :
    wr ly.n ly.n σ.mem (blk ly 37) 0 = σ.mem :=
  (MS_final (MS_init σ hR) (fun _ _ _ => rfl) hR).symm
theorem ireg_rB {ly : Lay} {σ : AS F} (hL : LayOK ly σ) {g : ℕ} (hg : g < 40) :
    σ.ireg (rB g) = blk ly g := by
  rw [hL.get _ (mem_constRegs_rB g hg), env_rB ly g hg]; unfold blk; push_cast; rfl
end ZamirInversion581.Mult.ZI.FOT
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace ZamirInversion581.Mult.ZI.FOT
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem evalA_seq' (I : InversionOracle F) (s t : Stmt F) (a : AS F) :
    evalA I (.seq s t) a = (evalA I s a).bind (evalA I t) := rfl
theorem evalA_ifLe' (I : InversionOracle F) (x y : ℕ) (s t : Stmt F) (a : AS F) :
    evalA I (.ifLe x y s t) a = if a.ireg x ≤ a.ireg y then evalA I s a else evalA I t a := rfl
theorem TZ_mono {lo hi lo' hi' : ℕ} {σ : AS F} (h : TZ lo hi σ) (h1 : lo ≤ lo') (h2 : hi' ≤ hi) :
    TZ lo' hi' σ := fun x a b => h x (by omega) (by omega)
section regs
variable {ly : Lay} {σ : AS F}
theorem ireg_N (hL : LayOK ly σ) : σ.ireg rN = ly.n := by
  rw [hL.get rN (by simp [constRegs, rN, rZero, rNN, rDF, rOne, rA])]; simp
theorem ireg_Zero (hL : LayOK ly σ) : σ.ireg rZero = 0 := by
  rw [hL.get rZero (by simp [constRegs, rN, rZero, rNN, rDF, rOne, rA])]; simp
theorem ireg_NN (hL : LayOK ly σ) : σ.ireg rNN = (ly.n : ℤ) * ly.n := by
  rw [hL.get rNN (by simp [constRegs, rN, rZero, rNN, rDF, rOne, rA])]; simp
theorem ireg_DF (hL : LayOK ly σ) : σ.ireg rDF = ly.dF := by
  rw [hL.get rDF (by simp [constRegs, rN, rZero, rNN, rDF, rOne, rA])]; simp
theorem ireg_One (hL : LayOK ly σ) : σ.ireg rOne = 1 := by
  rw [hL.get rOne (by simp [constRegs, rN, rZero, rNN, rDF, rOne, rA])]; simp
theorem ireg_A (hL : LayOK ly σ) : σ.ireg rA = ly.A := by
  rw [hL.get rA (by simp [constRegs, rN, rZero, rNN, rDF, rOne, rA])]; simp
end regs
theorem lt100_rB {g : ℕ} (hg : g < 40) : rB g < 100 := by unfold rB; omega
theorem hlo0 (ly : Lay) : (0 : ℤ) + (ly.n : ℤ) * ly.n ≤ ly.Z := by
  have := nn_le_Z ly; have := nn_nonneg ly; linarith
theorem hlo1 (ly : Lay) : (ly.n : ℤ) * ly.n + (ly.n : ℤ) * ly.n ≤ ly.Z := nn_le_Z ly
section steps
variable (I : InversionOracle F) {ly : Lay} {σ : AS F}
theorem sample_step (hL : LayOK ly σ) (hT : TZ 100 120 σ) (g : ℕ) (hg : g < 40) (m : ℤ → F) :
    evalA I (sampleB rN rN (rB g)) { σ with mem := m } =
      (unifM ly.n ly.n).map fun M => { σ with mem := wr ly.n ly.n m (blk ly g) M } := by
  rw [sampleB_spec I rN rN (rB g) ⟨by decide, by decide, lt100_rB hg⟩ { σ with mem := m } ly.n ly.n
    (blk ly g) (ireg_N hL) (ireg_N hL) (ireg_rB hL hg) hT]
theorem add_step (hL : LayOK ly σ) (hT : TZ 100 120 σ) (r1 r2 rd' : ℕ)
    (hp : r1 < 100 ∧ r2 < 100 ∧ rd' < 100) (b1 b2 bd : ℤ) (h1 : σ.ireg r1 = b1) (h2 : σ.ireg r2 = b2)
    (hd : σ.ireg rd' = bd) (hd1 : Disj b1 (ly.n * ly.n) bd (ly.n * ly.n))
    (hd2 : Disj b2 (ly.n * ly.n) bd (ly.n * ly.n)) (m : ℤ → F) :
    evalA I (addB rN rN r1 r2 rd') { σ with mem := m } =
      PMF.pure { σ with mem := wr ly.n ly.n m bd (rd ly.n ly.n m b1 + rd ly.n ly.n m b2) } := by
  rw [addB_spec I rN rN r1 r2 rd' ⟨by decide, by decide, hp.1, hp.2.1, hp.2.2⟩ { σ with mem := m }
    ly.n ly.n b1 b2 bd (ireg_N hL) (ireg_N hL) h1 h2 hd hT hd1 hd2]
theorem sub_step (hL : LayOK ly σ) (hT : TZ 100 120 σ) (r1 r2 rd' : ℕ)
    (hp : r1 < 100 ∧ r2 < 100 ∧ rd' < 100) (b1 b2 bd : ℤ) (h1 : σ.ireg r1 = b1) (h2 : σ.ireg r2 = b2)
    (hd : σ.ireg rd' = bd) (hd1 : Disj b1 (ly.n * ly.n) bd (ly.n * ly.n))
    (hd2 : Disj b2 (ly.n * ly.n) bd (ly.n * ly.n)) (m : ℤ → F) :
    evalA I (subB rN rN r1 r2 rd') { σ with mem := m } =
      PMF.pure { σ with mem := wr ly.n ly.n m bd (rd ly.n ly.n m b1 - rd ly.n ly.n m b2) } := by
  rw [subB_spec I rN rN r1 r2 rd' ⟨by decide, by decide, hp.1, hp.2.1, hp.2.2⟩ { σ with mem := m }
    ly.n ly.n b1 b2 bd (ireg_N hL) (ireg_N hL) h1 h2 hd hT hd1 hd2]
theorem copy_step (hL : LayOK ly σ) (hT : TZ 100 120 σ) (g1 gd : ℕ) (hg1 : g1 < 40) (hgd : gd < 40)
    (hne : g1 ≠ gd) (m : ℤ → F) :
    evalA I (copyB rN rN (rB g1) (rB gd)) { σ with mem := m } =
      PMF.pure { σ with mem := wr ly.n ly.n m (blk ly gd) (rd ly.n ly.n m (blk ly g1)) } := by
  rw [copyB_spec I rN rN (rB g1) (rB gd) ⟨by decide, by decide, lt100_rB hg1, lt100_rB hgd⟩
    { σ with mem := m } ly.n ly.n (blk ly g1) (blk ly gd) (ireg_N hL) (ireg_N hL) (ireg_rB hL hg1)
    (ireg_rB hL hgd) hT (disj_blk ly hne)]
theorem zero_step (hL : LayOK ly σ) (hT : TZ 100 120 σ) (g : ℕ) (hg : g < 40) (m : ℤ → F) :
    evalA I (zeroB rN rN (rB g)) { σ with mem := m } =
      PMF.pure { σ with mem := wr ly.n ly.n m (blk ly g) 0 } := by
  rw [zeroB_spec I rN rN (rB g) ⟨by decide, by decide, lt100_rB hg⟩ { σ with mem := m } ly.n ly.n
    (blk ly g) (ireg_N hL) (ireg_N hL) (ireg_rB hL hg) hT]
theorem pairRegions_bd {k : ℕ} (hk : k ∈ pairRegions) : 1 ≤ k ∧ k < 28 := by
  simp only [pairRegions, List.mem_range'_1] at hk; omega
theorem chkRegions_bd {k : ℕ} (hk : k ∈ chkRegions) : 1 ≤ k ∧ k < 28 := by
  simp only [chkRegions, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
theorem pair_step (J : InversionOracle F) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (hn : 1 ≤ ly.n)
    (hL : LayOK ly σ) (hT : TZ 100 140 σ) (hR : ∀ k, 1 ≤ k → k < 28 → RZ ly k σ)
    (hA : RZ ly 38 σ ∧ RZ ly 39 σ)
    (g1 g2 gd : ℕ) (hg1 : g1 ∈ myRegs) (hg2 : g2 ∈ myRegs) (hgd : gd ∈ myRegs)
    (hd1 : g1 ≠ gd) (hd2 : g2 ≠ gd) (m : ℤ → F) (v : ℕ → Matrix (Fin ly.n) (Fin ly.n) F)
    (hMS : MS ly σ.mem m v) :
    evalA I (pairB inv (rB g1) (rB g2) (rB gd)) { σ with mem := m } =
      (pairProc J ly.n ly.L ly.dO (rd ly.n ly.n m (blk ly g1)) (rd ly.n ly.n m (blk ly g2))).map
        fun Q => { σ with mem := wr ly.n ly.n m (blk ly gd) Q } := by
  have b1 := myRegs_ge hg1
  have b2 := myRegs_ge hg2
  have b3 := myRegs_ge hgd
  rw [pairB_spec I J ly T inv cost hinv hn (rB g1) (rB g2) (rB gd)
    (mem_constRegs_rB _ (by omega)) (mem_constRegs_rB _ (by omega)) (mem_constRegs_rB _ (by omega))
    { σ with mem := m } (blk ly g1) (blk ly g2) (blk ly gd) hL hT
    (fun k hk => MS_RZ hMS (pairRegions_bd hk).2 (hR k (pairRegions_bd hk).1 (pairRegions_bd hk).2))
    ⟨MS_RZ_hi hMS (by norm_num) hA.1, MS_RZ_hi hMS (by norm_num) hA.2⟩
    (ireg_rB hL (by omega)) (ireg_rB hL (by omega)) (ireg_rB hL (by omega))
    (outside_hi ly g1 _ (fun k hk => by have := pairRegions_bd hk; omega))
    (outside_hi ly g2 _ (fun k hk => by have := pairRegions_bd hk; omega))
    (outside_hi ly gd _ (fun k hk => by have := pairRegions_bd hk; omega))
    (disj_blk ly hd1) (disj_blk ly hd2)]
def fl (σ : AS F) (b : Bool) : AS F := { σ with ireg := Function.update σ.ireg 146 (if b then 1 else 0) }
theorem fl_LayOK (hL : LayOK ly σ) (b : Bool) : LayOK ly (fl σ b) := by
  intro x hx
  have : x ≠ 146 := by
    rintro rfl; simp [constRegs] at hx
  simp only [fl, Function.update_of_ne this]; exact hL x hx
theorem fl_TZ (hT : TZ 100 140 σ) (b : Bool) : TZ 100 120 (fl σ b) := by
  intro x h1 h2
  have : x ≠ 146 := by omega
  simp only [fl, Function.update_of_ne this]; exact hT x h1 (by omega)
theorem check_step (hL : LayOK ly σ) (hT : TZ 100 140 σ) (hR : ∀ k, 1 ≤ k → k < 28 → RZ ly k σ)
    (m : ℤ → F) (v : ℕ → Matrix (Fin ly.n) (Fin ly.n) F) (hMS : MS ly σ.mem m v) :
    evalA I (checkB rN rDF rZero rNN (rB 36) 146) { σ with mem := m } =
      (freiv (rd ly.n ly.n m 0) (rd ly.n ly.n m ((ly.n : ℤ) * ly.n)) (rd ly.n ly.n m (blk ly 36)) ly.dF).map
        fun b => { fl σ b with mem := m } := by
  rw [checkB_spec I ly rN rDF rZero rNN (rB 36) 146 ⟨by decide, by decide, by decide, by decide,
    lt100_rB (by norm_num)⟩ ⟨by norm_num, by norm_num⟩ { σ with mem := m } ly.n ly.dF 0
    ((ly.n : ℤ) * ly.n) (blk ly 36) hL (TZ_mono hT le_rfl (by norm_num))
    (fun k hk => MS_RZ hMS (chkRegions_bd hk).2 (hR k (chkRegions_bd hk).1 (chkRegions_bd hk).2))
    (ireg_N hL) (by omega) (ireg_DF hL) (ireg_Zero hL) (ireg_NN hL) (ireg_rB hL (by norm_num))
    (outside_lo ly (hlo0 ly) _ (fun k hk => (chkRegions_bd hk).1))
    (outside_lo ly (hlo1 ly) _ (fun k hk => (chkRegions_bd hk).1))
    (outside_hi ly 36 _ (fun k hk => by have := chkRegions_bd hk; omega))]
  rfl
end steps
noncomputable def zeroL : List ℕ → Stmt F
  | [] => .skip
  | g :: gs => .seq (zeroB rN rN (rB g)) (zeroL gs)
theorem zeroL_spec (I : InversionOracle F) (ly : Lay) (m0 : ℤ → F) :
    ∀ (gs : List ℕ), (∀ g ∈ gs, g ∈ myRegs) → ∀ (σ : AS F) (m : ℤ → F)
      (v : ℕ → Matrix (Fin ly.n) (Fin ly.n) F), LayOK ly σ → TZ 100 120 σ → MS ly m0 m v →
      ∃ m', evalA I (zeroL gs) { σ with mem := m } = PMF.pure { σ with mem := m' } ∧
        MS ly m0 m' (fun g => if g ∈ gs then 0 else v g)
  | [], _, σ, m, v, _, _, h => ⟨m, rfl, by simpa using h⟩
  | g :: gs, hgs, σ, m, v, hL, hT, h => by
    have hg := hgs g (by simp)
    obtain ⟨m', h1, h2⟩ := zeroL_spec I ly m0 gs (fun g' hg' => hgs g' (by simp [hg']))
      σ _ _ hL hT (MS_wr h hg 0)
    refine ⟨m', ?_, ?_⟩
    · rw [zeroL, evalA_seq', zero_step I hL hT g (by have := myRegs_ge hg; omega), PMF.pure_bind]
      exact h1
    · convert h2 using 1
      funext g'
      by_cases e : g' = g
      · subst e; simp
      · simp [e]
theorem zeroL_wf (gs : List ℕ) (hgs : ∀ g ∈ gs, g < 40) : (zeroL (F := F) gs).WF := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    exact ⟨zeroB_wf _ _ _ ⟨by decide, by decide, lt100_rB (hgs g (by simp))⟩,
      ih (fun g' hg' => hgs g' (by simp [hg']))⟩
theorem zeroL_wI (gs : List ℕ) : (zeroL (F := F) gs).wI ⊆ Finset.Ico 100 120 := by
  induction gs with
  | nil => simp [zeroL, Stmt.wI]
  | cons g gs ih =>
    simp only [zeroL, Stmt.wI, Finset.union_subset_iff]
    exact ⟨zeroB_wI _ _ _, ih⟩
theorem constRegs_lt (x : ℕ) (hx : x ∈ constRegs) : x < 100 := by
  simp [constRegs] at hx; omega
theorem rN_mem : rN ∈ constRegs := by simp [constRegs, rN]
theorem zeroL_okC (gs : List ℕ) : (zeroL (F := F) gs).OkC constRegs := by
  induction gs with
  | nil => trivial
  | cons g gs ih => exact ⟨zeroB_okC _ _ _ _ constRegs_lt rN_mem rN_mem, ih⟩
theorem zeroL_tub (T : ℕ → ℝ) (env : ℕ → ℕ) (gs : List ℕ) :
    (zeroL (F := F) gs).tub T env ≤ gs.length * (20 * ((env rN : ℝ) + 1) * ((env rN : ℝ) + 1)) := by
  induction gs with
  | nil => simp [zeroL, Stmt.tub]
  | cons g gs ih =>
    simp only [zeroL, Stmt.tub, List.length_cons]
    have := zeroB_tub (F := F) rN rN (rB g) T env
    push_cast; linarith
end ZamirInversion581.Mult.ZI.FOT
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
namespace ZamirInversion581.Mult.ZI.FOT
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def zRegs : List ℕ := [28, 29, 30, 31, 32, 33, 34, 35, 36]
noncomputable def attB (inv : ℕ → ℕ → ℕ → Stmt F) : Stmt F :=
  .seq (sampleB rN rN (rB 32)) <| .seq (sampleB rN rN (rB 33)) <|
  .seq (addB rN rN rZero (rB 32) (rB 34)) <| .seq (addB rN rN rNN (rB 33) (rB 35)) <|
  .seq (pairB inv (rB 34) (rB 35) (rB 28)) <| .seq (pairB inv (rB 34) (rB 33) (rB 29)) <|
  .seq (pairB inv (rB 32) (rB 35) (rB 30)) <| .seq (pairB inv (rB 32) (rB 33) (rB 31)) <|
  .seq (subB rN rN (rB 28) (rB 29) (rB 36)) <| .seq (subB rN rN (rB 36) (rB 30) (rB 28)) <|
  .seq (addB rN rN (rB 28) (rB 31) (rB 36)) <|
  .seq (checkB rN rDF rZero rNN (rB 36) 146) <|
  .seq (.ifLe rOne 146 (copyB rN rN (rB 36) (rB 37)) .skip) (zeroL zRegs)
noncomputable def attOut (ly : Lay) (σ : AS F) : Option (Matrix (Fin ly.n) (Fin ly.n) F) → AS F
  | none => σ
  | some M => { fl σ true with mem := wr ly.n ly.n σ.mem (blk ly 37) M }
theorem zRegs_my : ∀ g ∈ zRegs, g ∈ myRegs := by decide
theorem zRegs_cover {n : ℕ} (v : ℕ → Matrix (Fin n) (Fin n) F) :
    ∀ g ∈ myRegs, g ≠ 37 → (fun g => if g ∈ zRegs then (0 : Matrix (Fin n) (Fin n) F) else v g) g = 0 := by
  intro g hg hne
  have := myRegs_ge hg
  simp only
  rw [if_pos]
  simp only [zRegs, List.mem_cons, List.not_mem_nil, or_false]; omega
theorem suffix_spec (I : InversionOracle F) (ly : Lay) (σ : AS F) (hL : LayOK ly σ)
    (hT : TZ 100 140 σ) (h146 : σ.ireg 146 = 0) (hRm : ∀ g ∈ myRegs, RZ ly g σ)
    (m : ℤ → F) (v : ℕ → Matrix (Fin ly.n) (Fin ly.n) F) (hMS : MS ly σ.mem m v) (hv37 : v 37 = 0)
    (P : Matrix (Fin ly.n) (Fin ly.n) F) (hP : v 36 = P) (b : Bool) :
    evalA I (.seq (.ifLe rOne 146 (copyB rN rN (rB 36) (rB 37)) .skip) (zeroL zRegs))
      { fl σ b with mem := m } = PMF.pure (attOut ly σ (if b then some P else none)) := by
  have e1 : (fl σ b).ireg rOne = 1 := by
    simp only [fl, Function.update_of_ne (by decide : rOne ≠ 146)]; exact ireg_One hL
  have e2 : (fl σ b).ireg 146 = if b then 1 else 0 := by simp [fl]
  rw [evalA_seq', evalA_ifLe']
  cases b
  · rw [if_neg (by show ¬ ((fl σ false).ireg rOne ≤ (fl σ false).ireg 146); rw [e1, e2]; simp)]
    show (PMF.pure _).bind _ = _
    rw [PMF.pure_bind]
    obtain ⟨m', h1, h2⟩ := zeroL_spec I ly σ.mem zRegs zRegs_my (fl σ false) m v (fl_LayOK hL _)
      (fl_TZ hT _) hMS
    rw [h1, MS_final h2 (zRegs_cover v) hRm]
    have h37 : (if 37 ∈ zRegs then (0 : Matrix (Fin ly.n) (Fin ly.n) F) else v 37) = 0 := by
      simp [zRegs, hv37]
    rw [h37, wr_zero_self hRm]
    have hi : Function.update σ.ireg 146 (if false = true then 1 else 0) = σ.ireg := by
      funext x
      by_cases e : x = 146
      · subst e; simp [h146]
      · simp [Function.update_of_ne e]
    show PMF.pure (AS.mk σ.reg (Function.update σ.ireg 146 (if false = true then 1 else 0)) σ.mem) =
      PMF.pure σ
    rw [hi]
  · rw [if_pos (by show ((fl σ true).ireg rOne ≤ (fl σ true).ireg 146); rw [e1, e2]; simp)]
    rw [copy_step I (fl_LayOK hL true) (fl_TZ hT true) 36 37 (by norm_num) (by norm_num) (by norm_num) m,
      PMF.pure_bind]
    have e36 : rd ly.n ly.n m (blk ly 36) = P := by rw [hMS.2 36 (by decide), hP]
    rw [e36]
    obtain ⟨m', h1, h2⟩ := zeroL_spec I ly σ.mem zRegs zRegs_my (fl σ true) _ _ (fl_LayOK hL _)
      (fl_TZ hT _) (MS_wr hMS (g := 37) (by decide) P)
    rw [h1, MS_final h2 (zRegs_cover _) hRm]
    have h37 : (if 37 ∈ zRegs then (0 : Matrix (Fin ly.n) (Fin ly.n) F) else
        Function.update v 37 P 37) = P := by
      simp [zRegs]
    rw [h37]
    rfl
theorem attB_spec (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (hn : 1 ≤ ly.n)
    (σ : AS F) (hL : LayOK ly σ) (hT : TZ 100 140 σ) (h146 : σ.ireg 146 = 0)
    (hR : ∀ k, 1 ≤ k → k < 40 → RZ ly k σ) :
    evalA I (attB inv) σ = (attempt J ly.n ly.L ly.dO ly.dF (rd ly.n ly.n σ.mem 0)
      (rd ly.n ly.n σ.mem ((ly.n : ℤ) * ly.n))).map (attOut ly σ) := by
  have hRm : ∀ g ∈ myRegs, RZ ly g σ := fun g hg =>
    hR g (by have := myRegs_ge hg; omega) (by have := myRegs_ge hg; omega)
  have hRl : ∀ k, 1 ≤ k → k < 28 → RZ ly k σ := fun k h1 h2 => hR k h1 (by omega)
  have hA38 : RZ ly 38 σ ∧ RZ ly 39 σ := ⟨hR 38 (by norm_num) (by norm_num), hR 39 (by norm_num) (by norm_num)⟩
  have hT1 : TZ 100 120 σ := TZ_mono hT le_rfl (by norm_num)
  have h0 := MS_init σ hRm
  unfold attempt attB
  rw [PMF.map_bind, evalA_seq', sampleB_spec I rN rN (rB 32) ⟨by decide, by decide, lt100_rB (by norm_num)⟩
    σ ly.n ly.n (blk ly 32) (ireg_N hL) (ireg_N hL) (ireg_rB hL (by norm_num)) hT1, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun U => ?_)
  rw [Function.comp_apply]
  have h1 := MS_wr h0 (g := 32) (by decide) U
  generalize wr ly.n ly.n σ.mem (blk ly 32) U = m1 at h1 ⊢
  rw [PMF.map_bind, evalA_seq', sample_step I hL hT1 33 (by norm_num) m1, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun V => ?_)
  rw [Function.comp_apply]
  have h2 := MS_wr h1 (g := 33) (by decide) V
  generalize wr ly.n ly.n m1 (blk ly 33) V = m2 at h2 ⊢
  have eX : rd ly.n ly.n m2 0 = rd ly.n ly.n σ.mem 0 := MS_low h2 le_rfl (hlo0 ly)
  have eU : rd ly.n ly.n m2 (blk ly 32) = U := by rw [h2.2 32 (by decide)]; simp [Function.update_apply]
  rw [evalA_seq', add_step I hL hT1 rZero (rB 32) (rB 34) ⟨by decide, lt100_rB (by norm_num),
    lt100_rB (by norm_num)⟩ 0 (blk ly 32) (blk ly 34) (ireg_Zero hL) (ireg_rB hL (by norm_num))
    (ireg_rB hL (by norm_num)) (disj_lo ly (hlo0 ly) (by norm_num)) (disj_blk ly (by norm_num)) m2,
    PMF.pure_bind, eX, eU]
  have h3 := MS_wr h2 (g := 34) (by decide) (rd ly.n ly.n σ.mem 0 + U)
  generalize wr ly.n ly.n m2 (blk ly 34) (rd ly.n ly.n σ.mem 0 + U) = m3 at h3 ⊢
  have eY : rd ly.n ly.n m3 ((ly.n : ℤ) * ly.n) = rd ly.n ly.n σ.mem ((ly.n : ℤ) * ly.n) :=
    MS_low h3 (nn_nonneg ly) (hlo1 ly)
  have eV : rd ly.n ly.n m3 (blk ly 33) = V := by rw [h3.2 33 (by decide)]; simp [Function.update_apply]
  rw [evalA_seq', add_step I hL hT1 rNN (rB 33) (rB 35) ⟨by decide, lt100_rB (by norm_num),
    lt100_rB (by norm_num)⟩ ((ly.n : ℤ) * ly.n) (blk ly 33) (blk ly 35) (ireg_NN hL)
    (ireg_rB hL (by norm_num)) (ireg_rB hL (by norm_num)) (disj_lo ly (hlo1 ly) (by norm_num))
    (disj_blk ly (by norm_num)) m3, PMF.pure_bind, eY, eV]
  have h4 := MS_wr h3 (g := 35) (by decide) (rd ly.n ly.n σ.mem ((ly.n : ℤ) * ly.n) + V)
  generalize wr ly.n ly.n m3 (blk ly 35) (rd ly.n ly.n σ.mem ((ly.n : ℤ) * ly.n) + V) = m4 at h4 ⊢
  have e34 : rd ly.n ly.n m4 (blk ly 34) = rd ly.n ly.n σ.mem 0 + U := by
    rw [h4.2 34 (by decide)]; simp [Function.update_apply]
  have e35 : rd ly.n ly.n m4 (blk ly 35) = rd ly.n ly.n σ.mem ((ly.n : ℤ) * ly.n) + V := by
    rw [h4.2 35 (by decide)]; simp [Function.update_apply]
  rw [PMF.map_bind, evalA_seq', pair_step I J T inv cost hinv hn hL hT hRl hA38 34 35 28 (by decide)
    (by decide) (by decide) (by decide) (by decide) m4 _ h4, e34, e35, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun Q1 => ?_)
  rw [Function.comp_apply]
  have h5 := MS_wr h4 (g := 28) (by decide) Q1
  generalize wr ly.n ly.n m4 (blk ly 28) Q1 = m5 at h5 ⊢
  have e34 : rd ly.n ly.n m5 (blk ly 34) = rd ly.n ly.n σ.mem 0 + U := by
    rw [h5.2 34 (by decide)]; simp [Function.update_apply]
  have e33 : rd ly.n ly.n m5 (blk ly 33) = V := by
    rw [h5.2 33 (by decide)]; simp [Function.update_apply]
  rw [PMF.map_bind, evalA_seq', pair_step I J T inv cost hinv hn hL hT hRl hA38 34 33 29 (by decide)
    (by decide) (by decide) (by decide) (by decide) m5 _ h5, e34, e33, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun Q2 => ?_)
  rw [Function.comp_apply]
  have h6 := MS_wr h5 (g := 29) (by decide) Q2
  generalize wr ly.n ly.n m5 (blk ly 29) Q2 = m6 at h6 ⊢
  have e32 : rd ly.n ly.n m6 (blk ly 32) = U := by
    rw [h6.2 32 (by decide)]; simp [Function.update_apply]
  have e35 : rd ly.n ly.n m6 (blk ly 35) = rd ly.n ly.n σ.mem ((ly.n : ℤ) * ly.n) + V := by
    rw [h6.2 35 (by decide)]; simp [Function.update_apply]
  rw [PMF.map_bind, evalA_seq', pair_step I J T inv cost hinv hn hL hT hRl hA38 32 35 30 (by decide)
    (by decide) (by decide) (by decide) (by decide) m6 _ h6, e32, e35, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun Q3 => ?_)
  rw [Function.comp_apply]
  have h7 := MS_wr h6 (g := 30) (by decide) Q3
  generalize wr ly.n ly.n m6 (blk ly 30) Q3 = m7 at h7 ⊢
  have e32 : rd ly.n ly.n m7 (blk ly 32) = U := by
    rw [h7.2 32 (by decide)]; simp [Function.update_apply]
  have e33 : rd ly.n ly.n m7 (blk ly 33) = V := by
    rw [h7.2 33 (by decide)]; simp [Function.update_apply]
  rw [PMF.map_bind, evalA_seq', pair_step I J T inv cost hinv hn hL hT hRl hA38 32 33 31 (by decide)
    (by decide) (by decide) (by decide) (by decide) m7 _ h7, e32, e33, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun Q4 => ?_)
  rw [Function.comp_apply]
  have h8 := MS_wr h7 (g := 31) (by decide) Q4
  generalize wr ly.n ly.n m7 (blk ly 31) Q4 = m8 at h8 ⊢
  have e28 : rd ly.n ly.n m8 (blk ly 28) = Q1 := by
    rw [h8.2 28 (by decide)]; simp [Function.update_apply]
  have e29 : rd ly.n ly.n m8 (blk ly 29) = Q2 := by
    rw [h8.2 29 (by decide)]; simp [Function.update_apply]
  rw [evalA_seq', sub_step I hL hT1 (rB 28) (rB 29) (rB 36) ⟨lt100_rB (by norm_num),
    lt100_rB (by norm_num), lt100_rB (by norm_num)⟩ (blk ly 28) (blk ly 29) (blk ly 36)
    (ireg_rB hL (by norm_num)) (ireg_rB hL (by norm_num)) (ireg_rB hL (by norm_num))
    (disj_blk ly (by norm_num)) (disj_blk ly (by norm_num)) m8, PMF.pure_bind, e28, e29]
  have h9 := MS_wr h8 (g := 36) (by decide) (Q1 - Q2)
  generalize wr ly.n ly.n m8 (blk ly 36) (Q1 - Q2) = m9 at h9 ⊢
  have e36 : rd ly.n ly.n m9 (blk ly 36) = Q1 - Q2 := by
    rw [h9.2 36 (by decide)]; simp [Function.update_apply]
  have e30 : rd ly.n ly.n m9 (blk ly 30) = Q3 := by
    rw [h9.2 30 (by decide)]; simp [Function.update_apply]
  rw [evalA_seq', sub_step I hL hT1 (rB 36) (rB 30) (rB 28) ⟨lt100_rB (by norm_num),
    lt100_rB (by norm_num), lt100_rB (by norm_num)⟩ (blk ly 36) (blk ly 30) (blk ly 28)
    (ireg_rB hL (by norm_num)) (ireg_rB hL (by norm_num)) (ireg_rB hL (by norm_num))
    (disj_blk ly (by norm_num)) (disj_blk ly (by norm_num)) m9, PMF.pure_bind, e36, e30]
  have h10 := MS_wr h9 (g := 28) (by decide) (Q1 - Q2 - Q3)
  generalize wr ly.n ly.n m9 (blk ly 28) (Q1 - Q2 - Q3) = m10 at h10 ⊢
  have e28 : rd ly.n ly.n m10 (blk ly 28) = Q1 - Q2 - Q3 := by
    rw [h10.2 28 (by decide)]; simp [Function.update_apply]
  have e31 : rd ly.n ly.n m10 (blk ly 31) = Q4 := by
    rw [h10.2 31 (by decide)]; simp [Function.update_apply]
  rw [evalA_seq', add_step I hL hT1 (rB 28) (rB 31) (rB 36) ⟨lt100_rB (by norm_num),
    lt100_rB (by norm_num), lt100_rB (by norm_num)⟩ (blk ly 28) (blk ly 31) (blk ly 36)
    (ireg_rB hL (by norm_num)) (ireg_rB hL (by norm_num)) (ireg_rB hL (by norm_num))
    (disj_blk ly (by norm_num)) (disj_blk ly (by norm_num)) m10, PMF.pure_bind, e28, e31]
  have h11 := MS_wr h10 (g := 36) (by decide) (Q1 - Q2 - Q3 + Q4)
  generalize wr ly.n ly.n m10 (blk ly 36) (Q1 - Q2 - Q3 + Q4) = m11 at h11 ⊢
  have eX : rd ly.n ly.n m11 0 = rd ly.n ly.n σ.mem 0 := MS_low h11 le_rfl (hlo0 ly)
  have eY : rd ly.n ly.n m11 ((ly.n : ℤ) * ly.n) = rd ly.n ly.n σ.mem ((ly.n : ℤ) * ly.n) :=
    MS_low h11 (nn_nonneg ly) (hlo1 ly)
  have e36 : rd ly.n ly.n m11 (blk ly 36) = Q1 - Q2 - Q3 + Q4 := by
    rw [h11.2 36 (by decide)]; simp [Function.update_apply]
  rw [evalA_seq', check_step I hL hT hRl m11 _ h11, eX, eY, e36, PMF.bind_map, PMF.map_comp,
    ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  rw [Function.comp_apply, suffix_spec I ly σ hL hT h146 hRm m11 _ h11
    (by simp [Function.update_apply]) (Q1 - Q2 - Q3 + Q4) (by simp [Function.update_apply]) b]
  rfl
theorem rDF_mem : rDF ∈ constRegs := by simp [constRegs, rDF]
theorem rA_mem : rA ∈ constRegs := by simp [constRegs, rA]
theorem attB_wf (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) : (attB inv).WF := by
  have hc : ∀ g, g < 40 → rB g ∈ constRegs := mem_constRegs_rB
  simp only [attB, Stmt.WF, and_true]
  exact ⟨sampleB_wf _ _ _ ⟨by decide, by decide, by decide⟩,
    sampleB_wf _ _ _ ⟨by decide, by decide, by decide⟩,
    addB_wf _ _ _ _ _ ⟨by decide, by decide, by decide, by decide, by decide⟩,
    addB_wf _ _ _ _ _ ⟨by decide, by decide, by decide, by decide, by decide⟩,
    pairB_wf I J ly T inv cost hinv _ _ _ (hc _ (by norm_num)) (hc _ (by norm_num)) (hc _ (by norm_num)),
    pairB_wf I J ly T inv cost hinv _ _ _ (hc _ (by norm_num)) (hc _ (by norm_num)) (hc _ (by norm_num)),
    pairB_wf I J ly T inv cost hinv _ _ _ (hc _ (by norm_num)) (hc _ (by norm_num)) (hc _ (by norm_num)),
    pairB_wf I J ly T inv cost hinv _ _ _ (hc _ (by norm_num)) (hc _ (by norm_num)) (hc _ (by norm_num)),
    subB_wf _ _ _ _ _ ⟨by decide, by decide, by decide, by decide, by decide⟩,
    subB_wf _ _ _ _ _ ⟨by decide, by decide, by decide, by decide, by decide⟩,
    addB_wf _ _ _ _ _ ⟨by decide, by decide, by decide, by decide, by decide⟩,
    checkB_wf _ _ _ _ _ _ ⟨by decide, by decide, by decide, by decide, by decide⟩ ⟨by norm_num, by norm_num⟩,
    copyB_wf _ _ _ _ ⟨by decide, by decide, by decide, by decide⟩,
    zeroL_wf _ (by decide)⟩
theorem attB_wI (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) :
    (attB inv).wI ⊆ insert 146 (Finset.Ico 100 140) := by
  have h1 : Finset.Ico 100 120 ⊆ insert 146 (Finset.Ico 100 140) := by
    intro x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have h2 : Finset.Ico 100 140 ⊆ insert 146 (Finset.Ico 100 140) := Finset.subset_insert _ _
  have h3 : insert 146 (Finset.Ico 100 125) ⊆ insert 146 (Finset.Ico 100 140) :=
    Finset.insert_subset_insert _ (Finset.Ico_subset_Ico le_rfl (by norm_num))
  simp only [attB, Stmt.wI, Finset.union_subset_iff, Finset.union_empty]
  exact ⟨(sampleB_wI _ _ _).trans h1, (sampleB_wI _ _ _).trans h1, (addB_wI _ _ _ _ _).trans h1,
    (addB_wI _ _ _ _ _).trans h1, (pairB_wI I J ly T inv cost hinv _ _ _).trans h2,
    (pairB_wI I J ly T inv cost hinv _ _ _).trans h2, (pairB_wI I J ly T inv cost hinv _ _ _).trans h2,
    (pairB_wI I J ly T inv cost hinv _ _ _).trans h2, (subB_wI _ _ _ _ _).trans h1,
    (subB_wI _ _ _ _ _).trans h1, (addB_wI _ _ _ _ _).trans h1, (checkB_wI _ _ _ _ _ _).trans h3,
    (copyB_wI _ _ _ _).trans h1, (zeroL_wI _).trans h1⟩
theorem attB_okC (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) : (attB inv).OkC constRegs := by
  have hc : ∀ g, g < 40 → rB g ∈ constRegs := mem_constRegs_rB
  simp only [attB, Stmt.OkC, and_true]
  exact ⟨sampleB_okC _ _ _ _ constRegs_lt rN_mem rN_mem, sampleB_okC _ _ _ _ constRegs_lt rN_mem rN_mem,
    addB_okC _ _ _ _ _ _ constRegs_lt rN_mem rN_mem, addB_okC _ _ _ _ _ _ constRegs_lt rN_mem rN_mem,
    pairB_okC I J ly T inv cost hinv _ _ _ (hc _ (by norm_num)) (hc _ (by norm_num)) (hc _ (by norm_num)),
    pairB_okC I J ly T inv cost hinv _ _ _ (hc _ (by norm_num)) (hc _ (by norm_num)) (hc _ (by norm_num)),
    pairB_okC I J ly T inv cost hinv _ _ _ (hc _ (by norm_num)) (hc _ (by norm_num)) (hc _ (by norm_num)),
    pairB_okC I J ly T inv cost hinv _ _ _ (hc _ (by norm_num)) (hc _ (by norm_num)) (hc _ (by norm_num)),
    subB_okC _ _ _ _ _ _ constRegs_lt rN_mem rN_mem, subB_okC _ _ _ _ _ _ constRegs_lt rN_mem rN_mem,
    addB_okC _ _ _ _ _ _ constRegs_lt rN_mem rN_mem,
    checkB_okC _ _ _ _ _ _ rN_mem rDF_mem ⟨by norm_num, by norm_num⟩,
    copyB_okC _ _ _ _ _ constRegs_lt rN_mem rN_mem, zeroL_okC _⟩
theorem pairCost_nonneg (ly : Lay) (cost : ℕ → ℝ) (hc : ∀ m, 0 ≤ cost m) : 0 ≤ pairCost ly cost := by
  unfold pairCost
  have := hc ly.n; have := hc (2 * ly.n)
  positivity
theorem attB_tub (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (hc : ∀ m, 0 ≤ cost m) :
    (attB inv).tub T ly.env ≤ 4 * pairCost ly cost + 1000 * ((ly.dF : ℝ) + 1) * ((ly.n : ℝ) + 1) ^ 2
      + 340 * ((ly.n : ℝ) + 1) ^ 2 + 2 := by
  have hc' : ∀ g, g < 40 → rB g ∈ constRegs := mem_constRegs_rB
  simp only [attB, Stmt.tub]
  have s1 := sampleB_tub (F := F) rN rN (rB 32) T ly.env
  have s2 := sampleB_tub (F := F) rN rN (rB 33) T ly.env
  have a1 := addB_tub (F := F) rN rN rZero (rB 32) (rB 34) T ly.env
  have a2 := addB_tub (F := F) rN rN rNN (rB 33) (rB 35) T ly.env
  have p1 := pairB_tub I J ly T inv cost hinv hc (rB 34) (rB 35) (rB 28) (hc' _ (by norm_num))
    (hc' _ (by norm_num)) (hc' _ (by norm_num))
  have p2 := pairB_tub I J ly T inv cost hinv hc (rB 34) (rB 33) (rB 29) (hc' _ (by norm_num))
    (hc' _ (by norm_num)) (hc' _ (by norm_num))
  have p3 := pairB_tub I J ly T inv cost hinv hc (rB 32) (rB 35) (rB 30) (hc' _ (by norm_num))
    (hc' _ (by norm_num)) (hc' _ (by norm_num))
  have p4 := pairB_tub I J ly T inv cost hinv hc (rB 32) (rB 33) (rB 31) (hc' _ (by norm_num))
    (hc' _ (by norm_num)) (hc' _ (by norm_num))
  have b1 := subB_tub (F := F) rN rN (rB 28) (rB 29) (rB 36) T ly.env
  have b2 := subB_tub (F := F) rN rN (rB 36) (rB 30) (rB 28) T ly.env
  have a3 := addB_tub (F := F) rN rN (rB 28) (rB 31) (rB 36) T ly.env
  have c1 := checkB_tub (F := F) ly rN rDF rZero rNN (rB 36) 146 T rN_mem rDF_mem
  have c2 := copyB_tub (F := F) rN rN (rB 36) (rB 37) T ly.env
  have z := zeroL_tub (F := F) T ly.env zRegs
  have hz : (zRegs.length : ℝ) = 9 := by norm_num [zRegs]
  rw [hz] at z
  simp only [env_rN, env_rDF] at s1 s2 a1 a2 b1 b2 a3 c1 c2 z
  have hsq : ((ly.n : ℝ) + 1) * ((ly.n : ℝ) + 1) = ((ly.n : ℝ) + 1) ^ 2 := by ring
  have hpos : (0 : ℝ) ≤ ((ly.n : ℝ) + 1) ^ 2 := by positivity
  have hc2 : (copyB (F := F) rN rN (rB 36) (rB 37)).tub T ly.env ≤ 20 * ((ly.n : ℝ) + 1) ^ 2 := by
    nlinarith
  have hm : ∀ x y : ℝ, x ≤ 20 * ((ly.n : ℝ) + 1) ^ 2 → y = 0 → max x y ≤ 20 * ((ly.n : ℝ) + 1) ^ 2 :=
    fun x y hx hy => max_le hx (by rw [hy]; positivity)
  have hm' := hm _ 0 hc2 rfl
  have e1 : 20 * ((ly.n : ℝ) + 1) * ((ly.n : ℝ) + 1) = 20 * ((ly.n : ℝ) + 1) ^ 2 := by ring
  rw [e1] at s1 s2 a1 a2 b1 b2 a3
  rw [e1] at z
  linarith
end ZamirInversion581.Mult.ZI.FOT
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZamirInversion581.Mult.ZI.FOT
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def topBody (inv : ℕ → ℕ → ℕ → Stmt F) : Stmt F := .ifLe rOne 146 .skip (attB inv)
def cs (st : AS F) (c : ℤ) : AS F := { st with ireg := Function.update st.ireg 145 c }
theorem cs_mem (st : AS F) (c : ℤ) : (cs st c).mem = st.mem := rfl
theorem AS_eq {a b : AS F} (h1 : a.reg = b.reg) (h2 : a.ireg = b.ireg) (h3 : a.mem = b.mem) : a = b := by
  cases a; cases b; simp_all
theorem cs_LayOK {ly : Lay} {st : AS F} (hL : LayOK ly st) (c : ℤ) : LayOK ly (cs st c) := by
  intro x hx
  have : x ≠ 145 := by rintro rfl; simp [constRegs] at hx
  simp only [cs, Function.update_of_ne this]; exact hL x hx
theorem cs_TZ {st : AS F} (hT : TZ 100 150 st) (c : ℤ) : TZ 100 140 (cs st c) := by
  intro x h1 h2
  have : x ≠ 145 := by omega
  simp only [cs, Function.update_of_ne this]; exact hT x h1 (by omega)
def bump (t : AS F) : AS F := { t with ireg := Function.update t.ireg 145 (t.ireg 145 + 1) }
theorem incr (ly : Lay) (st : AS F) (c : ℤ) (o : Option (Matrix (Fin ly.n) (Fin ly.n) F)) :
    bump (attOut ly (cs st c) o) = attOut ly (cs st (c + 1)) o := by
  cases o with
  | none =>
    refine AS_eq (by rfl) ?_ (by rfl)
    funext x
    simp only [bump, attOut, cs, Function.update_apply]
    split_ifs <;> simp_all
  | some M =>
    refine AS_eq (by rfl) ?_ (by rfl)
    funext x
    simp only [bump, attOut, fl, cs, Function.update_apply]
    split_ifs <;> simp_all
theorem loop_spec (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (hn : 1 ≤ ly.n)
    (st : AS F) (hL : LayOK ly st) (hT : TZ 100 150 st) (hR : ∀ k, 1 ≤ k → k < 40 → RZ ly k st) :
    ∀ (k : ℕ) (o : Option (Matrix (Fin ly.n) (Fin ly.n) F)) (c : ℤ),
      loopA (evalA I (topBody inv)) 145 k (attOut ly (cs st c) o) =
        (topIter J ly.n ly.L ly.dO ly.dF (rd ly.n ly.n st.mem 0) (rd ly.n ly.n st.mem ((ly.n : ℤ) * ly.n))
          k o).map (fun o' => attOut ly (cs st (c + k)) o') := by
  intro k
  induction k with
  | zero =>
    intro o c
    simp only [loopA, topIter, PMF.pure_map, Nat.cast_zero, add_zero]
  | succ k ih =>
    intro o c
    have hstep : ∀ s : AS F, loopA (evalA I (topBody inv)) 145 (k + 1) s =
        (evalA I (topBody inv) s).bind fun t => loopA (evalA I (topBody inv)) 145 k (bump t) :=
      fun s => rfl
    have hc : c + ((k + 1 : ℕ) : ℤ) = c + 1 + (k : ℤ) := by push_cast; ring
    rw [hstep, hc]
    cases o with
    | none =>
      have e1 : (cs st c).ireg rOne = 1 := by
        simp only [cs, Function.update_of_ne (by decide : rOne ≠ 145)]; exact ireg_One hL
      have e2 : (cs st c).ireg 146 = 0 := by
        simp only [cs, Function.update_of_ne (by decide : (146 : ℕ) ≠ 145)]; exact (hT 146 (by norm_num) (by norm_num)).1
      have hb : evalA I (topBody inv) (attOut ly (cs st c) none) =
          (attempt J ly.n ly.L ly.dO ly.dF (rd ly.n ly.n st.mem 0)
            (rd ly.n ly.n st.mem ((ly.n : ℤ) * ly.n))).map (attOut ly (cs st c)) := by
        show evalA I (.ifLe rOne 146 .skip (attB inv)) (cs st c) = _
        rw [evalA_ifLe', if_neg (by rw [e1, e2]; norm_num)]
        exact attB_spec I J ly T inv cost hinv hn (cs st c) (cs_LayOK hL c) (cs_TZ hT c) e2 hR
      rw [hb, PMF.bind_map, topIter, if_neg (by simp), PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun o' => ?_)
      rw [Function.comp_apply, incr, ih o' (c + 1)]
    | some M =>
      have e1 : (attOut ly (cs st c) (some M)).ireg rOne = 1 := by
        simp only [attOut, fl, cs, Function.update_of_ne (by decide : rOne ≠ 145),
          Function.update_of_ne (by decide : rOne ≠ 146)]; exact ireg_One hL
      have e2 : (attOut ly (cs st c) (some M)).ireg 146 = 1 := by
        simp [attOut, fl]
      have hb : evalA I (topBody inv) (attOut ly (cs st c) (some M)) =
          PMF.pure (attOut ly (cs st c) (some M)) := by
        rw [topBody, evalA_ifLe', if_pos (by rw [e1, e2])]
        rfl
      rw [hb, PMF.pure_bind, topIter, if_pos (by simp), PMF.pure_bind, incr, ih (some M) (c + 1)]
theorem reset_eq (I : InversionOracle F) (t : AS F) :
    evalA I (.seq (.ins (.iset0 145)) (.ins (.iset0 146))) t =
      PMF.pure { t with ireg := Function.update (Function.update t.ireg 145 0) 146 0 } := by
  rw [evalA_seq']; exact PMF.pure_bind _ _
end ZamirInversion581.Mult.ZI.FOT
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def topCost (ly : Lay) (cost : ℕ → ℝ) : ℝ :=
  ((ly.A : ℝ) + 1) * (4 * ((ly.L : ℝ) + 1) * (4 * cost ly.n + 2 * cost (2 * ly.n)
      + 100000 * ((ly.dO : ℝ) + 1) * ((ly.n : ℝ) + 1) ^ 2)
    + 100000 * ((ly.dF : ℝ) + 1) * ((ly.n : ℝ) + 1) ^ 2)
  + 100000 * (((2 * ly.n + ly.r : ℕ) : ℝ) + 1) ^ 2
noncomputable def topB (inv : ℕ → ℕ → ℕ → Stmt F) : Stmt F :=
  .seq (.forUp 145 rA (FOT.topBody inv)) (.seq (.ins (.iset0 145)) (.ins (.iset0 146)))
theorem topB_spec (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (hn : 1 ≤ ly.n)
    (st : AS F) (hL : LayOK ly st) (hT : TZ 100 150 st) (hR : ∀ k, 1 ≤ k → k < 40 → RZ ly k st) :
    evalA I (topB inv) st =
      (topDist J ly.n ly.L ly.dO ly.dF ly.A (rd ly.n ly.n st.mem 0)
          (rd ly.n ly.n st.mem ((ly.n : ℤ) * ly.n))).map
        fun M => { st with mem := wr ly.n ly.n st.mem ((gOut : ℤ) * ly.Z) M } := by
  have hRm : ∀ g ∈ FOT.myRegs, RZ ly g st := fun g hg =>
    hR g (by have := FOT.myRegs_ge hg; omega) (by have := FOT.myRegs_ge hg; omega)
  have h145 := (hT 145 (by norm_num) (by norm_num)).1
  have h146 := (hT 146 (by norm_num) (by norm_num)).1
  show (loopA (evalA I (FOT.topBody inv)) 145 (st.ireg rA).toNat (FOT.attOut ly (FOT.cs st 0) none)).bind
      (evalA I (.seq (.ins (.iset0 145)) (.ins (.iset0 146)))) = _
  rw [FOT.ireg_A hL, Int.toNat_natCast, FOT.loop_spec I J ly T inv cost hinv hn st hL hT hR, PMF.bind_map]
  unfold topDist
  rw [PMF.map_comp, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun o => ?_)
  rw [Function.comp_apply, FOT.reset_eq]
  simp only [Function.comp_apply]
  congr 1
  cases o with
  | none =>
    refine FOT.AS_eq (by rfl) ?_ ?_
    · funext x
      simp only [FOT.attOut, FOT.cs, Function.update_apply]
      split_ifs <;> simp_all
    · exact (FOT.wr_zero_self hRm).symm
  | some M =>
    refine FOT.AS_eq (by rfl) ?_ (by rfl)
    funext x
    simp only [FOT.attOut, FOT.fl, FOT.cs, Function.update_apply]
    split_ifs <;> simp_all
theorem topB_wf (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) : (topB inv).WF := by
  have hw := FOT.attB_wI I J ly T inv cost hinv
  have hb : (FOT.topBody inv).wI ⊆ insert 146 (Finset.Ico 100 140) := by
    simp only [FOT.topBody, Stmt.wI, Finset.empty_union]; exact hw
  have h1 : (145 : ℕ) ∉ (FOT.topBody inv).wI := fun h => by have := hb h; simp at this
  have h2 : rA ∉ (FOT.topBody inv).wI := fun h => by have := hb h; simp [rA] at this
  have h3 : (FOT.topBody inv).WF := by
    simp only [FOT.topBody, Stmt.WF, true_and]; exact FOT.attB_wf I J ly T inv cost hinv
  simp only [topB, Stmt.WF]
  exact ⟨⟨by decide, h1, h2, h3⟩, rfl, rfl⟩
theorem topB_wI (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) : (topB inv).wI ⊆ Finset.Ico 100 150 := by
  have hw := FOT.attB_wI I J ly T inv cost hinv
  have hb : (FOT.topBody inv).wI ⊆ Finset.Ico 100 150 := by
    simp only [FOT.topBody, Stmt.wI, Finset.empty_union]
    refine hw.trans ?_
    intro x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  simp only [topB, Stmt.wI, insWI, Finset.union_subset_iff, Finset.insert_subset_iff]
  refine ⟨⟨by simp, hb⟩, by simp, by simp⟩
theorem topB_okC (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) : (topB inv).OkC constRegs := by
  have h3 : (FOT.topBody inv).OkC constRegs := by
    simp only [FOT.topBody, Stmt.OkC, true_and]; exact FOT.attB_okC I J ly T inv cost hinv
  simp only [topB, Stmt.OkC]
  refine ⟨⟨FOT.rA_mem, by simp [constRegs], h3⟩, ⟨by simp [insWI, constRegs], fun r a c h => by cases h⟩,
    ⟨by simp [insWI, constRegs], fun r a c h => by cases h⟩⟩
theorem topB_tub (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) (hinv : InvSpec I J ly T inv cost) (hc : ∀ m, 0 ≤ cost m) :
    (topB inv).tub T ly.env ≤ topCost ly cost := by
  have e : (topB inv).tub T ly.env =
      2 + (ly.env rA : ℝ) * (2 + max 0 ((FOT.attB inv).tub T ly.env) + 3) + (1 + 1) := rfl
  rw [e, env_rA]
  have hA := FOT.attB_tub I J ly T inv cost hinv hc
  have hP := FOT.pairCost_nonneg ly cost hc
  set P := pairCost ly cost
  set N2 : ℝ := ((ly.n : ℝ) + 1) ^ 2 with hN2
  set D : ℝ := ((ly.dF : ℝ) + 1) * N2 with hD
  have hN1 : 1 ≤ N2 := by rw [hN2]; nlinarith [(Nat.cast_nonneg ly.n : (0 : ℝ) ≤ ly.n)]
  have hDN : N2 ≤ D := by rw [hD]; nlinarith [(Nat.cast_nonneg ly.dF : (0 : ℝ) ≤ ly.dF)]
  have hA0 : (0 : ℝ) ≤ ly.A := Nat.cast_nonneg _
  have hB : max 0 ((FOT.attB inv).tub T ly.env) ≤ 4 * P + 1000 * D + 340 * N2 + 2 := by
    apply max_le
    · nlinarith
    · have : 1000 * ((ly.dF : ℝ) + 1) * ((ly.n : ℝ) + 1) ^ 2 = 1000 * D := by rw [hD, hN2]; ring
      linarith
  have k1 : 1000 * D + 340 * N2 + 7 ≤ 100000 * D := by nlinarith
  have k2 : (ly.A : ℝ) * (2 + max 0 ((FOT.attB inv).tub T ly.env) + 3) ≤ (ly.A : ℝ) * (4 * P + 100000 * D) :=
    mul_le_mul_of_nonneg_left (by linarith) hA0
  have k3 : (ly.A : ℝ) * (4 * P + 100000 * D) ≤ ((ly.A : ℝ) + 1) * (4 * P + 100000 * D) := by nlinarith
  have k4 : (4 : ℝ) ≤ 100000 * (((2 * ly.n + ly.r : ℕ) : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (((2 * ly.n + ly.r : ℕ) : ℝ) + 1) ^ 2 := by
      have h0 : (0 : ℝ) ≤ ((2 * ly.n + ly.r : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  have eT : topCost ly cost = ((ly.A : ℝ) + 1) * (4 * P + 100000 * D)
      + 100000 * (((2 * ly.n + ly.r : ℕ) : ℝ) + 1) ^ 2 := by
    simp only [topCost, P, pairCost, D, N2]; ring
  rw [eT]
  linarith
end ZamirInversion581.Mult.ZI
end


