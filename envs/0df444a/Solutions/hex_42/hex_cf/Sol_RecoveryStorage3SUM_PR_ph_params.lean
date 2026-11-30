-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.ph_params
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:48:14.515455+00:00
-- url     : https://prove2.me/submissions/b2faea67-ed54-446c-865a-701563844335

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

namespace RS3_PR2P

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.PR RS3_RR
open RecoveryStorage3SUM.Variant (lg theta iroot rootP)

variable {w : ℕ} {E : Env}

/-! ## Natural-number words -/

def nv (w : ℕ) (a : ℕ) : BitVec w := iv w (a : ℤ)

theorem nv_add (a b : ℕ) : nv w a + nv w b = nv w (a + b) := by
  unfold nv; rw [← iv_add]; push_cast; rfl

theorem nv_mul (a b : ℕ) : nv w a * nv w b = nv w (a * b) := by
  unfold nv; rw [← iv_mul]; push_cast; rfl

theorem nv_toInt {a : ℕ} (h : a < 2 ^ (w - 1)) : (nv w a).toInt = a :=
  toInt_iv_nat (by positivity) (by exact_mod_cast h)

theorem nv_toNat {a : ℕ} (h : a < 2 ^ (w - 1)) : (nv w a).toNat = a := by
  have hw : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le w 1)
  unfold nv
  rw [toNat_iv (by positivity) (by exact_mod_cast (show a < 2 ^ w by omega))]; simp

theorem ivn (a : ℕ) : BitVec.ofInt w (a : ℤ) = nv w a := rfl

theorem nv_udiv {a b : ℕ} (ha : a < 2 ^ (w - 1)) (hb : b < 2 ^ (w - 1)) :
    nv w a / nv w b = nv w (a / b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, nv_toNat ha, nv_toNat hb, nv_toNat]
  exact lt_of_le_of_lt (Nat.div_le_self a b) ha

theorem St.setv_setv (A : St w) (x : Fin NV) (u u' : BitVec w) :
    (A.setv x u).setv x u' = A.setv x u' := by
  simp (config := {decide := true}) [St.setv, Function.update_idem]

/-! ## Syntactic frames -/

def wr : HS → List (Fin NV)
  | .skip => []
  | .setc x _ => [x]
  | .mov x _ => [x]
  | .add x _ _ => [x]
  | .sub x _ _ => [x]
  | .mul x _ _ => [x]
  | .udiv x _ _ => [x]
  | .umod x _ _ => [x]
  | .aget x _ _ => [x]
  | .aset _ _ _ => []
  | .eget x _ => [x]
  | .eset _ _ => []
  | .coin x _ => [x]
  | .orc x _ => [x]
  | .seq a b => wr a ++ wr b
  | .ite _ a b => wr a ++ wr b
  | .loop _ b => wr b

def nm : HS → Bool
  | .aset _ _ _ => false
  | .eset _ _ => false
  | .coin _ _ => false
  | .seq a b => nm a && nm b
  | .ite _ a b => nm a && nm b
  | .loop _ b => nm b
  | _ => true

theorem hexec_fr {s : HS} {A B : St w} {c t c' : ℕ} (h : HExec E s A c t B c') :
    (∀ z, z ∉ wr s → B.v z = A.v z) ∧ (nm s = true → B.a = A.a ∧ B.e = A.e ∧ c' = c) := by
  induction h with
  | skip => simp
  | setc x k A c => exact ⟨fun z hz => by simp (config := {decide := true}) [wr] at hz; simp (config := {decide := true}) [hz], fun _ => by simp⟩
  | mov x y A c => exact ⟨fun z hz => by simp (config := {decide := true}) [wr] at hz; simp (config := {decide := true}) [hz], fun _ => by simp⟩
  | add x y z A c => exact ⟨fun u hu => by simp (config := {decide := true}) [wr] at hu; simp (config := {decide := true}) [hu], fun _ => by simp⟩
  | sub x y z A c => exact ⟨fun u hu => by simp (config := {decide := true}) [wr] at hu; simp (config := {decide := true}) [hu], fun _ => by simp⟩
  | mul x y z A c => exact ⟨fun u hu => by simp (config := {decide := true}) [wr] at hu; simp (config := {decide := true}) [hu], fun _ => by simp⟩
  | udiv x y z A c => exact ⟨fun u hu => by simp (config := {decide := true}) [wr] at hu; simp (config := {decide := true}) [hu], fun _ => by simp⟩
  | umod x y z A c => exact ⟨fun u hu => by simp (config := {decide := true}) [wr] at hu; simp (config := {decide := true}) [hu], fun _ => by simp⟩
  | aget x t i A c _ _ => exact ⟨fun u hu => by simp (config := {decide := true}) [wr] at hu; simp (config := {decide := true}) [hu], fun _ => by simp⟩
  | aset t i y A c _ _ => exact ⟨fun u _ => by simp, fun h => by simp (config := {decide := true}) [nm] at h⟩
  | eget x p A c _ => exact ⟨fun u hu => by simp (config := {decide := true}) [wr] at hu; simp (config := {decide := true}) [hu], fun _ => by simp⟩
  | eset p y A c _ => exact ⟨fun u _ => by simp, fun h => by simp (config := {decide := true}) [nm] at h⟩
  | coin x y A c => exact ⟨fun u hu => by simp (config := {decide := true}) [wr] at hu; simp (config := {decide := true}) [hu], fun h => by simp (config := {decide := true}) [nm] at h⟩
  | orc x y A c => exact ⟨fun u hu => by simp (config := {decide := true}) [wr] at hu; simp (config := {decide := true}) [hu], fun _ => by simp⟩
  | seq a b A c A1 c1 A2 c2 t1 t2 _ _ iha ihb =>
    refine ⟨fun z hz => ?_, fun h => ?_⟩
    · simp only [wr, List.mem_append, not_or] at hz
      rw [ihb.1 z hz.2, iha.1 z hz.1]
    · simp only [nm, Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3⟩ := iha.2 h.1
      obtain ⟨h4, h5, h6⟩ := ihb.2 h.2
      exact ⟨h4.trans h1, h5.trans h2, h6.trans h3⟩
  | iteT x a b A c A' c' t _ _ iha =>
    refine ⟨fun z hz => ?_, fun h => ?_⟩
    · simp only [wr, List.mem_append, not_or] at hz; exact iha.1 z hz.1
    · simp only [nm, Bool.and_eq_true] at h; exact iha.2 h.1
  | iteF x a b A c A' c' t _ _ ihb =>
    refine ⟨fun z hz => ?_, fun h => ?_⟩
    · simp only [wr, List.mem_append, not_or] at hz; exact ihb.1 z hz.2
    · simp only [nm, Bool.and_eq_true] at h; exact ihb.2 h.2
  | loopF x body A c _ => exact ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | loopT x body A c A1 c1 A2 c2 t1 t2 _ _ _ ihb ihr =>
    refine ⟨fun z hz => ?_, fun h => ?_⟩
    · rw [ihr.1 z hz, ihb.1 z (by simpa [wr] using hz)]
    · obtain ⟨h1, h2, h3⟩ := ihb.2 (by simpa [nm] using h)
      obtain ⟨h4, h5, h6⟩ := ihr.2 h
      exact ⟨h4.trans h1, h5.trans h2, h6.trans h3⟩

theorem Runs.withFr {s : HS} {A : St w} {c k : ℕ} {P : St w → ℕ → Prop}
    (h : Runs E s A c k P) (hs : nm s = true) :
    Runs E s A c k (fun B c' => P B c' ∧ (∀ z, z ∉ wr s → B.v z = A.v z) ∧ B.a = A.a ∧
      B.e = A.e ∧ c' = c) := by
  obtain ⟨t, B, c', hE, hP, ht⟩ := h
  have := hexec_fr hE
  exact ⟨t, B, c', hE, ⟨hP, this.1, this.2 hs⟩, ht⟩

/-- Block post: coin index kept, arrays and external memory kept, variables outside `W` kept,
plus a value fact. -/
def BP (A B : St w) (W : List (Fin NV)) (Q : Prop) : Prop :=
  B.a = A.a ∧ B.e = A.e ∧ (∀ z, z ∉ W → B.v z = A.v z) ∧ Q

theorem Runs.blk {s : HS} (hs : nm s = true) {A : St w} {c k : ℕ} {Q : St w → Prop}
    (h : Runs E s A c k (fun B c' => Q B)) :
    Runs E s A c k (fun B c' => c' = c ∧ BP A B (wr s) (Q B)) :=
  (Runs.withFr h hs).mono le_rfl (fun _ _ ⟨hq, hf, ha, he, hc⟩ => ⟨hc, ha, he, hf, hq⟩)

/-! ## Value lists -/

def VL (B : St w) (ks : List (Fin NV)) (g : Fin NV → BitVec w) : Prop := ∀ z ∈ ks, B.v z = g z

theorem VL.fr {B B' : St w} {W ks : List (Fin NV)} {g : Fin NV → BitVec w}
    (hf : ∀ z, z ∉ W → B'.v z = B.v z) (hk : ∀ z ∈ ks, z ∉ W) (h : VL B ks g) : VL B' ks g :=
  fun z hz => (hf z (hk z hz)).trans (h z hz)

theorem VL.cons {B : St w} {ks : List (Fin NV)} {g : Fin NV → BitVec w} (h : VL B ks g)
    {x : Fin NV} {u : BitVec w} (hx : B.v x = u) :
    VL B (x :: ks) (Function.update g x u) := by
  intro z hz
  by_cases hzx : z = x
  · subst hzx; simp (config := {decide := true}) [hx]
  · rw [Function.update_of_ne hzx]
    exact h z (by simpa [hzx] using hz)

/-! ## Scratch variables -/

abbrev sB : Fin NV := 16
abbrev sK : Fin NV := 17
abbrev sONE : Fin NV := 18
abbrev sX : Fin NV := 19
abbrev sX1 : Fin NV := 20
abbrev sR1 : Fin NV := 21
abbrev sP : Fin NV := 22
abbrev sC : Fin NV := 23
abbrev sD : Fin NV := 24

/-! ## Powers -/

def powHS (d s : Fin NV) : ℕ → HS
  | 0 => .setc d ((1 : ℕ) : ℤ)
  | k + 1 => .seq (powHS d s k) (.mul d d s)

theorem powHS_nm (d s : Fin NV) : ∀ k, nm (powHS d s k) = true
  | 0 => rfl
  | k + 1 => by simp (config := {decide := true}) [powHS, nm, powHS_nm d s k]

theorem powHS_ef (d s : Fin NV) : ∀ k, (powHS d s k).EvalFree
  | 0 => trivial
  | k + 1 => ⟨powHS_ef d s k, trivial⟩

theorem mem_wr_powHS (d s z : Fin NV) : ∀ k, z ∈ wr (powHS d s k) → z = d
  | 0 => by simp (config := {decide := true}) [powHS, wr]
  | k + 1 => by
    intro h
    simp only [powHS, wr, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact mem_wr_powHS d s z k h
    · exact h

theorem powHS_runs (d s : Fin NV) (hds : d ≠ s) (a : ℕ) (A : St w) (c : ℕ)
    (hs : A.v s = nv w a) : ∀ k, Runs E (powHS d s k) A c (k + 4)
      (fun B c' => B = A.setv d (nv w (a ^ k)) ∧ c' = c)
  | 0 => (Runs.prim (HExec.setc d ((1 : ℕ) : ℤ) A c)).mono (by simp (config := {decide := true}) [cC_1]) (by
      rintro B c' ⟨rfl, rfl⟩; rw [pow_zero]; exact ⟨rfl, rfl⟩)
  | k + 1 => by
    refine Runs.seq' (k2 := 1) (powHS_runs d s hds a A c hs k) (fun B c' h => ?_) (by omega)
    obtain ⟨rfl, rfl⟩ := h
    refine (Runs.prim (HExec.mul d d s _ _)).mono le_rfl ?_
    rintro B c' ⟨rfl, rfl⟩
    refine ⟨?_, rfl⟩
    rw [St.setv_setv]
    simp only [St.setv_v, if_true, if_neg (Ne.symm hds), hs, nv_mul, pow_succ]

/-! ## Root scan -/

theorem iroot_eq (x v r : ℕ) (hv : 1 ≤ v) (h1 : r ^ v ≤ x) (h2 : x < (r + 1) ^ v) :
    iroot x v = r := by
  unfold iroot
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(Nat.le_self_pow (by omega) r).trans h1, fun _ => h1, fun m hm _ hm' => ?_⟩
  have : (r + 1) ^ v ≤ m ^ v := Nat.pow_le_pow_left hm v
  omega

theorem iroot_spec (x v : ℕ) (hv : 1 ≤ v) : iroot x v ^ v ≤ x := by
  unfold iroot
  refine Nat.findGreatest_spec (P := fun r => r ^ v ≤ x) (m := 0) (Nat.zero_le _) ?_
  show 0 ^ v ≤ x
  rw [Nat.zero_pow (by omega)]; exact Nat.zero_le _

theorem le_iroot (x v r : ℕ) (hv : 1 ≤ v) (h : r ^ v ≤ x) : r ≤ iroot x v := by
  unfold iroot
  exact Nat.le_findGreatest ((Nat.le_self_pow (by omega) r).trans h) h

theorem iroot_le_sq (n u v : ℕ) (hv : 1 ≤ v) (hn : 1 ≤ n) (huv : u ≤ 2 * v) :
    iroot (n ^ u) v ≤ n ^ 2 := by
  have h1 := iroot_spec (n ^ u) v hv
  have h2 : n ^ u ≤ (n ^ 2) ^ v := by rw [← pow_mul]; exact Nat.pow_le_pow_right hn huv
  exact (Nat.pow_le_pow_iff_left (by omega)).mp (h1.trans h2)

theorem one_le_iroot (n u v : ℕ) (hv : 1 ≤ v) (hn : 1 ≤ n) : 1 ≤ iroot (n ^ u) v :=
  le_iroot _ _ _ hv (by simp; exact Nat.one_le_pow _ _ hn)

theorem bT_neg (hw : 2 ≤ w) : (bTrue w).toInt < 0 := by
  unfold bTrue
  have : (BitVec.ofInt w (-1)).toInt = -1 := by
    apply toInt_iv
    · have : (2 : ℤ) ≤ 2 ^ w := by
        calc (2 : ℤ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · have : (0 : ℤ) < 2 ^ w := by positivity
      linarith
  omega

theorem bF_nn : ¬ (bFalse w).toInt < 0 := by simp (config := {decide := true}) [bFalse]

theorem cond_iff (hw : 2 ≤ w) (P : Prop) [Decidable P] :
    ((if P then bTrue w else bFalse w).toInt < 0) ↔ P := by
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => bT_neg hw⟩
  · exact ⟨fun h' => absurd h' bF_nn, fun h' => absurd h' h⟩

def chk (v : ℕ) (dst : Fin NV) : HS :=
  .seq (.add sR1 dst sONE) (.seq (powHS sP sR1 v) (ltS sP sX1 sC sD))

theorem ne16 {x d : Fin NV} (hx : 16 ≤ x.val) (hd : d.val < 16) : x ≠ d := fun h => by
  subst h; omega

theorem chk_runs (v : ℕ) (dst : Fin NV) (hd : dst.val < 16) (hw : 2 ≤ w) (B : St w) (c r x : ℕ)
    (hr : B.v dst = nv w r) (h1 : B.v sONE = nv w 1) (hx : B.v sX1 = nv w (x + 1))
    (hb1 : (r + 1) ^ v < 2 ^ (w - 1)) (hb2 : x + 1 < 2 ^ (w - 1)) :
    Runs E (chk v dst) B c (v + 45) (fun B' c' => c' = c ∧
      (((B'.v sC).toInt < 0) ↔ (r + 1) ^ v ≤ x) ∧ B'.v dst = B.v dst ∧ B'.v sONE = B.v sONE ∧
      B'.v sX1 = B.v sX1) := by
  have hR1d : sR1 ≠ dst := ne16 (by decide) hd
  have hPd : sP ≠ dst := ne16 (by decide) hd
  have hCd : sC ≠ dst := ne16 (by decide) hd
  have hDd : sD ≠ dst := ne16 (by decide) hd
  refine Runs.step' (HExec.add sR1 dst sONE B c) (Runs.seq' (k2 := 40) (powHS_runs sP sR1 (by decide)
    (r + 1) _ c ?_ v) (fun B2 c2 h2 => ?_) le_rfl) (by omega)
  · simp (config := {decide := true}) [St.setv_v, hr, h1, nv_add]
  · obtain ⟨rfl, rfl⟩ := h2
    refine (ltS_runs sP sX1 sC sD _ _).mono le_rfl ?_
    rintro B3 c3 ⟨hC, hfr, -, -, rfl⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · rw [hC, cond_iff hw]
      have e1 : ((((B.setv sR1 (B.v dst + B.v sONE)).setv sP (nv w ((r + 1) ^ v))).v sP)) =
          nv w ((r + 1) ^ v) := by simp
      have e2 : ((((B.setv sR1 (B.v dst + B.v sONE)).setv sP (nv w ((r + 1) ^ v))).v sX1)) =
          nv w (x + 1) := by simp (config := {decide := true}) [hx]
      rw [e1, e2, nv_toInt hb1, nv_toInt hb2]
      constructor <;> intro h <;> omega
    · rw [hfr dst hCd.symm hDd.symm]; simp (config := {decide := true}) [hPd.symm, hR1d.symm]
    · rw [hfr sONE (by decide) (by decide)]; simp (config := {decide := true})
    · rw [hfr sX1 (by decide) (by decide)]; simp (config := {decide := true})

def rootHS (u v : ℕ) (dst : Fin NV) : HS :=
  .seq (powHS sX vN u) (.seq (.setc sONE ((1 : ℕ) : ℤ)) (.seq (.add sX1 sX sONE)
    (.seq (.setc dst ((0 : ℕ) : ℤ))
    (.seq (chk v dst) (.loop sC (.seq (.add dst dst sONE) (chk v dst)))))))

def rootW (dst : Fin NV) : List (Fin NV) := [dst, sX, sONE, sX1, sR1, sP, sC, sD]

theorem rootHS_nm (u v : ℕ) (dst : Fin NV) : nm (rootHS u v dst) = true := by
  simp (config := {decide := true}) [rootHS, chk, nm, powHS_nm, ltS]

theorem rootHS_ef (u v : ℕ) (dst : Fin NV) : (rootHS u v dst).EvalFree := by
  simp (config := {decide := true}) [rootHS, chk, HS.EvalFree, powHS_ef, ltS]

theorem rootHS_wr (u v : ℕ) (dst z : Fin NV) (h : z ∈ wr (rootHS u v dst)) : z ∈ rootW dst := by
  simp only [rootHS, chk, ltS, wr, List.mem_append, List.mem_singleton, List.not_mem_nil] at h
  have hX := mem_wr_powHS sX vN z u
  have hP := mem_wr_powHS sP sR1 z v
  simp only [rootW, List.mem_cons, List.not_mem_nil]
  tauto

theorem root_core (u v : ℕ) (dst : Fin NV) (hd : dst.val < 16) (hd0 : dst ≠ vN) (hv : 1 ≤ v)
    (huv : u ≤ 2 * v) (n : ℕ) (hn1 : 1 ≤ n) (hw : 2 ≤ w) (hfit : (n + 2) ^ (2 * v) < 2 ^ (w - 1))
    (A : St w) (c : ℕ) (hn : A.v vN = nv w n) :
    Runs E (rootHS u v dst) A c ((u + 2 * v + 112) * (n + 1) ^ 2)
      (fun B c' => c' = c ∧ B.v dst = nv w (iroot (n ^ u) v)) := by
  set x := n ^ u with hxdef
  set R := iroot x v with hRdef
  have hR : R ^ v ≤ x := iroot_spec x v hv
  have hRn : R ≤ n ^ 2 := iroot_le_sq n u v hv hn1 huv
  have hv0 : 2 * v ≠ 0 := by omega
  have hR1 : (R + 1) ^ v < 2 ^ (w - 1) := by
    have : (R + 1) ^ v ≤ (n + 2) ^ (2 * v) := by
      rw [pow_mul]; apply Nat.pow_le_pow_left; nlinarith
    omega
  have hx1 : x + 1 < 2 ^ (w - 1) := by
    have h1 : x ≤ n ^ (2 * v) := Nat.pow_le_pow_right hn1 huv
    have h2 : n ^ (2 * v) < (n + 2) ^ (2 * v) := Nat.pow_lt_pow_left (by omega) hv0
    omega
  have hRlt : R < 2 ^ (w - 1) := by
    have : R < (R + 1) ^ v := lt_of_lt_of_le (Nat.lt_succ_self R) (Nat.le_self_pow (by omega) _)
    omega
  have hdX : dst ≠ sX := (ne16 (by decide) hd).symm
  have hdO : dst ≠ sONE := (ne16 (by decide) hd).symm
  have hdX1 : dst ≠ sX1 := (ne16 (by decide) hd).symm
  -- the loop
  let body : HS := .seq (.add dst dst sONE) (chk v dst)
  let Inv : St w → ℕ → Prop := fun B c' => c' = c ∧ ∃ r, B.v dst = nv w r ∧ r ^ v ≤ x ∧
    (((B.v sC).toInt < 0) ↔ (r + 1) ^ v ≤ x) ∧ B.v sONE = nv w 1 ∧ B.v sX1 = nv w (x + 1)
  let μ : St w → ℕ := fun B => R + 1 - (B.v dst).toInt.toNat
  have hloop := hloop_while (E := E) sC body Inv μ (v + 46) (by
    intro B c' hI hc
    obtain ⟨hc', r, hr, hrv, hC, h1, hx⟩ := hI
    have hr1 : (r + 1) ^ v ≤ x := hC.mp hc
    have hrR : r + 1 ≤ R := le_iroot x v (r + 1) hv hr1
    have hb1 : (r + 1 + 1) ^ v < 2 ^ (w - 1) :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) v) hR1
    refine Runs.step' (HExec.add dst dst sONE B c') ((chk_runs v dst hd hw _ c' (r + 1) x ?_ ?_ ?_
      hb1 hx1).mono le_rfl ?_) (by omega)
    · simp (config := {decide := true}) [hr, h1, nv_add]
    · simp (config := {decide := true}) [hdO.symm, h1]
    · simp (config := {decide := true}) [hdX1.symm, hx]
    · rintro B2 c2 ⟨rfl, hC2, hd2, h12, hx2⟩
      have hv2 : B2.v dst = nv w (r + 1) := by rw [hd2]; simp (config := {decide := true}) [hr, h1, nv_add]
      refine ⟨⟨hc', r + 1, hv2, hr1, hC2, ?_, ?_⟩, ?_⟩
      · rw [h12]; simp (config := {decide := true}) [hdO.symm, h1]
      · rw [hx2]; simp (config := {decide := true}) [hdX1.symm, hx]
      · show R + 1 - (B2.v dst).toInt.toNat < R + 1 - (B.v dst).toInt.toNat
        rw [hv2, hr, nv_toInt (by omega), nv_toInt (by omega)]
        simp only [Int.toNat_natCast]; omega)
  -- the prefix
  refine Runs.seq' (powHS_runs sX vN (by decide) n A c hn u) (fun B1 c1 h1 => ?_) (k2 :=
    4 + (1 + (2 + ((v + 45) + ((R + 1) * (v + 46 + 5) + 5))))) ?_
  · obtain ⟨rfl, rfl⟩ := h1
    refine Runs.step' (k2 := 1 + (2 + ((v + 45) + ((R + 1) * (v + 46 + 5) + 5))))
      (HExec.setc sONE ((1 : ℕ) : ℤ) _ _) ?_ (by simp [cC_1])
    refine Runs.step' (k2 := 2 + ((v + 45) + ((R + 1) * (v + 46 + 5) + 5)))
      (HExec.add sX1 sX sONE _ _) ?_ le_rfl
    refine Runs.step' (k2 := (v + 45) + ((R + 1) * (v + 46 + 5) + 5))
      (HExec.setc dst ((0 : ℕ) : ℤ) _ _) ?_ (by simp [cC_0])
    refine Runs.seq' (k2 := (R + 1) * (v + 46 + 5) + 5)
        (chk_runs v dst hd hw _ _ 0 x ?_ ?_ ?_
        (by simpa using lt_of_le_of_lt (Nat.one_le_pow _ _ (by omega)) hR1) hx1)
        (fun B5 c5 h5 => ?_) le_rfl
    · simp only [ivn]; simp (config := {decide := true}) [ivn]
    · simp only [ivn]; simp (config := {decide := true}) [hdO.symm, ivn]
    · simp only [ivn]; simp (config := {decide := true}) [hdX1.symm, ivn, nv_add, hxdef]
    · obtain ⟨rfl, hC5, hd5, h15, hx5⟩ := h5
      have hd5' : B5.v dst = nv w 0 := by rw [hd5]; simp only [ivn]; simp (config := {decide := true}) [ivn]
      have hμ : μ B5 = R + 1 := by
        show R + 1 - (B5.v dst).toInt.toNat = R + 1
        rw [hd5', nv_toInt (by omega)]; simp
      refine ((hloop B5 _ ⟨rfl, 0, hd5', by simp (config := {decide := true}) [Nat.zero_pow (by omega : 0 < v)], hC5, ?_, ?_⟩).mono
        (by rw [hμ]) ?_)
      · rw [h15]; simp only [ivn]; simp (config := {decide := true}) [hdO.symm, ivn]
      · rw [hx5]; simp only [ivn]; simp (config := {decide := true}) [hdX1.symm, ivn, nv_add, hxdef]
      · rintro B6 c6 ⟨⟨rfl, r, hr, hrv, hC, -, -⟩, hnc⟩
        refine ⟨rfl, ?_⟩
        have hrR : R = r := iroot_eq x v r hv hrv (by
          by_contra hh; exact hnc (hC.mpr (by omega)))
        rw [hr, hrR]
  · have hX : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hR' : R + 1 ≤ (n + 1) ^ 2 := by nlinarith
    nlinarith

theorem root_runs (u v : ℕ) (dst : Fin NV) (hd : dst.val < 16) (hd0 : dst ≠ vN) (hv : 1 ≤ v)
    (huv : u ≤ 2 * v) (n : ℕ) (hn1 : 1 ≤ n) (hw : 2 ≤ w) (hfit : (n + 2) ^ (2 * v) < 2 ^ (w - 1))
    (A : St w) (c : ℕ) (hn : A.v vN = nv w n) :
    Runs E (rootHS u v dst) A c ((u + 2 * v + 112) * (n + 1) ^ 2)
      (fun B c' => c' = c ∧ BP A B (rootW dst) (B.v dst = nv w (iroot (n ^ u) v))) :=
  (Runs.withFr (root_core u v dst hd hd0 hv huv n hn1 hw hfit A c hn) (rootHS_nm u v dst)).mono le_rfl
    (fun _ _ ⟨⟨h1, h2⟩, hf, ha, he, _⟩ => ⟨h1, ha, he, fun z hz => hf z (fun hm =>
      hz (rootHS_wr u v dst z hm)), h2⟩)


/-! ## Straight-line blocks -/

def lgB (b : ℕ) : HS := .seq (.setc sB ((b : ℕ) : ℤ)) (.udiv vLG vWH sB)
def tauB : HS := .seq (.mul vTAU vTAU vLG) (.mul vTAU vTAU vLG)
def LB : HS := .seq (.setc sK ((6 : ℕ) : ℤ)) (.mul vL sK vTAU)
def sBk : HS := .seq (.setc sK ((3 : ℕ) : ℤ)) (.seq (.mul vS sK vS)
  (.seq (ltS vS vN sC sD) (.ite sC .skip (.mov vS vN))))
def RpB : HS := .seq (.mul vRP vRP vLG) (.seq (.mul vRP vRP vLG) (.mul vRP vRP vLG))
def cmB (x : Fin NV) (k : ℕ) : HS := .seq (.setc sK ((k : ℕ) : ℤ)) (.mul x sK vLG)
def thB : HS := .seq (.setc sK ((2 : ℕ) : ℤ)) (.seq (.mul vTH vN vN) (.seq (.mul vTH vTH sK)
  (.seq (.mul vTH vTH vLG) (.mul vTH vTH vLG))))

theorem lgB_runs (b l X : ℕ) (hX : 1 ≤ X) (hb : 0 < b) (hl : 1 ≤ l) (hbl : b * l < 2 ^ (w - 1))
    (A : St w)
    (c : ℕ) (hW : A.v vWH = nv w (b * l)) :
    Runs E (lgB b) A c ((cC (b : ℤ) + 1) * X) (fun B c' => c' = c ∧
      BP A B (wr (lgB b)) (B.v vLG = nv w l)) := by
  refine Runs.blk rfl ?_
  refine Runs.step' (HExec.setc sB ((b : ℕ) : ℤ) A c) ((Runs.prim (HExec.udiv vLG vWH sB _ c)).mono
    le_rfl ?_) (by nlinarith)
  rintro B c' ⟨rfl, rfl⟩
  have hbb : b ≤ b * l := Nat.le_mul_of_pos_right b hl
  simp only [ivn]
  simp (config := {decide := true}) [hW]
  rw [nv_udiv hbl (by omega), Nat.mul_div_cancel_left l hb]

theorem tauB_runs (r l X : ℕ) (hX : 1 ≤ X) (A : St w) (c : ℕ) (h1 : A.v vTAU = nv w r)
    (h2 : A.v vLG = nv w l) :
    Runs E tauB A c (2 * X) (fun B c' => c' = c ∧
      BP A B (wr tauB) (B.v vTAU = nv w (r * l ^ 2))) := by
  refine Runs.blk rfl ?_
  refine Runs.step' (HExec.mul vTAU vTAU vLG A c) ((Runs.prim (HExec.mul vTAU vTAU vLG _ c)).mono
    le_rfl ?_) (by omega)
  rintro B c' ⟨rfl, rfl⟩
  simp (config := {decide := true}) [h1, h2, nv_mul]
  congr 1; ring

theorem LB_runs (t X : ℕ) (hX : 1 ≤ X) (A : St w) (c : ℕ) (h1 : A.v vTAU = nv w t) :
    Runs E LB A c ((cC ((6 : ℕ) : ℤ) + 1) * X) (fun B c' => c' = c ∧
      BP A B (wr LB) (B.v vL = nv w (6 * t))) := by
  refine Runs.blk rfl ?_
  refine Runs.step' (HExec.setc sK ((6 : ℕ) : ℤ) A c) ((Runs.prim (HExec.mul vL sK vTAU _ c)).mono
    le_rfl ?_) (by nlinarith)
  rintro B c' ⟨rfl, rfl⟩
  simp only [ivn]
  simp (config := {decide := true}) [h1, nv_mul]

theorem cmB_runs (x : Fin NV) (hx : x ≠ sK) (k l X : ℕ) (hX : 1 ≤ X) (A : St w) (c : ℕ)
    (h1 : A.v vLG = nv w l) (hxl : vLG ≠ sK) :
    Runs E (cmB x k) A c ((cC (k : ℤ) + 1) * X) (fun B c' => c' = c ∧
      BP A B (wr (cmB x k)) (B.v x = nv w (k * l))) := by
  refine Runs.blk rfl ?_
  refine Runs.step' (HExec.setc sK ((k : ℕ) : ℤ) A c) ((Runs.prim (HExec.mul x sK vLG _ c)).mono
    le_rfl ?_) (by nlinarith)
  rintro B c' ⟨rfl, rfl⟩
  simp only [ivn]
  simp (config := {decide := true}) [h1, nv_mul, hx.symm, hxl]

theorem RpB_runs (r l X : ℕ) (hX : 1 ≤ X) (A : St w) (c : ℕ) (h1 : A.v vRP = nv w r)
    (h2 : A.v vLG = nv w l) :
    Runs E RpB A c (3 * X) (fun B c' => c' = c ∧
      BP A B (wr RpB) (B.v vRP = nv w (r * l ^ 3))) := by
  refine Runs.blk rfl ?_
  refine Runs.step' (HExec.mul vRP vRP vLG A c) (Runs.step' (HExec.mul vRP vRP vLG _ c)
    ((Runs.prim (HExec.mul vRP vRP vLG _ c)).mono le_rfl ?_) le_rfl) (by omega)
  rintro B c' ⟨rfl, rfl⟩
  simp (config := {decide := true}) [h1, h2, nv_mul]
  congr 1; ring

theorem thB_runs (n l X : ℕ) (hX : 1 ≤ X) (A : St w) (c : ℕ) (h1 : A.v vN = nv w n)
    (h2 : A.v vLG = nv w l) :
    Runs E thB A c ((cC ((2 : ℕ) : ℤ) + 4) * X) (fun B c' => c' = c ∧
      BP A B (wr thB) (B.v vTH = nv w (2 * n ^ 2 * l ^ 2))) := by
  refine Runs.blk rfl ?_
  refine Runs.step' (HExec.setc sK ((2 : ℕ) : ℤ) A c) (Runs.step' (HExec.mul vTH vN vN _ c)
    (Runs.step' (HExec.mul vTH vTH sK _ c) (Runs.step' (HExec.mul vTH vTH vLG _ c)
    ((Runs.prim (HExec.mul vTH vTH vLG _ c)).mono le_rfl ?_) le_rfl) le_rfl) le_rfl) (by nlinarith)
  rintro B c' ⟨rfl, rfl⟩
  simp only [ivn]
  simp (config := {decide := true}) [h1, h2, nv_mul]
  congr 1; ring

theorem sBk_runs (r n X : ℕ) (hX : 1 ≤ X) (hw : 2 ≤ w) (hr : 3 * r < 2 ^ (w - 1))
    (hn : n < 2 ^ (w - 1)) (A : St w) (c : ℕ) (h1 : A.v vS = nv w r) (h2 : A.v vN = nv w n) :
    Runs E sBk A c ((cC ((3 : ℕ) : ℤ) + 48) * X) (fun B c' => c' = c ∧
      BP A B (wr sBk) (B.v vS = nv w (min (3 * r) n))) := by
  refine Runs.blk rfl ?_
  refine Runs.step' (k2 := 1 + (40 + (max 0 2 + 5))) (HExec.setc sK ((3 : ℕ) : ℤ) A c) ?_
    (le_trans (by norm_num) (Nat.le_mul_of_pos_right _ hX))
  refine Runs.step' (k2 := 40 + (max 0 2 + 5)) (HExec.mul vS sK vS _ c) ?_ le_rfl
  refine Runs.seq' (k2 := max 0 2 + 5) (ltS_runs vS vN sC sD _ c) (fun B3 c3 h3 => ?_) le_rfl
  obtain ⟨hC, hfr, -, -, rfl⟩ := h3
  set B2 := ((A.setv sK (BitVec.ofInt w ((3 : ℕ) : ℤ))).setv vS
    ((A.setv sK (BitVec.ofInt w ((3 : ℕ) : ℤ))).v sK *
      (A.setv sK (BitVec.ofInt w ((3 : ℕ) : ℤ))).v vS)) with hB2
  have e1 : B2.v vS = nv w (3 * r) := by
    simp only [hB2, ivn]; simp (config := {decide := true}) [h1, nv_mul]
  have e2 : B2.v vN = nv w n := by
    simp only [hB2, ivn]; simp (config := {decide := true}) [h2]
  have hS3 : B3.v vS = nv w (3 * r) := by rw [hfr vS (by decide) (by decide), e1]
  have hN3 : B3.v vN = nv w n := by rw [hfr vN (by decide) (by decide), e2]
  rw [e1, e2, nv_toInt hr, nv_toInt hn] at hC
  apply Runs.ite
  · intro hneg
    rw [hC, cond_iff hw] at hneg
    refine Runs.done ?_
    rw [hS3, min_eq_left (by exact_mod_cast hneg.le)]
  · intro hneg
    rw [hC, cond_iff hw] at hneg
    refine (Runs.prim (HExec.mov vS vN B3 _)).mono le_rfl ?_
    rintro B c' ⟨rfl, rfl⟩
    simp (config := {decide := true}) [hN3]
    rw [min_eq_right (by exact_mod_cast (not_lt.mp hneg))]

/-! ## The phase program -/

def prog (cfg : VCfg) (b : ℕ) : HS :=
  .seq (lgB b) (.seq (rootHS (cfg.c - 2 * cfg.a) (2 * cfg.c) vTAU) (.seq tauB (.seq LB
  (.seq (rootHS (cfg.c + 2 * cfg.a) (2 * cfg.c) vS) (.seq sBk
  (.seq (rootHS (3 * cfg.c + 2 * cfg.a) (2 * cfg.c) vRP) (.seq RpB
  (.seq (cmB vK cfg.cK) (.seq (cmB vJ cfg.cJ) (.seq (cmB vNA cfg.cA)
  (.seq (rootHS (2 * cfg.a) cfg.c vT) thB)))))))))))

theorem prog_ef (cfg : VCfg) (b : ℕ) : (prog cfg b).EvalFree := by
  simp [prog, lgB, tauB, LB, sBk, RpB, cmB, thB, HS.EvalFree, rootHS_ef, ltS]

def kap (cfg : VCfg) (b : ℕ) : ℕ :=
  (cC (b : ℤ) + 1) +
  (cfg.c - 2 * cfg.a + 2 * (2 * cfg.c) + 112) +
  2 +
  (cC ((6 : ℕ) : ℤ) + 1) +
  (cfg.c + 2 * cfg.a + 2 * (2 * cfg.c) + 112) +
  (cC ((3 : ℕ) : ℤ) + 48) +
  (3 * cfg.c + 2 * cfg.a + 2 * (2 * cfg.c) + 112) +
  3 +
  (cC (cfg.cK : ℤ) + 1) +
  (cC (cfg.cJ : ℤ) + 1) +
  (cC (cfg.cA : ℤ) + 1) +
  (2 * cfg.a + 2 * cfg.c + 112) +
  (cC ((2 : ℕ) : ℤ) + 4)

def kapS (cfg : VCfg) (b X : ℕ) : ℕ :=
  (cC (b : ℤ) + 1) * X + ((cfg.c - 2 * cfg.a + 2 * (2 * cfg.c) + 112) * X + (2 * X + ((cC ((6 : ℕ) : ℤ) + 1) * X + ((cfg.c + 2 * cfg.a + 2 * (2 * cfg.c) + 112) * X + ((cC ((3 : ℕ) : ℤ) + 48) * X + ((3 * cfg.c + 2 * cfg.a + 2 * (2 * cfg.c) + 112) * X + (3 * X + ((cC (cfg.cK : ℤ) + 1) * X + ((cC (cfg.cJ : ℤ) + 1) * X + ((cC (cfg.cA : ℤ) + 1) * X + ((2 * cfg.a + 2 * cfg.c + 112) * X + ((cC ((2 : ℕ) : ℤ) + 4) * X))))))))))))

theorem main (cfg : VCfg) (b n : ℕ) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) (hn1 : 1 ≤ n)
    (hb : 0 < b) (hw : 2 ≤ w) (hfit : (n + 2) ^ (4 * cfg.c + 4) < 2 ^ (w - 1))
    (hbl : b * lg n < 2 ^ (w - 1)) (A : St w) (c : ℕ) (hn : A.v vN = nv w n)
    (hW : A.v vWH = nv w (b * lg n)) :
    Runs E (prog cfg b) A c (kapS cfg b ((n + 1) ^ 2)) (fun B c' => c' = c ∧ B.a = A.a ∧
      B.e = A.e ∧ VL B [vN, vWH, 12, 13, 14, vBR] A.v ∧
      B.v vLG = nv w (lg n) ∧ B.v vTAU = nv w (cfg.tau n) ∧ B.v vL = nv w (cfg.L n) ∧
      B.v vS = nv w (cfg.s n) ∧ B.v vRP = nv w (cfg.Rp n) ∧ B.v vK = nv w (cfg.K n) ∧
      B.v vJ = nv w (cfg.J n) ∧ B.v vNA = nv w (cfg.NA n) ∧ B.v vT = nv w (cfg.T n) ∧
      B.v vTH = nv w (theta n)) := by
  set X := (n + 1) ^ 2 with hXdef
  have hX : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hfit2 : (n + 2) ^ (2 * (2 * cfg.c)) < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hfit
  have hfit1 : (n + 2) ^ (2 * cfg.c) < 2 ^ (w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hfit
  have hn2 : n ^ 2 < 2 ^ (w - 1) := by
    have : n ^ 2 ≤ (n + 2) ^ (4 * cfg.c + 4) :=
      (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have V0 : VL A [vN, vWH, 12, 13, 14, vBR] A.v := fun _ _ => rfl
  unfold kapS
  -- 1: lg
  refine Runs.seq (lgB_runs b (lg n) X hX hb (by unfold lg; omega) hbl A c hW) (fun B1 c1 h1 => ?_)
  obtain ⟨rfl, ha1, he1, hf1, hv1⟩ := h1
  have V1 := (VL.fr (W := [sB, vLG]) hf1 (by decide) V0).cons hv1
  -- 2: root 1
  refine Runs.seq (root_runs (cfg.c - 2 * cfg.a) (2 * cfg.c) vTAU (by decide) (by decide)
    (by omega) (by omega) n hn1 hw hfit2 B1 _ (by rw [V1 vN (by decide)]; simpa (config := {decide := true}) [Function.update_apply] using hn))
    (fun B2 c2 h2 => ?_)
  obtain ⟨rfl, ha2, he2, hf2, hv2⟩ := h2
  have V2 := VL.fr hf2 (by decide) V1
  -- 3: tau
  refine Runs.seq (tauB_runs _ (lg n) X hX B2 _ hv2 (by rw [V2 vLG (by decide)]; simp (config := {decide := true}) [Function.update_apply]))
    (fun B3 c3 h3 => ?_)
  obtain ⟨rfl, ha3, he3, hf3, hv3⟩ := h3
  have V3 := (VL.fr hf3 (by decide) V2).cons hv3
  -- 4: L
  refine Runs.seq (LB_runs _ X hX B3 _ hv3) (fun B4 c4 h4 => ?_)
  obtain ⟨rfl, ha4, he4, hf4, hv4⟩ := h4
  have V4 := (VL.fr hf4 (by decide) V3).cons hv4
  -- 5: root 2
  refine Runs.seq (root_runs (cfg.c + 2 * cfg.a) (2 * cfg.c) vS (by decide) (by decide)
    (by omega) (by omega) n hn1 hw hfit2 B4 _ (by rw [V4 vN (by decide)]; simpa (config := {decide := true}) [Function.update_apply] using hn))
    (fun B5 c5 h5 => ?_)
  obtain ⟨rfl, ha5, he5, hf5, hv5⟩ := h5
  have V5 := VL.fr hf5 (by decide) V4
  -- 6: s
  have hr2 := iroot_le_sq n (cfg.c + 2 * cfg.a) (2 * cfg.c) (by omega) hn1 (by omega)
  refine Runs.seq (sBk_runs _ n X hX hw ?_ (lt_of_le_of_lt (Nat.le_self_pow (by norm_num) n) hn2) B5 _ hv5
    (by rw [V5 vN (by decide)]; simpa (config := {decide := true}) [Function.update_apply] using hn)) (fun B6 c6 h6 => ?_)
  · have : 3 * n ^ 2 ≤ (n + 2) ^ (4 * cfg.c + 4) := by
      have h4 : 4 ≤ (n + 2) ^ 2 := by nlinarith
      calc 3 * n ^ 2 ≤ (n + 2) ^ 2 * (n + 2) ^ 2 := by nlinarith
        _ = (n + 2) ^ 4 := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨rfl, ha6, he6, hf6, hv6⟩ := h6
  have V6 := (VL.fr hf6 (by decide) V5).cons hv6
  -- 7: root 3
  refine Runs.seq (root_runs (3 * cfg.c + 2 * cfg.a) (2 * cfg.c) vRP (by decide) (by decide)
    (by omega) (by omega) n hn1 hw hfit2 B6 _ (by rw [V6 vN (by decide)]; simpa (config := {decide := true}) [Function.update_apply] using hn))
    (fun B7 c7 h7 => ?_)
  obtain ⟨rfl, ha7, he7, hf7, hv7⟩ := h7
  have V7 := VL.fr hf7 (by decide) V6
  -- 8: Rp
  refine Runs.seq (RpB_runs _ (lg n) X hX B7 _ hv7 (by rw [V7 vLG (by decide)]; simp (config := {decide := true}) [Function.update_apply]))
    (fun B8 c8 h8 => ?_)
  obtain ⟨rfl, ha8, he8, hf8, hv8⟩ := h8
  have V8 := (VL.fr hf8 (by decide) V7).cons hv8
  -- 9-11: K, J, NA
  refine Runs.seq (cmB_runs vK (by decide) cfg.cK (lg n) X hX B8 _
    (by rw [V8 vLG (by decide)]; simp (config := {decide := true}) [Function.update_apply]) (by decide)) (fun B9 c9 h9 => ?_)
  obtain ⟨rfl, ha9, he9, hf9, hv9⟩ := h9
  have V9 := (VL.fr (W := [sK, vK]) hf9 (by decide) V8).cons hv9
  refine Runs.seq (cmB_runs vJ (by decide) cfg.cJ (lg n) X hX B9 _
    (by rw [V9 vLG (by decide)]; simp (config := {decide := true}) [Function.update_apply]) (by decide)) (fun B10 c10 h10 => ?_)
  obtain ⟨rfl, ha10, he10, hf10, hv10⟩ := h10
  have V10 := (VL.fr (W := [sK, vJ]) hf10 (by decide) V9).cons hv10
  refine Runs.seq (cmB_runs vNA (by decide) cfg.cA (lg n) X hX B10 _
    (by rw [V10 vLG (by decide)]; simp (config := {decide := true}) [Function.update_apply]) (by decide)) (fun B11 c11 h11 => ?_)
  obtain ⟨rfl, ha11, he11, hf11, hv11⟩ := h11
  have V11 := (VL.fr (W := [sK, vNA]) hf11 (by decide) V10).cons hv11
  -- 12: root 4
  have hfit4 : (n + 2) ^ (2 * cfg.c) < 2 ^ (w - 1) := hfit1
  refine Runs.seq (root_runs (2 * cfg.a) cfg.c vT (by decide) (by decide)
    (by omega) (by omega) n hn1 hw hfit4 B11 _ (by rw [V11 vN (by decide)]; simpa (config := {decide := true}) [Function.update_apply] using hn))
    (fun B12 c12 h12 => ?_)
  obtain ⟨rfl, ha12, he12, hf12, hv12⟩ := h12
  have V12 := (VL.fr hf12 (by decide) V11).cons hv12
  -- 13: theta
  refine (thB_runs n (lg n) X hX B12 _ (by rw [V12 vN (by decide)]; simpa (config := {decide := true}) [Function.update_apply] using hn)
    (by rw [V12 vLG (by decide)]; simp (config := {decide := true}) [Function.update_apply])).mono le_rfl ?_
  rintro B13 c13 ⟨rfl, ha13, he13, hf13, hv13⟩
  have V13 := (VL.fr hf13 (by decide) V12).cons hv13
  have hr1 := one_le_iroot n (cfg.c - 2 * cfg.a) (2 * cfg.c) (by omega) hn1
  have hr4 := one_le_iroot n (2 * cfg.a) cfg.c (by omega) hn1
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha13, ha12, ha11, ha10, ha9, ha8, ha7, ha6, ha5, ha4, ha3, ha2, ha1]
  · rw [he13, he12, he11, he10, he9, he8, he7, he6, he5, he4, he3, he2, he1]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [V13 _ (by decide)] <;>
      simp [Function.update_apply, vN, vWH, vLG, vTAU, vL, vS, vRP, vK, vJ, vNA, vT, vTH, vBR]
  · rw [V13 vLG (by decide)]; simp [Function.update_apply, vN, vWH, vLG, vTAU, vL, vS, vRP, vK, vJ, vNA, vT, vTH, vBR]
  · rw [V13 vTAU (by decide)]; simp [Function.update_apply, vN, vWH, vLG, vTAU, vL, vS, vRP, vK, vJ, vNA, vT, vTH, vBR]
    unfold RecoveryStorage3SUM.Variant.Cfg.tau rootP; rw [max_eq_right hr1]
  · rw [V13 vL (by decide)]; simp [Function.update_apply, vN, vWH, vLG, vTAU, vL, vS, vRP, vK, vJ, vNA, vT, vTH, vBR]
    unfold RecoveryStorage3SUM.Variant.Cfg.L RecoveryStorage3SUM.Variant.Cfg.tau rootP
    rw [max_eq_right hr1]
  · rw [V13 vS (by decide)]; simp [Function.update_apply, vN, vWH, vLG, vTAU, vL, vS, vRP, vK, vJ, vNA, vT, vTH, vBR]; rfl
  · rw [V13 vRP (by decide)]; simp [Function.update_apply, vN, vWH, vLG, vTAU, vL, vS, vRP, vK, vJ, vNA, vT, vTH, vBR]; rfl
  · rw [V13 vK (by decide)]; simp [Function.update_apply, vN, vWH, vLG, vTAU, vL, vS, vRP, vK, vJ, vNA, vT, vTH, vBR]; rfl
  · rw [V13 vJ (by decide)]; simp [Function.update_apply, vN, vWH, vLG, vTAU, vL, vS, vRP, vK, vJ, vNA, vT, vTH, vBR]; rfl
  · rw [V13 vNA (by decide)]; simp [Function.update_apply, vN, vWH, vLG, vTAU, vL, vS, vRP, vK, vJ, vNA, vT, vTH, vBR]; rfl
  · rw [V13 vT (by decide)]; simp [Function.update_apply, vN, vWH, vLG, vTAU, vL, vS, vRP, vK, vJ, vNA, vT, vTH, vBR]
    unfold RecoveryStorage3SUM.Variant.Cfg.T rootP; rw [max_eq_right hr4]
  · rw [V13 vTH (by decide)]; simp [Function.update_apply, vN, vWH, vLG, vTAU, vL, vS, vRP, vK, vJ, vNA, vT, vTH, vBR]; rfl

end RS3_PR2P

namespace RS3_PR2P

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.PR RS3_RR
open RecoveryStorage3SUM.Variant (lg theta iroot rootP)

theorem lg_le (n : ℕ) : lg n ≤ n + 2 := by
  have h1 := Nat.pow_log_le_self 2 (show n + 2 ≠ 0 by omega)
  have h2 : Nat.log 2 (n + 2) < 2 ^ Nat.log 2 (n + 2) := Nat.lt_two_pow_self
  unfold lg; omega

theorem vals_le (cfg : VCfg) (n : ℕ) (hn1 : 1 ≤ n) (hc : 0 < cfg.c) (hac : 2 * cfg.a ≤ cfg.c) :
    lg n ≤ (n + 2) ^ 6 ∧ cfg.tau n ≤ (n + 2) ^ 6 ∧ cfg.L n ≤ (n + 2) ^ 6 ∧
      cfg.s n ≤ (n + 2) ^ 6 ∧ cfg.Rp n ≤ (n + 2) ^ 6 ∧ cfg.T n ≤ (n + 2) ^ 6 ∧
      theta n ≤ (n + 2) ^ 6 := by
  set y := n + 2 with hy
  have hl : lg n ≤ y := lg_le n
  have hy3 : 3 ≤ y := by omega
  have hn2 : n ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have p1 : y ≤ y ^ 6 := Nat.le_self_pow (by norm_num) y
  have p2 : y ^ 2 ≤ y ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have p4 : y ^ 4 ≤ y ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have p5 : y ^ 5 ≤ y ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e4 : y ^ 4 = y ^ 2 * y ^ 2 := by ring
  have e5 : y ^ 5 = y ^ 2 * y ^ 3 := by ring
  have e6 : y ^ 6 = y ^ 2 * y ^ 4 := by ring
  have hy2 : 9 ≤ y ^ 2 := by nlinarith
  have r1 := iroot_le_sq n (cfg.c - 2 * cfg.a) (2 * cfg.c) (by omega) hn1 (by omega)
  have r3 := iroot_le_sq n (3 * cfg.c + 2 * cfg.a) (2 * cfg.c) (by omega) hn1 (by omega)
  have r4 := iroot_le_sq n (2 * cfg.a) cfg.c (by omega) hn1 (by omega)
  have hn1' : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  have ht : cfg.tau n ≤ y ^ 4 := by
    unfold RecoveryStorage3SUM.Variant.Cfg.tau
    rw [e4]
    exact Nat.mul_le_mul ((max_le hn1' r1).trans hn2) (Nat.pow_le_pow_left hl 2)
  refine ⟨hl.trans p1, ht.trans p4, ?_, ?_, ?_, ?_, ?_⟩
  · unfold RecoveryStorage3SUM.Variant.Cfg.L
    rw [e6]; nlinarith
  · unfold RecoveryStorage3SUM.Variant.Cfg.s
    exact (min_le_right _ _).trans (by omega)
  · unfold RecoveryStorage3SUM.Variant.Cfg.Rp
    refine le_trans ?_ p5
    rw [e5]; exact Nat.mul_le_mul (r3.trans hn2) (Nat.pow_le_pow_left hl 3)
  · unfold RecoveryStorage3SUM.Variant.Cfg.T
    exact ((max_le hn1' r4).trans hn2).trans p2
  · unfold theta
    have : n ^ 2 * lg n ^ 2 ≤ y ^ 2 * y ^ 2 := Nat.mul_le_mul hn2 (Nat.pow_le_pow_left hl 2)
    rw [e6]; nlinarith

theorem w_lt (w : ℕ) (hw : 16 ≤ w) : w < 2 ^ (w - 1) := by
  have h1 : w - 2 < 2 ^ (w - 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
    rw [show w - 1 = (w - 2) + 1 by omega, pow_succ]; ring
  have h3 : 2 ≤ 2 ^ (w - 2) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (w - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem K_le (cfg : VCfg) (n k : ℕ) (hk : k ≤ cfg.cJ + cfg.cK + cfg.cA + 12) :
    k * lg n ≤ bigI cfg n := by
  unfold bigI
  set S := cfg.cJ + cfg.cK + cfg.cA + 12
  have h1 : S ≤ S ^ 4 := Nat.le_self_pow (by norm_num) S
  have h2 : lg n ≤ (n + 2) ^ 10 := (lg_le n).trans (Nat.le_self_pow (by norm_num) _)
  exact Nat.mul_le_mul (hk.trans h1) h2

theorem nv_of_VI {w : ℕ} {A : St w} {x : Fin NV} {a : ℕ} (h : VI A x (a : ℤ)) : A.v x = nv w a := by
  unfold VI at h; rw [← iv_toInt (A.v x), h]; rfl

end RS3_PR2P

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR RS3_PR2P in
open RecoveryStorage3SUM.Variant (lg theta) in
theorem solution (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    X.cfg.n0 < X.n → ∀ (A : St X.w) c, X.S_in A → X.ExtInit A →
    Runs X.E ph A c (κ * X.shPar) (fun A' c' => X.S_par A' ∧ X.ExtInit A' ∧ c' = c) := by
  refine ⟨prog S.cfg S.b, prog_ef _ _, kap S.cfg S.b, ?_⟩
  intro X hS hG hn A c hin hext
  subst hS
  obtain ⟨-, hWO, hc, hac, -⟩ := hG
  obtain ⟨hw16, -, hWin, hfit, -, -, -⟩ := hWO
  replace hw16 : 16 ≤ X.w := hw16
  replace hWin : Win X.w (bigI X.cfg X.n + X.Gd.P.length) := hWin
  replace hfit : (X.n + 2) ^ (4 * X.cfg.c + 4) < 2 ^ (X.w - 2) := hfit
  have hn1 : 1 ≤ X.n := by omega
  have hwdef : X.w = X.b * lg X.n := rfl
  have hb : 0 < X.b := by
    rcases Nat.eq_zero_or_pos X.b with h | h
    · rw [hwdef, h] at hw16; simp at hw16
    · exact h
  have hwlt := w_lt X.w hw16
  have hfit' : (X.n + 2) ^ (4 * X.cfg.c + 4) < 2 ^ (X.w - 1) :=
    lt_of_lt_of_le hfit (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hnA : A.v vN = nv X.w X.n := nv_of_VI hin.1
  have hWA : A.v vWH = nv X.w (X.b * lg X.n) := by rw [← hwdef]; exact nv_of_VI hin.2.1
  refine (main X.cfg X.b X.n hc hac hn1 hb (by omega) hfit' (by rw [← hwdef]; exact hwlt) A c
    hnA hWA).mono (le_of_eq (by unfold kapS kap PCtx.shPar; ring)) ?_
  rintro B c' ⟨rfl, ha, he, hV, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := vals_le X.cfg X.n hn1 hc hac
  have hP : (X.n + 2) ^ 6 < 2 ^ (X.w - 1) :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hfit'
  have hBig : bigI X.cfg X.n < 2 ^ (X.w - 1) := by
    have := hWin; unfold Win at this; omega
  have vi : ∀ (x : Fin NV) (a : ℕ), B.v x = nv X.w a → a < 2 ^ (X.w - 1) → VI B x (a : ℤ) :=
    fun x a h hlt => by unfold VI; rw [h, nv_toInt hlt]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, vi _ _ h1 (lt_of_le_of_lt b1 hP), vi _ _ h2 (lt_of_le_of_lt b2 hP),
    vi _ _ h3 (lt_of_le_of_lt b3 hP), vi _ _ h4 (lt_of_le_of_lt b4 hP),
    vi _ _ h5 (lt_of_le_of_lt b5 hP),
    vi _ _ h6 (lt_of_le_of_lt (K_le X.cfg X.n _ (by omega)) hBig),
    vi _ _ h7 (lt_of_le_of_lt (K_le X.cfg X.n _ (by omega)) hBig),
    vi _ _ h8 (lt_of_le_of_lt (K_le X.cfg X.n _ (by omega)) hBig),
    vi _ _ h9 (lt_of_le_of_lt b6 hP), vi _ _ h10 (lt_of_le_of_lt b7 hP)⟩, ?_, rfl⟩
  · unfold VI; rw [hV vN (by decide)]; exact hin.1
  · unfold VI; rw [hV vWH (by decide)]; exact hin.2.1
  · unfold ALo; rw [ha]; exact hin.2.2.1
  · unfold ALo; rw [ha]; exact hin.2.2.2.1
  · unfold VI; rw [hV vBR (by decide)]; exact hin.2.2.2.2
  · intro m; rw [he]; exact hext m
