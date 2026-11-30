-- Prove2me | Definitions.hex_3d.hex_b2.Def_ForgetAltPkC_L03_002
-- name    : ForgetAltPkC_L03_002
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T10:33:59.840931+00:00
-- url     : https://prove2.me/theorems/3db280df-f61b-5a10-ae97-a4682eb9153f
-- title:
--   Forgetting Alternation packaged proof, part 03_002
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkC_L03_002` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Definitions.hex_88.hex_a1.Def_ForgetAltPkC_L02_001
set_option autoImplicit false
section
set_option autoImplicit false
namespace ForgetAlt.FA.MIE
open Light ECL ForgetAlt.FA ForgetAlt BergeMatching.Core
structure ClsH (c : Ctx) {n : ℕ} (x : AugInstance n) (arr : ℕ → ℤ) (μ : ℕ → ℤ) : Prop where
  ext : M_extRep
  valid : x.Valid
  hb : ∀ i < 2 * n0 x + 1, 0 ≤ arr i ∧ arr i ≤ 2 * n0 x
  hK : ((4 * n0 x + 3 : ℕ) : ℤ) ≤ c.B
  hmE : ((mE x : ℕ) : ℤ) ≤ c.B
  h5 : μ 5 = n0 x
  hslot : ∀ e < mE x, ar c.m μ 6 e = xu x e ∧ ar c.m μ 7 e = xv x e ∧
    ar c.m μ 8 e = (if xm x e then 1 else 0) ∧ (open Classical in ar c.m μ 9 e = if xp x e then 1 else 0)
  hde : ∀ i < 2 * n0 x + 1, ar c.m μ 16 i = enatCode (dist (G0 x) (M0 x) .even (eV (n0 x) i)) ∧
    ar c.m μ 17 i = enatCode (dist (G0 x) (M0 x) .odd (eV (n0 x) i))
  hdk : ∀ i < 2 * n0 x + 1, arN c.m μ 43 i = dkI (G0 x) (M0 x) i
  hpar : ∀ i < 2 * n0 x + 1, ar c.m μ 36 i = arr i
theorem rsI_iff_dk {N : ℕ} {G : SimpleGraph (Fin N)} {M : G.Subgraph} {i : ℕ} (hi : i < 2 * N + 1) :
    RsI G M i ↔ dkI G M i ≠ 0 := by
  unfold RsI dkI
  rw [if_pos hi]
  constructor
  · rintro ⟨-, h⟩; rw [enatCode_of_ne h.ne]; omega
  · intro h; refine ⟨hi, ?_⟩
    unfold Reach; rw [lt_top_iff_ne_top]; intro h'; rw [h', enatCode_top] at h; exact h rfl
def treeBlk (va vb vd : ℕ) : Stmt :=
  .ite (.eq (V vd) (C 0)) .skip (.ite (.eq (V va) (mulE (C 2) (hdE 5))) .skip
    (.ite (.eq (rdE 36 (V va)) (V vb)) (.set 6 (C 1)) .skip))
theorem treeBlk_ok (c : Ctx) (P : Program) {d : ℕ} {n : ℕ} (x : AugInstance n) (arr : ℕ → ℤ)
    (μ : ℕ → ℤ) (H : ClsH c x arr μ) (va vb vd : ℕ) (σ : State) (hm : σ.mem = μ)
    (hl : ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) (hstd : Std c μ) (y z : ℕ) (hy : y < 2 * n0 x + 1)
    (hz : z < 2 * n0 x + 1) (hva : σ.loc va = y) (hvb : σ.loc vb = z)
    (hvd : σ.loc vd = dkI (G0 x) (M0 x) y) (h6 : σ.loc 6 = 0 ∨ σ.loc 6 = 1) :
    Ends c.lim P d (treeBlk va vb vd) σ 45 (fun σ' => σ'.mem = μ ∧
      (∀ x, 0 ≤ σ'.loc x ∧ σ'.loc x ≤ c.B) ∧ (∀ x, x ≠ 6 → σ'.loc x = σ.loc x) ∧
      (σ'.loc 6 = 0 ∨ σ'.loc 6 = 1) ∧
      (σ'.loc 6 = 1 ↔ (σ.loc 6 = 1 ∨
        (RsI (G0 x) (M0 x) y ∧ y ≠ 2 * n0 x ∧ (arr y).toNat = z)))) := by
  have hPB : PB c.B σ := ⟨hl, hm ▸ hstd.1⟩
  have h4 : σ.mem 4 = (BASE c.m : ℤ) := hm ▸ hstd.2
  have hrs := rsI_iff_dk (G := G0 x) (M := M0 x) hy
  have keep : ∀ (hno : ¬ (RsI (G0 x) (M0 x) y ∧ y ≠ 2 * n0 x ∧ (arr y).toNat = z)),
      (fun σ' : State => σ'.mem = μ ∧
      (∀ x, 0 ≤ σ'.loc x ∧ σ'.loc x ≤ c.B) ∧ (∀ x, x ≠ 6 → σ'.loc x = σ.loc x) ∧
      (σ'.loc 6 = 0 ∨ σ'.loc 6 = 1) ∧
      (σ'.loc 6 = 1 ↔ (σ.loc 6 = 1 ∨
        (RsI (G0 x) (M0 x) y ∧ y ≠ 2 * n0 x ∧ (arr y).toNat = z)))) σ := by
    intro hno
    exact ⟨hm, hl, fun _ _ => rfl, h6, ⟨Or.inl, fun h => h.resolve_right hno⟩⟩
  refine Ends.ite' 41 (sfc hPB _ rfl) (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost, V, C])
  · simp only [Cond.Holds, val_V, val_C, hvd] at hc
    have hc0 : dkI (G0 x) (M0 x) y = 0 := by exact_mod_cast hc
    exact Ends.skip' (keep (fun h => (hrs.1 h.1) hc0))
  · simp only [Cond.Holds, val_V, val_C, hvd] at hc
    have hc0 : dkI (G0 x) (M0 x) y ≠ 0 := fun h => hc (by rw [h])
    have hR : RsI (G0 x) (M0 x) y := hrs.2 hc0
    refine Ends.ite' 32 (sfc hPB _ rfl) (fun hc' => ?_) (fun hc' => ?_)
      (by simp [Cond.cost, Expr.cost, V, C, hdE, mulE])
    · simp only [Cond.Holds, val_V, val_mul, val_C, val_hdE, hm, H.h5, hva] at hc'
      exact Ends.skip' (keep (fun h => h.2.1 (by exact_mod_cast hc')))
    · simp only [Cond.Holds, val_V, val_mul, val_C, val_hdE, hm, H.h5, hva] at hc'
      have hy2 : y ≠ 2 * n0 x := fun h => hc' (by rw [h]; push_cast; ring)
      have hrd : (rdE 36 (V va)).val σ = arr y := by
        rw [rd_val h4 36 (V va) y (by simp [hva]), hm, H.hpar y hy]
      have hab := H.hb y hy
      refine Ends.ite' 20 (sfc hPB _ rfl) (fun hc'' => ?_) (fun hc'' => ?_)
        (by simp [Cond.cost, Expr.cost, V, C, hdE, mulE, rdE, A, addE])
      · simp only [Cond.Holds, val_V, hrd, hvb] at hc''
        refine Ends.set' (sfe hPB _ rfl) (by decide) ⟨hm, locs_update hl 6 (by norm_num)
          (by simp only [val_C]; have := c.B_ge; push_cast; omega), fun x hx => by simp [hx], by simp, ?_⟩
        simp only [Function.update_self, val_C, Nat.cast_one, true_iff]
        right; exact ⟨hR, hy2, by omega⟩
      · simp only [Cond.Holds, val_V, hrd, hvb] at hc''
        exact Ends.skip' (keep (fun h => hc'' (by have := h.2.2; omega)))
theorem setv {c : Ctx} {P : Program} {d : ℕ} {l : ℕ → ℤ} {μ : ℕ → ℤ} {x : ℕ} {e : Expr} {T : ℕ}
    {Q : State → Prop} (hPB : PB c.B ⟨l, μ⟩) (he : eok e = true) (hT : e.cost + 1 ≤ T) (v : ℤ)
    (hv : e.val ⟨l, μ⟩ = v) (hQ : Q ⟨Function.update l x v, μ⟩) :
    Ends c.lim P d (.set x e) ⟨l, μ⟩ T Q :=
  Ends.set' (sfe hPB e he) hT (by show Q ⟨Function.update l x (e.val ⟨l, μ⟩), μ⟩; rw [hv]; exact hQ)
def clsTail : Stmt :=
  .seq (.ite (.eq (rdE 8 (V 1)) (C 1))
      (.seq (.set 7 (rdE 17 (V 2))) (.set 8 (rdE 17 (V 3))))
      (.seq (.set 7 (rdE 16 (V 2))) (.set 8 (rdE 16 (V 3)))))
  (.seq (.ite (.eq (mulE (V 7) (V 8)) (C 0))
      (.seq (wr 47 (V 1) (addE (mulE (C 4) (hdE 5)) (C 2))) (wr 48 (V 1) (C 0)))
      (.seq (wr 47 (V 1) (subE (addE (V 7) (V 8)) (C 1)))
        (.ite (.lt (V 7) (V 8)) (wr 48 (V 1) (V 8)) (wr 48 (V 1) (V 7)))))
    (.set 0 (C 1)))
def TailQ (c : Ctx) {n : ℕ} (x : AugInstance n) (e : ℕ) (μ : ℕ → ℤ) : State → Prop := fun σ' =>
  Std c σ'.mem ∧ σ'.loc 0 = 1 ∧ arN c.m σ'.mem 47 e = kvE x e ∧ arN c.m σ'.mem 48 e = khE x e ∧
    ∀ a, a ≠ cell c.m 47 e → a ≠ cell c.m 48 e → σ'.mem a = μ a
theorem cdE_ar (c : Ctx) {n : ℕ} (x : AugInstance n) (arr : ℕ → ℤ) (μ : ℕ → ℤ)
    (H : ClsH c x arr μ) {e : ℕ} (he : e < mE x) (hp : xp x e) (i : ℕ) (hi : i < 2 * n0 x + 1) :
    (cdE x e i : ℤ) = ar c.m μ (if xm x e then 17 else 16) i := by
  obtain ⟨-, -, -, hm⟩ := (H.ext x H.valid).2.1 e he hp
  have := H.hde i hi
  unfold cdE rho Ed
  by_cases hxmv : xm x e = true
  · rw [if_pos (hm.1 hxmv), if_pos hxmv, Int.toNat_of_nonneg (enatCode_nonneg _), this.2]
  · rw [if_neg (fun h => hxmv (hm.2 h)), if_neg hxmv, Int.toNat_of_nonneg (enatCode_nonneg _),
      this.1]
theorem tail_ok (c : Ctx) (P : Program) (d : ℕ) {n : ℕ} (x : AugInstance n) (arr : ℕ → ℤ)
    (μ : ℕ → ℤ) (H : ClsH c x arr μ) (hstd : Std c μ) (e : ℕ) (he : e < mE x) (hp : xp x e)
    (l : ℕ → ℤ) (hl : ∀ x, 0 ≤ l x ∧ l x ≤ c.B) (hl1 : l 1 = e) (hl2 : l 2 = xu x e)
    (hl3 : l 3 = xv x e) :
    Ends c.lim P d clsTail ⟨l, μ⟩ 130 (TailQ c x e μ) := by
  obtain ⟨hy, hz, -, -⟩ := (H.ext x H.valid).2.1 e he hp
  obtain ⟨-, -, hxm, -⟩ := H.hslot e he
  have h4 : μ 4 = BASE c.m := hstd.2
  have hB0 := c.B_nonneg
  have hB := c.B_ge
  have hK := H.hK
  have heB : (e : ℤ) ≤ c.B := by have := H.hmE; push_cast at *; omega
  have hcd := cdE_ar c x arr μ H he hp
  have hcy := cdE_le (x := x) e (xu x e)
  have hcz := cdE_le (x := x) e (xv x e)
  set cy := cdE x e (xu x e) with hcy_def
  set cz := cdE x e (xv x e) with hcz_def
  have hcyB : (cy : ℤ) ≤ c.B := by push_cast at hK; omega
  have hczB : (cz : ℤ) ≤ c.B := by push_cast at hK; omega
  have hPB : PB c.B ⟨l, μ⟩ := ⟨hl, hstd.1⟩
  refine Ends.seqR (T₁ := 50) (T₂ := 80) (fun σ => σ.mem = μ ∧ (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) ∧
    σ.loc 1 = e ∧ σ.loc 7 = cy ∧ σ.loc 8 = cz) ?_ ?_ (by norm_num)
  · have hr8 : (rdE 8 (V 1)).val ⟨l, μ⟩ = ar c.m μ 8 e :=
      rd_val (σ := ⟨l, μ⟩) h4 8 (V 1) e (by simp [hl1])
    have hrd : ∀ r, (rdE r (V 2)).val ⟨l, μ⟩ = ar c.m μ r (xu x e) := fun r =>
      rd_val (σ := ⟨l, μ⟩) h4 r (V 2) _ (by simp [hl2])
    have hrd3 : ∀ r, (rdE r (V 3)).val ⟨Function.update l 7 cy, μ⟩ = ar c.m μ r (xv x e) := fun r =>
      rd_val (σ := ⟨Function.update l 7 cy, μ⟩) h4 r (V 3) _ (by simp [hl3])
    have hfin : (fun σ : State => σ.mem = μ ∧ (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) ∧
        σ.loc 1 = e ∧ σ.loc 7 = cy ∧ σ.loc 8 = cz) ⟨Function.update (Function.update l 7 cy) 8 cz, μ⟩ :=
      ⟨rfl, locs_update (locs_update hl 7 (by positivity) hcyB) 8 (by positivity) hczB,
        by simp [hl1], by simp, by simp⟩
    have hPB7 : PB c.B ⟨Function.update l 7 cy, μ⟩ := ⟨locs_update hl 7 (by positivity) hcyB, hstd.1⟩
    refine Ends.ite' 30 (sfc hPB _ rfl) (fun hc => ?_) (fun hc => ?_) (by decide)
    · have hxt : xm x e = true := by
        simp only [Cond.Holds, hr8, hxm, val_C] at hc; by_contra h; simp [h] at hc
      refine Ends.seq' 12 12 (setv hPB rfl (by decide) cy ?_ ?_) (by norm_num)
      · rw [hrd, hcd _ hy, if_pos hxt]
      · exact setv hPB7 rfl (by decide) cz (by rw [hrd3, hcd _ hz, if_pos hxt]) hfin
    · have hxt : xm x e = false := by
        simp only [Cond.Holds, hr8, hxm, val_C] at hc; by_contra h; simp_all
      refine Ends.seq' 12 12 (setv hPB rfl (by decide) cy ?_ ?_) (by norm_num)
      · rw [hrd, hcd _ hy, if_neg (by simp [hxt])]
      · exact setv hPB7 rfl (by decide) cz (by rw [hrd3, hcd _ hz, if_neg (by simp [hxt])]) hfin
  · rintro ⟨l', μ'⟩ ⟨hm', hl', h1', h7', h8'⟩
    dsimp only at hm' hl' h1' h7' h8'
    subst hm'
    have hPB' : PB c.B ⟨l', μ'⟩ := ⟨hl', hstd.1⟩
    have h1v : (V 1).val ⟨l', μ'⟩ = e := by simp [h1']
    have c47 : cell c.m 48 e ≠ cell c.m 47 e := fun h => by
      have := cell_inj (by norm_num) (by norm_num) h; omega
    have fin : ∀ μ2 : ℕ → ℤ, Std c μ2 → arN c.m μ2 47 e = kvE x e → arN c.m μ2 48 e = khE x e →
        (∀ a, a ≠ cell c.m 47 e → a ≠ cell c.m 48 e → μ2 a = μ' a) →
        Ends c.lim P d (.set 0 (C 1)) ⟨l', μ2⟩ 5 (TailQ c x e μ') := by
      intro μ2 hs2 hk hh hsm
      exact Ends.set' (safeC c _ 1 (by norm_num)) (by decide)
        ⟨hs2, by simp, hk, hh, hsm⟩
    have hy7 : (V 7).val ⟨l', μ'⟩ = cy := by simp [h7']
    have hy8 : (V 8).val ⟨l', μ'⟩ = cz := by simp [h8']
    refine Ends.seqR (T₁ := 70) (T₂ := 5) (fun σ => σ.loc = l' ∧ Std c σ.mem ∧
      arN c.m σ.mem 47 e = kvE x e ∧ arN c.m σ.mem 48 e = khE x e ∧
      ∀ a, a ≠ cell c.m 47 e → a ≠ cell c.m 48 e → σ.mem a = μ' a) ?_ ?_ (by norm_num)
    · refine Ends.ite' 60 (sfc hPB' _ rfl) (fun hc => ?_) (fun hc => ?_) (by decide)
      · simp only [Cond.Holds, val_mul, hy7, hy8, val_C, Nat.cast_zero, mul_eq_zero,
          Nat.cast_eq_zero] at hc
        have hkv : kvE x e = 4 * n0 x + 2 := by
          unfold kvE kvF; rw [if_pos hc]
        have hkh : khE x e = 0 := by
          unfold khE khF; rw [if_pos hc]
        unfold wr
        refine Ends.seq' 20 20 ?_ (by norm_num)
        refine Ends.wr (r := 47) (i := e) hPB' hstd.2 (by norm_num) rfl rfl h1v heB (by decide) ?_
        dsimp only
        set μa := Function.update μ' (cell c.m 47 e) ((addE (mulE (C 4) (hdE 5)) (C 2)).val ⟨l', μ'⟩)
          with hμa
        have hva : (addE (mulE (C 4) (hdE 5)) (C 2)).val ⟨l', μ'⟩ = ((4 * n0 x + 2 : ℕ) : ℤ) := by
          simp only [val_add, val_mul, val_C, val_hdE, H.h5]; push_cast; ring
        have hsa : Std c μa := by
          rw [hμa, hva]; exact Std.store_arr hstd (by positivity) (by push_cast at hK ⊢; omega)
        refine Ends.wr (r := 48) (i := e) (σ := ⟨l', μa⟩) ⟨hl', hsa.1⟩ hsa.2 (by norm_num) rfl rfl
          h1v heB (by decide) ?_
        refine ⟨rfl, Std.store_arr hsa le_rfl hB0, ?_, ?_, ?_⟩
        · dsimp only
          rw [arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), hμa, arN_upd_same,
            hva, hkv]; simp; omega
        · dsimp only
          rw [arN_upd_same, hkh]; simp
        · intro a ha1 ha2
          dsimp only
          rw [Function.update_of_ne ha2, hμa, Function.update_of_ne ha1]
      · simp only [Cond.Holds, val_mul, hy7, hy8, val_C, Nat.cast_zero, mul_eq_zero,
          Nat.cast_eq_zero] at hc
        have hc1 : cy ≠ 0 := fun h => hc (Or.inl h)
        have hc2 : cz ≠ 0 := fun h => hc (Or.inr h)
        have hkv : kvE x e = cy + cz - 1 := by
          unfold kvE kvF; rw [if_neg hc]
        have hkh : khE x e = max cy cz := by
          unfold khE khF; rw [if_neg hc]
        unfold wr
        refine Ends.seq' 20 30 ?_ (by norm_num)
        refine Ends.wr (r := 47) (i := e) hPB' hstd.2 (by norm_num) rfl rfl h1v heB (by decide) ?_
        dsimp only
        have hva : (subE (addE (V 7) (V 8)) (C 1)).val ⟨l', μ'⟩ = ((cy + cz - 1 : ℕ) : ℤ) := by
          simp only [val_sub, val_add, hy7, hy8, val_C]; push_cast [show 1 ≤ cy + cz by omega]; ring
        rw [hva]
        set μa := Function.update μ' (cell c.m 47 e) ((cy + cz - 1 : ℕ) : ℤ) with hμa
        have hsa : Std c μa := by
          rw [hμa]; exact Std.store_arr hstd (by positivity) (by push_cast at hK ⊢; omega)
        have hPBa : PB c.B ⟨l', μa⟩ := ⟨hl', hsa.1⟩
        have kv_ok : arN c.m μa 47 e = kvE x e := by rw [hμa, arN_upd_same, hkv]; simp
        have post : ∀ v : ℕ, v = max cy cz → (v : ℤ) ≤ c.B → (fun σ : State => σ.loc = l' ∧
            Std c σ.mem ∧ arN c.m σ.mem 47 e = kvE x e ∧ arN c.m σ.mem 48 e = khE x e ∧
            ∀ a, a ≠ cell c.m 47 e → a ≠ cell c.m 48 e → σ.mem a = μ' a)
            ⟨l', Function.update μa (cell c.m 48 e) (v : ℤ)⟩ := by
          intro v hv hvB
          refine ⟨rfl, Std.store_arr hsa (by positivity) hvB, ?_, ?_, ?_⟩
          · dsimp only
            rw [arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num), kv_ok]
          · dsimp only; rw [arN_upd_same, hkh, ← hv]; simp
          · intro a ha1 ha2
            dsimp only
            rw [Function.update_of_ne ha2, hμa, Function.update_of_ne ha1]
        refine Ends.ite' 20 (sfc hPBa _ rfl) (fun hc' => ?_) (fun hc' => ?_) (by decide)
        · simp only [Cond.Holds, val_V] at hc'
          refine Ends.wr (r := 48) (i := e) (σ := ⟨l', μa⟩) hPBa hsa.2 (by norm_num) rfl rfl
            (by simp [h1']) heB (by decide) ?_
          have : (V 8).val ⟨l', μa⟩ = ((cz : ℕ) : ℤ) := by simp [h8']
          rw [this]
          exact post cz (by rw [h7', h8'] at hc'; omega) hczB
        · simp only [Cond.Holds, val_V] at hc'
          refine Ends.wr (r := 48) (i := e) (σ := ⟨l', μa⟩) hPBa hsa.2 (by norm_num) rfl rfl
            (by simp [h1']) heB (by decide) ?_
          have : (V 7).val ⟨l', μa⟩ = ((cy : ℕ) : ℤ) := by simp [h7']
          rw [this]
          exact post cy (by rw [h7', h8'] at hc'; omega) hcyB
    · rintro ⟨l2, μ2⟩ ⟨hl2', hs2, hk, hh, hsm⟩
      dsimp only at hl2' hs2 hk hh hsm
      subst hl2'
      exact fin μ2 hs2 hk hh hsm
def clsB : Stmt :=
  .ite (.eq (rdE 9 (V 1)) (C 0)) .skip
  (.seq (.set 2 (rdE 6 (V 1))) (.seq (.set 3 (rdE 7 (V 1)))
  (.seq (.set 4 (rdE 43 (V 2))) (.seq (.set 5 (rdE 43 (V 3)))
  (.ite (.eq (addE (V 4) (V 5)) (C 0)) .skip
  (.seq (.set 6 (C 0)) (.seq (treeBlk 2 3 4) (.seq (treeBlk 3 2 5)
  (.ite (.eq (V 6) (C 1)) .skip clsTail)))))))))
def clsPost (c : Ctx) {n : ℕ} (x : AugInstance n) (arr : ℕ → ℤ) (e : ℕ) :
    (ℕ → ℤ) → (ℕ → ℤ) → ℤ → Prop := fun μ μ' r =>
  (r = 1 ↔ relI x arr e) ∧ (r = 0 ∨ r = 1) ∧
  (relI x arr e → arN c.m μ' 47 e = kvE x e ∧ arN c.m μ' 48 e = khE x e) ∧
  ∀ a, a ≠ cell c.m 47 e → a ≠ cell c.m 48 e → μ' a = μ a
theorem cls_spec (c : Ctx) (P : Program) {n : ℕ} (x : AugInstance n) (arr : ℕ → ℤ) (e : ℕ) :
    SpecP c P 0 clsB [(e : ℤ)] (fun μ => ClsH c x arr μ ∧ e < mE x) (fun _ => 420)
      (clsPost c x arr e) := by
  intro _ d μ _ hstd ⟨H, he⟩
  have hB0 := c.B_nonneg
  have hB := c.B_ge
  have h4 : μ 4 = BASE c.m := hstd.2
  have heB : (e : ℤ) ≤ c.B := by have := H.hmE; push_cast at *; omega
  have hK := H.hK
  have pbU : ∀ (l : ℕ → ℤ) (k : ℕ) (v : ℤ), PB c.B ⟨l, μ⟩ → 0 ≤ v → v ≤ c.B →
      PB c.B ⟨Function.update l k v, μ⟩ := fun l k v h h0 h1 => ⟨locs_update h.1 k h0 h1, h.2⟩
  set l0 : ℕ → ℤ := frame [0, (e : ℤ)] with hl0
  have hl0b : ∀ x, 0 ≤ l0 x ∧ l0 x ≤ c.B := frame_bnd _ (by
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> constructor <;> omega) hB0
  have hl01 : l0 1 = e := by simp [hl0]
  have hl00 : l0 0 = 0 := by simp [hl0]
  have hPB0 : PB c.B ⟨l0, μ⟩ := ⟨hl0b, hstd.1⟩
  obtain ⟨hxu, hxv, -, hxp⟩ := H.hslot e he
  have ret0 : ∀ σ' : State, σ'.mem = μ → σ'.loc 0 = 0 → ¬ relI x arr e →
      Std c σ'.mem ∧ 0 ≤ σ'.loc 0 ∧ σ'.loc 0 ≤ c.B ∧ clsPost c x arr e μ σ'.mem (σ'.loc 0) := by
    intro σ' hm h0 hn
    rw [hm, h0]
    exact ⟨hstd, le_rfl, hB0, ⟨by simp [hn], Or.inl rfl, fun h => absurd h hn, fun _ _ _ => rfl⟩⟩
  have hr9 := rd_val (σ := ⟨l0, μ⟩) h4 9 (V 1) e (by simp [hl01])
  refine Ends.ite' 400 (sfc hPB0 _ rfl) (fun hc => ?_) (fun hc => ?_) (by show _ ≤ 420; decide)
  · have hnp : ¬ xp x e := by
      intro hp
      simp only [Cond.Holds, hr9, hxp, if_pos hp, val_C] at hc
      norm_num at hc
    exact Ends.skip' (ret0 _ rfl hl00 (fun h => hnp h.2.1))
  · have hp : xp x e := by
      by_contra hnp
      apply hc
      simp only [Cond.Holds, hr9, hxp, if_neg hnp, val_C, Nat.cast_zero]
    obtain ⟨hy, hz, hyz, -⟩ := (H.ext x H.valid).2.1 e he hp
    have hyB : ((xu x e : ℕ) : ℤ) ≤ c.B := by push_cast at hK; omega
    have hzB : ((xv x e : ℕ) : ℤ) ≤ c.B := by push_cast at hK; omega
    have hdy : ar c.m μ 43 (xu x e) = dkI (G0 x) (M0 x) (xu x e) := by
      rw [← arN_eq hstd, H.hdk _ hy]
    have hdz : ar c.m μ 43 (xv x e) = dkI (G0 x) (M0 x) (xv x e) := by
      rw [← arN_eq hstd, H.hdk _ hz]
    have hdyB : ((dkI (G0 x) (M0 x) (xu x e) : ℕ) : ℤ) ≤ c.B := hdy ▸ ar_le hstd 43 _
    have hdzB : ((dkI (G0 x) (M0 x) (xv x e) : ℕ) : ℤ) ≤ c.B := hdz ▸ ar_le hstd 43 _
    set y := xu x e with hy_def
    set z := xv x e with hz_def
    set dy := dkI (G0 x) (M0 x) y with hdy_def
    set dz := dkI (G0 x) (M0 x) z with hdz_def
    set l1 := Function.update l0 2 (y : ℤ) with hl1
    set l2 := Function.update l1 3 (z : ℤ) with hl2
    set l3 := Function.update l2 4 (dy : ℤ) with hl3
    set l4 := Function.update l3 5 (dz : ℤ) with hl4
    have hPB1 : PB c.B ⟨l1, μ⟩ := pbU _ _ _ hPB0 (by positivity) hyB
    have hPB2 : PB c.B ⟨l2, μ⟩ := pbU _ _ _ hPB1 (by positivity) hzB
    have hPB3 : PB c.B ⟨l3, μ⟩ := pbU _ _ _ hPB2 (by positivity) hdyB
    have hPB4 : PB c.B ⟨l4, μ⟩ := pbU _ _ _ hPB3 (by positivity) hdzB
    refine Ends.seq' 10 390 (setv hPB0 rfl (by decide) (y : ℤ)
      (by rw [rd_val (σ := ⟨l0, μ⟩) h4 6 (V 1) e (by simp [hl01]), hxu]) ?_) (by norm_num)
    beta_reduce
    refine Ends.seq' 10 380 (setv hPB1 rfl (by decide) (z : ℤ)
      (by rw [rd_val (σ := ⟨l1, μ⟩) h4 7 (V 1) e (by simp [hl1, hl01]), hxv]) ?_) (by norm_num)
    beta_reduce
    refine Ends.seq' 10 370 (setv hPB2 rfl (by decide) (dy : ℤ)
      (by rw [rd_val (σ := ⟨l2, μ⟩) h4 43 (V 2) y (by simp [hl2, hl1]), hdy]) ?_) (by norm_num)
    beta_reduce
    refine Ends.seq' 10 360 (setv hPB3 rfl (by decide) (dz : ℤ)
      (by rw [rd_val (σ := ⟨l3, μ⟩) h4 43 (V 3) z (by simp [hl3, hl2]), hdz]) ?_) (by norm_num)
    beta_reduce
    have h40 : l4 0 = 0 := by simp [hl4, hl3, hl2, hl1, hl00]
    have h41 : l4 1 = e := by simp [hl4, hl3, hl2, hl1, hl01]
    have h42 : l4 2 = y := by simp [hl4, hl3, hl2, hl1]
    have h43 : l4 3 = z := by simp [hl4, hl3, hl2]
    have h44 : l4 4 = dy := by simp [hl4, hl3]
    have h45 : l4 5 = dz := by simp [hl4]
    refine Ends.ite' 350 (sfc hPB4 _ rfl) (fun hc => ?_) (fun hc => ?_) (by decide)
    · have hc2 : (dy : ℤ) + dz = 0 := by
        have h' : l4 4 + l4 5 = ((0 : ℕ) : ℤ) := hc
        rw [h44, h45] at h'; simpa using h'
      have hy0 : dy = 0 := by omega
      have hz0 : dz = 0 := by omega
      refine Ends.skip' (ret0 _ rfl h40 ?_)
      rintro ⟨-, -, hr, -⟩
      rcases hr with hr | hr
      · exact (rsI_iff_dk hy).1 hr hy0
      · exact (rsI_iff_dk hz).1 hr hz0
    · have hc2 : ¬ ((dy : ℤ) + dz = 0) := fun h => hc (by
        show l4 4 + l4 5 = ((0 : ℕ) : ℤ)
        rw [h44, h45]; simpa using h)
      have hrs : RsI (G0 x) (M0 x) y ∨ RsI (G0 x) (M0 x) z := by
        by_cases h0 : dy = 0
        · right; exact (rsI_iff_dk hz).2 (fun h => hc2 (by rw [h0, show dz = 0 from h]; simp))
        · left; exact (rsI_iff_dk hy).2 h0
      set l5 := Function.update l4 6 (0 : ℤ) with hl5
      have hPB5 : PB c.B ⟨l5, μ⟩ := pbU _ _ _ hPB4 le_rfl hB0
      refine Ends.seq' 2 348 (setv hPB4 rfl (by decide) 0 (by simp) ?_) (by norm_num)
      beta_reduce
      have hT1 := treeBlk_ok c P (d := d) x arr μ H 2 3 4 ⟨l5, μ⟩ rfl hPB5.1 hstd y z hy hz
        (by simp [hl5, h42]) (by simp [hl5, h43]) (by simp [hl5, h44, hdy_def]) (by simp [hl5])
      refine Ends.seqR (T₁ := 45) (T₂ := 303) _ hT1 ?_ (by norm_num)
      rintro ⟨la, μa⟩ ⟨hma, hla, hsa, h6a, hia⟩
      dsimp only at hma hla hsa h6a hia
      subst μa
      have hT2 := treeBlk_ok c P (d := d) x arr μ H 3 2 5 ⟨la, μ⟩ rfl hla hstd z y hz hy
        (by dsimp only; rw [hsa 3 (by norm_num)]; simp [hl5, h43])
        (by dsimp only; rw [hsa 2 (by norm_num)]; simp [hl5, h42])
        (by dsimp only; rw [hsa 5 (by norm_num)]; simp [hl5, h45, hdz_def]) h6a
      refine Ends.seqR (T₁ := 45) (T₂ := 258) _ hT2 ?_ (by norm_num)
      rintro ⟨lb, μb⟩ ⟨hmb, hlb, hsb, h6b, hib⟩
      dsimp only at hmb hlb hsb h6b hib
      subst μb
      have hl5_6 : l5 6 = 0 := by simp [hl5]
      have htree : lb 6 = 1 ↔ treeI x arr e := by
        rw [hib, hia, hl5_6]; unfold treeI
        constructor
        · rintro ((h | h) | h)
          · norm_num at h
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      have hPBb : PB c.B ⟨lb, μ⟩ := ⟨hlb, hstd.1⟩
      have lb_eq : ∀ k, k ≠ 6 → lb k = l5 k := fun k hk => by rw [hsb k hk, hsa k hk]
      refine Ends.ite' 130 (sfc hPBb _ rfl) (fun hc' => ?_) (fun hc' => ?_) (by decide)
      · simp only [Cond.Holds, val_V, val_C, Nat.cast_one] at hc'
        refine Ends.skip' (ret0 _ rfl ?_ (fun h => h.2.2.2 (htree.1 hc')))
        dsimp only; rw [lb_eq 0 (by norm_num)]; simp [hl5, h40]
      · simp only [Cond.Holds, val_V, val_C, Nat.cast_one] at hc'
        have hrel : relI x arr e := ⟨he, hp, hrs, fun h => hc' (htree.2 h)⟩
        refine Ends.mono' (tail_ok c P d x arr μ H hstd e he hp lb hlb
          (by rw [lb_eq 1 (by norm_num)]; simp [hl5, h41])
          (by rw [lb_eq 2 (by norm_num)]; simp [hl5, h42, hy_def])
          (by rw [lb_eq 3 (by norm_num)]; simp [hl5, h43, hz_def])) le_rfl ?_
        rintro σ' ⟨hs', h0', hk, hh, hsm⟩
        refine ⟨hs', by rw [h0']; norm_num, by rw [h0']; omega, ?_⟩
        rw [h0']
        exact ⟨⟨fun _ => hrel, fun _ => rfl⟩, Or.inr rfl, fun _ => ⟨hk, hh⟩, hsm⟩
end ForgetAlt.FA.MIE
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.MIE
open Light ECL ForgetAlt.FA
section csm
variable (κ : ℕ → ℕ) (l : List ℕ)
def Fk (j k : ℕ) : List ℕ := (l.take j).filter (fun e => κ e = k)
theorem Fk_succ {j : ℕ} (hj : j < l.length) (k : ℕ) :
    Fk κ l (j + 1) k = Fk κ l j k ++ (if κ l[j] = k then [l[j]] else []) := by
  unfold Fk
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.filter_append]
  congr 1
  by_cases h : κ l[j] = k <;> simp [h]
theorem Fk_len_succ {j : ℕ} (hj : j < l.length) (k : ℕ) :
    (Fk κ l (j + 1) k).length = (Fk κ l j k).length + if κ l[j] = k then 1 else 0 := by
  rw [Fk_succ κ l hj, List.length_append]
  split_ifs <;> simp
theorem Fk_len_le (j k : ℕ) : (Fk κ l j k).length ≤ cntK κ l k := by
  unfold Fk cntK
  exact ((List.take_prefix j l).filter _).sublist.length_le
theorem Fk_len_le_j (j k : ℕ) : (Fk κ l j k).length ≤ j := by
  unfold Fk
  exact (List.length_filter_le _ _).trans (List.length_take_le _ _)
theorem Fk_zero (k : ℕ) : Fk κ l 0 k = [] := by simp [Fk]
theorem Fk_all (k : ℕ) : Fk κ l l.length k = l.filter (fun e => κ e = k) := by
  unfold Fk; rw [List.take_length]
theorem blk_ne {k k0 r r0 : ℕ} (hr : r < cntK κ l k) (hr0 : r0 < cntK κ l k0) (hne : k ≠ k0) :
    stK κ l k + r ≠ stK κ l k0 + r0 := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := stK_lt_of_lt κ l h r hr; omega
  · have := stK_lt_of_lt κ l h r0 hr0; omega
theorem stK_le_len (R : ℕ) (hκ : ∀ e ∈ l, κ e < R) {k : ℕ} (hk : k < R) :
    stK κ l (k + 1) ≤ l.length := by
  rw [← cntK_sum R κ l hκ]; exact stK_mono κ l (by omega)
theorem sort_of_blocks (R : ℕ) (hκ : ∀ e ∈ l, κ e < R) (D : ℕ → ℕ)
    (hD : ∀ k < R, ∀ r < cntK κ l k, D (stK κ l k + r) = (l.filter (fun e => κ e = k)).getD r 0) :
    (List.range l.length).map D = sortK R κ l := by
  apply List.ext_getElem
  · simp [sortK_length R κ l hκ]
  · intro p h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hp : p < l.length := by simpa using h1
    obtain ⟨k, hk, r, hr, rfl⟩ := pos_block R κ l hκ hp
    obtain ⟨h3, h4⟩ := sortK_get R κ l hk hr
    rw [h4, hD k hk r hr, List.getD_eq_getElem _ _ hr]
end csm
theorem wrv {c : Ctx} {P : Program} {d : ℕ} {l : ℕ → ℤ} {μ : ℕ → ℤ} {r : ℕ} {e v : Expr} {i : ℕ}
    {T : ℕ} {Q : State → Prop} (hPB : PB c.B ⟨l, μ⟩) (h4 : μ 4 = (BASE c.m : ℤ)) (hr : r < 64)
    (ha : eok (A r e) = true) (hv : eok v = true) (hi : e.val ⟨l, μ⟩ = i) (hiB : (i : ℤ) ≤ c.B)
    (hT : (A r e).cost + v.cost + 1 ≤ T) (w : ℤ) (hw : v.val ⟨l, μ⟩ = w)
    (hQ : Q ⟨l, Function.update μ (cell c.m r i) w⟩) : Ends c.lim P d (wr r e v) ⟨l, μ⟩ T Q :=
  Ends.wr hPB h4 hr ha hv hi hiB hT
    (by show Q ⟨l, Function.update μ (cell c.m r i) (v.val ⟨l, μ⟩)⟩; rw [hw]; exact hQ)
def CB (c : Ctx) (dst len R : ℕ) (μ0 : ℕ → ℤ) (σ : State) : Prop :=
  (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) ∧ σ.loc 0 = 0 ∧ σ.loc 1 = len ∧ σ.loc 2 = R ∧
    Std c σ.mem ∧ Same c [] [dst, 52] (fun _ => False) μ0 σ.mem
theorem CB.loc {c : Ctx} {dst len R : ℕ} {μ0 : ℕ → ℤ} {l : ℕ → ℤ} {μ : ℕ → ℤ}
    (h : CB c dst len R μ0 ⟨l, μ⟩) {k : ℕ} (hk : 3 ≤ k) {v : ℤ} (h0 : 0 ≤ v) (h1 : v ≤ c.B) :
    CB c dst len R μ0 ⟨Function.update l k v, μ⟩ := by
  obtain ⟨hl, h0', h1', h2', hs, hsm⟩ := h
  refine ⟨locs_update hl k h0 h1, ?_, ?_, ?_, hs, hsm⟩ <;> dsimp only <;>
    rw [Function.update_of_ne (by omega)] <;> assumption
theorem CB.mem {c : Ctx} {dst len R : ℕ} {μ0 : ℕ → ℤ} {l : ℕ → ℤ} {μ : ℕ → ℤ}
    (h : CB c dst len R μ0 ⟨l, μ⟩) {r i : ℕ} (hr : r = dst ∨ r = 52) {v : ℤ} (h0 : 0 ≤ v)
    (h1 : v ≤ c.B) : CB c dst len R μ0 ⟨l, Function.update μ (cell c.m r i) v⟩ := by
  obtain ⟨hl, h0', h1', h2', hs, hsm⟩ := h
  refine ⟨hl, h0', h1', h2', Std.store_arr hs h0 h1, hsm.trans (Same.store_arr ?_ _ _)⟩
  rcases hr with rfl | rfl <;> simp
def csortB (src dst key : ℕ) : Stmt :=
  .seq (forL 3 (C 0) (V 2) (wr 52 (V 3) (C 0)))
  (.seq (forL 3 (C 0) (V 1) (.seq (.set 6 (rdE src (V 3))) (.seq (.set 4 (rdE key (V 6)))
        (wr 52 (V 4) (addE (rdE 52 (V 4)) (C 1))))))
  (.seq (.set 5 (C 0))
  (.seq (forL 3 (C 0) (V 2) (.seq (.set 4 (rdE 52 (V 3))) (.seq (wr 52 (V 3) (V 5))
        (.set 5 (addE (V 5) (V 4))))))
  (forL 3 (C 0) (V 1) (.seq (.set 6 (rdE src (V 3))) (.seq (.set 4 (rdE key (V 6)))
     (.seq (.set 7 (rdE 52 (V 4))) (.seq (wr dst (V 7) (V 6)) (wr 52 (V 4) (addE (V 7) (C 1)))))))))))
section phases
variable (c : Ctx) (P : Program) (d : ℕ) (len R : ℕ) (dst : ℕ) (μ0 : ℕ → ℤ)
theorem ph1 (hRB : (R : ℤ) ≤ c.B) (σ : State) (hσ : CB c dst len R μ0 σ) :
    Ends c.lim P d (forL 3 (C 0) (V 2) (wr 52 (V 3) (C 0))) σ (18 * R + 10)
      (fun σ' => CB c dst len R μ0 σ' ∧ ∀ k < R, arN c.m σ'.mem 52 k = 0) := by
  have hB0 := c.B_nonneg
  obtain ⟨l0, m0⟩ := σ
  let I : ℕ → State → Prop := fun j σ =>
    σ.loc 3 = j ∧ CB c dst len R μ0 σ ∧ ∀ k < j, arN c.m σ.mem 52 k = 0
  refine Ends.forL' 0 R (Nat.zero_le _) I (fun _ => 10) (safeC c _ 0 (by norm_num)) (by simp)
    ⟨by simp, hσ.loc (by norm_num) le_rfl hB0, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    ?_ ?_ ?_ ?_ ?_
  · rintro j σ - - ⟨h3, hc, -⟩
    exact ⟨h3, trivial, by simp [hc.2.2.2.1]⟩
  · intro j σ _ hj _; exact c.small_word (by push_cast; omega)
  · rintro j ⟨l, μ⟩ - hj ⟨h3, hc, hdone⟩
    dsimp only at h3
    have hjB : (j : ℤ) ≤ c.B := by omega
    refine wrv (i := j) ⟨hc.1, hc.2.2.2.2.1.1⟩ hc.2.2.2.2.1.2 (by norm_num) rfl rfl (by simp [h3]) hjB
      (by decide) 0 (by simp) ⟨h3, ?_⟩
    refine ⟨by simp, (hc.mem (Or.inr rfl) le_rfl hB0).loc (by norm_num) (by positivity)
      (by push_cast; omega), ?_⟩
    intro k hk
    show arN c.m (Function.update μ (cell c.m 52 j) 0) 52 k = 0
    rw [arN_upd_same]
    by_cases hkj : k = j
    · subst hkj; simp
    · rw [Function.update_of_ne hkj]; exact hdone k (by omega)
  · rintro σ ⟨-, hc, hdone⟩; exact ⟨hc, hdone⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, V, Expr.cost]
    omega
variable (src key : ℕ)
def lst (c : Ctx) (len src : ℕ) (μ0 : ℕ → ℤ) : List ℕ := (List.range len).map (arN c.m μ0 src)
theorem lst_len : (lst c len src μ0).length = len := by simp [lst]
theorem lst_get {j : ℕ} (hj : j < (lst c len src μ0).length) :
    (lst c len src μ0)[j] = arN c.m μ0 src j := by simp [lst]
theorem ph2 (hsrc : src < 64) (hkey : key < 64) (hs1 : src ≠ dst) (hs2 : src ≠ 52) (hk1 : key ≠ dst)
    (hk2 : key ≠ 52) (hdst : dst < 64) (hstd0 : Std c μ0)
    (hE1 : eok (rdE src (V 3)) = true) (hE2 : eok (rdE key (V 6)) = true)
    (hlenB : (len : ℤ) ≤ c.B) (hRB : (R : ℤ) ≤ c.B)
    (hkeys : ∀ p < len, arN c.m μ0 key (arN c.m μ0 src p) < R)
    (σ : State) (hσ : CB c dst len R μ0 σ) (hz : ∀ k < R, arN c.m σ.mem 52 k = 0) :
    Ends c.lim P d (forL 3 (C 0) (V 1) (.seq (.set 6 (rdE src (V 3))) (.seq (.set 4 (rdE key (V 6)))
        (wr 52 (V 4) (addE (rdE 52 (V 4)) (C 1)))))) σ (48 * len + 10)
      (fun σ' => CB c dst len R μ0 σ' ∧
        ∀ k < R, arN c.m σ'.mem 52 k = cntK (arN c.m μ0 key) (lst c len src μ0) k) := by
  have hB0 := c.B_nonneg
  set κ := arN c.m μ0 key with hκ
  set L := lst c len src μ0 with hL
  have hLl : L.length = len := lst_len c len μ0 src
  obtain ⟨l0, m0⟩ := σ
  let I : ℕ → State → Prop := fun j σ =>
    σ.loc 3 = j ∧ CB c dst len R μ0 σ ∧ ∀ k < R, arN c.m σ.mem 52 k = (Fk κ L j k).length
  refine Ends.forL' 0 len (Nat.zero_le _) I (fun _ => 40) (safeC c _ 0 (by norm_num)) (by simp)
    ⟨by simp, hσ.loc (by norm_num) le_rfl hB0, fun k hk => by rw [Fk_zero]; exact hz k hk⟩
    ?_ ?_ ?_ ?_ ?_
  · rintro j σ - - ⟨h3, hc, -⟩
    exact ⟨h3, trivial, by simp [hc.2.2.1]⟩
  · intro j σ _ hj _; exact c.small_word (by push_cast; omega)
  · rintro j ⟨l, μ⟩ - hj ⟨h3, hc, hcnt⟩
    dsimp only at h3 hcnt
    have hstd : Std c μ := hc.2.2.2.2.1
    have hsm : Same c [] [dst, 52] (fun _ => False) μ0 μ := hc.2.2.2.2.2
    have h4 : μ 4 = (BASE c.m : ℤ) := hstd.2
    have hPB : PB c.B ⟨l, μ⟩ := ⟨hc.1, hstd.1⟩
    have hjB : (j : ℤ) ≤ c.B := by omega
    set e := arN c.m μ0 src j with he
    have hk0 : κ e < R := hkeys j hj
    have hsrc_eq : ar c.m μ src j = e := by
      rw [Same.ar_eq hsm hsrc (by simp; omega), he, arN_eq hstd0]
    have hkey_eq : ar c.m μ key e = κ e := by
      rw [Same.ar_eq hsm hkey (by simp; omega), hκ, arN_eq hstd0]
    have heB : (e : ℤ) ≤ c.B := by rw [← hsrc_eq]; exact ar_le hstd _ _
    have hkB : (κ e : ℤ) ≤ c.B := by omega
    have hPB6 : PB c.B ⟨Function.update l 6 e, μ⟩ := ⟨locs_update hc.1 6 (by positivity) heB, hstd.1⟩
    have hPB4 : PB c.B ⟨Function.update (Function.update l 6 e) 4 (κ e), μ⟩ :=
      ⟨locs_update hPB6.1 4 (by positivity) hkB, hstd.1⟩
    refine Ends.seq' 10 30 (setv hPB hE1 (by simp [Expr.cost, rdE, A, addE, mulE, hdE, C, V]) e
      (by rw [rd_val (σ := ⟨l, μ⟩) h4 src (V 3) j (by simp [h3]), hsrc_eq]) ?_) (by norm_num)
    refine Ends.seq' 10 20 (setv hPB6 hE2 (by simp [Expr.cost, rdE, A, addE, mulE, hdE, C, V]) (κ e)
      (by rw [rd_val (σ := ⟨_, μ⟩) h4 key (V 6) e (by simp), hkey_eq]) ?_) (by norm_num)
    have hFk := Fk_len_le_j κ L j (κ e)
    have hval : (addE (rdE 52 (V 4)) (C 1)).val ⟨Function.update (Function.update l 6 e) 4 (κ e), μ⟩ =
        (((Fk κ L j (κ e)).length + 1 : ℕ) : ℤ) := by
      simp only [val_add, val_C]
      rw [rd_val (σ := ⟨_, μ⟩) h4 52 (V 4) (κ e) (by simp), ← arN_eq hstd, hcnt _ hk0]
      push_cast; ring
    refine wrv (i := κ e) hPB4 h4 (by norm_num) rfl rfl (by simp) hkB (by decide) _ hval ⟨by simp [h3], ?_⟩
    refine ⟨by simp, ((hc.loc (by norm_num : 3 ≤ 6) (by positivity) heB).loc (by norm_num : 3 ≤ 4)
      (by positivity) hkB |>.mem (Or.inr rfl) (by positivity) (by push_cast; omega)).loc
      (by norm_num) (by positivity) (by push_cast; omega), ?_⟩
    intro k hk
    show arN c.m (Function.update μ (cell c.m 52 (κ e)) _) 52 k = _
    rw [arN_upd_same, Fk_len_succ κ L (by omega), lst_get]
    by_cases hkk : k = κ e
    · subst hkk; simp [he]
    · rw [Function.update_of_ne hkk, hcnt k hk, if_neg (fun h => hkk h.symm)]; simp
  · rintro σ ⟨-, hc, hdone⟩
    refine ⟨hc, fun k hk => ?_⟩
    rw [hdone k hk, ← hLl, Fk_all]; rfl
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, V, Expr.cost]
    omega
theorem keys_mem (hkeys : ∀ p < len, arN c.m μ0 key (arN c.m μ0 src p) < R) :
    ∀ e ∈ lst c len src μ0, arN c.m μ0 key e < R := by
  intro e he
  simp only [lst, List.mem_map, List.mem_range] at he
  obtain ⟨p, hp, rfl⟩ := he
  exact hkeys p hp
theorem ph3 (hlenB : (len : ℤ) ≤ c.B) (hRB : (R : ℤ) ≤ c.B)
    (hkeys : ∀ p < len, arN c.m μ0 key (arN c.m μ0 src p) < R)
    (σ : State) (hσ : CB c dst len R μ0 σ) (h5 : σ.loc 5 = 0)
    (hcnt : ∀ k < R, arN c.m σ.mem 52 k = cntK (arN c.m μ0 key) (lst c len src μ0) k) :
    Ends c.lim P d (forL 3 (C 0) (V 2) (.seq (.set 4 (rdE 52 (V 3))) (.seq (wr 52 (V 3) (V 5))
        (.set 5 (addE (V 5) (V 4)))))) σ (32 * R + 10)
      (fun σ' => CB c dst len R μ0 σ' ∧
        ∀ k < R, arN c.m σ'.mem 52 k = stK (arN c.m μ0 key) (lst c len src μ0) k) := by
  have hB0 := c.B_nonneg
  set κ := arN c.m μ0 key with hκ
  set L := lst c len src μ0 with hL
  have hLl : L.length = len := lst_len c len μ0 src
  have hκL := keys_mem c len R μ0 src key hkeys
  obtain ⟨l0, m0⟩ := σ
  let I : ℕ → State → Prop := fun j σ =>
    σ.loc 3 = j ∧ CB c dst len R μ0 σ ∧ σ.loc 5 = stK κ L j ∧
      (∀ k < j, arN c.m σ.mem 52 k = stK κ L k) ∧
      (∀ k, j ≤ k → k < R → arN c.m σ.mem 52 k = cntK κ L k)
  refine Ends.forL' 0 R (Nat.zero_le _) I (fun _ => 24) (safeC c _ 0 (by norm_num)) (by simp)
    ⟨by simp, hσ.loc (by norm_num) le_rfl hB0, by simp [stK]; exact h5,
      fun k hk => absurd hk (Nat.not_lt_zero _), fun k _ hk => hcnt k hk⟩ ?_ ?_ ?_ ?_ ?_
  · rintro j σ - - ⟨h3, hc, -⟩
    exact ⟨h3, trivial, by simp [hc.2.2.2.1]⟩
  · intro j σ _ hj _; exact c.small_word (by push_cast; omega)
  · rintro j ⟨l, μ⟩ - hj ⟨h3, hc, h5', hlo, hhi⟩
    dsimp only at h3 h5' hlo hhi
    have hstd : Std c μ := hc.2.2.2.2.1
    have h4 : μ 4 = (BASE c.m : ℤ) := hstd.2
    have hPB : PB c.B ⟨l, μ⟩ := ⟨hc.1, hstd.1⟩
    have hjB : (j : ℤ) ≤ c.B := by omega
    have hst := stK_le_len κ L R hκL hj
    rw [stK_succ, hLl] at hst
    have hsucc := stK_succ κ L j
    have hcB : (cntK κ L j : ℤ) ≤ c.B := by push_cast; omega
    have hsB : (stK κ L j : ℤ) ≤ c.B := by push_cast; omega
    have hPB4 : PB c.B ⟨Function.update l 4 (cntK κ L j), μ⟩ :=
      ⟨locs_update hc.1 4 (by positivity) hcB, hstd.1⟩
    refine Ends.seq' 10 14 (setv hPB rfl (by decide) (cntK κ L j)
      (by rw [rd_val (σ := ⟨l, μ⟩) h4 52 (V 3) j (by simp [h3]), ← arN_eq hstd, hhi j le_rfl hj]) ?_)
      (by norm_num)
    refine Ends.seq' 10 4 (wrv (i := j) hPB4 h4 (by norm_num) rfl rfl (by simp [h3]) hjB (by decide)
      (stK κ L j) (by simp [h5']) ?_) (by norm_num)
    have hs2 : Std c (Function.update μ (cell c.m 52 j) (stK κ L j)) :=
      Std.store_arr hstd (by positivity) hsB
    refine setv ⟨locs_update hc.1 4 (by positivity) hcB, hs2.1⟩ rfl (by decide)
      ((stK κ L (j + 1) : ℕ) : ℤ) (by simp [h5', stK_succ]) ⟨by simp [h3], ?_⟩
    refine ⟨by simp, (((hc.loc (by norm_num : 3 ≤ 4) (by positivity) hcB).mem (Or.inr rfl)
      (by positivity) hsB).loc (by norm_num : 3 ≤ 5) (by positivity) (by push_cast; omega)).loc
      (by norm_num) (by positivity) (by push_cast; omega), by simp, ?_, ?_⟩
    · intro k hk
      show arN c.m (Function.update μ (cell c.m 52 j) _) 52 k = _
      rw [arN_upd_same]
      by_cases hkj : k = j
      · subst hkj; simp
      · rw [Function.update_of_ne hkj]; exact hlo k (by omega)
    · intro k hk1 hk2
      show arN c.m (Function.update μ (cell c.m 52 j) _) 52 k = _
      rw [arN_upd_same, Function.update_of_ne (by omega)]; exact hhi k (by omega) hk2
  · rintro σ ⟨-, hc, -, hlo, -⟩; exact ⟨hc, hlo⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, V, Expr.cost]
    omega
theorem ph4 (hsrc : src < 64) (hkey : key < 64) (hs1 : src ≠ dst) (hs2 : src ≠ 52) (hk1 : key ≠ dst)
    (hk2 : key ≠ 52) (hdst : dst < 64) (hd2 : dst ≠ 52) (hstd0 : Std c μ0)
    (hE1 : eok (rdE src (V 3)) = true) (hE2 : eok (rdE key (V 6)) = true)
    (hE3 : eok (A dst (V 7)) = true)
    (hlenB : (len : ℤ) ≤ c.B) (hRB : (R : ℤ) ≤ c.B)
    (hkeys : ∀ p < len, arN c.m μ0 key (arN c.m μ0 src p) < R)
    (σ : State) (hσ : CB c dst len R μ0 σ)
    (hst : ∀ k < R, arN c.m σ.mem 52 k = stK (arN c.m μ0 key) (lst c len src μ0) k) :
    Ends c.lim P d (forL 3 (C 0) (V 1) (.seq (.set 6 (rdE src (V 3))) (.seq (.set 4 (rdE key (V 6)))
     (.seq (.set 7 (rdE 52 (V 4))) (.seq (wr dst (V 7) (V 6)) (wr 52 (V 4) (addE (V 7) (C 1))))))))
      σ (60 * len + 10)
      (fun σ' => CB c dst len R μ0 σ' ∧
        ∀ k < R, ∀ r < cntK (arN c.m μ0 key) (lst c len src μ0) k,
          arN c.m σ'.mem dst (stK (arN c.m μ0 key) (lst c len src μ0) k + r) =
            ((lst c len src μ0).filter (fun e => arN c.m μ0 key e = k)).getD r 0) := by
  have hB0 := c.B_nonneg
  set κ := arN c.m μ0 key with hκ
  set L := lst c len src μ0 with hL
  have hLl : L.length = len := lst_len c len μ0 src
  have hκL := keys_mem c len R μ0 src key hkeys
  obtain ⟨l0, m0⟩ := σ
  let I : ℕ → State → Prop := fun j σ =>
    σ.loc 3 = j ∧ CB c dst len R μ0 σ ∧
      (∀ k < R, arN c.m σ.mem 52 k = stK κ L k + (Fk κ L j k).length) ∧
      (∀ k < R, ∀ r < (Fk κ L j k).length, arN c.m σ.mem dst (stK κ L k + r) = (Fk κ L j k).getD r 0)
  refine Ends.forL' 0 len (Nat.zero_le _) I (fun _ => 52) (safeC c _ 0 (by norm_num)) (by simp)
    ⟨by simp, hσ.loc (by norm_num) le_rfl hB0, fun k hk => by simp [Fk_zero, hst k hk],
      fun k _ r hr => by simp [Fk_zero] at hr⟩ ?_ ?_ ?_ ?_ ?_
  · rintro j σ - - ⟨h3, hc, -⟩
    exact ⟨h3, trivial, by simp [hc.2.2.1]⟩
  · intro j σ _ hj _; exact c.small_word (by push_cast; omega)
  · rintro j ⟨l, μ⟩ - hj ⟨h3, hc, hcn, hds⟩
    dsimp only at h3 hcn hds
    have hstd : Std c μ := hc.2.2.2.2.1
    have hsm : Same c [] [dst, 52] (fun _ => False) μ0 μ := hc.2.2.2.2.2
    have h4 : μ 4 = (BASE c.m : ℤ) := hstd.2
    have hPB : PB c.B ⟨l, μ⟩ := ⟨hc.1, hstd.1⟩
    have hjL : j < L.length := by omega
    set e := arN c.m μ0 src j with he
    have hLj : L[j] = e := lst_get c len μ0 src hjL
    set k0 := κ e with hk0d
    have hk0 : k0 < R := hkeys j hj
    have hsrc_eq : ar c.m μ src j = e := by
      rw [Same.ar_eq hsm hsrc (by simp; omega), he, arN_eq hstd0]
    have hkey_eq : ar c.m μ key e = k0 := by
      rw [Same.ar_eq hsm hkey (by simp; omega), hk0d, hκ, arN_eq hstd0]
    have heB : (e : ℤ) ≤ c.B := by rw [← hsrc_eq]; exact ar_le hstd _ _
    have hkB : (k0 : ℤ) ≤ c.B := by omega
    set f := (Fk κ L j k0).length with hf
    have hf1 : (Fk κ L (j + 1) k0).length = f + 1 := by
      rw [Fk_len_succ κ L hjL, hLj, if_pos rfl]
    have hfc : f + 1 ≤ cntK κ L k0 := hf1 ▸ Fk_len_le κ L (j + 1) k0
    have hst1 := stK_le_len κ L R hκL hk0
    rw [stK_succ, hLl] at hst1
    set pos := stK κ L k0 + f with hpos
    have hpB : ((pos + 1 : ℕ) : ℤ) ≤ c.B := by push_cast; omega
    have hpB' : (pos : ℤ) ≤ c.B := by push_cast at hpB ⊢; omega
    have hPB6 : PB c.B ⟨Function.update l 6 e, μ⟩ := ⟨locs_update hc.1 6 (by positivity) heB, hstd.1⟩
    have hPB4 : PB c.B ⟨Function.update (Function.update l 6 e) 4 k0, μ⟩ :=
      ⟨locs_update hPB6.1 4 (by positivity) hkB, hstd.1⟩
    set l7 := Function.update (Function.update (Function.update l 6 e) 4 k0) 7 pos with hl7
    have hl7b : ∀ x, 0 ≤ l7 x ∧ l7 x ≤ c.B := locs_update hPB4.1 7 (by positivity) hpB'
    have hPB7 : PB c.B ⟨l7, μ⟩ := ⟨hl7b, hstd.1⟩
    refine Ends.seq' 10 42 (setv hPB hE1 (by simp [Expr.cost, rdE, A, addE, mulE, hdE, C, V]) e
      (by rw [rd_val (σ := ⟨l, μ⟩) h4 src (V 3) j (by simp [h3]), hsrc_eq]) ?_) (by norm_num)
    refine Ends.seq' 10 32 (setv hPB6 hE2 (by simp [Expr.cost, rdE, A, addE, mulE, hdE, C, V]) k0
      (by rw [rd_val (σ := ⟨_, μ⟩) h4 key (V 6) e (by simp), hkey_eq]) ?_) (by norm_num)
    refine Ends.seq' 10 22 (setv hPB4 rfl (by decide) pos
      (by rw [rd_val (σ := ⟨_, μ⟩) h4 52 (V 4) k0 (by simp), ← arN_eq hstd, hcn k0 hk0]) ?_)
      (by norm_num)
    have hμ1 : Std c (Function.update μ (cell c.m dst pos) e) := Std.store_arr hstd (by positivity) heB
    refine Ends.seq' 10 12 (wrv (i := pos) hPB7 h4 hdst hE3 rfl (by simp [hl7]) hpB'
      (by simp [Expr.cost, A, addE, mulE, hdE, C, V]) e (by simp [hl7]) ?_) (by norm_num)
    have hPB7' : PB c.B ⟨l7, Function.update μ (cell c.m dst pos) e⟩ := ⟨hl7b, hμ1.1⟩
    refine wrv (i := k0) hPB7' (by rw [Function.update_of_ne (by have := @cell_ge c.m dst pos; omega)]; exact h4)
      (by norm_num) rfl rfl (by simp [hl7]) hkB (by decide) ((pos + 1 : ℕ) : ℤ) (by simp [hl7]) ⟨by simp [hl7, h3], ?_⟩
    refine ⟨by simp, ((((((hc.loc (by norm_num : 3 ≤ 6) (by positivity) heB).loc (by norm_num : 3 ≤ 4)
      (by positivity) hkB).loc (by norm_num : 3 ≤ 7) (by positivity) hpB').mem (Or.inl rfl)
      (by positivity) heB).mem (Or.inr rfl) (by positivity) hpB).loc (by norm_num) (by positivity)
      (by push_cast; omega)), ?_, ?_⟩
    · intro k hk
      show arN c.m (Function.update (Function.update μ (cell c.m dst pos) e) (cell c.m 52 k0) _) 52 k = _
      rw [arN_upd_same, arN_upd_ne _ _ _ _ hdst (by norm_num) (Ne.symm hd2)]
      by_cases hkk : k = k0
      · subst hkk; simp [hf1, hpos]; omega
      · rw [Function.update_of_ne hkk, hcn k hk, Fk_len_succ κ L hjL, hLj,
          if_neg (fun h => hkk h.symm)]; simp
    · intro k hk r hr
      show arN c.m (Function.update (Function.update μ (cell c.m dst pos) e) (cell c.m 52 k0) _) dst _ = _
      rw [arN_upd_ne _ _ _ _ (by norm_num) hdst hd2, arN_upd_same]
      rw [Fk_succ κ L hjL, hLj]
      by_cases hkk : k = k0
      · subst hkk
        rw [if_pos rfl]
        rw [Fk_succ κ L hjL, hLj, if_pos rfl, List.length_append] at hr
        simp only [List.length_singleton] at hr
        by_cases hrf : r = f
        · subst hrf
          rw [List.getD_append_right _ _ _ _ le_rfl]
          simp [hpos]
        · have hrf' : r < f := by omega
          rw [Function.update_of_ne (by omega), List.getD_append _ _ _ _ hrf']
          exact hds _ hk r hrf'
      · rw [if_neg (fun h => hkk h.symm), List.append_nil]
        rw [Fk_succ κ L hjL, hLj, if_neg (fun h => hkk h.symm), List.append_nil] at hr
        have hne : stK κ L k + r ≠ pos :=
          blk_ne κ L (lt_of_lt_of_le hr (Fk_len_le κ L j k)) (by omega : f < cntK κ L k0) hkk
        rw [Function.update_of_ne hne]
        exact hds k hk r hr
  · rintro σ ⟨-, hc, -, hds⟩
    refine ⟨hc, fun k hk r hr => ?_⟩
    have := hds k hk r (by rw [← hLl, Fk_all]; exact hr)
    rw [this, ← hLl, Fk_all]
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, V, Expr.cost]
    omega
end phases
theorem csort_spec (c : Ctx) (P : Program) (src dst key : ℕ) (hsrc : src < 64) (hkey : key < 64)
    (hdst : dst < 64) (hs1 : src ≠ dst) (hs2 : src ≠ 52) (hk1 : key ≠ dst) (hk2 : key ≠ 52)
    (hd2 : dst ≠ 52) (hE1 : eok (rdE src (V 3)) = true) (hE2 : eok (rdE key (V 6)) = true)
    (hE3 : eok (A dst (V 7)) = true) (len R : ℕ) :
    SpecP c P 0 (csortB src dst key) [(len : ℤ), (R : ℤ)]
      (fun μ => ∀ p < len, arN c.m μ key (arN c.m μ src p) < R)
      (fun _ => 120 * (len + R) + 50)
      (fun μ μ' _ => Same c [] [dst, 52] (fun _ => False) μ μ' ∧
        (List.range len).map (arN c.m μ' dst) = sortK R (arN c.m μ key) (lst c len src μ)) := by
  intro hargs d μ _ hstd hkeys
  have hB0 := c.B_nonneg
  have hlenB : (len : ℤ) ≤ c.B := (hargs _ (by simp)).2
  have hRB : (R : ℤ) ≤ c.B := (hargs _ (by simp)).2
  have hl0 : ∀ x, 0 ≤ frame [0, (len : ℤ), (R : ℤ)] x ∧ frame [0, (len : ℤ), (R : ℤ)] x ≤ c.B :=
    frame_bnd _ (by
      intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> constructor <;> omega) hB0
  have hCB : CB c dst len R μ ⟨frame [0, (len : ℤ), (R : ℤ)], μ⟩ :=
    ⟨hl0, by simp, by simp, by simp, hstd, Same.refl _ _ _ _ _⟩
  unfold csortB
  refine Ends.seqR (T₁ := 18 * R + 10) (T₂ := 48 * len + 10 + 2 + (32 * R + 10) + (60 * len + 10)) _
    (ph1 c P d len R dst μ hRB _ hCB) ?_ (by beta_reduce; omega)
  rintro σ1 ⟨hc1, hz⟩
  refine Ends.seqR (T₁ := 48 * len + 10) (T₂ := 2 + (32 * R + 10) + (60 * len + 10)) _
    (ph2 c P d len R dst μ src key hsrc hkey hs1 hs2 hk1 hk2 hdst hstd hE1 hE2 hlenB hRB hkeys σ1 hc1 hz)
    ?_ (by omega)
  rintro ⟨l2, μ2⟩ ⟨hc2, hcnt⟩
  refine Ends.seq' 2 ((32 * R + 10) + (60 * len + 10))
    (Ends.set' (safeC c _ 0 (by norm_num)) (by decide) ?_) (by omega)
  refine Ends.seqR (T₁ := 32 * R + 10) (T₂ := 60 * len + 10) _
    (ph3 c P d len R dst μ src key hlenB hRB hkeys _ (hc2.loc (by norm_num) le_rfl hB0) (by simp) hcnt)
    ?_ (by omega)
  rintro σ3 ⟨hc3, hst⟩
  refine Ends.mono' (ph4 c P d len R dst μ src key hsrc hkey hs1 hs2 hk1 hk2 hdst hd2 hstd hE1 hE2 hE3
    hlenB hRB hkeys σ3 hc3 hst) le_rfl ?_
  rintro σ4 ⟨hc4, hblk⟩
  refine ⟨hc4.2.2.2.2.1, by rw [hc4.2.1], by rw [hc4.2.1]; exact hB0, hc4.2.2.2.2.2, ?_⟩
  have := sort_of_blocks (arN c.m μ key) (lst c len src μ) R (keys_mem c len R μ src key hkeys)
    (arN c.m σ4.mem dst) hblk
  rw [lst_len] at this
  exact this
end ForgetAlt.FA.MIE
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.MIE
open Light ECL ForgetAlt.FA ForgetAlt BergeMatching.Core
noncomputable def relJ {n : ℕ} (x : AugInstance n) (arr : ℕ → ℤ) (j : ℕ) : List ℕ := by
  classical exact (List.range j).filter (fun e => decide (relI x arr e))
theorem relJ_succ {n : ℕ} (x : AugInstance n) (arr : ℕ → ℤ) (j : ℕ) :
    relJ x arr (j + 1) = relJ x arr j ++ (open Classical in if relI x arr j then [j] else []) := by
  classical
  unfold relJ
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : relI x arr j <;> simp [h]
theorem mem_relJ {n : ℕ} (x : AugInstance n) (arr : ℕ → ℤ) (j e : ℕ) :
    e ∈ relJ x arr j ↔ e < j ∧ relI x arr e := by
  classical
  unfold relJ; simp
theorem ClsH.same {c : Ctx} {n : ℕ} {x : AugInstance n} {arr : ℕ → ℤ} {μ μ' : ℕ → ℤ}
    (H : ClsH c x arr μ) {rs : List ℕ} (hs : Same c [] rs (fun _ => False) μ μ')
    (hrs : ∀ r ∈ rs, r < 64 ∧ 41 ≤ r ∧ r ≠ 43) : ClsH c x arr μ' := by
  have e : ∀ r, r < 64 → (r < 41 ∨ r = 43) → ∀ i, ar c.m μ' r i = ar c.m μ r i := by
    intro r hr hr' i
    refine Same.ar_eq hs hr (fun r' h' => ⟨(hrs r' h').1, ?_⟩) i
    have := hrs r' h'; omega
  refine ⟨H.ext, H.valid, H.hb, H.hK, H.hmE, by rw [Same.hdr_eq hs (by norm_num)]; exact H.h5, ?_, ?_, ?_, ?_⟩
  · intro e' he'
    rw [e 6 (by norm_num) (by norm_num), e 7 (by norm_num) (by norm_num), e 8 (by norm_num) (by norm_num),
      e 9 (by norm_num) (by norm_num)]
    exact H.hslot e' he'
  · intro i hi
    rw [e 16 (by norm_num) (by norm_num), e 17 (by norm_num) (by norm_num)]; exact H.hde i hi
  · intro i hi
    unfold arN; rw [e 43 (by norm_num) (by norm_num)]; exact H.hdk i hi
  · intro i hi
    rw [e 36 (by norm_num) (by norm_num)]; exact H.hpar i hi
theorem same_of_cells {c : Ctx} {μ μ' : ℕ → ℤ} {e : ℕ}
    (h : ∀ a, a ≠ cell c.m 47 e → a ≠ cell c.m 48 e → μ' a = μ a) :
    Same c [] [47, 48, 49] (fun _ => False) μ μ' := by
  intro a _ ha _
  exact h a (ha 47 (by simp) e) (ha 48 (by simp) e)
def buildB : Stmt :=
  .seq (.set 2 (C 0))
  (.seq (forL 1 (C 0) (hdE 7) (.seq (.call 69 [C 0, V 1] 3)
      (.ite (.eq (V 3) (C 1)) (.seq (wr 49 (V 2) (V 1)) (.set 2 (addE (V 2) (C 1)))) .skip)))
   (.set 0 (V 2)))
theorem build_spec (c : Ctx) (P : Program) (hP69 : P[69]? = some clsB) {n : ℕ} (x : AugInstance n)
    (arr : ℕ → ℤ) :
    SpecP c P 1 buildB [] (fun μ => ClsH c x arr μ ∧ μ 7 = mE x)
      (fun _ => 460 * mE x + 30)
      (fun μ μ' r => r = (relJ x arr (mE x)).length ∧
        lst c (relJ x arr (mE x)).length 49 μ' = relJ x arr (mE x) ∧
        (∀ e, relI x arr e → arN c.m μ' 47 e = kvE x e ∧ arN c.m μ' 48 e = khE x e) ∧
        Same c [] [47, 48, 49] (fun _ => False) μ μ') := by
  intro _ d μ hd hstd ⟨H, h7⟩
  have hB0 := c.B_nonneg
  have hB := c.B_ge
  have hmB : ((mE x : ℕ) : ℤ) ≤ c.B := H.hmE
  have hl0 : ∀ x, 0 ≤ frame [0] x ∧ frame [0] x ≤ c.B := fun x => by simp [frame_zero, hB0]
  have hlen_le : ∀ j, (relJ x arr j).length ≤ j := fun j => by
    classical
    unfold relJ; exact (List.length_filter_le _ _).trans (by simp)
  let I : ℕ → State → Prop := fun j σ =>
    σ.loc 1 = j ∧ σ.loc 0 = 0 ∧ σ.loc 2 = (relJ x arr j).length ∧
      (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) ∧ Std c σ.mem ∧
      Same c [] [47, 48, 49] (fun _ => False) μ σ.mem ∧
      (∀ p < (relJ x arr j).length, arN c.m σ.mem 49 p = (relJ x arr j).getD p 0) ∧
      (∀ e, e < j → relI x arr e → arN c.m σ.mem 47 e = kvE x e ∧ arN c.m σ.mem 48 e = khE x e)
  unfold buildB
  refine Ends.seq' 2 (460 * mE x + 28) (Ends.set' (safeC c _ 0 (by norm_num)) (by decide) ?_)
    (by beta_reduce; omega)
  have hl1 := locs_update hl0 2 (v := ((0 : ℕ) : ℤ)) le_rfl hB0
  refine Ends.seqR (T₁ := 460 * mE x + 26) (T₂ := 2) (I (mE x)) ?_ ?_ (by omega)
  · refine Ends.forL' 0 (mE x) (Nat.zero_le _) I (fun _ => 442) (safeC c _ 0 (by norm_num))
      (by simp) ⟨by simp, by simp [frame_zero], by simp [relJ], locs_update hl1 1 le_rfl hB0, hstd,
        Same.refl _ _ _ _ _, fun p hp => by simp [relJ] at hp, fun e he => absurd he (Nat.not_lt_zero _)⟩
      ?_ ?_ ?_ (fun _ h => h) ?_
    · rintro j σ - - ⟨h1, -, -, hl, hs, hsm, -⟩
      exact ⟨h1, sfe ⟨hl, hs.1⟩ _ rfl, by simp only [val_hdE]; rw [Same.hdr_eq hsm (by norm_num), h7]⟩
    · intro j σ _ hj _; exact c.small_word (by push_cast; omega)
    · rintro j ⟨l, μ1⟩ - hj ⟨h1, h0, h2, hl, hs1, hsm, hL, hK⟩
      dsimp only at h1 h0 h2 hl hs1 hsm hL hK
      have H1 : ClsH c x arr μ1 := H.same hsm (by decide)
      have hPB : PB c.B ⟨l, μ1⟩ := ⟨hl, hs1.1⟩
      have hjB : (j : ℤ) ≤ c.B := by omega
      refine Ends.seq' 424 18 ?_ (by norm_num)
      refine call1 (cls_spec c P x arr j) hP69 (by omega) (by omega) hPB rfl (by simp [h1])
        (by positivity) hjB hs1 ⟨H1, hj⟩ ?_ (by simp [Expr.cost, V])
      rintro μ2 r hs2 - - ⟨hrel, hr01, hkeys, hcells⟩
      have hsm2 : Same c [] [47, 48, 49] (fun _ => False) μ1 μ2 := same_of_cells hcells
      have hPB2 : PB c.B ⟨Function.update l 3 r, μ2⟩ := ⟨locs_update hl 3 (by omega) (by omega), hs2.1⟩
      have f49 : arN c.m μ2 49 = arN c.m μ1 49 := by
        funext i; unfold arN; congr 1
        exact hcells _ (fun h => by have := cell_inj (by norm_num) (by norm_num) h; omega)
          (fun h => by have := cell_inj (by norm_num) (by norm_num) h; omega)
      have hK2 : ∀ e, e < j → relI x arr e → arN c.m μ2 47 e = kvE x e ∧ arN c.m μ2 48 e = khE x e := by
        intro e he hr
        have g : ∀ r', (r' = 47 ∨ r' = 48) → arN c.m μ2 r' e = arN c.m μ1 r' e := by
          intro r' hr'; unfold arN; congr 1
          exact hcells _ (fun h => by have := cell_inj (by omega) (by norm_num) h; omega)
            (fun h => by have := cell_inj (by omega) (by norm_num) h; omega)
        rw [g 47 (Or.inl rfl), g 48 (Or.inr rfl)]; exact hK e he hr
      have hlenJ := hlen_le j
      refine Ends.ite' 14 (sfc hPB2 _ rfl) (fun hc => ?_) (fun hc => ?_) (by decide)
      · simp only [Cond.Holds, val_V, val_C, Function.update_self, Nat.cast_one] at hc
        have hrj : relI x arr j := hrel.1 hc
        have hJ : relJ x arr (j + 1) = relJ x arr j ++ [j] := by
          classical
          rw [relJ_succ]; simp [hrj]
        set q := (relJ x arr j).length with hq
        have hqB : (q : ℤ) ≤ c.B := by omega
        refine Ends.seq' 10 4 (wrv (i := q) hPB2 hs2.2 (by norm_num) rfl rfl (by simp [h2, hq]) hqB
          (by decide) (j : ℤ) (by simp [h1]) ?_) (by norm_num)
        have hs3 : Std c (Function.update μ2 (cell c.m 49 q) j) := Std.store_arr hs2 (by positivity) hjB
        refine setv ⟨locs_update hl 3 (by omega) (by omega), hs3.1⟩ rfl (by decide) ((q + 1 : ℕ) : ℤ)
          (by simp [h2]) ⟨by simp [h1], ?_⟩
        refine ⟨by simp, by simp [h0], by simp [hJ, hq], ?_, hs3, ?_, ?_, ?_⟩
        · exact locs_update (locs_update (locs_update hl 3 (by omega) (by omega)) 2 (by positivity)
            (by push_cast; omega)) 1 (by positivity) (by push_cast; omega)
        · exact (hsm.trans hsm2).trans (Same.store_arr (by simp) _ _)
        · intro p hp
          rw [hJ, List.length_append, List.length_singleton] at hp
          show arN c.m (Function.update μ2 (cell c.m 49 q) j) 49 p = _
          rw [arN_upd_same, f49, hJ]
          by_cases hpq : p = q
          · subst hpq; rw [Function.update_self, List.getD_append_right _ _ _ _ (le_of_eq hq), ← hq]; simp
          · rw [Function.update_of_ne hpq, List.getD_append _ _ _ _ (by omega)]
            exact hL p (by omega)
        · intro e he hr
          show arN c.m (Function.update μ2 (cell c.m 49 q) j) 47 e = _ ∧
            arN c.m (Function.update μ2 (cell c.m 49 q) j) 48 e = _
          rw [arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num),
            arN_upd_ne _ _ _ _ (by norm_num) (by norm_num) (by norm_num)]
          by_cases hej : e = j
          · subst hej; exact hkeys hr
          · exact hK2 e (by omega) hr
      · simp only [Cond.Holds, val_V, val_C, Function.update_self, Nat.cast_one] at hc
        have hr0 : r = 0 := by omega
        have hrj : ¬ relI x arr j := fun h => hc (hrel.2 h)
        have hJ : relJ x arr (j + 1) = relJ x arr j := by
          classical
          rw [relJ_succ]; simp [hrj]
        refine Ends.skip' ⟨by simp [h1], ?_⟩
        refine ⟨by simp, by simp [h0], by simp [hJ, h2], ?_, hs2, hsm.trans hsm2, ?_, ?_⟩
        · exact locs_update (locs_update hl 3 (by omega) (by omega)) 1 (by positivity)
            (by push_cast; omega)
        · intro p hp
          rw [hJ] at hp ⊢; rw [f49]; exact hL p hp
        · intro e he hr
          by_cases hej : e = j
          · subst hej; exact absurd hr hrj
          · exact hK2 e (by omega) hr
    · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, Expr.cost, hdE]
      omega
  · rintro σ ⟨-, h0, h2, hl, hs, hsm, hL, hK⟩
    refine Ends.set' trivial (by decide) ⟨hs, by simp [h2], by simp [h2]; have := hlen_le (mE x); omega, ?_⟩
    simp only [Function.update_self, val_V, h2]
    refine ⟨trivial, ?_, fun e hr => hK e ((mem_relJ x arr _ e).1 ?_).1 hr, hsm⟩
    · apply List.ext_getElem
      · simp [lst]
      · intro p h1 h2'
        simp only [lst, List.getElem_map, List.getElem_range]
        rw [hL p (by simpa [lst] using h1), List.getD_eq_getElem]
    · exact (mem_relJ x arr _ e).2 ⟨hr.1, hr⟩
end ForgetAlt.FA.MIE
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.MIE
open Light ECL ForgetAlt.FA ForgetAlt BergeMatching.Core
theorem length_foldl_addV' {n : ℕ} (l acc : List (Fin n)) :
    (l.foldl addV acc).length ≤ acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (addV acc a)
    have h2 : (addV acc a).length ≤ acc.length + 1 := by
      unfold addV; split_ifs <;> simp
    omega
theorem n0_le2m {n : ℕ} (x : AugInstance n) : n0 x ≤ 2 * x.edges.length := by
  have h := length_foldl_addV' (endpts x) []
  have h2 : (endpts x).length = 2 * x.edges.length := by
    unfold endpts
    induction x.edges with
    | nil => simp
    | cons e l ih => simp [List.flatMap_cons] at ih ⊢; omega
  unfold n0 vertsOf; simp at h; omega
theorem nodup_foldl_addV' {n : ℕ} (l acc : List (Fin n)) (h : acc.Nodup) :
    (l.foldl addV acc).Nodup := by
  induction l generalizing acc with
  | nil => simpa
  | cons a l ih =>
    apply ih
    unfold addV; split_ifs with ha
    · exact h
    · exact h.append (List.nodup_singleton a) (by simpa using ha)
theorem n0_le_n {n : ℕ} (x : AugInstance n) : n0 x ≤ n := by
  have := (nodup_foldl_addV' (endpts x) [] List.nodup_nil).length_le_card
  simpa [n0, vertsOf] using this
theorem log_bound (N n : ℕ) (h : N ≤ n) : Nat.log 2 (2 * N + 2) ≤ Nat.log 2 n + 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : N = 0 := by omega
    subst this; norm_num [Nat.log]
  · calc Nat.log 2 (2 * N + 2) ≤ Nat.log 2 (n * 2 * 2) := Nat.log_mono_right (by omega)
      _ = Nat.log 2 n + 2 := by
        rw [Nat.log_mul_base (by norm_num) (by omega), Nat.log_mul_base (by norm_num) (by omega)]
theorem sortK_congr (R : ℕ) {κ κ' : ℕ → ℕ} (l : List ℕ) (h : ∀ e ∈ l, κ e = κ' e) :
    sortK R κ l = sortK R κ' l := by
  unfold sortK; congr 1; funext k; apply List.filter_congr; intro e he; simp [h e he]
theorem relJ_pairwise {n : ℕ} (x : AugInstance n) (arr : ℕ → ℤ) (j : ℕ) :
    (relJ x arr j).Pairwise (· < ·) := by
  classical
  unfold relJ; exact List.pairwise_lt_range.filter _
theorem mem_of_map_eq {f : ℕ → ℕ} {len : ℕ} {S : List ℕ} (h : (List.range len).map f = S) {p : ℕ}
    (hp : p < len) : f p ∈ S := h ▸ List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩
theorem kvE_le {n : ℕ} (x : AugInstance n) (e : ℕ) : kvE x e ≤ 4 * n0 x + 2 := by
  unfold kvE kvF
  have := cdE_le (x := x) e (xu x e); have := cdE_le (x := x) e (xv x e)
  split_ifs <;> omega
theorem khE_le {n : ℕ} (x : AugInstance n) (e : ℕ) : khE x e ≤ 2 * n0 x + 1 := by
  unfold khE khF
  have := cdE_le (x := x) e (xu x e); have := cdE_le (x := x) e (xv x e)
  split_ifs <;> omega
theorem sorted_keyLE {n : ℕ} (x : AugInstance n) (L0 : List ℕ) (R : ℕ) (f : ℕ → ℕ) (len : ℕ)
    (h : (List.range len).map f = sortK R (kvE x) (sortK R (khE x) L0)) {p q : ℕ} (hpq : p ≤ q)
    (hq : q < len) : keyLE x (f p) (f q) := by
  rcases Nat.lt_or_eq_of_le hpq with hlt | rfl
  · have pw1 := sortK_pairwise R (khE x) L0 (fun _ _ => True)
      (List.pairwise_of_forall (fun _ _ => trivial))
    have pw1' : (sortK R (khE x) L0).Pairwise (fun a b => khE x a ≤ khE x b) :=
      pw1.imp (fun h => by rcases h with h | h <;> omega)
    have pw2 := sortK_pairwise R (kvE x) _ _ pw1'
    rw [← h, List.pairwise_map] at pw2
    have := List.pairwise_iff_getElem.1 pw2 p q (by simp; omega) (by simp; omega) hlt
    simp only [List.getElem_range] at this
    exact this
  · right; exact ⟨rfl, le_rfl⟩
end ForgetAlt.FA.MIE
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.MIE
open Light ECL ForgetAlt.FA ForgetAlt BergeMatching.Core
def mainB : Stmt :=
  .seq (.call 61 [C 0] 1)
  (.seq (.call 62 [C 0] 2)
  (.seq (.set 3 (addE (mulE (C 4) (hdE 5)) (C 3)))
  (.seq (.call 63 [C 0, V 2, V 3] 1)
  (.seq (.call 64 [C 0, V 2, V 3] 1)
  (.seq (.call 66 [C 0] 1)
        (.call 65 [C 0, V 2] 1))))))
def bodies : List (ℕ × Stmt) :=
  [(60, mainB), (61, init1B), (62, buildB), (63, csortB 49 50 48), (64, csortB 50 51 47),
   (65, loopB), (66, init2B), (67, findB), (68, unionB), (69, clsB)]
def CCm : ℕ := 30000
def AllR : List ℕ := [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52]
theorem cost_bound (m n N len : ℕ) (hm1 : 1 ≤ m) (hNn : N ≤ n) (hN2 : N ≤ 2 * m)
    (hlen : len ≤ m + 2 * N) :
    3 + (100 * (2 * N + 1) + 40) + (3 + (460 * (m + 2 * N) + 30) + (7 +
      (2 + 3 + (120 * (len + (4 * N + 3)) + 50) + (2 + 3 + (120 * (len + (4 * N + 3)) + 50) +
      (3 + (60 * (2 * N + 2) + 20) +
      (1 + 3 + ((len + 2 * N + 5) * (2 * TF (2 * N + 1) + 304) + 20)))))))
      ≤ CCm * (m + 1) * (Nat.log 2 n + 1) := by
  have hTF : TF (2 * N + 1) ≤ 30 * Nat.log 2 n + 90 := by
    unfold TF; rw [show 2 * N + 1 + 1 = 2 * N + 2 by ring]; have := log_bound N n hNn; omega
  have hA : len + 2 * N + 5 ≤ 14 * m := by omega
  have hTL : (len + 2 * N + 5) * (2 * TF (2 * N + 1) + 304) ≤ 14 * m * (60 * Nat.log 2 n + 484) :=
    Nat.mul_le_mul hA (by omega)
  have e1 : 14 * m * (60 * Nat.log 2 n + 484) = 840 * (m * Nat.log 2 n) + 6776 * m := by ring
  have e2 : CCm * (m + 1) * (Nat.log 2 n + 1) =
      30000 * (m * Nat.log 2 n) + 30000 * m + 30000 * Nat.log 2 n + 30000 := by unfold CCm; ring
  omega
theorem same_all {c : Ctx} {rs : List ℕ} {μ μ' : ℕ → ℤ} (h : Same c [] rs (fun _ => False) μ μ')
    (hrs : ∀ r ∈ rs, r ∈ AllR) : Same c [] AllR (fun _ => False) μ μ' :=
  h.mono (fun _ h => h) (fun r hr => hrs r hr) (fun _ h => h)
theorem main_spec (hext : M_extRep) (c : Ctx) (P : Program) (x : AugInstance c.n) (hx : x.Valid)
    (hm : c.m = x.edges.length) (hm1 : 1 ≤ c.m) (hP : HasBodies P bodies)
    (D : List (List (Fin (n0 x)) × List (Fin (n0 x)) × Fin (n0 x) × Fin (n0 x))) :
    SpecP c P 8 mainB [] (fun μ => St5 c x D μ ∧ IsABT (G0 x) (M0 x) (par2 c x μ))
      (fun _ => CCm * (c.m + 1) * (Nat.log 2 c.n + 1))
      (fun μ μ' _ => MIEok c x μ' ∧
        Same c [40, 41, 42, 43, 44, 45, 46, 47] ((List.range 12).map (· + 41)) (fun _ => False) μ μ') := by
  intro _ d μ0 hd hstd0 ⟨hSt5, hT⟩
  obtain ⟨⟨⟨⟨-, -, -, h5, -, h7, -, -, hslot, -⟩, hde, -, -⟩, -, -⟩, -, -, hpb, -⟩ := hSt5
  have hB0 := c.B_nonneg
  have hBc := c.hB
  have hgetP : ∀ p b, (p, b) ∈ bodies → P[p]? = some b := fun p b h => hP _ h
  have hP61 := hgetP 61 init1B (by simp [bodies])
  have hP62 := hgetP 62 buildB (by simp [bodies])
  have hP63 := hgetP 63 (csortB 49 50 48) (by simp [bodies])
  have hP64 := hgetP 64 (csortB 50 51 47) (by simp [bodies])
  have hP65 := hgetP 65 loopB (by simp [bodies])
  have hP66 := hgetP 66 init2B (by simp [bodies])
  have hP67 := hgetP 67 findB (by simp [bodies])
  have hP68 := hgetP 68 unionB (by simp [bodies])
  have hP69 := hgetP 69 clsB (by simp [bodies])
  have hNn := n0_le_n x
  have hN2 := n0_le2m x
  rw [← hm] at hN2
  obtain ⟨arr, harr⟩ : ∃ arr, arr = ar c.m μ0 36 := ⟨_, rfl⟩
  have hb : ∀ i < 2 * n0 x + 1, 0 ≤ arr i ∧ arr i ≤ 2 * n0 x := by rw [harr]; exact hpb
  have hT' : IsABT (G0 x) (M0 x) (parOf (n0 x) arr) := by rw [harr]; exact hT
  have hmE : mE x = c.m + 2 * n0 x := by simp only [mE, hm]
  have hK2 : ((2 * n0 x + 2 : ℕ) : ℤ) ≤ c.B := by push_cast; omega
  have hK4 : ((4 * n0 x + 3 : ℕ) : ℤ) ≤ c.B := by push_cast; omega
  have hmEB : ((mE x : ℕ) : ℤ) ≤ c.B := by rw [hmE]; push_cast; omega
  obtain ⟨len, hlen⟩ : ∃ len, len = (relJ x arr (mE x)).length := ⟨_, rfl⟩
  have hlenmE : len ≤ mE x := by
    classical
    rw [hlen]; unfold relJ; exact (List.length_filter_le _ _).trans (by simp)
  have hlenB : (len : ℤ) ≤ c.B := by omega
  have hcost := cost_bound c.m c.n (n0 x) len hm1 hNn hN2 (by omega)
  have hl0 : ∀ x, 0 ≤ frame [0] x ∧ frame [0] x ≤ c.B := fun x => by simp [frame_zero, hB0]
  unfold mainB
  refine Ends.seq' (3 + (100 * (2 * n0 x + 1) + 40)) (3 + (460 * (c.m + 2 * n0 x) + 30) + (7 +
      (2 + 3 + (120 * (len + (4 * n0 x + 3)) + 50) + (2 + 3 + (120 * (len + (4 * n0 x + 3)) + 50) +
      (3 + (60 * (2 * n0 x + 2) + 20) +
      (1 + 3 + ((len + 2 * n0 x + 5) * (2 * TF (2 * n0 x + 1) + 304) + 20)))))))
    ?_ (by beta_reduce; omega)
  refine call0 (init1_spec c P (n0 x) (G0 x) (M0 x) hK2) hP61 (by omega) (by omega) hstd0
    ⟨h5, hde⟩ ?_ le_rfl
  rintro μ1 r1 hs1 hr1 hr1B ⟨hS01, hdk1, hdkvt⟩
  dsimp only at hS01 hdk1 hdkvt ⊢
  have hl1 := locs_update hl0 1 hr1 hr1B
  have e6 : ar c.m μ1 6 = ar c.m μ0 6 := funext (Same.ar_eq hS01 (by norm_num) (by decide))
  have e7 : ar c.m μ1 7 = ar c.m μ0 7 := funext (Same.ar_eq hS01 (by norm_num) (by decide))
  have e8 : ar c.m μ1 8 = ar c.m μ0 8 := funext (Same.ar_eq hS01 (by norm_num) (by decide))
  have e9 : ar c.m μ1 9 = ar c.m μ0 9 := funext (Same.ar_eq hS01 (by norm_num) (by decide))
  have e16 : ar c.m μ1 16 = ar c.m μ0 16 := funext (Same.ar_eq hS01 (by norm_num) (by decide))
  have e17 : ar c.m μ1 17 = ar c.m μ0 17 := funext (Same.ar_eq hS01 (by norm_num) (by decide))
  have e36 : ar c.m μ1 36 = ar c.m μ0 36 := funext (Same.ar_eq hS01 (by norm_num) (by decide))
  have hdk1' : ∀ i < 2 * n0 x + 1, arN c.m μ1 43 i = dkI (G0 x) (M0 x) i := by
    intro i hi; rw [(hdk1 i hi).1]; unfold dkI; rw [if_pos hi]
  have H1 : ClsH c x arr μ1 :=
    { ext := hext, valid := hx, hb := hb, hK := hK4, hmE := hmEB,
      h5 := by rw [Same.hdr_eq hS01 (by norm_num)]; exact h5,
      hslot := fun e he => by rw [e6, e7, e8, e9]; exact hslot e he,
      hde := fun i hi => by rw [e16, e17]; exact hde i hi,
      hdk := hdk1',
      hpar := fun i hi => by rw [e36, harr] }
  refine Ends.seq' (3 + (460 * (c.m + 2 * n0 x) + 30))
    (7 + ((2 + 3 + (120 * (len + (4 * n0 x + 3)) + 50)) + ((2 + 3 + (120 * (len + (4 * n0 x + 3)) + 50)) + ((3 + (60 * (2 * n0 x + 2) + 20)) + (1 + 3 + ((len + 2 * n0 x + 5) * (2 * TF (2 * n0 x + 1) + 304) + 20)))))) ?_ (by omega)
  refine call0 (build_spec c P hP69 x arr) hP62 (by omega) (by omega) hs1
    ⟨H1, by show μ1 7 = _; rw [Same.hdr_eq hS01 (by norm_num)]; exact h7⟩ ?_ (by beta_reduce; rw [← hmE])
  rintro μ2 r2 hs2 - - ⟨hr2, hlst2, hkeys2, hS12⟩
  dsimp only at hr2 hlst2 hkeys2 hS12 ⊢
  rw [← hlen] at hr2 hlst2
  rw [hr2]
  set L0 := relJ x arr (mE x) with hL0
  have hl2 := locs_update hl1 2 (v := (len : ℤ)) (by positivity) hlenB
  have h5' : μ2 5 = n0 x := by rw [Same.hdr_eq hS12 (by norm_num), Same.hdr_eq hS01 (by norm_num), h5]
  have hRB : ((4 * n0 x + 3 : ℕ) : ℤ) ≤ c.B := hK4
  refine Ends.seq' 7 ((2 + 3 + (120 * (len + (4 * n0 x + 3)) + 50)) + ((2 + 3 + (120 * (len + (4 * n0 x + 3)) + 50)) + ((3 + (60 * (2 * n0 x + 2) + 20)) + (1 + 3 + ((len + 2 * n0 x + 5) * (2 * TF (2 * n0 x + 1) + 304) + 20))))) (setv ⟨hl2, hs2.1⟩ rfl (by decide) ((4 * n0 x + 3 : ℕ) : ℤ)
    (by simp only [val_add, val_mul, val_C, val_hdE, h5']; push_cast; ring) ?_) (by omega)
  beta_reduce
  have hl3 := locs_update hl2 3 (v := ((4 * n0 x + 3 : ℕ) : ℤ)) (by positivity) hRB
  set l3 := Function.update (Function.update (Function.update (frame [0]) 1 r1) 2 (len : ℤ)) 3
    ((4 * n0 x + 3 : ℕ) : ℤ) with hl3d
  have l32 : l3 2 = len := by simp [hl3d]
  have l33 : l3 3 = ((4 * n0 x + 3 : ℕ) : ℤ) := by simp [hl3d]
  have l30 : l3 0 = 0 := by simp [hl3d]
  have hL0mem : ∀ e ∈ L0, relI x arr e := fun e he => ((mem_relJ x arr _ e).1 he).2
  have hkh : ∀ e ∈ L0, khE x e < 4 * n0 x + 3 := fun e _ => by have := khE_le x e; omega
  refine Ends.seq' (2 + 3 + (120 * (len + (4 * n0 x + 3)) + 50)) ((2 + 3 + (120 * (len + (4 * n0 x + 3)) + 50)) + ((3 + (60 * (2 * n0 x + 2) + 20)) + (1 + 3 + ((len + 2 * n0 x + 5) * (2 * TF (2 * n0 x + 1) + 304) + 20)))) ?_ (by omega)
  refine (csort_spec c P 49 50 48 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl len (4 * n0 x + 3)).call
    (argsE := [V 2, V 3]) hP63 (by omega) (by omega) (by simp [Expr.Safe, V]) (by simp [l32, l33])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro a (rfl | rfl) <;>
      constructor <;> omega) hs2 ?_ ?_ (by simp [Expr.cost, V])
  · intro p hp
    have hm := mem_of_map_eq hlst2 hp
    rw [(hkeys2 _ (hL0mem _ hm)).2]; exact hkh _ hm
  rintro μ3 r3 hs3 hr3 hr3B ⟨hS23, hsort1⟩
  dsimp only at hS23 hsort1 ⊢
  have hS1 : (List.range len).map (arN c.m μ3 50) = sortK (4 * n0 x + 3) (khE x) L0 := by
    rw [hsort1, hlst2]
    exact sortK_congr _ _ (fun e he => (hkeys2 e (hL0mem e he)).2)
  set S1 := sortK (4 * n0 x + 3) (khE x) L0 with hS1d
  have hS1mem : ∀ e ∈ S1, e ∈ L0 := fun e he => (sortK_mem _ _ _ hkh e).1 he
  have f47 : arN c.m μ3 47 = arN c.m μ2 47 := arN_same hS23 (by norm_num) (by decide)
  have hkv : ∀ e ∈ S1, kvE x e < 4 * n0 x + 3 := fun e _ => by have := kvE_le x e; omega
  have hl4 := locs_update hl3 1 hr3 hr3B
  refine Ends.seq' (2 + 3 + (120 * (len + (4 * n0 x + 3)) + 50)) ((3 + (60 * (2 * n0 x + 2) + 20)) + (1 + 3 + ((len + 2 * n0 x + 5) * (2 * TF (2 * n0 x + 1) + 304) + 20))) ?_ (by omega)
  refine (csort_spec c P 50 51 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl len (4 * n0 x + 3)).call
    (argsE := [V 2, V 3]) hP64 (by omega) (by omega) (by simp [Expr.Safe, V])
    (by simp [l32, l33])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro a (rfl | rfl) <;>
      constructor <;> omega) hs3 ?_ ?_ (by simp [Expr.cost, V])
  · intro p hp
    have hm := mem_of_map_eq hS1 hp
    rw [f47, (hkeys2 _ (hL0mem _ (hS1mem _ hm))).1]; exact hkv _ hm
  rintro μ4 r4 hs4 hr4 hr4B ⟨hS34, hsort2⟩
  dsimp only at hS34 hsort2 ⊢
  have hS2 : (List.range len).map (arN c.m μ4 51) = sortK (4 * n0 x + 3) (kvE x) S1 := by
    rw [hsort2]; unfold lst; rw [hS1]
    exact sortK_congr _ _ (fun e he => by rw [f47]; exact (hkeys2 e (hL0mem e (hS1mem e he))).1)
  have hS2mem : ∀ e ∈ sortK (4 * n0 x + 3) (kvE x) S1, e ∈ S1 :=
    fun e he => (sortK_mem _ _ _ hkv e).1 he
  have hl5 := locs_update hl4 1 hr4 hr4B
  have h5'' : μ4 5 = n0 x := by
    rw [Same.hdr_eq hS34 (by norm_num), Same.hdr_eq hS23 (by norm_num), h5']
  refine Ends.seq' (3 + (60 * (2 * n0 x + 2) + 20)) (1 + 3 + ((len + 2 * n0 x + 5) * (2 * TF (2 * n0 x + 1) + 304) + 20)) ?_ (by omega)
  refine call0 (init2_spec c P (n0 x) hK2) hP66 (by omega) (by omega) hs4 h5'' ?_ le_rfl
  rintro μ5 r5 hs5 hr5 hr5B ⟨hS45, hinit⟩
  dsimp only at hS45 hinit ⊢
  have hl6 := locs_update hl5 1 hr5 hr5B
  have hS15 : Same c [] [44, 45, 46, 47, 48, 49, 50, 51, 52] (fun _ => False) μ1 μ5 :=
    ((hS12.mono (fun _ h => h) (by decide) (fun _ h => h)).trans
      (hS23.mono (fun _ h => h) (by decide) (fun _ h => h))).trans
      ((hS34.mono (fun _ h => h) (by decide) (fun _ h => h)).trans
        (hS45.mono (fun _ h => h) (by decide) (fun _ h => h)))
  have g : ∀ r, r < 64 → (r < 44 ∨ 52 < r) → arN c.m μ5 r = arN c.m μ1 r := by
    intro r hr hr'
    have hne : ∀ r' ∈ [44, 45, 46, 47, 48, 49, 50, 51, 52], r' < 64 ∧ r' ≠ r := by
      intro r' h'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      omega
    exact arN_same hS15 hr hne
  have h55 : μ5 5 = n0 x := by
    rw [Same.hdr_eq hS45 (by norm_num), h5'']
  have f51 : arN c.m μ5 51 = arN c.m μ4 51 := arN_same hS45 (by norm_num) (by decide)
  have g0 : ∀ r, r < 41 → ar c.m μ1 r = ar c.m μ0 r := by
    intro r hr
    have hne : ∀ r' ∈ [41, 42, 43], r' < 64 ∧ r' ≠ r := by
      intro r' h'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      omega
    exact funext (Same.ar_eq hS01 (by omega) hne)
  have hslotN : ∀ e < mE x, xp x e → arN c.m μ5 6 e = xu x e ∧ arN c.m μ5 7 e = xv x e := by
    intro e he _
    rw [g 6 (by norm_num) (by norm_num), g 7 (by norm_num) (by norm_num)]
    have hs := hslot e he
    unfold arN; rw [g0 6 (by norm_num), g0 7 (by norm_num), show ar c.m μ0 6 e = xu x e from hs.1,
      show ar c.m μ0 7 e = xv x e from hs.2.1]
    simp
  have hLoop : LoopH c (n0 x) len (upI (n0 x) arr) (dkI (G0 x) (M0 x)) (RsI (G0 x) (M0 x))
      (xu x) (xv x) (arN c.m μ5 51) (relI x arr) (keyLE x) (GoodI x arr) μ5 :=
    { tree := treeH hb hT'
      rs_lt := fun i h => h.1
      rs_dk := fun i hi => rsI_iff_dk hi
      hK := by push_cast; omega
      hlen := hlenB
      h5 := h55
      hdk := by
        intro i hi
        rw [g 43 (by norm_num) (by norm_num)]
        rcases Nat.lt_or_eq_of_le hi with hi | rfl
        · exact hdk1' i hi
        · rw [hdkvt]; unfold dkI; rw [if_neg (by omega)]
      hup := by
        intro a ha
        have ha' := ha.1
        unfold upM upI
        refine ⟨?_, ?_⟩
        · by_cases h2 : a = 2 * n0 x
          · rw [if_pos h2, if_neg (by omega)]
          · rw [if_neg h2, if_pos (by omega), g 36 (by norm_num) (by norm_num)]
            unfold arN; rw [e36, ← harr]
        · split_ifs
          · have := hb a (by omega); omega
          · omega
      hL := by
        intro p hp
        refine ⟨rfl, ?_⟩
        rw [f51]
        exact hL0mem _ (hS1mem _ (hS2mem _ (mem_of_map_eq hS2 hp)))
      hex := by
        intro e hr
        have he := hr.1
        have hp := hr.2.1
        obtain ⟨hu, hv, -⟩ := (hext x hx).2.1 e he hp
        obtain ⟨s6, s7⟩ := hslotN e he hp
        exact ⟨s6, s7, hu, hv, by omega⟩
      hcov := by
        intro e hr
        have hm0 : e ∈ L0 := (mem_relJ x arr _ e).2 ⟨hr.1, hr⟩
        have hm1' : e ∈ S1 := (sortK_mem _ _ _ hkh e).2 hm0
        have hm2 : e ∈ sortK (4 * n0 x + 3) (kvE x) S1 := (sortK_mem _ _ _ hkv e).2 hm1'
        rw [← hS2] at hm2
        obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hm2
        exact ⟨p, List.mem_range.1 hp, by rw [f51]; exact hpe⟩
      hsort := by
        intro p q hpq hq
        rw [f51]
        exact sorted_keyLE x L0 (4 * n0 x + 3) _ len hS2 hpq hq
      hgood := fun e t hr ht h1 h2 hmin => hgood_of hext hx hb hT' hr ht h1 h2 hmin
      hgood' := fun e t hr ht h1 h2 hmin => hgood_of' hext hx hb hT' hr ht h1 h2 hmin }
  have hori5 : ∀ i < 2 * n0 x + 1, arN c.m μ5 41 i ≤ 2 * n0 x ∧ arN c.m μ5 42 i ≤ 2 * n0 x := by
    intro i hi
    rw [g 41 (by norm_num) (by norm_num), g 42 (by norm_num) (by norm_num), (hdk1 i hi).2.1,
      (hdk1 i hi).2.2]
    omega
  refine call1 (loop_spec c P hP67 hP68) hP65 (by omega) (by omega) ⟨hl6, hs5.1⟩ rfl
    (by simp [hl3d]) (by positivity) hlenB hs5 ⟨hLoop, hinit, hori5⟩ ?_ (by simp [Expr.cost, V])
  rintro μ6 r6 hs6 - - ⟨hS56, hori6, hgood6⟩
  dsimp only at hS56 hori6 hgood6 ⊢
  refine ⟨hs6, by simp [hl3d], by simp [hl3d, hB0], ?_, ?_⟩
  · 
    have e36' : ar c.m μ6 36 = arr := by
      rw [harr]
      funext i
      have h1 := Same.ar_eq hS56 (r := 36) (by norm_num) (by decide) i
      have h2 := Same.ar_eq hS15 (r := 36) (by norm_num) (by decide) i
      rw [h1, h2, e36]
    have hpar6 : par2 c x μ6 = parOf (n0 x) arr := by unfold par2; rw [← e36']; rfl
    refine ⟨fun i hi => ?_, fun v hv => ?_⟩
    · obtain ⟨b1, b2⟩ := hori6 i hi
      have a1 := arN_eq hs6 41 i
      have a2 := arN_eq hs6 42 i
      show 0 ≤ ar c.m μ6 41 i ∧ ar c.m μ6 41 i ≤ 2 * n0 x ∧ 0 ≤ ar c.m μ6 42 i ∧ ar c.m μ6 42 i ≤ 2 * n0 x
      omega
    · obtain ⟨t, ht, rfl⟩ := exists_eV v
      rw [hpar6] at hv ⊢
      obtain ⟨E, hE⟩ := hv
      obtain ⟨hRt, e, hrel, -, hinc⟩ := slot_of_incoming hext hx hb hT' ht hE
      have hG := hgood6 t hRt ⟨e, hrel, hinc⟩
      have hori : ori2 c x μ6 (eV (n0 x) t) = (eV (n0 x) (arN c.m μ6 41 t), eV (n0 x) (arN c.m μ6 42 t)) := by
        unfold ori2 oriOf; rw [extIdx_eV ht]; rfl
      rw [hori]
      exact hG
  · 
    have hall : Same c [] AllR (fun _ => False) μ0 μ6 :=
      (same_all hS01 (by decide)).trans ((same_all hS15 (by decide)).trans (same_all hS56 (by decide)))
    exact hall.mono (by simp) (by decide) (fun _ h => h)
theorem ok : M_extRep → S_MIE bodies := by
  intro hext
  refine ⟨?_, CCm, mainB, by simp [bodies], ?_⟩
  · intro p hp
    simp only [bodies, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro c P x hx hm hm1 hP D
    exact main_spec hext c P x hx hm hm1 hP D
end ForgetAlt.FA.MIE
end
section

end


