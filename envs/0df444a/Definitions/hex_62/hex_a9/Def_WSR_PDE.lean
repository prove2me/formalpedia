-- Prove2me | Definitions.hex_62.hex_a9.Def_WSR_PDE
-- name    : WSR_PDE
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:02:49.823206+00:00
-- url     : https://prove2.me/theorems/62a943a4-9fc5-5cda-a529-db69594c24db
-- title:
--   Two-master roommates program verification unit WSR_PDE
-- statement:
--   Verification unit of the formalized decision-and-construction program for Theorem 1.1 (weakly stable roommates with two master lists and personal caps).
--
--   The unit contains `Light`-language procedure bodies together with their Hoare-style correctness and step-budget proofs against the frozen specifications of the library unit `WSR_Base`: the kernel decision procedures (Appendix A), the explicit batch test and successor enumeration (Appendix B), the layered reachability sweep of the batch graph, the dense compression of an embedded residual instance, and the self-reduction loop that constructs a solution.
--
--   This unit is a support library for the main theorem; it states no new open problem.
-- source:
--   STOC 2027 #225 (Weakly stable roommates with two master lists), Theorem 1.1 / B.1, Appendices A-B

import Definitions.hex_bb.hex_cc.Def_WSR_Base
import Theorems.hex_5c.hex_69.Thm_TwoMasterRoommates_Capped_cap_compression
import Theorems.hex_46.hex_9b.Thm_TwoMasterRoommates_Capped_reachability
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.DE
open TwoMasterRoommates.Capped
variable {N : ℕ}
def foP {R : Type} [LinearOrder R] (f : Fin N → R) (w : Fin N) : Prop :=
  ∀ w' : Fin N, w' < w → f w' ≠ f w
instance foP_dec {R : Type} [LinearOrder R] (f : Fin N → R) (w : Fin N) : Decidable (foP f w) := by
  unfold foP; infer_instance
theorem card_fo {R : Type} [LinearOrder R] (f : Fin N → R) (p : R → Prop) :
    (by classical exact ((attained f).filter p).card) =
      (by classical exact (Finset.univ.filter fun w => foP f w ∧ p (f w)).card) := by
  classical
  have himg : (Finset.univ.filter fun w => foP f w ∧ p (f w)).image f = (attained f).filter p := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, attained]
    constructor
    · rintro ⟨w, ⟨_, hp⟩, rfl⟩; exact ⟨⟨w, rfl⟩, hp⟩
    · rintro ⟨⟨w, rfl⟩, hp⟩
      let S := Finset.univ.filter fun w' => f w' = f w
      have hS : S.Nonempty := ⟨w, by simp [S]⟩
      refine ⟨S.min' hS, ⟨?_, ?_⟩, ?_⟩
      · intro w' hw' he
        have : w' ∈ S := by
          have h1 : f (S.min' hS) = f w := by
            have := Finset.min'_mem S hS; simpa [S] using this
          simp [S, he, h1]
        exact absurd (Finset.min'_le S w' this) (not_le.mpr hw')
      · have h1 : f (S.min' hS) = f w := by
          have := Finset.min'_mem S hS; simpa [S] using this
        rw [h1]; exact hp
      · have := Finset.min'_mem S hS; simpa [S] using this
  rw [← himg, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hy.1 x h hxy
  · exact hx.1 y h hxy.symm
theorem card_range_fin (q : Fin N → Prop) [DecidablePred q] :
    ((Finset.range N).filter fun j => ∃ h : j < N, q ⟨j, h⟩).card = (Finset.univ.filter q).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨h, h', hq⟩; exact ⟨⟨j, h⟩, hq, rfl⟩
  · rintro ⟨x, hq, rfl⟩; exact ⟨x.2, x.2, hq⟩
def eF (al : Fin N → Bool) (g : Fin N → ℤ) (x : Fin N) : WithBot ℤ :=
  if al x then ((g x : ℤ) : WithBot ℤ) else ⊥
theorem eF_eq (al : Fin N → Bool) (g : Fin N → ℤ) (x y : Fin N) :
    eF al g x = eF al g y ↔ (al x = false ∧ al y = false) ∨ (al x = true ∧ al y = true ∧ g x = g y) := by
  unfold eF
  cases hx : al x <;> cases hy : al y <;> simp
theorem eF_lt (al : Fin N → Bool) (g : Fin N → ℤ) (x y : Fin N) :
    eF al g x < eF al g y ↔ al y = true ∧ (al x = false ∨ (al x = true ∧ g x < g y)) := by
  unfold eF
  cases hx : al x <;> cases hy : al y <;> simp [WithBot.bot_lt_coe]
theorem eF_le_c (al : Fin N → Bool) (g : Fin N → ℤ) (x : Fin N) (c : ℤ) :
    eF al g x ≤ ((c : ℤ) : WithBot ℤ) ↔ al x = false ∨ (al x = true ∧ ¬ c < g x) := by
  unfold eF
  cases hx : al x <;> simp
theorem emb_a (J : Instance ℤ N) (al : Fin N → Bool) (cap : Fin N → WithTop ℤ) :
    (Emb J al cap).a = eF al J.a := rfl
theorem emb_b (J : Instance ℤ N) (al : Fin N → Bool) (cap : Fin N → WithTop ℤ) :
    (Emb J al cap).b = eF al J.b := rfl
theorem denseRank_fo (f : Fin N → WithBot ℤ) (x : Fin N) :
    denseRank f x = (by classical exact ((Finset.univ.filter fun w => foP f w ∧ f w < f x).card : ℤ)) := by
  classical
  have := card_fo f (fun r => r < f x)
  simp only [denseRank]
  rw [Int.ofNat_eq_natCast]
  congr 1
  convert this using 2 <;> (ext; simp)
theorem denseRank_lt (f : Fin N → WithBot ℤ) (x : Fin N) : 0 ≤ denseRank f x ∧ denseRank f x < N := by
  classical
  simp only [denseRank, Int.ofNat_eq_natCast]
  refine ⟨by positivity, ?_⟩
  have h1 : ((attained f).filter fun r => r < f x).card < (attained f).card := by
    apply Finset.card_lt_card
    refine Finset.filter_ssubset.mpr ⟨f x, ?_, lt_irrefl _⟩
    simp [attained]
  have h2 : (attained f).card ≤ N := by
    unfold attained; exact (Finset.card_image_le).trans (by simp)
  have h3 : ((attained f).filter fun r => r < f x).card < N := by omega
  convert (show ((((attained f).filter fun r => r < f x).card : ℕ) : ℤ) < N by exact_mod_cast h3)
theorem compress_kappa {R : Type} [LinearOrder R] (I : Instance R N) (v : Fin N) :
    I.compress.κ v = if I.κ v = ⊤ then ⊤ else
      (((((attained (I.r v)).filter fun (r : R) => WithTop.some r ≤ I.κ v).card : ℤ) - 1 : ℤ) :
        WithTop ℤ) := by
  classical
  have key : ∀ (T : Finset (WithTop R)), (∀ x, x ∈ T ↔ ∃ a ∈ attained (I.r v), WithTop.some a = x) →
      (T.filter (fun r => r ≤ I.κ v)).card =
        ((attained (I.r v)).filter fun (r : R) => WithTop.some r ≤ I.κ v).card := by
    intro T hT
    have : T = Finset.image (α := R) (β := WithTop R) WithTop.some (attained (I.r v)) := by
      ext x; rw [hT]; simp
    rw [this, Finset.filter_image, Finset.card_image_of_injective _ WithTop.coe_injective]
  unfold Instance.compress
  dsimp only
  congr 1
  rw [key _ (by intro x; simp)]
  rfl
section Comp
variable (J : Instance ℤ N) (al : Fin N → Bool) (cap : Fin N → WithTop ℤ)
theorem comp_isA : (Emb J al cap).compress.isA = J.isA := rfl
theorem comp_a : (Emb J al cap).compress.a = denseRank (eF al J.a) := rfl
theorem comp_b : (Emb J al cap).compress.b = denseRank (eF al J.b) := rfl
def gOf (z : Fin N) : Fin N → ℤ := if J.isA z then J.a else J.b
theorem emb_r (z : Fin N) : (Emb J al cap).r z = eF al (gOf J z) := by
  funext x; unfold gOf; simp only [Instance.r, Emb]
  by_cases h : J.isA z = true <;> simp [h, eF]
theorem comp_kappa_removed (z : Fin N) (hz : al z = false) :
    (Emb J al cap).compress.κ z = ((0 : ℤ) : WithTop ℤ) := by
  classical
  have hk : (Emb J al cap).κ z = (((⊥ : WithBot ℤ)) : WithTop (WithBot ℤ)) := by simp [Emb, hz]
  rw [compress_kappa, if_neg (by rw [hk]; exact WithTop.coe_ne_top)]
  have hf : ((attained ((Emb J al cap).r z)).filter fun (r : WithBot ℤ) =>
      WithTop.some r ≤ (Emb J al cap).κ z) = {⊥} := by
    ext r
    rw [hk]
    simp only [Finset.mem_filter, attained, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, WithTop.coe_le_coe, le_bot_iff]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨⟨z, by rw [emb_r]; simp [eF, hz]⟩, rfl⟩
  rw [hf]
  simp
theorem comp_kappa_top (z : Fin N) (hz : al z = true) (hc : cap z = ⊤) :
    (Emb J al cap).compress.κ z = ⊤ := by
  have hk : (Emb J al cap).κ z = ⊤ := by simp [Emb, hz, hc]
  rw [compress_kappa, if_pos hk]
theorem comp_kappa_fin (z : Fin N) (hz : al z = true) (c : ℤ) (hc : cap z = (c : WithTop ℤ)) :
    (Emb J al cap).compress.κ z = ((((Finset.univ.filter fun w =>
      foP (eF al (gOf J z)) w ∧ eF al (gOf J z) w ≤ ((c : ℤ) : WithBot ℤ)).card : ℤ) - 1 : ℤ) :
        WithTop ℤ) := by
  classical
  have hk : (Emb J al cap).κ z = ((((c : ℤ) : WithBot ℤ)) : WithTop (WithBot ℤ)) := by
    simp [Emb, hz, hc]
  rw [compress_kappa, if_neg (by rw [hk]; exact WithTop.coe_ne_top)]
  have hcf := card_fo (eF al (gOf J z)) (fun r => r ≤ ((c : ℤ) : WithBot ℤ))
  rw [hk, emb_r]
  simp only [WithTop.coe_le_coe]
  congr 3
  convert hcf using 2 <;> (ext; simp)
theorem dense_wf (J : Instance ℤ N) (al : Fin N → Bool) (cap : Fin N → WithTop ℤ) :
    DenseWF N (Emb J al cap).compress ∧ SameComparisons (Emb J al cap) (Emb J al cap).compress := by
  classical
  have hc := cap_compression (Emb J al cap)
  refine ⟨⟨hc.2.1, fun v => ?_, fun v => ?_, fun v c hv => ?_⟩, hc.1⟩
  · rw [comp_a]; exact denseRank_lt _ _
  · rw [comp_b]; exact denseRank_lt _ _
  · cases hal : al v
    · rw [comp_kappa_removed J al cap v hal] at hv
      have := WithTop.coe_injective hv; subst this; omega
    · cases hcv : cap v with
      | top => rw [comp_kappa_top J al cap v hal hcv] at hv; exact absurd hv.symm WithTop.coe_ne_top
      | coe c0 =>
        rw [comp_kappa_fin J al cap v hal c0 hcv] at hv
        have := WithTop.coe_injective hv
        subst this
        have h1 : (Finset.univ.filter fun w => foP (eF al (gOf J v)) w ∧
            eF al (gOf J v) w ≤ ((c0 : ℤ) : WithBot ℤ)).card ≤ N :=
          (Finset.card_filter_le _ _).trans (by simp)
        constructor <;> omega
end Comp
end WSR.DE
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.DE
open Light TwoMasterRoommates.Capped
def eN (c m : ℕ) : Expr := k c *' v 0 +' k m
def inc : Stmt := .set 5 (v 5 +' k 1)
def eqT (rb : Expr) (x y : ℕ) : Stmt :=
  .ite (M (eN 9 8 +' v x) =' k 0)
    (.ite (M (eN 9 8 +' v y) =' k 0) (.set 4 (k 0)) .skip)
    (.ite (M (eN 9 8 +' v y) =' k 0) .skip
      (.ite (M (rb +' v x) =' M (rb +' v y)) (.set 4 (k 0)) .skip))
def foS (rb fb : Expr) : Stmt :=
  .set 4 (k 1) ;; forL 3 (k 0) (v 2) (eqT rb 3 2) ;; .store (fb +' v 2) (v 4)
def phase1 : Stmt := forL 2 (k 0) (v 0) (foS (eN 1 1) (eN 16 8) ;; foS (eN 2 1) (eN 17 8))
def ltT (rb : Expr) : Stmt :=
  .ite (M (eN 9 8 +' v 1) =' k 0) .skip
    (.ite (M (eN 9 8 +' v 2) =' k 0) inc
      (.ite (M (rb +' v 2) <' M (rb +' v 1)) inc .skip))
def leT : Stmt :=
  .ite (M (eN 9 8 +' v 2) =' k 0) inc
    (.ite (M (eN 11 8 +' v 1) <' M (v 6 +' v 2)) .skip inc)
def cntS (fb : Expr) (t : Stmt) : Stmt :=
  .set 5 (k 0) ;; forL 2 (k 0) (v 0) (.ite (M (fb +' v 2) =' k 1) t .skip)
def capS : Stmt :=
  .ite (M (eN 9 8 +' v 1) =' k 0) (.store (eN 15 8 +' v 1) (k 0))
   (.ite (M (eN 10 8 +' v 1) =' k 0) (.store (eN 15 8 +' v 1) (k 4 *' v 0 +' k 16))
     (.ite (M (k 1 +' v 1) =' k 1) (.set 6 (eN 1 1) ;; .set 7 (eN 16 8))
        (.set 6 (eN 2 1) ;; .set 7 (eN 17 8)) ;;
       cntS (v 7) leT ;; .store (eN 15 8 +' v 1) (v 5 -' k 1)))
def phase2 : Stmt := forL 1 (k 0) (v 0)
  (.store (eN 12 8 +' v 1) (M (k 1 +' v 1)) ;;
   cntS (eN 16 8) (ltT (eN 1 1)) ;; .store (eN 13 8 +' v 1) (v 5) ;;
   cntS (eN 17 8) (ltT (eN 2 1)) ;; .store (eN 14 8 +' v 1) (v 5) ;;
   capS)
def bodyDense : Stmt := phase1 ;; phase2
end WSR.DE
namespace WSR
def progDense : List (ℕ × Light.Stmt) := [(2, DE.bodyDense)]
end WSR
namespace WSR.DE
open Light TwoMasterRoommates.Capped
theorem tn (z : ℤ) (n : ℕ) (h : z = n) : z.toNat = n := by subst h; simp
structure Env (lim : Limits) (N : ℕ) : Prop where
  w : (1000 * (N : ℤ) + 1000) ≤ lim.word
  sp : 18 * N + 16 ≤ lim.space
theorem env_of {lim : Limits} {N d h : ℕ} (o : OkL lim N d h) : Env lim N := by
  have h1 := o.word
  have h2 := o.space
  have hs : 28 * N + 16 ≤ SPACE N := by
    unfold SPACE GT KMS KB BASE; omega
  constructor
  · have : (28 * (N : ℤ) + 16) ≤ SPACE N := by exact_mod_cast hs
    nlinarith
  · omega
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem eqT_spec {N : ℕ} (E : Env lim N) (al : Fin N → Bool) (g : Fin N → ℤ) (rb : Expr) (rbv : ℕ)
    (x y : ℕ) (xv yv : Fin N) (σ : State) (h0 : σ.loc 0 = N) (hx : σ.loc x = (xv : ℕ))
    (hy : σ.loc y = (yv : ℕ)) (hrb : rb.Safe lim σ) (hrbv : rb.val σ = rbv) (hrbN : rbv ≤ 2 * N + 1) (hrbc : rb.cost ≤ 5)
    (hal : ∀ z : Fin N, σ.mem (9 * N + 8 + z) = if al z then 1 else 0)
    (hg : ∀ z : Fin N, σ.mem (rbv + z) = g z) :
    Ends lim P d (eqT rb x y) σ 100 fun σ' => σ'.mem = σ.mem ∧ (∀ z, z ≠ 4 → σ'.loc z = σ.loc z) ∧
      σ'.loc 4 = if eF al g xv = eF al g yv then 0 else σ.loc 4 := by
  have hw := E.w
  have hs := E.sp
  have hxN := xv.2
  have hyN := yv.2
  have ax : (9 * (N : ℤ) + 8 + xv).toNat = 9 * N + 8 + xv := tn _ _ (by push_cast; ring)
  have ay : (9 * (N : ℤ) + 8 + yv).toNat = 9 * N + 8 + yv := tn _ _ (by push_cast; ring)
  have bx : ((rbv : ℤ) + xv).toNat = rbv + xv := tn _ _ (by push_cast; ring)
  have byy : ((rbv : ℤ) + yv).toNat = rbv + yv := tn _ _ (by push_cast; ring)
  have hax := hal xv
  have hay := hal yv
  have hgx := hg xv
  have hgy := hg yv
  unfold eqT
  refine Ends.iteL (by simp [eN, Limits.Addr, abs_le, h0, hx]; omega) (by simp [eN]) ?_ ?_
  · intro hc
    simp [eN, h0, hx, ax, hax] at hc
    refine Ends.iteL (by simp [eN, Limits.Addr, abs_le, h0, hy]; omega) (by simp [eN]) ?_ ?_
    · intro hc'
      simp [eN, h0, hy, ay, hay] at hc'
      refine Ends.setL (by simp; omega) (by simp [eN] <;> omega) ?_
      simp [hc, hc', eF_eq]
      intro z hz; simp [Function.update, hz]
    · intro hc'
      simp [eN, h0, hy, ay, hay] at hc'
      refine Ends.skip' ⟨rfl, fun _ _ => rfl, ?_⟩
      simp [hc, hc', eF_eq]
  · intro hc
    simp [eN, h0, hx, ax, hax] at hc
    refine Ends.iteL (by simp [eN, Limits.Addr, abs_le, h0, hy]; omega) (by simp [eN]) ?_ ?_
    · intro hc'
      simp [eN, h0, hy, ay, hay] at hc'
      refine Ends.skip' ⟨rfl, fun _ _ => rfl, ?_⟩
      simp [hc, hc', eF_eq]
    · intro hc'
      simp [eN, h0, hy, ay, hay] at hc'
      refine Ends.iteL (by simp [Limits.Addr, abs_le, hy, hx, hrb, hrbv]; omega) (by simp [eN]; omega) ?_ ?_
      · intro hc''
        simp [hx, hy, hrbv, bx, byy, hgx, hgy] at hc''
        refine Ends.setL (by simp; omega) (by simp [eN] <;> omega) ?_
        simp [hc, hc', hc'', eF_eq]
        intro z hz; simp [Function.update, hz]
      · intro hc''
        simp [hx, hy, hrbv, bx, byy, hgx, hgy] at hc''
        refine Ends.skip' ⟨rfl, fun _ _ => rfl, ?_⟩
        simp [hc, hc', hc'', eF_eq]
theorem foS_spec {N : ℕ} (E : Env lim N) (al : Fin N → Bool) (g : Fin N → ℤ) (rb fb : Expr)
    (rbv fbv : ℕ) (wv : Fin N) (σ : State) (h0 : σ.loc 0 = N) (h2 : σ.loc 2 = (wv : ℕ))
    (hrb : ∀ σ' : State, σ'.loc 0 = σ.loc 0 → rb.Safe lim σ' ∧ rb.val σ' = rbv)
    (hrbN : rbv ≤ 2 * N + 1) (hrbc : rb.cost ≤ 5)
    (hfb : ∀ σ' : State, σ'.loc 0 = σ.loc 0 → fb.Safe lim σ' ∧ fb.val σ' = fbv)
    (hfbN : fbv + N ≤ 18 * N + 8) (hfbc : fb.cost ≤ 5)
    (hal : ∀ z : Fin N, σ.mem (9 * N + 8 + z) = if al z then 1 else 0)
    (hg : ∀ z : Fin N, σ.mem (rbv + z) = g z) :
    Ends lim P d (foS rb fb) σ (120 * N + 40) fun σ' =>
      σ'.mem = Function.update σ.mem (fbv + wv) (if foP (eF al g) wv then 1 else 0) ∧
      (∀ z, z ≠ 3 → z ≠ 4 → σ'.loc z = σ.loc z) := by
  classical
  have hw := E.w
  have hs := E.sp
  have hwN := wv.2
  unfold foS
  refine Ends.setB (by simp; omega) (by simp) ?_
  let I : ℕ → State → Prop := fun j τ => τ.loc 3 = j ∧ τ.mem = σ.mem ∧
    (∀ z, z ≠ 3 → z ≠ 4 → τ.loc z = σ.loc z) ∧
    τ.loc 4 = if (∀ w' : Fin N, (w' : ℕ) < j → eF al g w' ≠ eF al g wv) then 1 else 0
  refine Ends.forB 0 wv 100 I (by simp; omega) (by simp) (Nat.zero_le _) (by omega) ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, by simp, ?_, ?_⟩
    · intro z h3 h4; simp [Function.update, h3, h4]
    · simp
  · rintro j τ - hj ⟨h3, hm, hl, h4⟩
    refine ⟨h3, by simp, ?_⟩
    simp [hl 2 (by omega) (by omega), h2]
  · rintro j τ - hj ⟨h3, hm, hl, h4⟩
    have hjN : j < N := by omega
    have e := eqT_spec (P := P) (d := d) E al g rb rbv 3 2 ⟨j, hjN⟩ wv τ
      (by rw [hl 0 (by omega) (by omega), h0]) (by simp [h3]) (by rw [hl 2 (by omega) (by omega), h2])
      (hrb τ (hl 0 (by omega) (by omega))).1 (hrb τ (hl 0 (by omega) (by omega))).2 hrbN hrbc
      (by rw [hm]; exact hal) (by rw [hm]; exact hg)
    refine Ends.mono e le_rfl ?_
    rintro τ' ⟨hm', hl', h4'⟩
    refine ⟨by rw [hl' 3 (by omega), h3], ?_, ?_, ?_, ?_⟩
    · simp
    · simp [hm', hm]
    · intro z hz3 hz4
      simp [Function.update, hz3, hl' z hz4, hl z hz3 hz4]
    · simp only [State.setv_loc, Function.update_of_ne (show (4:ℕ) ≠ 3 by omega)]
      rw [h4', h4]
      by_cases hall : ∀ w' : Fin N, (w' : ℕ) < j + 1 → eF al g w' ≠ eF al g wv
      · have hj' : eF al g ⟨j, hjN⟩ ≠ eF al g wv := hall ⟨j, hjN⟩ (by simp)
        have hall' : ∀ w' : Fin N, (w' : ℕ) < j → eF al g w' ≠ eF al g wv :=
          fun w' hw' => hall w' (by omega)
        rw [if_neg hj', if_pos hall', if_pos hall]
      · rw [if_neg hall]
        by_cases hj' : eF al g ⟨j, hjN⟩ = eF al g wv
        · simp [hj']
        · have : ¬ ∀ w' : Fin N, (w' : ℕ) < j → eF al g w' ≠ eF al g wv := by
            intro h; apply hall; intro w' hw'
            rcases Nat.lt_succ_iff_lt_or_eq.mp hw' with h' | h'
            · exact h w' h'
            · have : w' = ⟨j, hjN⟩ := Fin.ext h'
              rw [this]; exact hj'
          simp [hj', this]
  · simp [forOv]
    nlinarith
  · rintro τ ⟨h3, hm, hl, h4⟩
    have hf := hfb τ (hl 0 (by omega) (by omega))
    have e2 : τ.loc 2 = (wv : ℕ) := by rw [hl 2 (by omega) (by omega), h2]
    have hb : (wv : ℕ) * (forOv (v 2) + 100) ≤ 108 * N := by
      simp only [forOv, Expr.cost]; nlinarith
    refine Ends.storeL ⟨hf.1, trivial, by simp [hf.2, e2, abs_le]; omega⟩ (by simp) ?_
      (by simp; omega) ?_
    · simp [Limits.Addr, hf.2, e2]; omega
    · have hfo : (∀ w' : Fin N, (w' : ℕ) < (wv : ℕ) → eF al g w' ≠ eF al g wv) ↔ foP (eF al g) wv := by
        unfold foP; exact ⟨fun h w' hw' => h w' hw', fun h w' hw' => h w' hw'⟩
      refine ⟨?_, ?_⟩
      · simp only [State.setm_mem, Expr.val, Op.eval, hf.2, e2, hm, h4]
        rw [tn _ (fbv + wv) (by push_cast; ring)]
        simp only [hfo]
      · intro z h3' h4'; simp [hl z h3' h4']
theorem eN_ok {N : ℕ} (E : Env lim N) (c m : ℕ) (hc : c ≤ 20) (hm : m ≤ 20) (σ : State)
    (h0 : σ.loc 0 = N) : (eN c m).Safe lim σ ∧ (eN c m).val σ = ((c * N + m : ℕ) : ℤ) := by
  have hw := E.w
  have hN : (0 : ℤ) ≤ N := by positivity
  refine ⟨?_, ?_⟩
  · simp only [eN, Expr.Safe, Expr.val, Op.eval, h0, abs_le]
    refine ⟨⟨by push_cast; omega, trivial, ?_⟩, by push_cast; omega, ?_⟩ <;>
      constructor <;> push_cast <;> nlinarith
  · simp [eN, h0]
theorem eN_cost (c m : ℕ) : (eN c m).cost = 5 := by simp [eN]
def P1Post {N : ℕ} (mem : ℕ → ℤ) (al : Fin N → Bool) (ga gb : Fin N → ℤ) (σ' : State) : Prop :=
  σ'.loc 0 = N ∧ (∀ a, (a < 16 * N + 8 ∨ 18 * N + 8 ≤ a) → σ'.mem a = mem a) ∧
  ∀ z : Fin N, σ'.mem (16 * N + 8 + z) = (if foP (eF al ga) z then 1 else 0) ∧
    σ'.mem (17 * N + 8 + z) = (if foP (eF al gb) z then 1 else 0)
theorem phase1_spec {N : ℕ} (E : Env lim N) (al : Fin N → Bool) (ga gb : Fin N → ℤ) (σ : State)
    (h0 : σ.loc 0 = N)
    (hal : ∀ z : Fin N, σ.mem (9 * N + 8 + z) = if al z then 1 else 0)
    (hga : ∀ z : Fin N, σ.mem (N + 1 + z) = ga z) (hgb : ∀ z : Fin N, σ.mem (2 * N + 1 + z) = gb z) :
    Ends lim P d phase1 σ (300 * (N + 1) ^ 2) (P1Post σ.mem al ga gb) := by
  classical
  have hw := E.w
  have hs := E.sp
  let I : ℕ → State → Prop := fun j τ => τ.loc 2 = j ∧ τ.loc 0 = N ∧
    (∀ a, (a < 16 * N + 8 ∨ 18 * N + 8 ≤ a) → τ.mem a = σ.mem a) ∧
    ∀ z : Fin N, (z : ℕ) < j → τ.mem (16 * N + 8 + z) = (if foP (eF al ga) z then 1 else 0) ∧
      τ.mem (17 * N + 8 + z) = (if foP (eF al gb) z then 1 else 0)
  unfold phase1
  refine Ends.forL' 0 N (250 * N + 100) I (by simp; omega) (by simp) (Nat.zero_le _) (by omega)
    ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, by simp [h0], fun a _ => rfl, fun z hz => absurd hz (by omega)⟩
  · rintro j τ - hj ⟨h2, h0', -, -⟩; exact ⟨h2, trivial, by simp [h0']⟩
  · rintro j τ - hj ⟨h2, h0', hm, hfo⟩
    have hjN : j < N := hj
    have halτ : ∀ z : Fin N, τ.mem (9 * N + 8 + z) = if al z then 1 else 0 := fun z => by
      rw [hm _ (Or.inl (by omega))]; exact hal z
    have hgaτ : ∀ z : Fin N, τ.mem ((1 * N + 1 : ℕ) + z) = ga z := fun z => by
      rw [hm _ (Or.inl (by omega))]; simpa [Nat.one_mul] using hga z
    refine Ends.seqB (T₁ := 120 * N + 40) (by omega) ?_
    refine Ends.mono (foS_spec (P := P) (d := d) E al ga (eN 1 1) (eN 16 8) (1 * N + 1) (16 * N + 8)
      ⟨j, hjN⟩ τ h0' h2 (fun σ' h => by rw [h0'] at h; exact eN_ok E 1 1 (by omega) (by omega) σ' h)
      (by omega) (by simp [eN_cost])
      (fun σ' h => by rw [h0'] at h; exact eN_ok E 16 8 (by omega) (by omega) σ' h)
      (by omega) (by simp [eN_cost]) halτ hgaτ) le_rfl ?_
    rintro τ1 ⟨hm1, hl1⟩
    have h0₁ : τ1.loc 0 = N := by rw [hl1 0 (by omega) (by omega), h0']
    have h2₁ : τ1.loc 2 = (⟨j, hjN⟩ : Fin N) := by rw [hl1 2 (by omega) (by omega), h2]
    have halτ1 : ∀ z : Fin N, τ1.mem (9 * N + 8 + z) = if al z then 1 else 0 := fun z => by
      rw [hm1, Function.update_of_ne (by simp; omega)]; exact halτ z
    have hgbτ1 : ∀ z : Fin N, τ1.mem ((2 * N + 1 : ℕ) + z) = gb z := fun z => by
      rw [hm1, Function.update_of_ne (by simp; omega), hm _ (Or.inl (by omega))]; exact hgb z
    refine Ends.mono (foS_spec (P := P) (d := d) E al gb (eN 2 1) (eN 17 8) (2 * N + 1) (17 * N + 8)
      ⟨j, hjN⟩ τ1 h0₁ h2₁ (fun σ' h => by rw [h0₁] at h; exact eN_ok E 2 1 (by omega) (by omega) σ' h)
      (by omega) (by simp [eN_cost])
      (fun σ' h => by rw [h0₁] at h; exact eN_ok E 17 8 (by omega) (by omega) σ' h)
      (by omega) (by simp [eN_cost]) halτ1 hgbτ1) (by omega) ?_
    rintro τ2 ⟨hm2, hl2⟩
    refine ⟨by rw [hl2 2 (by omega) (by omega), h2₁], ?_, ?_, ?_, ?_⟩
    · simp
    · simp [hl2 0 (by omega) (by omega), h0₁]
    · intro a ha
      simp only [State.setv_mem, hm2, hm1]
      rw [Function.update_of_ne (by simp; omega), Function.update_of_ne (by simp; omega)]
      exact hm a ha
    · intro z hz
      simp only [State.setv_mem, hm2, hm1]
      by_cases hzj : (z : ℕ) = j
      · have hze : z = ⟨j, hjN⟩ := Fin.ext hzj
        subst hze
        refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne (by simp; omega), Function.update_self]
        · rw [Function.update_self]
      · have hz' : (z : ℕ) < j := by omega
        obtain ⟨e1, e2⟩ := hfo z hz'
        refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne (by simp; omega), Function.update_of_ne (by simp; omega)]; exact e1
        · rw [Function.update_of_ne (by simp; omega), Function.update_of_ne (by simp; omega)]; exact e2
  · simp [forOv]; nlinarith
  · rintro τ ⟨h2, h0', hm, hfo⟩
    exact ⟨h0', hm, fun z => hfo z z.2⟩
theorem cnt_step {N : ℕ} (q : Fin N → Prop) [DecidablePred q] (j : ℕ) (hj : j < N) :
    ((Finset.range (j + 1)).filter fun i => ∃ h : i < N, q ⟨i, h⟩).card =
      ((Finset.range j).filter fun i => ∃ h : i < N, q ⟨i, h⟩).card + if q ⟨j, hj⟩ then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases hq : q ⟨j, hj⟩
  · rw [if_pos ⟨hj, hq⟩, if_pos hq, Finset.card_insert_of_notMem]
    simp
  · rw [if_neg (by rintro ⟨h, h'⟩; exact hq h'), if_neg hq]; simp
theorem cnt_spec {N : ℕ} (E : Env lim N) (fb : Expr) (fbv : ℕ) (t : Stmt) (Bt : ℕ)
    (fo pr : Fin N → Prop) [DecidablePred fo] [DecidablePred pr] (σ : State) (h0 : σ.loc 0 = N)
    (hfb : ∀ τ : State, (∀ z, z ≠ 2 → z ≠ 5 → τ.loc z = σ.loc z) → fb.Safe lim τ ∧ fb.val τ = fbv)
    (hfbN : fbv + N ≤ 18 * N + 8) (hfbc : fb.cost ≤ 5)
    (hfo : ∀ z : Fin N, σ.mem (fbv + z) = if fo z then 1 else 0)
    (ht : ∀ (τ : State) (z : Fin N), τ.mem = σ.mem → (∀ x, x ≠ 2 → x ≠ 5 → τ.loc x = σ.loc x) →
      τ.loc 2 = (z : ℕ) → 0 ≤ τ.loc 5 → τ.loc 5 ≤ z →
      Ends lim P d t τ Bt fun τ' => τ'.mem = τ.mem ∧ (∀ x, x ≠ 5 → τ'.loc x = τ.loc x) ∧
        τ'.loc 5 = τ.loc 5 + if pr z then 1 else 0) :
    Ends lim P d (cntS fb t) σ (2 + 1 + 1 + (N * (forOv (v 0) + (Bt + 20)) + 4))
      fun τ => τ.mem = σ.mem ∧ (∀ x, x ≠ 2 → x ≠ 5 → τ.loc x = σ.loc x) ∧
        τ.loc 5 = ((Finset.univ.filter fun z => fo z ∧ pr z).card : ℤ) := by
  classical
  have hw := E.w
  have hs := E.sp
  let q : Fin N → Prop := fun z => fo z ∧ pr z
  let I : ℕ → State → Prop := fun j τ => τ.loc 2 = j ∧ τ.mem = σ.mem ∧
    (∀ x, x ≠ 2 → x ≠ 5 → τ.loc x = σ.loc x) ∧
    τ.loc 5 = (((Finset.range j).filter fun i => ∃ h : i < N, q ⟨i, h⟩).card : ℤ)
  unfold cntS
  refine Ends.setB (by simp; omega) (by simp only [Expr.cost]; omega) ?_
  refine Ends.forL' 0 N (Bt + 20) I (by simp; omega) (by simp) (Nat.zero_le _) (by omega)
    ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, by simp, ?_, by simp⟩
    intro x h2 h5; simp [Function.update, h2, h5]
  · rintro j τ - hj ⟨h2, -, hl, -⟩
    exact ⟨h2, trivial, by simp [hl 0 (by omega) (by omega), h0]⟩
  · rintro j τ - hj ⟨h2, hm, hl, h5⟩
    have hjN : j < N := hj
    have hf := hfb τ hl
    have hcnt : ((Finset.range j).filter fun i => ∃ h : i < N, q ⟨i, h⟩).card ≤ j := by
      refine (Finset.card_filter_le _ _).trans (by simp)
    have ha : (fb.val τ + τ.loc 2).toNat = fbv + j := by rw [hf.2, h2]; exact tn _ _ (by push_cast; ring)
    refine Ends.iteL ⟨⟨⟨hf.1, trivial, by simp [hf.2, h2, abs_le]; omega⟩,
      by simp [Limits.Addr, hf.2, h2]; omega⟩, by simp; omega⟩ (by simp; omega) ?_ ?_
    · intro hc
      simp only [Cond.Holds, Expr.val, Op.eval, ha, hm, hfo ⟨j, hjN⟩] at hc
      have hfoj : fo ⟨j, hjN⟩ := by by_contra hn; simp [hn] at hc
      refine Ends.mono (ht τ ⟨j, hjN⟩ hm hl h2 (by rw [h5]; positivity) (by rw [h5]; exact_mod_cast hcnt))
        (by simp; omega) ?_
      rintro τ' ⟨hm', hl', h5'⟩
      refine ⟨by rw [hl' 2 (by omega), h2], ?_, ?_, ?_, ?_⟩
      · simp
      · simp [hm', hm]
      · intro x hx2 hx5; simp [Function.update, hx2, hl' x hx5, hl x hx2 hx5]
      · simp only [State.setv_loc, Function.update_of_ne (show (5:ℕ) ≠ 2 by omega)]
        rw [h5', h5, cnt_step q j hjN]
        by_cases hp : pr ⟨j, hjN⟩
        · simp [q, hp, hfoj]
        · simp [q, hp]
    · intro hc
      simp only [Cond.Holds, Expr.val, Op.eval, ha, hm, hfo ⟨j, hjN⟩] at hc
      have hfoj : ¬ fo ⟨j, hjN⟩ := by intro hh; simp [hh] at hc
      refine Ends.skip' ⟨h2, by simp, ?_, ?_, ?_⟩
      · simp [hm]
      · intro x hx2 hx5; simp [Function.update, hx2, hl x hx2 hx5]
      · simp only [State.setv_loc, Function.update_of_ne (show (5:ℕ) ≠ 2 by omega)]
        rw [h5, cnt_step q j hjN]
        simp [q, hfoj]
  · simp only [Expr.cost, Nat.sub_zero]; omega
  · rintro τ ⟨h2, hm, hl, h5⟩
    refine ⟨hm, hl, ?_⟩
    rw [h5, card_range_fin q]
theorem inc_spec {N : ℕ} (E : Env lim N) (τ : State) (h5 : 0 ≤ τ.loc 5) (h5' : τ.loc 5 ≤ N) (T : ℕ)
    (hT : 4 ≤ T) :
    Ends lim P d inc τ T fun τ' => τ'.mem = τ.mem ∧ (∀ x, x ≠ 5 → τ'.loc x = τ.loc x) ∧
      τ'.loc 5 = τ.loc 5 + 1 := by
  have hw := E.w
  unfold inc
  refine Ends.setL (by simp [abs_le]; omega) (by simp; omega) ?_
  refine ⟨rfl, fun x hx => by simp [Function.update, hx], by simp⟩
theorem ltT_spec {N : ℕ} (E : Env lim N) (al : Fin N → Bool) (g : Fin N → ℤ) (rb : Expr) (rbv : ℕ)
    (vv z : Fin N) (τ : State) (h0 : τ.loc 0 = N) (h1 : τ.loc 1 = (vv : ℕ)) (h2 : τ.loc 2 = (z : ℕ))
    (h5 : 0 ≤ τ.loc 5) (h5' : τ.loc 5 ≤ N)
    (hrb : rb.Safe lim τ) (hrbv : rb.val τ = rbv) (hrbN : rbv ≤ 2 * N + 1) (hrbc : rb.cost ≤ 5)
    (hal : ∀ x : Fin N, τ.mem (9 * N + 8 + x) = if al x then 1 else 0)
    (hg : ∀ x : Fin N, τ.mem (rbv + x) = g x) :
    Ends lim P d (ltT rb) τ 60 fun τ' => τ'.mem = τ.mem ∧ (∀ x, x ≠ 5 → τ'.loc x = τ.loc x) ∧
      τ'.loc 5 = τ.loc 5 + if eF al g z < eF al g vv then 1 else 0 := by
  have hw := E.w
  have hs := E.sp
  have hvN := vv.2
  have hzN := z.2
  have av : (9 * (N : ℤ) + 8 + vv).toNat = 9 * N + 8 + vv := tn _ _ (by push_cast; ring)
  have az : (9 * (N : ℤ) + 8 + z).toNat = 9 * N + 8 + z := tn _ _ (by push_cast; ring)
  have bv : ((rbv : ℤ) + vv).toNat = rbv + vv := tn _ _ (by push_cast; ring)
  have bz : ((rbv : ℤ) + z).toNat = rbv + z := tn _ _ (by push_cast; ring)
  have hav := hal vv
  have haz := hal z
  have hgv := hg vv
  have hgz := hg z
  unfold ltT
  refine Ends.iteL (by simp [eN, Limits.Addr, abs_le, h0, h1]; omega) (by simp [eN]) ?_ ?_
  · intro hc
    simp [eN, h0, h1, av, hav] at hc
    refine Ends.skip' ⟨rfl, fun _ _ => rfl, ?_⟩
    simp [eF_lt, hc]
  · intro hc
    simp [eN, h0, h1, av, hav] at hc
    refine Ends.iteL (by simp [eN, Limits.Addr, abs_le, h0, h2]; omega) (by simp [eN]) ?_ ?_
    · intro hc'
      simp [eN, h0, h2, az, haz] at hc'
      refine Ends.mono (inc_spec E τ h5 h5' 4 le_rfl) (by simp [eN]) ?_
      rintro τ' ⟨a, b, c⟩
      exact ⟨a, b, by rw [c]; simp [eF_lt, hc, hc']⟩
    · intro hc'
      simp [eN, h0, h2, az, haz] at hc'
      refine Ends.iteL (by simp [Limits.Addr, abs_le, h1, h2, hrb, hrbv]; omega) (by simp [eN]; omega) ?_ ?_
      · intro hc''
        simp [h1, h2, hrbv, bv, bz, hgv, hgz] at hc''
        refine Ends.mono (inc_spec E τ h5 h5' 4 le_rfl) (by simp [eN]; omega) ?_
        rintro τ' ⟨a, b, c⟩
        exact ⟨a, b, by rw [c]; simp [eF_lt, hc, hc', hc'']⟩
      · intro hc''
        simp [h1, h2, hrbv, bv, bz, hgv, hgz] at hc''
        refine Ends.skip' ⟨rfl, fun _ _ => rfl, ?_⟩
        simp [eF_lt, hc, hc', hc'']
theorem leT_spec {N : ℕ} (E : Env lim N) (al : Fin N → Bool) (g : Fin N → ℤ) (rbv : ℕ) (c : ℤ)
    (vv z : Fin N) (τ : State) (h0 : τ.loc 0 = N) (h1 : τ.loc 1 = (vv : ℕ)) (h2 : τ.loc 2 = (z : ℕ))
    (h5 : 0 ≤ τ.loc 5) (h5' : τ.loc 5 ≤ N) (h6 : τ.loc 6 = rbv) (hrbN : rbv ≤ 2 * N + 1)
    (hal : ∀ x : Fin N, τ.mem (9 * N + 8 + x) = if al x then 1 else 0)
    (hg : ∀ x : Fin N, τ.mem (rbv + x) = g x) (hc : τ.mem (11 * N + 8 + vv) = c) :
    Ends lim P d leT τ 60 fun τ' => τ'.mem = τ.mem ∧ (∀ x, x ≠ 5 → τ'.loc x = τ.loc x) ∧
      τ'.loc 5 = τ.loc 5 + if eF al g z ≤ ((c : ℤ) : WithBot ℤ) then 1 else 0 := by
  have hw := E.w
  have hs := E.sp
  have hvN := vv.2
  have hzN := z.2
  have cv : (11 * (N : ℤ) + 8 + vv).toNat = 11 * N + 8 + vv := tn _ _ (by push_cast; ring)
  have az : (9 * (N : ℤ) + 8 + z).toNat = 9 * N + 8 + z := tn _ _ (by push_cast; ring)
  have bz : ((rbv : ℤ) + z).toNat = rbv + z := tn _ _ (by push_cast; ring)
  have haz := hal z
  have hgz := hg z
  unfold leT
  refine Ends.iteL (by simp [eN, Limits.Addr, abs_le, h0, h2]; omega) (by simp [eN]) ?_ ?_
  · intro hc'
    simp [eN, h0, h2, az, haz] at hc'
    refine Ends.mono (inc_spec E τ h5 h5' 4 le_rfl) (by simp [eN]) ?_
    rintro τ' ⟨a, b, e⟩
    exact ⟨a, b, by rw [e]; simp [eF_le_c, hc']⟩
  · intro hc'
    simp [eN, h0, h2, az, haz] at hc'
    refine Ends.iteL (by simp [eN, Limits.Addr, abs_le, h0, h1, h2, h6]; omega) (by simp [eN]) ?_ ?_
    · intro hc''
      simp [eN, h0, h1, h2, h6, cv, bz, hc, hgz] at hc''
      refine Ends.skip' ⟨rfl, fun _ _ => rfl, ?_⟩
      simp [eF_le_c, hc', hc'']
    · intro hc''
      simp [eN, h0, h1, h2, h6, cv, bz, hc, hgz] at hc''
      refine Ends.mono (inc_spec E τ h5 h5' 4 le_rfl) (by simp [eN]) ?_
      rintro τ' ⟨a, b, e⟩
      exact ⟨a, b, by rw [e]; simp [eF_le_c, hc', hc'']⟩
structure MF {N : ℕ} (J : Instance ℤ N) (al : Fin N → Bool) (cap : Fin N → WithTop ℤ) (m : ℕ → ℤ) :
    Prop where
  hisA : ∀ z : Fin N, m (1 + z) = if J.isA z then 1 else 0
  hga : ∀ z : Fin N, m (N + 1 + z) = J.a z
  hgb : ∀ z : Fin N, m (2 * N + 1 + z) = J.b z
  hal : ∀ z : Fin N, m (9 * N + 8 + z) = if al z then 1 else 0
  hcf : ∀ z : Fin N, m (10 * N + 8 + z) = 0 ∨ m (10 * N + 8 + z) = 1
  hcap : ∀ z : Fin N, cap z = capOfFV (m (10 * N + 8 + z)) (m (11 * N + 8 + z))
  hfoa : ∀ z : Fin N, m (16 * N + 8 + z) = if foP (eF al J.a) z then 1 else 0
  hfob : ∀ z : Fin N, m (17 * N + 8 + z) = if foP (eF al J.b) z then 1 else 0
theorem MF.mono {N : ℕ} {J : Instance ℤ N} {al : Fin N → Bool} {cap : Fin N → WithTop ℤ}
    {m m' : ℕ → ℤ} (h : MF J al cap m) (hm : ∀ a, (a < 12 * N + 8 ∨ 16 * N + 8 ≤ a) → m' a = m a) :
    MF J al cap m' := by
  constructor
  · intro z; rw [hm _ (Or.inl (by omega))]; exact h.hisA z
  · intro z; rw [hm _ (Or.inl (by omega))]; exact h.hga z
  · intro z; rw [hm _ (Or.inl (by omega))]; exact h.hgb z
  · intro z; rw [hm _ (Or.inl (by omega))]; exact h.hal z
  · intro z; rw [hm _ (Or.inl (by omega))]; exact h.hcf z
  · intro z; rw [hm _ (Or.inl (by omega)), hm _ (Or.inl (by omega))]; exact h.hcap z
  · intro z; rw [hm _ (Or.inr (by omega))]; exact h.hfoa z
  · intro z; rw [hm _ (Or.inr (by omega))]; exact h.hfob z
def capRest : Stmt := cntS (v 7) leT ;; .store (eN 15 8 +' v 1) (v 5 -' k 1)
theorem capRest_spec {N : ℕ} (E : Env lim N) (J : Instance ℤ N) (al : Fin N → Bool)
    (cap : Fin N → WithTop ℤ) (z : Fin N) (τ : State) (hM : MF J al cap τ.mem) (h0 : τ.loc 0 = N)
    (h1 : τ.loc 1 = (z : ℕ)) (rbv fbv : ℕ) (h6 : τ.loc 6 = rbv) (h7 : τ.loc 7 = fbv)
    (hrbN : rbv ≤ 2 * N + 1) (hfbN : fbv + N ≤ 18 * N + 8)
    (hg : ∀ x : Fin N, τ.mem (rbv + x) = gOf J z x)
    (hfo : ∀ x : Fin N, τ.mem (fbv + x) = if foP (eF al (gOf J z)) x then 1 else 0) :
    Ends lim P d capRest τ (100 * N + 40) fun τ' => (∀ x, x ≠ 2 → x ≠ 5 → τ'.loc x = τ.loc x) ∧
      τ'.mem = Function.update τ.mem (15 * N + 8 + z)
        (((Finset.univ.filter fun w => foP (eF al (gOf J z)) w ∧
          eF al (gOf J z) w ≤ ((τ.mem (11 * N + 8 + z) : ℤ) : WithBot ℤ)).card : ℤ) - 1) := by
  classical
  have hw := E.w
  have hs := E.sp
  have hzN := z.2
  unfold capRest
  have hc := cnt_spec (P := P) (d := d) E (v 7) fbv leT 60 (foP (eF al (gOf J z)))
    (fun w => eF al (gOf J z) w ≤ ((τ.mem (11 * N + 8 + z) : ℤ) : WithBot ℤ)) τ h0
    (fun τ' hl => ⟨trivial, by simp [hl 7 (by omega) (by omega), h7]⟩) hfbN (by simp) hfo ?_
  · refine Ends.seqB (by simp [forOv]; nlinarith) (Ends.mono hc le_rfl ?_)
    rintro τ' ⟨hm', hl', h5'⟩
    have hcard : (Finset.univ.filter fun w => foP (eF al (gOf J z)) w ∧
          eF al (gOf J z) w ≤ ((τ.mem (11 * N + 8 + z) : ℤ) : WithBot ℤ)).card ≤ N :=
      (Finset.card_filter_le _ _).trans (by simp)
    have e0 : τ'.loc 0 = N := by rw [hl' 0 (by omega) (by omega), h0]
    have e1 : τ'.loc 1 = (z : ℕ) := by rw [hl' 1 (by omega) (by omega), h1]
    refine Ends.storeL (by simp [eN, e0, e1, abs_le]; omega) (by simp [h5', abs_le]; omega)
      (by simp [Limits.Addr, eN, e0, e1]; omega) (by simp [eN, forOv]; omega) ?_
    refine ⟨fun x h2 h5 => by simp [hl' x h2 h5], ?_⟩
    simp only [State.setm_mem, Expr.val, Op.eval, eN, e0, e1, h5', hm']
    rw [tn _ (15 * N + 8 + z) (by push_cast; ring)]
    simp
  · intro τ1 w hm1 hl1 h21 h51 h51'
    have e0 : τ1.loc 0 = N := by rw [hl1 0 (by omega) (by omega), h0]
    have e1 : τ1.loc 1 = (z : ℕ) := by rw [hl1 1 (by omega) (by omega), h1]
    have e6 : τ1.loc 6 = rbv := by rw [hl1 6 (by omega) (by omega), h6]
    exact leT_spec E al (gOf J z) rbv (τ.mem (11 * N + 8 + z)) z w τ1 e0 e1 h21 h51
      (by have := w.2; omega) e6 hrbN (by rw [hm1]; exact hM.hal) (by rw [hm1]; exact hg)
      (by rw [hm1])
theorem capS_spec {N : ℕ} (E : Env lim N) (J : Instance ℤ N) (al : Fin N → Bool)
    (cap : Fin N → WithTop ℤ) (z : Fin N) (τ : State) (hM : MF J al cap τ.mem) (h0 : τ.loc 0 = N)
    (h1 : τ.loc 1 = (z : ℕ)) :
    Ends lim P d capS τ (200 * N + 120) fun τ' => (∀ x, x ≠ 2 → x ≠ 5 → x ≠ 6 → x ≠ 7 →
      τ'.loc x = τ.loc x) ∧
      τ'.mem = Function.update τ.mem (15 * N + 8 + z) (capCode N ((Emb J al cap).compress.κ z)) := by
  classical
  have hw := E.w
  have hs := E.sp
  have hzN := z.2
  have a9 : (9 * (N : ℤ) + 8 + z).toNat = 9 * N + 8 + z := tn _ _ (by push_cast; ring)
  have a10 : (10 * (N : ℤ) + 8 + z).toNat = 10 * N + 8 + z := tn _ _ (by push_cast; ring)
  have a15 : (15 * (N : ℤ) + 8 + z).toNat = 15 * N + 8 + z := tn _ _ (by push_cast; ring)
  have a1 : (1 + (z : ℤ)).toNat = 1 + z := tn _ _ (by push_cast; ring)
  have hal := hM.hal z
  have hcf := hM.hcf z
  have hcap := hM.hcap z
  have hisA := hM.hisA z
  unfold capS
  refine Ends.iteL (by simp [eN, Limits.Addr, abs_le, h0, h1]; omega) (by simp [eN]) ?_ ?_
  · intro hc
    simp [eN, h0, h1, a9, hal] at hc
    refine Ends.storeL (by simp [eN, h0, h1, abs_le]; omega) (by simp; omega)
      (by simp [Limits.Addr, eN, h0, h1]; omega) (by simp [eN]) ?_
    refine ⟨fun x _ _ _ _ => rfl, ?_⟩
    simp only [State.setm_mem, Expr.val, Op.eval, eN, h0, h1, Nat.cast_ofNat]
    rw [a15, comp_kappa_removed J al cap z hc]
    simp [capCode]
  · intro hc
    simp [eN, h0, h1, a9, hal] at hc
    refine Ends.iteL (by simp [eN, Limits.Addr, abs_le, h0, h1]; omega) (by simp [eN]) ?_ ?_
    · intro hc'
      simp [eN, h0, h1, a10] at hc'
      have hct : cap z = ⊤ := by rw [hcap, hc']; simp [capOfFV]
      refine Ends.storeL (by simp [eN, h0, h1, abs_le]; omega) (by simp [h0, abs_le]; omega)
        (by simp [Limits.Addr, eN, h0, h1]; omega) (by simp [eN]) ?_
      refine ⟨fun x _ _ _ _ => rfl, ?_⟩
      simp only [State.setm_mem, Expr.val, Op.eval, eN, h0, h1, Nat.cast_ofNat]
      rw [a15, comp_kappa_top J al cap z hc hct]
      simp [capCode, TOPV]
    · intro hc'
      simp [eN, h0, h1, a10] at hc'
      have hcf1 : τ.mem (10 * N + 8 + z) = 1 := by omega
      have hct : cap z = ((τ.mem (11 * N + 8 + z) : ℤ) : WithTop ℤ) := by
        rw [hcap, hcf1]; simp [capOfFV]
      rw [comp_kappa_fin J al cap z hc _ hct]
      have key : ∀ (rbv fbv : ℕ) (τ1 : State), τ1.mem = τ.mem → τ1.loc 0 = N → τ1.loc 1 = (z : ℕ) →
          τ1.loc 6 = rbv → τ1.loc 7 = fbv → rbv ≤ 2 * N + 1 → fbv + N ≤ 18 * N + 8 →
          (∀ x : Fin N, τ.mem (rbv + x) = gOf J z x) →
          (∀ x : Fin N, τ.mem (fbv + x) = if foP (eF al (gOf J z)) x then 1 else 0) →
          (∀ x, x ≠ 6 → x ≠ 7 → τ1.loc x = τ.loc x) →
          Ends lim P d capRest τ1 (100 * N + 40) fun τ' => (∀ x, x ≠ 2 → x ≠ 5 → x ≠ 6 → x ≠ 7 →
            τ'.loc x = τ.loc x) ∧
            τ'.mem = Function.update τ.mem (15 * N + 8 + z) (capCode N ((((Finset.univ.filter fun w =>
              foP (eF al (gOf J z)) w ∧ eF al (gOf J z) w ≤ ((τ.mem (11 * N + 8 + z) : ℤ) :
                WithBot ℤ)).card : ℤ) - 1 : ℤ) : WithTop ℤ)) := by
        intro rbv fbv τ1 hm1 e0 e1 e6 e7 hr hf hg hfo hl
        refine Ends.mono (capRest_spec E J al cap z τ1 (by rw [hm1]; exact hM) e0 e1 rbv fbv e6 e7 hr hf
          (by rw [hm1]; exact hg) (by rw [hm1]; exact hfo)) le_rfl ?_
        rintro τ' ⟨hl', hm'⟩
        refine ⟨fun x h2 h5 h6 h7 => by rw [hl' x h2 h5, hl x h6 h7], ?_⟩
        rw [hm', hm1]; simp only [capCode, WithTop.untopD_coe]
      refine Ends.iteB (by simp [Limits.Addr, abs_le, h1]; omega) (by simp [eN] <;> omega) ?_ ?_
      · intro hc''
        simp [h1, a1, hisA] at hc''
        have hg : ∀ x : Fin N, τ.mem (N + 1 + x) = gOf J z x := fun x => by
          rw [hM.hga x]; simp [gOf, hc'']
        have hfo : ∀ x : Fin N, τ.mem (16 * N + 8 + x) = if foP (eF al (gOf J z)) x then 1 else 0 :=
          fun x => by rw [hM.hfoa x]; simp [gOf, hc'']
        refine Ends.seqB (T₁ := 12) (by simp [eN] <;> omega) ?_
        refine Ends.setB (eN_ok E 1 1 (by omega) (by omega) τ h0).1 (by simp [eN]) ?_
        refine Ends.setL (eN_ok E 16 8 (by omega) (by omega) _ (by simp [h0])).1 (by simp [eN]) ?_
        refine Ends.mono (key (1 * N + 1) (16 * N + 8) _ rfl (by simp [h0]) (by simp [h1])
          (by simp [(eN_ok E 1 1 (by omega) (by omega) τ h0).2])
          (by simp [(eN_ok E 16 8 (by omega) (by omega) _ (by simp [h0] : (τ.setv 6 _).loc 0 = N)).2])
          (by omega) (by omega) (by simpa using hg) hfo
          (fun x h6 h7 => by simp [Function.update, h6, h7])) (by simp [eN] <;> omega) (fun _ h => h)
      · intro hc''
        simp [h1, a1, hisA] at hc''
        have hg : ∀ x : Fin N, τ.mem (2 * N + 1 + x) = gOf J z x := fun x => by
          rw [hM.hgb x]; simp [gOf, hc'']
        have hfo : ∀ x : Fin N, τ.mem (17 * N + 8 + x) = if foP (eF al (gOf J z)) x then 1 else 0 :=
          fun x => by rw [hM.hfob x]; simp [gOf, hc'']
        refine Ends.seqB (T₁ := 12) (by simp [eN] <;> omega) ?_
        refine Ends.setB (eN_ok E 2 1 (by omega) (by omega) τ h0).1 (by simp [eN]) ?_
        refine Ends.setL (eN_ok E 17 8 (by omega) (by omega) _ (by simp [h0])).1 (by simp [eN]) ?_
        refine Ends.mono (key (2 * N + 1) (17 * N + 8) _ rfl (by simp [h0]) (by simp [h1])
          (by simp [(eN_ok E 2 1 (by omega) (by omega) τ h0).2])
          (by simp [(eN_ok E 17 8 (by omega) (by omega) _ (by simp [h0] : (τ.setv 6 _).loc 0 = N)).2])
          (by omega) (by omega) hg hfo
          (fun x h6 h7 => by simp [Function.update, h6, h7])) (by simp [eN] <;> omega) (fun _ h => h)
theorem MF.upd {N : ℕ} {J : Instance ℤ N} {al : Fin N → Bool} {cap : Fin N → WithTop ℤ}
    {m : ℕ → ℤ} (h : MF J al cap m) (a : ℕ) (x : ℤ) (ha1 : 12 * N + 8 ≤ a) (ha2 : a < 16 * N + 8) :
    MF J al cap (Function.update m a x) :=
  h.mono fun b hb => Function.update_of_ne (by omega) _ _
def cntA {N : ℕ} (al : Fin N → Bool) (g : Fin N → ℤ) (z : Fin N) : ℤ :=
  ((Finset.univ.filter fun w => foP (eF al g) w ∧ eF al g w < eF al g z).card : ℤ)
theorem cntA_bd {N : ℕ} (al : Fin N → Bool) (g : Fin N → ℤ) (z : Fin N) :
    0 ≤ cntA al g z ∧ cntA al g z ≤ N := by
  classical
  unfold cntA
  refine ⟨by positivity, ?_⟩
  have hle : (Finset.univ.filter fun w => foP (eF al g) w ∧ eF al g w < eF al g z).card ≤ N :=
    (Finset.card_filter_le _ _).trans (by simp)
  exact_mod_cast hle
def body2 : Stmt :=
  .store (eN 12 8 +' v 1) (M (k 1 +' v 1)) ;;
   cntS (eN 16 8) (ltT (eN 1 1)) ;; .store (eN 13 8 +' v 1) (v 5) ;;
   cntS (eN 17 8) (ltT (eN 2 1)) ;; .store (eN 14 8 +' v 1) (v 5) ;;
   capS
theorem cntLt_spec {N : ℕ} (E : Env lim N) (J : Instance ℤ N) (al : Fin N → Bool)
    (cap : Fin N → WithTop ℤ) (z : Fin N) (τ : State) (hM : MF J al cap τ.mem) (h0 : τ.loc 0 = N)
    (h1 : τ.loc 1 = (z : ℕ)) (c m : ℕ) (g : Fin N → ℤ) (hc : c = 1 ∨ c = 2)
    (hg : ∀ x : Fin N, τ.mem (c * N + 1 + x) = g x) (hm : m = 16 ∨ m = 17)
    (hfo : ∀ x : Fin N, τ.mem (m * N + 8 + x) = if foP (eF al g) x then 1 else 0) :
    Ends lim P d (cntS (eN m 8) (ltT (eN c 1))) τ (100 * N + 20) fun τ' => τ'.mem = τ.mem ∧
      (∀ x, x ≠ 2 → x ≠ 5 → τ'.loc x = τ.loc x) ∧ τ'.loc 5 = cntA al g z := by
  classical
  have hw := E.w
  have hs := E.sp
  refine Ends.mono (cnt_spec E (eN m 8) (m * N + 8) (ltT (eN c 1)) 60 (foP (eF al g))
    (fun w => eF al g w < eF al g z) τ h0
    (fun τ' hl => eN_ok E m 8 (by omega) (by omega) τ' (by rw [hl 0 (by omega) (by omega), h0]))
    (by rcases hm with rfl | rfl <;> omega) (by simp [eN_cost]) hfo ?_) (by simp [forOv]; omega) ?_
  · intro τ1 w hm1 hl1 h21 h51 h51'
    have e0 : τ1.loc 0 = N := by rw [hl1 0 (by omega) (by omega), h0]
    have e1 : τ1.loc 1 = (z : ℕ) := by rw [hl1 1 (by omega) (by omega), h1]
    have hb := eN_ok E c 1 (by omega) (by omega) τ1 e0
    exact ltT_spec E al g (eN c 1) (c * N + 1) z w τ1 e0 e1 h21 h51 (by have := w.2; omega)
      hb.1 hb.2 (by rcases hc with rfl | rfl <;> omega) (by simp [eN_cost])
      (by rw [hm1]; exact hM.hal) (by rw [hm1]; exact hg)
  · rintro τ' ⟨a, b, e⟩; exact ⟨a, b, e⟩
theorem body2_spec {N : ℕ} (E : Env lim N) (J : Instance ℤ N) (al : Fin N → Bool)
    (cap : Fin N → WithTop ℤ) (z : Fin N) (τ : State) (hM : MF J al cap τ.mem) (h0 : τ.loc 0 = N)
    (h1 : τ.loc 1 = (z : ℕ)) :
    Ends lim P d body2 τ (500 * N + 300) fun τ' => τ'.loc 0 = N ∧ τ'.loc 1 = (z : ℕ) ∧
      τ'.mem = Function.update (Function.update (Function.update (Function.update τ.mem
        (12 * N + 8 + z) (if J.isA z then 1 else 0)) (13 * N + 8 + z) (cntA al J.a z))
        (14 * N + 8 + z) (cntA al J.b z)) (15 * N + 8 + z) (capCode N ((Emb J al cap).compress.κ z)) := by
  classical
  have hw := E.w
  have hs := E.sp
  have hzN := z.2
  have a1 : (1 + (z : ℤ)).toNat = 1 + z := tn _ _ (by push_cast; ring)
  unfold body2
  refine Ends.storeB (by simp [eN, h0, h1, abs_le]<;> omega) (by simp [Limits.Addr, h1, abs_le]<;> omega)
    (by simp [Limits.Addr, eN, h0, h1]<;> omega) (by simp [eN] <;> omega) ?_
  have hv1 : (M (k 1 +' v 1)).val τ = if J.isA z then 1 else 0 := by
    simp only [Expr.val, Op.eval, h1, Nat.cast_one]; rw [a1]; exact hM.hisA z
  have ad1 : ((eN 12 8 +' v 1).val τ).toNat = 12 * N + 8 + z := by
    simp only [Expr.val, Op.eval, eN, h0, h1]; exact tn _ _ (by push_cast; ring)
  rw [hv1, ad1]
  obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = τ.setm (12 * N + 8 + z) (if J.isA z then 1 else 0) := ⟨_, rfl⟩
  rw [← hτ1]
  have hM1 : MF J al cap τ1.mem := by rw [hτ1]; exact hM.upd _ _ (by omega) (by omega)
  refine Ends.seqB (T₁ := 100 * N + 20) (by simp [eN]<;> omega) ?_
  refine Ends.mono (cntLt_spec E J al cap z τ1 hM1 (by rw [hτ1]; simp [h0]) (by rw [hτ1]; simp [h1]) 1 16 J.a
    (Or.inl rfl) (by simpa using hM1.hga) (Or.inl rfl) hM1.hfoa) le_rfl ?_
  rintro τ2 ⟨hm2, hl2, h52⟩
  have e0 : τ2.loc 0 = N := by rw [hl2 0 (by omega) (by omega)]; rw [hτ1]; simp [h0]
  have e1 : τ2.loc 1 = (z : ℕ) := by rw [hl2 1 (by omega) (by omega)]; rw [hτ1]; simp [h1]
  have hcA : 0 ≤ cntA al J.a z ∧ cntA al J.a z ≤ N := cntA_bd al J.a z
  have hcB : 0 ≤ cntA al J.b z ∧ cntA al J.b z ≤ N := cntA_bd al J.b z
  refine Ends.storeB (by simp [eN, e0, e1, abs_le]<;> omega) (by simp [h52, abs_le]<;> omega)
    (by simp [Limits.Addr, eN, e0, e1]<;> omega) (by simp [eN] <;> omega) ?_
  have ad2 : ((eN 13 8 +' v 1).val τ2).toNat = 13 * N + 8 + z := by
    simp only [Expr.val, Op.eval, eN, e0, e1]; exact tn _ _ (by push_cast; ring)
  have hv2 : (v 5).val τ2 = cntA al J.a z := by simp [h52]
  rw [hv2, ad2]
  obtain ⟨τ3, hτ3⟩ : ∃ τ3, τ3 = τ2.setm (13 * N + 8 + z) (cntA al J.a z) := ⟨_, rfl⟩
  rw [← hτ3]
  have hM3 : MF J al cap τ3.mem := by
    rw [hτ3]; simp only [State.setm_mem, hm2]; exact hM1.upd _ _ (by omega) (by omega)
  refine Ends.seqB (T₁ := 100 * N + 20) (by simp [eN]<;> omega) ?_
  refine Ends.mono (cntLt_spec E J al cap z τ3 hM3 (by rw [hτ3]; simp [e0]) (by rw [hτ3]; simp [e1]) 2 17 J.b
    (Or.inr rfl) hM3.hgb (Or.inr rfl) hM3.hfob) le_rfl ?_
  rintro τ4 ⟨hm4, hl4, h54⟩
  have f0 : τ4.loc 0 = N := by rw [hl4 0 (by omega) (by omega)]; rw [hτ3]; simp [e0]
  have f1 : τ4.loc 1 = (z : ℕ) := by rw [hl4 1 (by omega) (by omega)]; rw [hτ3]; simp [e1]
  refine Ends.storeB (by simp [eN, f0, f1, abs_le]<;> omega) (by simp [h54, abs_le]<;> omega)
    (by simp [Limits.Addr, eN, f0, f1]<;> omega) (by simp [eN] <;> omega) ?_
  have ad3 : ((eN 14 8 +' v 1).val τ4).toNat = 14 * N + 8 + z := by
    simp only [Expr.val, Op.eval, eN, f0, f1]; exact tn _ _ (by push_cast; ring)
  have hv3 : (v 5).val τ4 = cntA al J.b z := by simp [h54]
  rw [hv3, ad3]
  obtain ⟨τ5, hτ5⟩ : ∃ τ5, τ5 = τ4.setm (14 * N + 8 + z) (cntA al J.b z) := ⟨_, rfl⟩
  rw [← hτ5]
  have hM5 : MF J al cap τ5.mem := by
    rw [hτ5]; simp only [State.setm_mem, hm4]; exact hM3.upd _ _ (by omega) (by omega)
  refine Ends.mono (capS_spec E J al cap z τ5 hM5 (by rw [hτ5]; simp [f0]) (by rw [hτ5]; simp [f1])) (by
    simp [eN]<;> omega) ?_
  rintro τ6 ⟨hl6, hm6⟩
  refine ⟨by rw [hl6 0 (by omega) (by omega) (by omega) (by omega)]; rw [hτ5]; simp [f0],
    by rw [hl6 1 (by omega) (by omega) (by omega) (by omega)]; rw [hτ5]; simp [f1], ?_⟩
  rw [hm6]
  rw [hτ5]; simp only [State.setm_mem, hm4, hτ3, hm2, hτ1]
def P2Post {N : ℕ} (J : Instance ℤ N) (al : Fin N → Bool) (cap : Fin N → WithTop ℤ) (m : ℕ → ℤ)
    (τ : State) : Prop :=
  (∀ a, (a < 12 * N + 8 ∨ 16 * N + 8 ≤ a) → τ.mem a = m a) ∧
  ∀ z : Fin N, τ.mem (12 * N + 8 + z) = (if J.isA z then 1 else 0) ∧
    τ.mem (13 * N + 8 + z) = cntA al J.a z ∧ τ.mem (14 * N + 8 + z) = cntA al J.b z ∧
    τ.mem (15 * N + 8 + z) = capCode N ((Emb J al cap).compress.κ z)
theorem phase2_spec {N : ℕ} (E : Env lim N) (J : Instance ℤ N) (al : Fin N → Bool)
    (cap : Fin N → WithTop ℤ) (σ : State) (hM : MF J al cap σ.mem) (h0 : σ.loc 0 = N) :
    Ends lim P d phase2 σ (600 * (N + 1) ^ 2) (P2Post J al cap σ.mem) := by
  classical
  have hw := E.w
  have hs := E.sp
  have hph : phase2 = forL 1 (k 0) (v 0) body2 := rfl
  rw [hph]
  let I : ℕ → State → Prop := fun j τ => τ.loc 1 = j ∧ τ.loc 0 = N ∧
    (∀ a, (a < 12 * N + 8 ∨ 16 * N + 8 ≤ a) → τ.mem a = σ.mem a) ∧
    ∀ z : Fin N, (z : ℕ) < j → τ.mem (12 * N + 8 + z) = (if J.isA z then 1 else 0) ∧
      τ.mem (13 * N + 8 + z) = cntA al J.a z ∧ τ.mem (14 * N + 8 + z) = cntA al J.b z ∧
      τ.mem (15 * N + 8 + z) = capCode N ((Emb J al cap).compress.κ z)
  refine Ends.forL' 0 N (500 * N + 300) I (by simp; omega) (by simp) (Nat.zero_le _) (by omega)
    ?_ ?_ ?_ ?_ ?_
  · exact ⟨by simp, by simp [h0], fun a _ => rfl, fun z hz => absurd hz (by omega)⟩
  · rintro j τ - hj ⟨h1, h0', -, -⟩; exact ⟨h1, trivial, by simp [h0']⟩
  · rintro j τ - hj ⟨h1, h0', hm, hout⟩
    have hjN : j < N := hj
    have hMτ : MF J al cap τ.mem := hM.mono hm
    refine Ends.mono (body2_spec E J al cap ⟨j, hjN⟩ τ hMτ h0' h1) le_rfl ?_
    rintro τ' ⟨e0, e1, em⟩
    refine ⟨e1, by simp, by simp [e0], ?_, ?_⟩
    · intro a ha
      simp only [State.setv_mem, em]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hm a ha
    · intro z hz
      simp only [State.setv_mem, em]
      by_cases hzj : (z : ℕ) = j
      · have hze : z = ⟨j, hjN⟩ := Fin.ext hzj
        subst hze
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by simp; omega), Function.update_of_ne (by simp; omega),
            Function.update_of_ne (by simp; omega), Function.update_self]
        · rw [Function.update_of_ne (by simp; omega), Function.update_of_ne (by simp; omega),
            Function.update_self]
        · rw [Function.update_of_ne (by simp; omega), Function.update_self]
        · rw [Function.update_self]
      · have hz' : (z : ℕ) < j := by omega
        obtain ⟨o1, o2, o3, o4⟩ := hout z hz'
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by simp; omega), Function.update_of_ne (by simp; omega),
            Function.update_of_ne (by simp; omega), Function.update_of_ne (by simp; omega)]; exact o1
        · rw [Function.update_of_ne (by simp; omega), Function.update_of_ne (by simp; omega),
            Function.update_of_ne (by simp; omega), Function.update_of_ne (by simp; omega)]; exact o2
        · rw [Function.update_of_ne (by simp; omega), Function.update_of_ne (by simp; omega),
            Function.update_of_ne (by simp; omega), Function.update_of_ne (by simp; omega)]; exact o3
        · rw [Function.update_of_ne (by simp; omega), Function.update_of_ne (by simp; omega),
            Function.update_of_ne (by simp; omega), Function.update_of_ne (by simp; omega)]; exact o4
  · simp [forOv]; nlinarith
  · rintro τ ⟨h1, h0', hm, hout⟩
    exact ⟨hm, fun z => hout z z.2⟩
theorem cntA_eq {N : ℕ} (al : Fin N → Bool) (g : Fin N → ℤ) (z : Fin N) :
    cntA al g z = denseRank (eF al g) z := by
  classical
  rw [denseRank_fo]
  unfold cntA
  congr 2
theorem dense_main {N : ℕ} (lim : Limits) (P : Program) (d : ℕ) (J : Instance ℤ N)
    (al : Fin N → Bool) (cap : Fin N → WithTop ℤ) (mem : ℕ → ℤ) (o : OkL lim N d 1)
    (hI : InpIs mem N J) (hS : SArr mem (TAL N) (TCF N) (TCV N) al cap) :
    Ends lim P d bodyDense ⟨frame [(N : ℤ)], mem⟩ (TDEN N) fun σ =>
      (∃ D, DenseArr σ.mem N D ∧ DenseWF N D ∧ SameComparisons (Emb J al cap) D) ∧
      Frame mem σ.mem [RD N] := by
  classical
  have E := env_of o
  have h0 : (⟨frame [(N : ℤ)], mem⟩ : State).loc 0 = N := by simp
  have hal : ∀ z : Fin N, mem (9 * N + 8 + z) = if al z then 1 else 0 := fun z => by
    have := (hS z).1; simp only [TAL, BASE] at this; rw [← this]; congr 1; omega
  have hga : ∀ z : Fin N, mem (N + 1 + z) = J.a z := fun z => by
    rw [← (hI.2 z).2.1]; congr 1; omega
  have hgb : ∀ z : Fin N, mem (2 * N + 1 + z) = J.b z := fun z => by
    rw [← (hI.2 z).2.2]; congr 1; omega
  unfold bodyDense
  refine Ends.seqB (T₁ := 300 * (N + 1) ^ 2) (by unfold TDEN; have := Nat.pow_le_pow_right (show 0 < N + 1 by omega) (show 2 ≤ 3 by omega); omega)
    (Ends.mono (phase1_spec (P := P) (d := d) E al J.a J.b _ h0 hal hga hgb) le_rfl ?_)
  rintro σ1 ⟨h01, hm1, hfo1⟩
  have hM : MF J al cap σ1.mem := by
    constructor
    · intro z; rw [hm1 _ (Or.inl (by omega))]; exact (hI.2 z).1
    · intro z; rw [hm1 _ (Or.inl (by omega))]; exact hga z
    · intro z; rw [hm1 _ (Or.inl (by omega))]; exact hgb z
    · intro z; rw [hm1 _ (Or.inl (by omega))]; exact hal z
    · intro z; rw [hm1 _ (Or.inl (by omega))]
      have := (hS z).2.1; simp only [TCF, BASE] at this
      rwa [show 5 * N + 8 + 5 * N + z = 10 * N + 8 + z by omega] at this
    · intro z; rw [hm1 _ (Or.inl (by omega)), hm1 _ (Or.inl (by omega))]
      have := (hS z).2.2; simp only [TCF, TCV, BASE] at this
      rwa [show 5 * N + 8 + 5 * N + z = 10 * N + 8 + z by omega,
        show 5 * N + 8 + 6 * N + z = 11 * N + 8 + z by omega] at this
    · intro z; exact (hfo1 z).1
    · intro z; exact (hfo1 z).2
  refine Ends.mono (phase2_spec E J al cap σ1 hM h01) (by unfold TDEN; have := Nat.pow_le_pow_right (show 0 < N + 1 by omega) (show 2 ≤ 3 by omega); omega) ?_
  rintro σ2 ⟨hm2, hout⟩
  have hwf := dense_wf J al cap
  refine ⟨⟨(Emb J al cap).compress, fun z => ?_, hwf.1, hwf.2⟩, ?_⟩
  · obtain ⟨o1, o2, o3, o4⟩ := hout z
    simp only [DIS, DA, DB, DK, BASE]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show 5 * N + 8 + 7 * N + z = 12 * N + 8 + z by omega, o1]; rfl
    · rw [show 5 * N + 8 + 8 * N + z = 13 * N + 8 + z by omega, o2, comp_a, cntA_eq]
    · rw [show 5 * N + 8 + 9 * N + z = 14 * N + 8 + z by omega, o3, comp_b, cntA_eq]
    · rw [show 5 * N + 8 + 10 * N + z = 15 * N + 8 + z by omega, o4]
  · intro a ha
    have ha' := ha (RD N) (by simp)
    simp only [RD, DIS, BASE] at ha'
    rw [hm2 a (by omega), hm1 a (by omega)]
end
end WSR.DE
namespace WSR
open Light TwoMasterRoommates.Capped
theorem specDense_ok (P : Program) (hb : ∀ p ∈ progDense, P[p.1]? = some p.2) : SpecDense P :=
  ⟨DE.bodyDense, hb (2, DE.bodyDense) (by simp [progDense]), fun lim d N J al cap mem o hI hS =>
    DE.dense_main lim P d J al cap mem o hI hS⟩
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.DE
open Light TwoMasterRoommates.Capped
def bodyDecide : Stmt :=
  .call 2 [v 0] 1 ;;
  .ite (v 0 =' k 0) (.set 0 (k 1))
    (.set 2 (k 0) ;; .set 3 (k 0) ;;
     .while (v 2 <' v 0) (.set 3 (k 1 -' v 3) ;; .set 2 (v 2 +' k 1)) ;;
     .ite (v 3 =' k 1) (.set 0 (k 0)) (.call 3 [v 0] 0))
end WSR.DE
namespace WSR
def progDecide : List (ℕ × Light.Stmt) := [(1, DE.bodyDecide)]
end WSR
namespace WSR.DE
open Light TwoMasterRoommates.Capped
theorem frame_trans {m1 m2 m3 : ℕ → ℤ} {W1 W2 W : List (ℕ × ℕ)} (h1 : Frame m1 m2 W1)
    (h2 : Frame m2 m3 W2) (hW1 : ∀ w ∈ W1, w ∈ W) (hW2 : ∀ w ∈ W2, w ∈ W) : Frame m1 m3 W := by
  intro a ha
  rw [h2 a (fun w hw => ha w (hW2 w hw)), h1 a (fun w hw => ha w (hW1 w hw))]
theorem decide_main {N : ℕ} (lim : Limits) (P : Program) (d : ℕ) (J : Instance ℤ N)
    (al : Fin N → Bool) (cap : Fin N → WithTop ℤ) (mem : ℕ → ℤ) (o : OkL lim N d 6)
    (hI : InpIs mem N J) (hS : SArr mem (TAL N) (TCF N) (TCV N) al cap)
    (hD : SpecDense P) (hG : SpecGlob P) :
    Ends lim P d bodyDecide ⟨frame [(N : ℤ)], mem⟩ (TDEC N) fun σ =>
      (σ.loc 0 = 0 ∨ σ.loc 0 = 1) ∧ (σ.loc 0 = 1 ↔ ∃ M, IsSolution (Emb J al cap) M) ∧
      Frame mem σ.mem [RD N, RG N, RC N, RKA N] := by
  classical
  have E := env_of o
  have hw := E.w
  obtain ⟨bD, hpD, sD⟩ := hD
  obtain ⟨bG, hpG, sG⟩ := hG
  have hdep := o.depth
  have oD : OkL lim N (d + 1) 1 := ⟨o.word, o.space, by omega⟩
  have oG : OkL lim N (d + 1) 5 := ⟨o.word, o.space, by omega⟩
  have hTD : TDEN N ≤ 2 ^ 30 * (N + 1) ^ 28 := by
    unfold TDEN; have := Nat.pow_le_pow_right (show 0 < N + 1 by omega) (show 3 ≤ 28 by omega)
    omega
  have hbig : TDEN N + TGLOB N + 100 * N + 100 ≤ TDEC N := by
    unfold TGLOB TDEC
    have := Nat.pow_le_pow_right (show 0 < N + 1 by omega) (show 1 ≤ 28 by omega)
    simp only [pow_one] at this
    omega
  unfold bodyDecide
  refine Ends.callB (T₁ := TDEN N) (by simp <;> omega) hpD (by omega) (by simp <;> omega) ?_
  refine Ends.mono (sD lim (d + 1) N J al cap mem oD hI hS) le_rfl ?_
  rintro σ1 ⟨⟨D, hDA, hDW, hSC⟩, hF1⟩
  set τ : State := ⟨Function.update (frame [(N : ℤ)]) 1 (σ1.loc 0), σ1.mem⟩ with hτ
  have t0 : τ.loc 0 = N := by simp [τ]
  have hsol : (∃ M, IsSolution (Emb J al cap) M) ↔ ∃ M, IsSolution D M :=
    ⟨fun ⟨M, hM⟩ => ⟨M, (same_cmp_sol _ D hSC M).mp hM⟩,
     fun ⟨M, hM⟩ => ⟨M, (same_cmp_sol _ D hSC M).mpr hM⟩⟩
  have hF1' : Frame mem σ1.mem [RD N, RG N, RC N, RKA N] :=
    frame_trans (m2 := mem) (W1 := []) (fun _ _ => rfl) hF1 (by simp <;> omega) (by simp <;> omega)
  refine Ends.iteL (by simp <;> omega) (by simp <;> omega) ?_ ?_
  · intro hc
    simp [t0] at hc
    subst hc
    refine Ends.setL (by simp <;> omega) (by simp <;> omega) ?_
    refine ⟨by simp, ⟨fun _ => zero_sol _, fun _ => by simp⟩, hF1'⟩
  · intro hc
    simp [t0] at hc
    have hN : 0 < N := Nat.pos_of_ne_zero hc
    refine Ends.setB (by simp <;> omega) (by simp <;> omega) ?_
    refine Ends.setB (by simp <;> omega) (by simp <;> omega) ?_
    let I : ℕ → State → Prop := fun i ρ => ρ.loc 2 = i ∧ ρ.loc 3 = (if Even i then 0 else 1) ∧
      ρ.loc 0 = N ∧ ρ.mem = σ1.mem
    refine Ends.whileB I N 12 ?_ ?_ ?_ ?_
    · exact ⟨by simp, by simp, by simp [t0], by simp [τ]⟩
    · simp; omega
    · rintro i ρ hi ⟨h2, h3, h0, hm⟩
      refine ⟨by simp, by simp [h2, h0]; omega, ?_⟩
      refine Ends.setB (by simp [h3, abs_le]; split_ifs <;> omega) (by simp <;> omega) ?_
      refine Ends.setL (by simp [h2, abs_le]; omega) (by simp <;> omega) ?_
      refine ⟨by simp [h2], ?_, by simp [h0], by simp [hm]⟩
      simp only [State.setv_loc, Function.update_of_ne (show (3:ℕ) ≠ 2 by omega),
        Function.update_self, Expr.val, Op.eval, h3]
      by_cases he : Even i
      · have : ¬ Even (i + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
        simp [he, this]
      · have : Even (i + 1) := by rw [Nat.even_add_one]; exact he
        simp [he, this]
    · rintro ρ ⟨h2, h3, h0, hm⟩
      refine ⟨by simp, by simp [h2, h0], ?_⟩
      refine Ends.iteL (by simp <;> omega) (by simp <;> omega) ?_ ?_
      · intro hc3
        have hv : ρ.loc 3 = 1 := by simpa using hc3
        have hodd : ¬ Even N := by intro he; rw [h3, if_pos he] at hv; exact absurd hv (by norm_num)
        refine Ends.setL (by simp <;> omega) (by simp <;> omega) ?_
        refine ⟨by simp, ⟨fun h => absurd h (by simp), fun h => absurd h (odd_no_sol _ hodd)⟩, ?_⟩
        simpa [hm] using hF1'
      · intro hc3
        have hv : ¬ ρ.loc 3 = 1 := by simpa using hc3
        have hev : Even N := by by_contra he; rw [h3, if_neg he] at hv; exact hv rfl
        have hR := reachability hN hev D hDW.1
        have hargs : ([v 0].map (·.val ρ)) = [(N : ℤ)] := by simp [h0]
        refine Ends.mono (Ends.call' (T := TGLOB N) (by simp <;> omega) hpG (by omega) ?_) (by simp <;> omega)
          (fun _ h => h)
        rw [hargs]
        refine Ends.mono (sG lim (d + 1) N D ρ.mem oG (by rw [hm]; exact hDA) hDW hN) le_rfl ?_
        rintro σ2 ⟨h01, hiff, hF2⟩
        refine ⟨by simpa using h01, ?_, ?_⟩
        · simp only [Function.update_self]
          rw [hiff, hsol, hR]
        · rw [hm] at hF2
          exact frame_trans hF1' hF2 (fun w hw => hw) (by simp <;> omega)
end WSR.DE
namespace WSR
open Light TwoMasterRoommates.Capped
theorem specDecide_ok (P : Program) (hb : ∀ p ∈ progDecide, P[p.1]? = some p.2)
    (hD : SpecDense P) (hG : SpecGlob P) : SpecDecide P :=
  ⟨DE.bodyDecide, hb (1, DE.bodyDecide) (by simp [progDecide]),
    fun lim d N J al cap mem o hI hS => DE.decide_main lim P d J al cap mem o hI hS hD hG⟩
end WSR


