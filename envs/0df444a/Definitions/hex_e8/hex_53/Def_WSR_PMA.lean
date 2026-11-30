-- Prove2me | Definitions.hex_e8.hex_53.Def_WSR_PMA
-- name    : WSR_PMA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:02:43.476127+00:00
-- url     : https://prove2.me/theorems/e8539ee6-55f3-5440-ab60-052aa1f90740
-- title:
--   Two-master roommates program verification unit WSR_PMA
-- statement:
--   Verification unit of the formalized decision-and-construction program for Theorem 1.1 (weakly stable roommates with two master lists and personal caps).
--
--   The unit contains `Light`-language procedure bodies together with their Hoare-style correctness and step-budget proofs against the frozen specifications of the library unit `WSR_Base`: the kernel decision procedures (Appendix A), the explicit batch test and successor enumeration (Appendix B), the layered reachability sweep of the batch graph, the dense compression of an embedded residual instance, and the self-reduction loop that constructs a solution.
--
--   This unit is a support library for the main theorem; it states no new open problem.
-- source:
--   STOC 2027 #225 (Weakly stable roommates with two master lists), Theorem 1.1 / B.1, Appendices A-B

import Definitions.hex_bb.hex_cc.Def_WSR_Base
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.MA
open Light TwoMasterRoommates.Capped WSR
theorem getD_flatMap_two {α β : Type} (g : α → List β) (hg : ∀ a, (g a).length = 2) (d : β) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length),
      (l.flatMap g).getD (2 * i) d = (g l[i]).getD 0 d ∧
      (l.flatMap g).getD (2 * i + 1) d = (g l[i]).getD 1 d := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi
    rcases i with _ | i
    · simp only [List.flatMap_cons, List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add]
      refine ⟨?_, ?_⟩
      · rw [List.getD_append _ _ _ _ (by rw [hg]; omega)]
      · rw [List.getD_append _ _ _ _ (by rw [hg]; omega)]
    · simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hi' : i < l.length := by simp at hi; omega
      obtain ⟨h1, h2⟩ := ih i hi'
      refine ⟨?_, ?_⟩
      · rw [List.getD_append_right _ _ _ _ (by rw [hg]; omega)]
        rw [hg]; convert h1 using 2; omega
      · rw [List.getD_append_right _ _ _ _ (by rw [hg]; omega)]
        rw [hg]; convert h2 using 2; omega
theorem encodeCap_length (k : WithTop ℤ) : (encodeCap k).length = 2 := by
  unfold encodeCap; split <;> rfl
theorem enc_get {N : ℕ} (J : Instance ℤ N) :
    memOf (encode J) 0 = N ∧ ∀ v : Fin N,
      memOf (encode J) (1 + v) = (if J.isA v then 1 else 0) ∧
      memOf (encode J) (1 + N + v) = J.a v ∧
      memOf (encode J) (1 + 2 * N + v) = J.b v ∧
      memOf (encode J) (3 * N + 1 + 2 * v) = (encodeCap (J.κ v)).getD 0 0 ∧
      memOf (encode J) (3 * N + 2 + 2 * v) = (encodeCap (J.κ v)).getD 1 0 := by
  have hL : ∀ (f : Fin N → ℤ), (List.ofFn f).length = N := fun f => by simp
  refine ⟨by simp [memOf, encode], fun v => ?_⟩
  have hv := v.isLt
  unfold memOf encode
  simp only [List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.getD_append_right _ _ _ _ (by simp <;> omega)]
    rw [List.getD_append _ _ _ _ (by simp <;> omega)]
    simp [show 1 + (v : ℕ) - 1 = v by omega]
  · rw [List.getD_append_right _ _ _ _ (by simp <;> omega)]
    rw [List.getD_append_right _ _ _ _ (by simp <;> omega)]
    rw [List.getD_append _ _ _ _ (by simp <;> omega)]
    simp [show 1 + N + (v : ℕ) - 1 - N = v by omega]
  · rw [List.getD_append_right _ _ _ _ (by simp <;> omega)]
    rw [List.getD_append_right _ _ _ _ (by simp <;> omega)]
    rw [List.getD_append_right _ _ _ _ (by simp <;> omega)]
    rw [List.getD_append _ _ _ _ (by simp <;> omega)]
    simp [show 1 + 2 * N + (v : ℕ) - 1 - N - N = v by omega]
  · rw [List.getD_append_right _ _ _ _ (by simp <;> omega)]
    rw [List.getD_append_right _ _ _ _ (by simp <;> omega)]
    rw [List.getD_append_right _ _ _ _ (by simp <;> omega)]
    rw [List.getD_append_right _ _ _ _ (by simp <;> omega)]
    have := (getD_flatMap_two encodeCap encodeCap_length 0 (List.ofFn J.κ) v (by simp)).1
    simp only [List.length_singleton, List.length_ofFn] at this ⊢
    convert this using 2
    · omega
    · simp
  · rw [List.getD_append_right _ _ _ _ (by simp <;> omega)]
    rw [List.getD_append_right _ _ _ _ (by simp <;> omega)]
    rw [List.getD_append_right _ _ _ _ (by simp <;> omega)]
    rw [List.getD_append_right _ _ _ _ (by simp <;> omega)]
    have := (getD_flatMap_two encodeCap encodeCap_length 0 (List.ofFn J.κ) v (by simp)).2
    simp only [List.length_singleton, List.length_ofFn] at this ⊢
    convert this using 2
    · omega
    · simp
theorem encodeCap_cap (k : WithTop ℤ) :
    ((encodeCap k).getD 0 0 = 0 ∨ (encodeCap k).getD 0 0 = 1) ∧
    k = capOfFV ((encodeCap k).getD 0 0) ((encodeCap k).getD 1 0) := by
  unfold encodeCap capOfFV
  by_cases h : k = ⊤
  · simp [h]
  · obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.mp h
    simp
theorem space_ge (N : ℕ) : 12 * N + 20 ≤ SPACE N := by
  unfold SPACE GT KMS KB BASE
  have := Nat.zero_le (KMSZ N); have := Nat.zero_le (GSZ N); have := Nat.zero_le (KM N)
  omega
theorem OkL.sp {lim : Limits} {N d h : ℕ} (o : OkL lim N d h) : 12 * N + 20 ≤ lim.space :=
  le_trans (space_ge N) o.space
theorem OkL.wd {lim : Limits} {N d h : ℕ} (o : OkL lim N d h) : (16 * N + 100 : ℤ) ≤ lim.word := by
  have h1 := o.word
  have h2 : ((12 * N + 20 : ℕ) : ℤ) ≤ SPACE N := by exact_mod_cast space_ge N
  push_cast at h2
  nlinarith
theorem frame_lo {m m' : ℕ → ℤ} {W : List (ℕ × ℕ)} (h : Frame m m' W) (c : ℕ)
    (hW : ∀ w ∈ W, c ≤ w.1) : ∀ a, a < c → m' a = m a :=
  fun a ha => h a (fun w hw => Or.inl (lt_of_lt_of_le ha (hW w hw)))
theorem frame_nil {m : ℕ → ℤ} (W : List (ℕ × ℕ)) : Frame m m W := fun _ _ => rfl
theorem frame_trans {m m' m'' : ℕ → ℤ} {W W' : List (ℕ × ℕ)} (h : Frame m m' W)
    (h' : Frame m' m'' W') : Frame m m'' (W ++ W') := by
  intro a ha
  rw [h' a (fun w hw => ha w (List.mem_append_right _ hw)),
    h a (fun w hw => ha w (List.mem_append_left _ hw))]
theorem frame_mono {m m' : ℕ → ℤ} {W W' : List (ℕ × ℕ)} (h : Frame m m' W)
    (hs : ∀ a, (∀ w ∈ W', a < w.1 ∨ w.1 + w.2 ≤ a) → ∀ w ∈ W, a < w.1 ∨ w.1 + w.2 ≤ a) :
    Frame m m' W' := fun a ha => h a (hs a ha)
theorem dec_frame_lo (N : ℕ) : ∀ w ∈ [RD N, RG N, RC N, RKA N], 12 * N + 8 ≤ w.1 := by
  intro w hw
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
  unfold RD RG RC RKA DIS GT KMS CSCR KB BASE at *
  rcases hw with rfl | rfl | rfl | rfl <;> simp <;> omega
theorem inp_frame {m m' : ℕ → ℤ} {N : ℕ} {J : Instance ℤ N} (h : InpIs m N J)
    (hf : ∀ a, a < 5 * N + 8 → m' a = m a) : InpIs m' N J := by
  obtain ⟨h0, hv⟩ := h
  refine ⟨by rw [hf 0 (by omega)]; exact h0, fun v => ?_⟩
  have := v.isLt
  obtain ⟨a1, a2, a3⟩ := hv v
  refine ⟨?_, ?_, ?_⟩
  · rw [hf _ (by omega)]; exact a1
  · rw [hf _ (by omega)]; exact a2
  · rw [hf _ (by omega)]; exact a3
def Comm (mem : ℕ → ℤ) (N : ℕ) (al : Fin N → Bool) (mo : Fin N → Fin N)
    (cap : Fin N → WithTop ℤ) : Prop :=
  SArr mem (AL N) (CF N) (CV N) al cap ∧ ∀ v : Fin N, al v = false → mem (MO N + v) = ((mo v : ℕ) : ℤ)
theorem sarr_frame {m m' : ℕ → ℤ} {N ba bf bv : ℕ} {al : Fin N → Bool} {cap : Fin N → WithTop ℤ}
    (h : SArr m ba bf bv al cap) (hf : ∀ v : Fin N, m' (ba + v) = m (ba + v) ∧
      m' (bf + v) = m (bf + v) ∧ m' (bv + v) = m (bv + v)) : SArr m' ba bf bv al cap := by
  intro v
  obtain ⟨h1, h2, h3⟩ := hf v
  rw [h1, h2, h3]; exact h v
theorem comm_frame {m m' : ℕ → ℤ} {N : ℕ} {al : Fin N → Bool} {mo : Fin N → Fin N}
    {cap : Fin N → WithTop ℤ} (h : Comm m N al mo cap)
    (hf : ∀ a, a < 9 * N + 8 → m' a = m a) : Comm m' N al mo cap := by
  refine ⟨sarr_frame h.1 fun v => ?_, fun v hv => ?_⟩
  · have := v.isLt; unfold AL CF CV BASE
    exact ⟨hf _ (by omega), hf _ (by omega), hf _ (by omega)⟩
  · have := v.isLt; rw [hf _ (by unfold MO BASE; omega)]; exact h.2 v hv
theorem tarr_frame {m m' : ℕ → ℤ} {N : ℕ} {al : Fin N → Bool} {cap : Fin N → WithTop ℤ}
    (h : SArr m (TAL N) (TCF N) (TCV N) al cap)
    (hf : ∀ a, a < 12 * N + 8 → m' a = m a) : SArr m' (TAL N) (TCF N) (TCV N) al cap := by
  refine sarr_frame h fun v => ?_
  have := v.isLt; unfold TAL TCF TCV BASE
  exact ⟨hf _ (by omega), hf _ (by omega), hf _ (by omega)⟩
def adr (c e n w : ℕ) : Expr := k c *' v n +' k e +' v w
section blocks
variable {lim : Limits} {P : Program} {d : ℕ}
theorem adr_val (σ : State) (c e n w N j : ℕ) (hn : σ.loc n = N) (hw : σ.loc w = j) :
    (adr c e n w).val σ = ((c * N + e + j : ℕ) : ℤ) := by
  simp [adr, hn, hw]
theorem adr_toNat (σ : State) (c e n w N j : ℕ) (hn : σ.loc n = N) (hw : σ.loc w = j) :
    ((adr c e n w).val σ).toNat = c * N + e + j := by
  rw [adr_val σ c e n w N j hn hw]; exact Int.toNat_natCast _
theorem adr_cost (c e n w : ℕ) : (adr c e n w).cost = 7 := rfl
theorem adr_safe (σ : State) (c e n w N j : ℕ) (hn : σ.loc n = N) (hw : σ.loc w = j)
    (hW : (((c + 1) * (N + 1) + e + j : ℕ) : ℤ) ≤ lim.word) : (adr c e n w).Safe lim σ := by
  have h1 : c ≤ (c + 1) * (N + 1) := by nlinarith
  have h2 : c * N ≤ (c + 1) * (N + 1) := by nlinarith
  simp only [adr, Expr.Safe, Expr.val, Op.eval, hn, hw]
  push_cast at hW
  have h1' : (c : ℤ) ≤ (c + 1) * (N + 1) := by exact_mod_cast h1
  have h2' : (c : ℤ) * N ≤ (c + 1) * (N + 1) := by exact_mod_cast h2
  have h3 : (0 : ℤ) ≤ c * N := by positivity
  have h4 : (0 : ℤ) ≤ e := by positivity
  have h5 : (0 : ℤ) ≤ j := by positivity
  refine ⟨⟨⟨by linarith, trivial, ?_⟩, by linarith, ?_⟩, trivial, ?_⟩ <;>
    rw [abs_le] <;> constructor <;> nlinarith
theorem ld_safe (σ : State) (c e n w N j : ℕ) (hn : σ.loc n = N) (hw : σ.loc w = j)
    (hW : (((c + 1) * (N + 1) + e + j : ℕ) : ℤ) ≤ lim.word) (hS : c * N + e + j < lim.space) :
    (M (adr c e n w)).Safe lim σ := by
  refine ⟨adr_safe σ c e n w N j hn hw hW, ?_⟩
  rw [adr_val σ c e n w N j hn hw]
  constructor
  · positivity
  · exact_mod_cast hS
theorem ld_val (σ : State) (c e n w N j : ℕ) (hn : σ.loc n = N) (hw : σ.loc w = j) :
    (M (adr c e n w)).val σ = σ.mem (c * N + e + j) := by
  show σ.mem _ = _
  rw [adr_toNat σ c e n w N j hn hw]
theorem Ends.seqE {σ τ : State} {T₁ T₂ : ℕ} {Q : State → Prop} {s₁ s₂ : Stmt}
    (h₁ : Ends lim P d s₁ σ T₁ (fun σ' => σ' = τ)) (h₂ : Ends lim P d s₂ τ T₂ Q) :
    Ends lim P d (.seq s₁ s₂) σ (T₁ + T₂) Q :=
  Ends.seq' (Ends.mono h₁ le_rfl (fun σ' h => h ▸ h₂))
end blocks
def ldr (n dst a b : ℕ) : Stmt :=
  .ite (M (adr 0 1 n a) =' k 1) (.set dst (M (adr 1 1 n b))) (.set dst (M (adr 2 1 n b)))
def capok (n dst x r : ℕ) : Stmt :=
  .ite (M (adr 7 8 n x) =' k 0) (.set dst (k 1))
    (.ite (M (adr 8 8 n x) <' v r) (.set dst (k 0)) (.set dst (k 1)))
def minw (f c r : ℕ) : Stmt :=
  .ite (v f =' k 0) (.set f (k 1) ;; .set c (v r))
    (.ite (v r <' v c) (.set c (v r)) .skip)
section blocks2
variable {lim : Limits} {P : Program} {d : ℕ}
theorem isA_mem {N : ℕ} {J : Instance ℤ N} {mem : ℕ → ℤ} (hI : InpIs mem N J) (x : Fin N) :
    (mem (0 * N + 1 + x) = 1 ↔ J.isA x = true) := by
  have := (hI.2 x).1
  rw [show 0 * N + 1 + (x : ℕ) = 1 + x by omega, this]
  cases J.isA x <;> simp
theorem ldr_spec {N : ℕ} {J : Instance ℤ N} (σ : State) (n dst a b : ℕ) (xa xb : Fin N)
    (hn : σ.loc n = N) (ha : σ.loc a = (xa : ℕ)) (hb : σ.loc b = (xb : ℕ))
    (hI : InpIs σ.mem N J) (hs : 12 * N + 20 ≤ lim.space) (hw : (16 * N + 100 : ℤ) ≤ lim.word) :
    Ends lim P d (ldr n dst a b) σ 20 (fun σ' => σ' = σ.setv dst (J.r xa xb)) := by
  have h1 := xa.isLt; have h2 := xb.isLt
  have hW : ∀ c e j : ℕ, c ≤ 2 → e ≤ 1 → j < N → (((c + 1) * (N + 1) + e + j : ℕ) : ℤ) ≤ lim.word := by
    intro c e j hc he hj
    have : (c + 1) * (N + 1) + e + j ≤ 16 * N + 100 := by nlinarith
    have : (((c + 1) * (N + 1) + e + j : ℕ) : ℤ) ≤ 16 * N + 100 := by exact_mod_cast this
    linarith
  have hS : ∀ c e j : ℕ, c ≤ 2 → e ≤ 1 → j < N → c * N + e + j < lim.space := by
    intro c e j hc he hj; nlinarith
  obtain ⟨_, b2, b3⟩ := hI.2 xb
  unfold ldr
  refine Ends.iteL ⟨ld_safe σ 0 1 n a N xa hn ha (hW 0 1 xa (by omega) le_rfl h1)
    (hS 0 1 xa (by omega) le_rfl h1), by simp; omega⟩ (by simp [adr_cost]) ?_ ?_
  · intro hc
    simp only [Cond.Holds, ld_val σ 0 1 n a N xa hn ha] at hc
    have hA : J.isA xa = true := (isA_mem hI xa).1 (by simpa using hc)
    refine Ends.setL (ld_safe σ 1 1 n b N xb hn hb (hW 1 1 xb (by omega) le_rfl h2)
      (hS 1 1 xb (by omega) le_rfl h2)) (by simp [adr_cost]) ?_
    rw [ld_val σ 1 1 n b N xb hn hb, show 1 * N + 1 + (xb : ℕ) = 1 + N + xb by omega, b2]
    simp [Instance.r, hA]
  · intro hc
    simp only [Cond.Holds, ld_val σ 0 1 n a N xa hn ha] at hc
    have hA : J.isA xa = false := by
      by_contra hh; exact hc (by have := (isA_mem hI xa).2 (by simpa using hh); simpa using this)
    refine Ends.setL (ld_safe σ 2 1 n b N xb hn hb (hW 2 1 xb le_rfl le_rfl h2)
      (hS 2 1 xb le_rfl le_rfl h2)) (by simp [adr_cost]) ?_
    rw [ld_val σ 2 1 n b N xb hn hb, show 2 * N + 1 + (xb : ℕ) = 1 + 2 * N + xb by omega, b3]
    simp [Instance.r, hA]
theorem capok_spec {N : ℕ} {al : Fin N → Bool} {cap : Fin N → WithTop ℤ} (σ : State)
    (n dst x r : ℕ) (xx : Fin N) (hn : σ.loc n = N) (hx : σ.loc x = (xx : ℕ))
    (hS : SArr σ.mem (AL N) (CF N) (CV N) al cap)
    (hs : 12 * N + 20 ≤ lim.space) (hw : (16 * N + 100 : ℤ) ≤ lim.word) :
    Ends lim P d (capok n dst x r) σ 30
      (fun σ' => σ' = σ.setv dst (if ((σ.loc r : ℤ) : WithTop ℤ) ≤ cap xx then 1 else 0)) := by
  have h1 := xx.isLt
  obtain ⟨_, hf, hc⟩ := hS xx
  have hW : ∀ c : ℕ, c ≤ 8 → (((c + 1) * (N + 1) + 8 + xx : ℕ) : ℤ) ≤ lim.word := by
    intro c hc
    have : (c + 1) * (N + 1) + 8 + xx ≤ 16 * N + 100 := by nlinarith
    have : (((c + 1) * (N + 1) + 8 + xx : ℕ) : ℤ) ≤ 16 * N + 100 := by exact_mod_cast this
    linarith
  have hS' : ∀ c : ℕ, c ≤ 8 → c * N + 8 + xx < lim.space := by intro c hc; nlinarith
  have eF : 7 * N + 8 + (xx : ℕ) = CF N + xx := by unfold CF BASE; omega
  have eV : 8 * N + 8 + (xx : ℕ) = CV N + xx := by unfold CV BASE; omega
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  unfold capok
  refine Ends.iteL ⟨ld_safe σ 7 8 n x N xx hn hx (hW 7 (by omega)) (hS' 7 (by omega)), by simp; omega⟩
    (by simp [adr_cost]) ?_ ?_
  · intro h0
    simp only [Cond.Holds, ld_val σ 7 8 n x N xx hn hx, eF] at h0
    refine Ends.setL (by simp; omega) (by simp [adr_cost]) ?_
    simp [hc, capOfFV, h0]
  · intro h0
    simp only [Cond.Holds, ld_val σ 7 8 n x N xx hn hx, eF] at h0
    have hf1 : σ.mem (CF N + xx) = 1 := by simp at h0; omega
    refine Ends.iteL ⟨ld_safe σ 8 8 n x N xx hn hx (hW 8 le_rfl) (hS' 8 le_rfl), trivial⟩
      (by simp [adr_cost]) ?_ ?_
    · intro hlt
      simp only [Cond.Holds, ld_val σ 8 8 n x N xx hn hx, eV] at hlt
      simp only [Expr.val] at hlt
      refine Ends.setL (by simp; omega) (by simp [adr_cost]) ?_
      have : ¬ ((σ.loc r : ℤ) : WithTop ℤ) ≤ ((σ.mem (CV N + xx) : ℤ) : WithTop ℤ) := by
        rw [WithTop.coe_le_coe]; omega
      simp [hc, capOfFV, hf1, this]
    · intro hlt
      simp only [Cond.Holds, ld_val σ 8 8 n x N xx hn hx, eV] at hlt
      simp only [Expr.val] at hlt
      refine Ends.setL (by simp; omega) (by simp [adr_cost]) ?_
      have : ((σ.loc r : ℤ) : WithTop ℤ) ≤ ((σ.mem (CV N + xx) : ℤ) : WithTop ℤ) := by
        rw [WithTop.coe_le_coe]; omega
      simp [hc, capOfFV, hf1, this]
theorem minw_spec (σ : State) (f c r : ℕ) (hfc : f ≠ c) (hrf : r ≠ f) (hrc : r ≠ c)
    (hf : σ.loc f = 0 ∨ σ.loc f = 1) (hw : (16 : ℤ) ≤ lim.word) :
    Ends lim P d (minw f c r) σ 20 (fun σ' => σ'.mem = σ.mem ∧
      (∀ i, i ≠ f → i ≠ c → σ'.loc i = σ.loc i) ∧ (σ'.loc f = 0 ∨ σ'.loc f = 1) ∧
      capOfFV (σ'.loc f) (σ'.loc c) = capOfFV (σ.loc f) (σ.loc c) ⊓ ((σ.loc r : ℤ) : WithTop ℤ)) := by
  unfold minw
  refine Ends.iteL (by simp; omega) (by simp) ?_ ?_
  · intro h0
    simp at h0
    refine Ends.seq' (T₁ := 2) (T₂ := 2) ?_ |>.mono (by simp) (fun _ h => h)
    refine Ends.setL (by simp; omega) (by simp) ?_
    refine Ends.setL (by simp) (by simp) ?_
    refine ⟨rfl, fun i hi1 hi2 => ?_, ?_, ?_⟩
    · simp [Function.update, hi1, hi2]
    · simp [Function.update, hfc]
    · simp [Function.update, hfc, capOfFV, h0, hrf, Ne.symm hfc]
  · intro h0
    simp at h0
    have h1 : σ.loc f = 1 := by omega
    refine Ends.iteL (by simp) (by simp) ?_ ?_
    · intro hlt
      simp at hlt
      refine Ends.setL (by simp) (by simp) ?_
      refine ⟨rfl, fun i hi1 hi2 => ?_, ?_, ?_⟩
      · simp [Function.update, hi2]
      · simp [Function.update, hfc, h1]
      · simp [Function.update, hfc, capOfFV, h1, Ne.symm hfc]
        exact_mod_cast hlt.le
    · intro hlt
      simp at hlt
      refine Ends.skip' ⟨rfl, fun i _ _ => rfl, Or.inr h1, ?_⟩
      simp [capOfFV, h1]
      exact_mod_cast hlt
end blocks2
end WSR.MA
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.MA
open Light TwoMasterRoommates.Capped WSR
def TH (N : ℕ) : ℕ := 2 ^ 12 * (N + 1)
def bodyPairok : Stmt :=
  .set 3 (k 0) ;;
  .ite (v 2 =' v 1) .skip
    (.ite (M (adr 5 8 0 2) =' k 1)
      (ldr 0 4 1 2 ;; ldr 0 5 2 1 ;; capok 0 6 1 4 ;; capok 0 7 2 5 ;;
        .ite (v 6 =' k 1) (.ite (v 7 =' k 1) (.set 3 (k 1)) .skip) .skip)
      .skip) ;;
  .set 0 (v 3)
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem pairok_spec {N : ℕ} (J : Instance ℤ N) (al : Fin N → Bool) (cap : Fin N → WithTop ℤ)
    (mem : ℕ → ℤ) (x y : Fin N) (hI : InpIs mem N J) (hS : SArr mem (AL N) (CF N) (CV N) al cap)
    (hs : 12 * N + 20 ≤ lim.space) (hw : (16 * N + 100 : ℤ) ≤ lim.word) :
    Ends lim P d bodyPairok ⟨frame [(N : ℤ), (x : ℕ), (y : ℕ)], mem⟩ 400 (fun σ => σ.mem = mem ∧
      (σ.loc 0 = 0 ∨ σ.loc 0 = 1) ∧
      (σ.loc 0 = 1 ↔ (y ≠ x ∧ al y = true ∧ PairOK J cap x y))) := by
  have hx := x.isLt; have hy := y.isLt
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  unfold bodyPairok
  refine Ends.setB (by simp; omega) (by simp) ?_
  refine Ends.iteB (by simp) (by simp) ?_ ?_
  · intro hc
    simp at hc
    have hxy : y = x := Fin.ext (by exact_mod_cast hc)
    refine Ends.skipB (Ends.setL (by simp <;> omega) (by simp [adr_cost]) ?_)
    simp [State.setv, hxy]
  · intro hc
    simp at hc
    have hxy : y ≠ x := fun h => hc (by rw [h])
    have eA : 5 * N + 8 + (y : ℕ) = AL N + y := by unfold AL BASE; omega
    have hW5 : (((5 + 1) * (N + 1) + 8 + (y : ℕ) : ℕ) : ℤ) ≤ lim.word := by
      have : (5 + 1) * (N + 1) + 8 + (y : ℕ) ≤ 16 * N + 100 := by nlinarith
      have : (((5 + 1) * (N + 1) + 8 + (y : ℕ) : ℕ) : ℤ) ≤ 16 * N + 100 := by exact_mod_cast this
      linarith
    refine Ends.iteB ⟨ld_safe _ 5 8 0 2 N y (by simp [State.setv]) (by simp [State.setv]) hW5 (by nlinarith), by simp; omega⟩ (by simp [adr_cost]) ?_ ?_
    · intro hc2
      rw [Cond.Holds, ld_val _ 5 8 0 2 N y (by simp [State.setv]) (by simp [State.setv]), eA] at hc2
      have hc2' : mem (AL N + y) = 1 := by simpa [State.setv] using hc2
      have hal : al y = true := by
        have := (hS y).1; rw [hc2'] at this
        cases h : al y <;> simp [h] at this ⊢
      refine Ends.seqB (T₁ := 120) (by simp [adr_cost]) ?_
      refine Ends.mono (T := 20 + (20 + (30 + (30 + 20)))) ?_ (by norm_num) (fun _ h => h)
      refine Ends.seqE (ldr_spec (J := J) _ 0 4 1 2 x y (by simp [State.setv])
        (by simp [State.setv]) (by simp [State.setv]) (by simpa [State.setv] using hI) hs hw) ?_
      refine Ends.seqE (ldr_spec (J := J) _ 0 5 2 1 y x (by simp [State.setv])
        (by simp [State.setv]) (by simp [State.setv]) (by simpa [State.setv] using hI) hs hw) ?_
      refine Ends.seqE (capok_spec (al := al) (cap := cap) _ 0 6 1 4 x (by simp [State.setv])
        (by simp [State.setv]) (by simpa [State.setv] using hS) hs hw) ?_
      refine Ends.seqE (capok_spec (al := al) (cap := cap) _ 0 7 2 5 y (by simp [State.setv])
        (by simp [State.setv]) (by simpa [State.setv] using hS) hs hw) ?_
      by_cases h1 : ((J.r x y : ℤ) : WithTop ℤ) ≤ cap x
      · by_cases h2 : ((J.r y x : ℤ) : WithTop ℤ) ≤ cap y
        · refine Ends.iteL (by simp <;> omega) (by simp) (fun _ => ?_) (fun hh => absurd ?_ hh)
          · refine Ends.iteL (by simp <;> omega) (by simp) (fun _ => ?_) (fun hh => absurd ?_ hh)
            · refine Ends.setL (by simp; omega) (by simp) ?_
              refine Ends.setL (by simp <;> omega) (by simp [adr_cost]) ?_
              simp [State.setv, hxy, hal, PairOK, h1, h2]
            · simp [State.setv, h2]
          · simp [State.setv, h1]
        · refine Ends.iteL (by simp <;> omega) (by simp) (fun _ => ?_) (fun hh => absurd ?_ hh)
          · refine Ends.iteL (by simp <;> omega) (by simp) (fun hh => absurd hh ?_) (fun _ => ?_)
            · simp [State.setv, h2]
            · refine Ends.skip' (Ends.setL (by simp <;> omega) (by simp [adr_cost]) ?_)
              simp [State.setv, PairOK, h2]
          · simp [State.setv, h1]
      · refine Ends.iteL (by simp <;> omega) (by simp) (fun hh => absurd hh ?_) (fun _ => ?_)
        · simp [State.setv, h1]
        · refine Ends.skip' (Ends.setL (by simp <;> omega) (by simp [adr_cost]) ?_)
          simp [State.setv, PairOK, h1]
    · intro hc2
      rw [Cond.Holds, ld_val _ 5 8 0 2 N y (by simp [State.setv]) (by simp [State.setv]), eA] at hc2
      have hc2' : ¬ mem (AL N + y) = 1 := by simpa [State.setv] using hc2
      have hal : al y = false := by
        have := (hS y).1
        cases h : al y <;> simp [h] at this ⊢; exact hc2' this
      refine Ends.skipB (Ends.setL (by simp <;> omega) (by simp [adr_cost]) ?_)
      simp [State.setv, hal]
end
end WSR.MA
namespace WSR.MA
open Light TwoMasterRoommates.Capped WSR
theorem frame_upd3 {m m' m'' : ℕ → ℤ} {b len p1 p2 p3 : ℕ} (h : Frame m m' [(b, len)])
    (h' : ∀ a, a ≠ p1 → a ≠ p2 → a ≠ p3 → m'' a = m' a)
    (h1 : b ≤ p1 ∧ p1 < b + len) (h2 : b ≤ p2 ∧ p2 < b + len) (h3 : b ≤ p3 ∧ p3 < b + len) :
    Frame m m'' [(b, len)] := by
  intro a ha
  have ha' := ha (b, len) (by simp)
  simp only at ha'
  rw [h' a (by omega) (by omega) (by omega)]
  exact h a ha
def tA : Stmt :=
  .ite (v 5 =' v 1) (.store (adr 9 8 0 5) (k 0))
    (.ite (v 5 =' v 2) (.store (adr 9 8 0 5) (k 0)) (.store (adr 9 8 0 5) (M (adr 5 8 0 5))))
def tB (a ra : ℕ) : Stmt := ldr 0 8 a 5 ;; ldr 0 9 5 a ;; .ite (v 8 <' v ra) (minw 6 7 9) .skip
def tentBody : Stmt :=
  tA ;; .set 6 (M (adr 7 8 0 5)) ;; .set 7 (M (adr 8 8 0 5)) ;; tB 1 3 ;; tB 2 4 ;;
    .store (adr 10 8 0 5) (v 6) ;; .store (adr 11 8 0 5) (v 7)
def bodyTent : Stmt := ldr 0 3 1 2 ;; ldr 0 4 2 1 ;; forL 5 (k 0) (v 0) tentBody
def TGood {N : ℕ} (J : Instance ℤ N) (al : Fin N → Bool) (cap : Fin N → WithTop ℤ) (x y : Fin N)
    (mem : ℕ → ℤ) (w : Fin N) : Prop :=
  mem (TAL N + w) = (if alStep al x y w then 1 else 0) ∧ (mem (TCF N + w) = 0 ∨ mem (TCF N + w) = 1) ∧
    capStep J cap x y w = capOfFV (mem (TCF N + w)) (mem (TCV N + w))
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem wbound {N : ℕ} (hw : (16 * N + 100 : ℤ) ≤ lim.word) (c e j : ℕ) (hc : c ≤ 11) (he : e ≤ 8)
    (hj : j < N) : (((c + 1) * (N + 1) + e + j : ℕ) : ℤ) ≤ lim.word := by
  have : (c + 1) * (N + 1) + e + j ≤ 12 * (N + 1) + 8 + N := by nlinarith
  have : (((c + 1) * (N + 1) + e + j : ℕ) : ℤ) ≤ 13 * N + 20 := by
    have h' : (c + 1) * (N + 1) + e + j ≤ 13 * N + 20 := by omega
    exact_mod_cast h'
  linarith
theorem sbound {N : ℕ} {lim : Limits} (hs : 12 * N + 20 ≤ lim.space) (c e j : ℕ) (hc : c ≤ 11)
    (he : e ≤ 8) (hj : j < N) : c * N + e + j < lim.space := by nlinarith
theorem tA_spec {N : ℕ} (al : Fin N → Bool) (cap : Fin N → WithTop ℤ) (σ : State) (x y w : Fin N)
    (h0 : σ.loc 0 = N) (h1 : σ.loc 1 = (x : ℕ)) (h2 : σ.loc 2 = (y : ℕ)) (h5 : σ.loc 5 = (w : ℕ))
    (hS : SArr σ.mem (AL N) (CF N) (CV N) al cap)
    (hs : 12 * N + 20 ≤ lim.space) (hw : (16 * N + 100 : ℤ) ≤ lim.word) :
    Ends lim P d tA σ 40 (fun σ' => σ' = σ.setm (TAL N + w) (if alStep al x y w then 1 else 0)) := by
  have hwl := w.isLt
  have eT : 9 * N + 8 + (w : ℕ) = TAL N + w := by unfold TAL BASE; omega
  have eA : 5 * N + 8 + (w : ℕ) = AL N + w := by unfold AL BASE; omega
  have hsa := adr_safe σ 9 8 0 5 N w h0 h5 (wbound hw 9 8 w (by omega) le_rfl hwl)
  have hA : lim.Addr ((adr 9 8 0 5).val σ) := by
    rw [adr_val σ 9 8 0 5 N w h0 h5]; exact ⟨by positivity, by exact_mod_cast sbound hs 9 8 w (by omega) le_rfl hwl⟩
  have hto := adr_toNat σ 9 8 0 5 N w h0 h5
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  unfold tA
  refine Ends.iteL (by simp) (by simp) ?_ ?_
  · intro hc
    simp [h5, h1] at hc
    have : w = x := Fin.ext (by exact_mod_cast hc)
    refine Ends.storeL hsa (by simp; omega) hA (by simp [adr_cost]) ?_
    show σ.setm _ _ = _
    rw [hto, eT]; simp [alStep, this]
  · intro hc
    simp [h5, h1] at hc
    have hwx : w ≠ x := fun h => hc (by rw [h])
    refine Ends.iteL (by simp) (by simp) ?_ ?_
    · intro hc2
      simp [h5, h2] at hc2
      have : w = y := Fin.ext (by exact_mod_cast hc2)
      refine Ends.storeL hsa (by simp; omega) hA (by simp [adr_cost]) ?_
      show σ.setm _ _ = _
      rw [hto, eT]; simp [alStep, this]
    · intro hc2
      simp [h5, h2] at hc2
      have hwy : w ≠ y := fun h => hc2 (by rw [h])
      refine Ends.storeL hsa (ld_safe σ 5 8 0 5 N w h0 h5 (wbound hw 5 8 w (by omega) le_rfl hwl)
        (sbound hs 5 8 w (by omega) le_rfl hwl)) hA (by simp [adr_cost]) ?_
      show σ.setm _ _ = _
      rw [ld_val σ 5 8 0 5 N w h0 h5, eA, (hS w).1, hto, eT]
      simp [alStep, hwx, hwy]
theorem tB_spec {N : ℕ} (J : Instance ℤ N) (σ : State) (a ra : ℕ) (ha : a < 5) (hra : ra < 5)
    (xa w : Fin N) (t : ℤ)
    (h0 : σ.loc 0 = N) (h1 : σ.loc a = (xa : ℕ)) (h5 : σ.loc 5 = (w : ℕ)) (hr : σ.loc ra = t)
    (h6 : σ.loc 6 = 0 ∨ σ.loc 6 = 1) (hI : InpIs σ.mem N J)
    (hs : 12 * N + 20 ≤ lim.space) (hw : (16 * N + 100 : ℤ) ≤ lim.word) :
    Ends lim P d (tB a ra) σ 70 (fun σ' => σ'.mem = σ.mem ∧
      (∀ i, i < 6 → σ'.loc i = σ.loc i) ∧ (σ'.loc 6 = 0 ∨ σ'.loc 6 = 1) ∧
      capOfFV (σ'.loc 6) (σ'.loc 7) = capOfFV (σ.loc 6) (σ.loc 7) ⊓
        (if J.r xa w < t then ((J.r w xa : ℤ) : WithTop ℤ) else ⊤)) := by
  have hw16 : (16 : ℤ) ≤ lim.word := by omega
  unfold tB
  refine Ends.mono (T := 20 + (20 + 30)) ?_ (by norm_num) (fun _ h => h)
  refine Ends.seqE (ldr_spec (J := J) σ 0 8 a 5 xa w h0 h1 h5 hI hs hw) ?_
  refine Ends.seqE (ldr_spec (J := J) _ 0 9 5 a w xa (by simp [State.setv, h0])
    (by simp [State.setv, h5]) (by simp [State.setv, Function.update_apply, show a ≠ 8 by omega, h1]) (by simpa [State.setv] using hI) hs hw) ?_
  by_cases hc : J.r xa w < t
  · refine Ends.iteL (by simp) (by simp) (fun _ => ?_) (fun hh => absurd ?_ hh)
    · refine Ends.mono (minw_spec _ 6 7 9 (by omega) (by omega) (by omega)
        (by simpa [State.setv] using h6) hw16) (by simp) ?_
      rintro σ' ⟨hm, hl, hf, hc'⟩
      refine ⟨by simp [hm, State.setv], fun i hi => ?_, hf, ?_⟩
      · rw [hl i (by omega) (by omega)]; simp [State.setv, Function.update]; omega
      · rw [hc']; simp [State.setv, hc]
    · simpa [State.setv, Function.update_apply, show ra ≠ 8 by omega, show ra ≠ 9 by omega, hr] using hc
  · refine Ends.iteL (by simp) (by simp) (fun hh => absurd hh ?_) (fun _ => ?_)
    · simpa [State.setv, Function.update_apply, show ra ≠ 8 by omega, show ra ≠ 9 by omega, hr] using hc
    · refine Ends.skip' ⟨by simp [State.setv], fun i hi => ?_, ?_, ?_⟩
      · simp [State.setv, Function.update]; omega
      · simpa [State.setv] using h6
      · simp [State.setv, hc]
theorem tentBody_spec {N : ℕ} (J : Instance ℤ N) (al : Fin N → Bool) (cap : Fin N → WithTop ℤ)
    (σ : State) (x y w : Fin N)
    (h0 : σ.loc 0 = N) (h1 : σ.loc 1 = (x : ℕ)) (h2 : σ.loc 2 = (y : ℕ)) (h3 : σ.loc 3 = J.r x y)
    (h4 : σ.loc 4 = J.r y x) (h5 : σ.loc 5 = (w : ℕ))
    (hI : InpIs σ.mem N J) (hS : SArr σ.mem (AL N) (CF N) (CV N) al cap)
    (hs : 12 * N + 20 ≤ lim.space) (hw : (16 * N + 100 : ℤ) ≤ lim.word) :
    Ends lim P d tentBody σ 300 (fun σ' => (∀ i, i < 6 → σ'.loc i = σ.loc i) ∧
      (∀ a, a ≠ TAL N + w → a ≠ TCF N + w → a ≠ TCV N + w → σ'.mem a = σ.mem a) ∧
      TGood J al cap x y σ'.mem w) := by
  have hwl := w.isLt
  have eF : 7 * N + 8 + (w : ℕ) = CF N + w := by unfold CF BASE; omega
  have eV : 8 * N + 8 + (w : ℕ) = CV N + w := by unfold CV BASE; omega
  have eTF : 10 * N + 8 + (w : ℕ) = TCF N + w := by unfold TCF BASE; omega
  have eTV : 11 * N + 8 + (w : ℕ) = TCV N + w := by unfold TCV BASE; omega
  have dTF : TAL N + (w : ℕ) ≠ CF N + w := by unfold TAL CF BASE; omega
  have dTV : TAL N + (w : ℕ) ≠ CV N + w := by unfold TAL CV BASE; omega
  obtain ⟨_, hfw, hcw⟩ := hS w
  unfold tentBody
  refine Ends.mono (T := 40 + 260) ?_ (by norm_num) (fun _ h => h)
  refine Ends.seqE (tA_spec al cap σ x y w h0 h1 h2 h5 hS hs hw) ?_
  set A : ℤ := if alStep al x y w then 1 else 0 with hA
  set σ1 := σ.setm (TAL N + w) A with hσ1
  have l1 : σ1.loc = σ.loc := rfl
  have m1 : σ1.mem (CF N + w) = σ.mem (CF N + w) := by
    simp only [σ1, State.setm_mem]; exact Function.update_of_ne (Ne.symm dTF) _ _
  have m1' : σ1.mem (CV N + w) = σ.mem (CV N + w) := by
    simp only [σ1, State.setm_mem]; exact Function.update_of_ne (Ne.symm dTV) _ _
  refine Ends.setB (ld_safe σ1 7 8 0 5 N w (by rw [l1]; exact h0) (by rw [l1]; exact h5)
    (wbound hw 7 8 w (by omega) le_rfl hwl) (sbound hs 7 8 w (by omega) le_rfl hwl)) (by simp [adr_cost]) ?_
  rw [ld_val σ1 7 8 0 5 N w (by rw [l1]; exact h0) (by rw [l1]; exact h5), eF, m1]
  set σ2 := σ1.setv 6 (σ.mem (CF N + w)) with hσ2
  refine Ends.setB (ld_safe σ2 8 8 0 5 N w (by simp [σ2, l1, h0]) (by simp [σ2, l1, h5])
    (wbound hw 8 8 w (by omega) le_rfl hwl) (sbound hs 8 8 w (by omega) le_rfl hwl)) (by simp [adr_cost]) ?_
  rw [ld_val σ2 8 8 0 5 N w (by simp [σ2, l1, h0]) (by simp [σ2, l1, h5]), eV]
  have m2 : σ2.mem (CV N + w) = σ.mem (CV N + w) := by simp [σ2, m1']
  rw [m2]
  set σ3 := σ2.setv 7 (σ.mem (CV N + w)) with hσ3
  have l3 : ∀ i, i < 6 → σ3.loc i = σ.loc i := by
    intro i hi; simp [σ3, σ2, l1, Function.update_apply]; omega
  have hI3 : InpIs σ3.mem N J := by
    refine inp_frame hI fun a ha => ?_
    simp [σ3, σ2, σ1, State.setm, Function.update_apply]; intro h; unfold TAL BASE at h; omega
  have c3 : capOfFV (σ3.loc 6) (σ3.loc 7) = cap w := by simp [σ3, σ2, hcw]
  refine Ends.seqB (T₁ := 70) (by simp [adr_cost]) ?_
  refine Ends.mono (tB_spec J σ3 1 3 (by omega) (by omega) x w (J.r x y) (by rw [l3 0 (by omega), h0])
    (by rw [l3 1 (by omega), h1]) (by rw [l3 5 (by omega), h5]) (by rw [l3 3 (by omega), h3])
    (by simp [σ3, σ2]; exact hfw) hI3 hs hw) le_rfl ?_
  rintro σ4 ⟨hm4, hl4, hf4, hc4⟩
  refine Ends.seqB (T₁ := 70) (by simp [adr_cost]) ?_
  refine Ends.mono (tB_spec J σ4 2 4 (by omega) (by omega) y w (J.r y x)
    (by rw [hl4 0 (by omega), l3 0 (by omega), h0]) (by rw [hl4 2 (by omega), l3 2 (by omega), h2])
    (by rw [hl4 5 (by omega), l3 5 (by omega), h5]) (by rw [hl4 4 (by omega), l3 4 (by omega), h4])
    hf4 (by rw [hm4]; exact hI3) hs hw) le_rfl ?_
  rintro σ5 ⟨hm5, hl5, hf5, hc5⟩
  have l5 : ∀ i, i < 6 → σ5.loc i = σ.loc i := fun i hi => by rw [hl5 i hi, hl4 i hi, l3 i hi]
  have hs0 : σ5.loc 0 = N := by rw [l5 0 (by omega), h0]
  have hs5 : σ5.loc 5 = (w : ℕ) := by rw [l5 5 (by omega), h5]
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  refine Ends.storeB (adr_safe σ5 10 8 0 5 N w hs0 hs5 (wbound hw 10 8 w (by omega) le_rfl hwl)) trivial
    (by rw [adr_val σ5 10 8 0 5 N w hs0 hs5]; exact ⟨by positivity,
      by exact_mod_cast sbound hs 10 8 w (by omega) le_rfl hwl⟩) (by simp [adr_cost]) ?_
  rw [adr_toNat σ5 10 8 0 5 N w hs0 hs5, eTF]
  refine Ends.storeL (adr_safe _ 11 8 0 5 N w (by simpa using hs0) (by simpa using hs5)
    (wbound hw 11 8 w (by omega) le_rfl hwl)) trivial
    (by rw [adr_val _ 11 8 0 5 N w (by simpa using hs0) (by simpa using hs5)]; exact ⟨by positivity,
      by exact_mod_cast sbound hs 11 8 w (by omega) le_rfl hwl⟩) (by simp [adr_cost]) ?_
  rw [adr_toNat _ 11 8 0 5 N w (by simpa using hs0) (by simpa using hs5), eTV]
  have dFV : TCF N + (w : ℕ) ≠ TCV N + w := by unfold TCF TCV BASE; omega
  have dTF' : TAL N + (w : ℕ) ≠ TCF N + w := by unfold TAL TCF BASE; omega
  have dTV' : TAL N + (w : ℕ) ≠ TCV N + w := by unfold TAL TCV BASE; omega
  have hm : σ5.mem = σ1.mem := by rw [hm5, hm4]; rfl
  have hFV : TCF N ≠ TCV N := by unfold TCF TCV; omega
  have hTF : TAL N ≠ TCF N := by unfold TAL TCF; omega
  have hTV : TAL N ≠ TCV N := by unfold TAL TCV; omega
  refine ⟨fun i hi => by simpa using l5 i hi, fun a h1' h2' h3' => ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply, h2', h3', hm, σ1, h1']
  · simp [Function.update_apply, dTF', dTV', hm, σ1, A, hTF, hTV]
  · simp [Function.update_apply, Ne.symm dFV, hFV]; exact hf5
  · simp [Function.update_apply, Ne.symm dFV, hFV]
    rw [hc5, hc4, c3]; simp [capStep, h3, h4]
theorem rt_lo {N : ℕ} {m m' : ℕ → ℤ} (h : Frame m m' [RT N]) : ∀ a, a < 9 * N + 8 → m' a = m a :=
  frame_lo h _ (by intro w hw; simp at hw; subst hw; simp [RT, TAL, BASE]; omega)
theorem tent_spec {N : ℕ} (J : Instance ℤ N) (al : Fin N → Bool) (cap : Fin N → WithTop ℤ)
    (mem : ℕ → ℤ) (x y : Fin N) (hI : InpIs mem N J) (hS : SArr mem (AL N) (CF N) (CV N) al cap)
    (hs : 12 * N + 20 ≤ lim.space) (hw : (16 * N + 100 : ℤ) ≤ lim.word) :
    Ends lim P d bodyTent ⟨frame [(N : ℤ), (x : ℕ), (y : ℕ)], mem⟩ (TH N) (fun σ =>
      SArr σ.mem (TAL N) (TCF N) (TCV N) (alStep al x y) (capStep J cap x y) ∧ Frame mem σ.mem [RT N]) := by
  unfold bodyTent
  refine Ends.mono (T := 20 + (20 + ((k 0).cost + 1 + ((N - 0) * (forOv (v 0) + 300) + ((v 0).cost + 3)))))
    ?_ (by simp [forOv, TH]; nlinarith) (fun _ h => h)
  refine Ends.seqE (ldr_spec (J := J) _ 0 3 1 2 x y (by simp) (by simp) (by simp) hI hs hw) ?_
  refine Ends.seqE (ldr_spec (J := J) _ 0 4 2 1 y x (by simp [State.setv]) (by simp [State.setv])
    (by simp [State.setv]) (by simpa [State.setv] using hI) hs hw) ?_
  have hNw : (N : ℤ) + 1 ≤ lim.word := by omega
  refine Ends.forL' 0 N 300 (fun j σ => σ.loc 0 = N ∧ σ.loc 1 = (x : ℕ) ∧ σ.loc 2 = (y : ℕ) ∧
      σ.loc 3 = J.r x y ∧ σ.loc 4 = J.r y x ∧ σ.loc 5 = j ∧ Frame mem σ.mem [RT N] ∧
      ∀ w : Fin N, (w : ℕ) < j → TGood J al cap x y σ.mem w)
    (by simp; omega) (by simp) (Nat.zero_le _) hNw ?_ ?_ ?_ le_rfl ?_
  · refine ⟨by simp [State.setv], by simp [State.setv], by simp [State.setv], by simp [State.setv],
      by simp [State.setv], by simp [State.setv], fun a _ => rfl, fun w hw => by omega⟩
  · rintro j σ - - ⟨h0, -, -, -, -, h5, -⟩
    exact ⟨h5, trivial, by simp [h0]⟩
  · rintro j σ - hj ⟨h0, h1, h2, h3, h4, h5, hF, hG⟩
    have hI' : InpIs σ.mem N J := inp_frame hI fun a ha => rt_lo hF a (by omega)
    have hS' : SArr σ.mem (AL N) (CF N) (CV N) al cap := sarr_frame hS fun v => by
      have := v.isLt; unfold AL CF CV BASE
      exact ⟨rt_lo hF _ (by omega), rt_lo hF _ (by omega), rt_lo hF _ (by omega)⟩
    refine Ends.mono (tentBody_spec J al cap σ x y ⟨j, hj⟩ h0 h1 h2 h3 h4 (by simpa using h5) hI' hS' hs hw)
      le_rfl ?_
    rintro σ' ⟨hl, hm, hg⟩
    refine ⟨by rw [hl 5 (by omega), h5], ?_⟩
    have dd : ∀ w : Fin N, (w : ℕ) < j → ∀ c : ℕ, c ≤ 2 →
        TAL N + c * N + w ≠ TAL N + j ∧ TAL N + c * N + w ≠ TCF N + j ∧ TAL N + c * N + w ≠ TCV N + j := by
      intro w hw c hc; unfold TCF TCV TAL BASE
      refine ⟨?_, ?_, ?_⟩ <;> interval_cases c <;> omega
    refine ⟨by simp [hl 0 (by omega), h0], by simp [hl 1 (by omega), h1], by simp [hl 2 (by omega), h2],
      by simp [hl 3 (by omega), h3], by simp [hl 4 (by omega), h4], by simp, ?_, fun w hw => ?_⟩
    · refine frame_upd3 hF (fun a h1 h2 h3 => hm a h1 h2 h3) ?_ ?_ ?_ <;>
        simp [RT, TCF, TCV, TAL, BASE] <;> omega
    · simp only [State.setv_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hw | hw
      · obtain ⟨g1, g2, g3⟩ := hG w hw
        obtain ⟨a0, b0, c0⟩ := dd w hw 0 (by omega)
        obtain ⟨a1, b1, c1⟩ := dd w hw 1 (by omega)
        obtain ⟨a2, b2, c2⟩ := dd w hw 2 (by omega)
        have e1 : TCF N + (w : ℕ) = TAL N + 1 * N + w := by unfold TCF TAL BASE; omega
        have e2 : TCV N + (w : ℕ) = TAL N + 2 * N + w := by unfold TCV TAL BASE; omega
        have e0 : TAL N + (w : ℕ) = TAL N + 0 * N + w := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [e0, hm _ a0 b0 c0, ← e0]; exact g1
        · rw [e1, hm _ a1 b1 c1, ← e1]; exact g2
        · rw [e1, e2, hm _ a1 b1 c1, hm _ a2 b2 c2, ← e1, ← e2]; exact g3
      · have : w = ⟨j, hj⟩ := Fin.ext hw
        subst this; exact hg
  · rintro σ ⟨-, -, -, -, -, -, hF, hG⟩
    exact ⟨fun w => hG w w.isLt, hF⟩
theorem upd_eq' {m : ℕ → ℤ} {a b : ℕ} {x : ℤ} (h : a = b) : Function.update m b x a = x := by
  subst h; simp
theorem upd_ne' {m : ℕ → ℤ} {a b : ℕ} {x : ℤ} (h : a ≠ b) : Function.update m b x a = m a :=
  Function.update_of_ne h _ _
theorem storeA {σ : State} {T : ℕ} {Q : State → Prop} {s : Stmt} {e : Expr} {N : ℕ} (c w j : ℕ)
    (hj : j < N) (hc : c ≤ 11) (h0 : σ.loc 0 = N) (hw' : σ.loc w = j)
    (hs : 12 * N + 20 ≤ lim.space) (hw : (16 * N + 100 : ℤ) ≤ lim.word)
    (he : e.Safe lim σ) (hT : 8 + e.cost ≤ T)
    (h : Ends lim P d s (σ.setm (c * N + 8 + j) (e.val σ)) (T - (8 + e.cost)) Q) :
    Ends lim P d (.seq (.store (adr c 8 0 w) e) s) σ T Q := by
  refine Ends.storeB (adr_safe σ c 8 0 w N j h0 hw' (wbound hw c 8 j hc le_rfl hj)) he
    (by rw [adr_val σ c 8 0 w N j h0 hw']; exact ⟨by positivity,
      by exact_mod_cast sbound hs c 8 j hc le_rfl hj⟩) (by simp [adr_cost]; omega) ?_
  rw [adr_toNat σ c 8 0 w N j h0 hw']
  have : (adr c 8 0 w).cost + e.cost + 1 = 8 + e.cost := by simp [adr_cost]; omega
  rw [this]; exact h
theorem storeAL {σ : State} {T : ℕ} {Q : State → Prop} {e : Expr} {N : ℕ} (c w j : ℕ)
    (hj : j < N) (hc : c ≤ 11) (h0 : σ.loc 0 = N) (hw' : σ.loc w = j)
    (hs : 12 * N + 20 ≤ lim.space) (hw : (16 * N + 100 : ℤ) ≤ lim.word)
    (he : e.Safe lim σ) (hT : 8 + e.cost ≤ T) (h : Q (σ.setm (c * N + 8 + j) (e.val σ))) :
    Ends lim P d (.store (adr c 8 0 w) e) σ T Q := by
  refine Ends.storeL (adr_safe σ c 8 0 w N j h0 hw' (wbound hw c 8 j hc le_rfl hj)) he
    (by rw [adr_val σ c 8 0 w N j h0 hw']; exact ⟨by positivity,
      by exact_mod_cast sbound hs c 8 j hc le_rfl hj⟩) (by simp [adr_cost]; omega) ?_
  rw [adr_toNat σ c 8 0 w N j h0 hw']; exact h
def commitBody : Stmt :=
  .store (adr 5 8 0 3) (M (adr 9 8 0 3)) ;;
  .store (adr 7 8 0 3) (M (adr 10 8 0 3)) ;;
  .store (adr 8 8 0 3) (M (adr 11 8 0 3))
def bodyCommit : Stmt :=
  forL 3 (k 0) (v 0) commitBody ;; .store (adr 6 8 0 1) (v 2) ;; .store (adr 6 8 0 2) (v 1)
theorem commitBody_spec {N : ℕ} (σ : State) (j : ℕ) (hj : j < N) (h0 : σ.loc 0 = N) (h3 : σ.loc 3 = j)
    (hs : 12 * N + 20 ≤ lim.space) (hw : (16 * N + 100 : ℤ) ≤ lim.word) :
    Ends lim P d commitBody σ 100 (fun σ' => σ'.loc = σ.loc ∧
      σ'.mem = Function.update (Function.update (Function.update σ.mem (5 * N + 8 + j)
        (σ.mem (9 * N + 8 + j))) (7 * N + 8 + j) (σ.mem (10 * N + 8 + j))) (8 * N + 8 + j)
        (σ.mem (11 * N + 8 + j))) := by
  unfold commitBody
  refine storeA 5 3 j hj (by omega) h0 h3 hs hw
    (ld_safe σ 9 8 0 3 N j h0 h3 (wbound hw 9 8 j (by omega) le_rfl hj) (sbound hs 9 8 j (by omega) le_rfl hj))
    (by simp [adr_cost]) ?_
  rw [ld_val σ 9 8 0 3 N j h0 h3]
  refine storeA 7 3 j hj (by omega) h0 h3 hs hw
    (ld_safe _ 10 8 0 3 N j h0 h3 (wbound hw 10 8 j (by omega) le_rfl hj) (sbound hs 10 8 j (by omega) le_rfl hj))
    (by simp [adr_cost]) ?_
  rw [ld_val _ 10 8 0 3 N j (by simpa using h0) (by simpa using h3)]
  refine storeAL 8 3 j hj (by omega) h0 h3 hs hw
    (ld_safe _ 11 8 0 3 N j h0 h3 (wbound hw 11 8 j (by omega) le_rfl hj) (sbound hs 11 8 j (by omega) le_rfl hj))
    (by simp [adr_cost]) ?_
  rw [ld_val _ 11 8 0 3 N j (by simpa using h0) (by simpa using h3)]
  refine ⟨rfl, ?_⟩
  simp only [State.setm_mem]
  rw [upd_ne' (by omega : 10 * N + 8 + j ≠ 5 * N + 8 + j), upd_ne' (by omega : 11 * N + 8 + j ≠ 7 * N + 8 + j),
    upd_ne' (by omega : 11 * N + 8 + j ≠ 5 * N + 8 + j)]
theorem commit_spec {N : ℕ} (al al' : Fin N → Bool) (mo : Fin N → Fin N) (cap cap' : Fin N → WithTop ℤ)
    (mem : ℕ → ℤ) (x y : Fin N) (hxy : x ≠ y) (hC : Comm mem N al mo cap)
    (hT : SArr mem (TAL N) (TCF N) (TCV N) al' cap')
    (hal : ∀ v, al' v = false → (v = x ∨ v = y ∨ al v = false))
    (hs : 12 * N + 20 ≤ lim.space) (hw : (16 * N + 100 : ℤ) ≤ lim.word) :
    Ends lim P d bodyCommit ⟨frame [(N : ℤ), (x : ℕ), (y : ℕ)], mem⟩ (TH N) (fun σ =>
      Comm σ.mem N al' (moStep mo x y) cap' ∧ Frame mem σ.mem [(AL N, 4 * N)]) := by
  have hx := x.isLt; have hy := y.isLt
  have hxy' : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
  unfold bodyCommit
  have hNw : (N : ℤ) + 1 ≤ lim.word := by omega
  have eAL : AL N = 5 * N + 8 := by unfold AL BASE; ring
  have eCF : CF N = 7 * N + 8 := by unfold CF BASE; ring
  have eCV : CV N = 8 * N + 8 := by unfold CV BASE; ring
  have eMO : MO N = 6 * N + 8 := by unfold MO BASE; ring
  have eTA : TAL N = 9 * N + 8 := by unfold TAL BASE; ring
  have eTF : TCF N = 10 * N + 8 := by unfold TCF BASE; ring
  have eTV : TCV N = 11 * N + 8 := by unfold TCV BASE; ring
  refine Ends.mono (T := ((k 0).cost + 1 + ((N - 0) * (forOv (v 0) + 100) + ((v 0).cost + 3))) + 18)
    ?_ (by simp [forOv, TH]; nlinarith) (fun _ h => h)
  refine Ends.seqB (T₁ := (k 0).cost + 1 + ((N - 0) * (forOv (v 0) + 100) + ((v 0).cost + 3)))
    (by omega) ?_
  refine Ends.forL' 0 N 100 (fun j σ => σ.loc 0 = N ∧ σ.loc 1 = (x : ℕ) ∧ σ.loc 2 = (y : ℕ) ∧
      σ.loc 3 = j ∧ (∀ a, (a < 5 * N + 8 ∨ (6 * N + 8 ≤ a ∧ a < 7 * N + 8) ∨ 9 * N + 8 ≤ a) → σ.mem a = mem a) ∧
      ∀ w : Fin N, (w : ℕ) < j → σ.mem (AL N + w) = mem (TAL N + w) ∧
        σ.mem (CF N + w) = mem (TCF N + w) ∧ σ.mem (CV N + w) = mem (TCV N + w))
    (by simp; omega) (by simp) (Nat.zero_le _) hNw ?_ ?_ ?_ le_rfl ?_
  · exact ⟨by simp [State.setv], by simp [State.setv], by simp [State.setv], by simp [State.setv],
      fun a _ => rfl, fun w hw => by omega⟩
  · rintro j σ - - ⟨h0, -, -, h3, -⟩
    exact ⟨h3, trivial, by simp [h0]⟩
  · rintro j σ - hj ⟨h0, h1, h2, h3, hF, hG⟩
    refine Ends.mono (commitBody_spec σ j hj h0 h3 hs hw) le_rfl ?_
    rintro σ' ⟨hl, hm⟩
    refine ⟨by rw [hl, h3], by simp [hl, h0], by simp [hl, h1], by simp [hl, h2], by simp, ?_, ?_⟩
    · intro a ha
      simp only [State.setv_mem, hm]
      rw [upd_ne' (by omega), upd_ne' (by omega), upd_ne' (by omega)]
      exact hF a ha
    · intro w hw
      simp only [State.setv_mem, hm]
      simp only [eAL, eCF, eCV, eTA, eTF, eTV]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hw | hw
      · obtain ⟨g1, g2, g3⟩ := hG w hw
        simp only [eAL, eCF, eCV, eTA, eTF, eTV] at g1 g2 g3
        refine ⟨?_, ?_, ?_⟩
        · rw [upd_ne' (by omega), upd_ne' (by omega), upd_ne' (by omega)]; exact g1
        · rw [upd_ne' (by omega), upd_ne' (by omega), upd_ne' (by omega)]; exact g2
        · rw [upd_ne' (by omega), upd_ne' (by omega), upd_ne' (by omega)]; exact g3
      · subst hw
        refine ⟨?_, ?_, ?_⟩
        · rw [upd_ne' (by omega), upd_ne' (by omega), upd_eq' (by omega), hF _ (by omega)]
        · rw [upd_ne' (by omega), upd_eq' (by omega), hF _ (by omega)]
        · rw [upd_eq' (by omega), hF _ (by omega)]
  · rintro σ ⟨h0, h1, h2, h3, hF, hG⟩
    have hw1 : (0 : ℤ) ≤ lim.word := by omega
    refine storeA 6 1 x hx (by omega) h0 h1 hs hw trivial (by simp) ?_
    refine storeAL 6 2 y hy (by omega) (by simpa using h0) (by simpa using h2) hs hw trivial (by simp) ?_
    simp only [State.setm_mem, Expr.val, State.setm_loc, h1, h2]
    refine ⟨⟨fun w => ?_, fun w hw => ?_⟩, ?_⟩
    · have hwl := w.isLt
      obtain ⟨g1, g2, g3⟩ := hG w hwl
      obtain ⟨t1, t2, t3⟩ := hT w
      simp only [eAL, eCF, eCV, eTA, eTF, eTV] at g1 g2 g3 t1 t2 t3 ⊢
      rw [upd_ne' (by omega), upd_ne' (by omega), upd_ne' (by omega), upd_ne' (by omega),
        upd_ne' (by omega), upd_ne' (by omega), g1, g2, g3]
      exact ⟨t1, t2, t3⟩
    · have hwl := w.isLt
      rw [eMO]
      by_cases hwx : w = x
      · subst hwx
        rw [upd_ne' (by omega), upd_eq' (by omega)]
        simp [moStep]
      · have hwx' : (w : ℕ) ≠ x := fun h => hwx (Fin.ext h)
        by_cases hwy : w = y
        · subst hwy
          rw [upd_eq' (by omega)]
          simp [moStep, hwx]
        · have hwy' : (w : ℕ) ≠ y := fun h => hwy (Fin.ext h)
          have hw' : al w = false := by
            rcases hal w hw with h | h | h
            · exact absurd h hwx
            · exact absurd h hwy
            · exact h
          rw [upd_ne' (by omega), upd_ne' (by omega), hF _ (by omega), ← eMO, hC.2 w hw']
          simp [moStep, hwx, hwy]
    · intro a ha
      have ha' := ha _ (List.mem_singleton_self _)
      simp only [eAL] at ha'
      rw [upd_ne' (by omega), upd_ne' (by omega), hF _ (by omega)]
def cfa (e n w : ℕ) : Expr := k 3 *' v n +' k e +' k 2 *' v w
theorem ldc_val (σ : State) (e n w N j : ℕ) (hn : σ.loc n = N) (hw : σ.loc w = j) :
    (M (cfa e n w)).val σ = σ.mem (3 * N + e + 2 * j) := by
  show σ.mem _ = _
  congr 1
  simp [cfa, hn, hw]; omega
theorem ldc_safe (σ : State) (e n w N j : ℕ) (hn : σ.loc n = N) (hw : σ.loc w = j) (he : e ≤ 2)
    (hj : j < N) (hs : 12 * N + 20 ≤ lim.space) (hW : (16 * N + 100 : ℤ) ≤ lim.word) :
    (M (cfa e n w)).Safe lim σ := by
  have hj' : (j : ℤ) < N := by exact_mod_cast hj
  have hs' : ((12 * N + 20 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hs
  push_cast at hs'
  have he' : (e : ℤ) ≤ 2 := by exact_mod_cast he
  simp only [cfa, Expr.Safe, Expr.val, Op.eval, hn, hw, Limits.Addr]
  have h0 : (0 : ℤ) ≤ j := by positivity
  have h1 : (0 : ℤ) ≤ e := by positivity
  refine ⟨⟨⟨⟨by push_cast; omega, trivial, ?_⟩, by push_cast; omega, ?_⟩, ⟨by push_cast; omega, trivial, ?_⟩, ?_⟩,
    ?_, ?_⟩ <;> push_cast <;> (try rw [abs_le]) <;> (try constructor) <;> omega
def initBody : Stmt :=
  .store (adr 5 8 0 1) (k 1) ;;
  .store (adr 7 8 0 1) (M (cfa 1 0 1)) ;;
  .store (adr 8 8 0 1) (M (cfa 2 0 1)) ;;
  .store (adr 9 8 0 1) (k 1) ;;
  .store (adr 10 8 0 1) (M (cfa 1 0 1)) ;;
  .store (adr 11 8 0 1) (M (cfa 2 0 1))
def bodyInit : Stmt := forL 1 (k 0) (v 0) initBody
theorem initBody_spec {N : ℕ} (σ : State) (j : ℕ) (hj : j < N) (h0 : σ.loc 0 = N) (h1 : σ.loc 1 = j)
    (hs : 12 * N + 20 ≤ lim.space) (hw : (16 * N + 100 : ℤ) ≤ lim.word) :
    Ends lim P d initBody σ 200 (fun σ' => σ'.loc = σ.loc ∧
      σ'.mem = Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update σ.mem (5 * N + 8 + j) 1) (7 * N + 8 + j) (σ.mem (3 * N + 1 + 2 * j)))
        (8 * N + 8 + j) (σ.mem (3 * N + 2 + 2 * j))) (9 * N + 8 + j) 1)
        (10 * N + 8 + j) (σ.mem (3 * N + 1 + 2 * j))) (11 * N + 8 + j) (σ.mem (3 * N + 2 + 2 * j))) := by
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  unfold initBody
  refine storeA 5 1 j hj (by omega) h0 h1 hs hw (by simp; omega) (by simp) ?_
  refine storeA 7 1 j hj (by omega) h0 h1 hs hw (ldc_safe _ 1 0 1 N j h0 h1 (by omega) hj hs hw)
    (by simp [cfa]) ?_
  rw [ldc_val _ 1 0 1 N j (by simpa using h0) (by simpa using h1)]
  refine storeA 8 1 j hj (by omega) h0 h1 hs hw (ldc_safe _ 2 0 1 N j h0 h1 (by omega) hj hs hw)
    (by simp [cfa]) ?_
  rw [ldc_val _ 2 0 1 N j (by simpa using h0) (by simpa using h1)]
  refine storeA 9 1 j hj (by omega) h0 h1 hs hw (by simp; omega) (by simp [cfa]) ?_
  refine storeA 10 1 j hj (by omega) h0 h1 hs hw (ldc_safe _ 1 0 1 N j h0 h1 (by omega) hj hs hw)
    (by simp [cfa]) ?_
  rw [ldc_val _ 1 0 1 N j (by simpa using h0) (by simpa using h1)]
  refine storeAL 11 1 j hj (by omega) h0 h1 hs hw (ldc_safe _ 2 0 1 N j h0 h1 (by omega) hj hs hw)
    (by simp [cfa]) ?_
  rw [ldc_val _ 2 0 1 N j (by simpa using h0) (by simpa using h1)]
  refine ⟨rfl, ?_⟩
  simp only [State.setm_mem, Expr.val, Nat.cast_ofNat]
  rw [upd_ne' (by omega : 3 * N + 1 + 2 * j ≠ 5 * N + 8 + j),
    upd_ne' (by omega : 3 * N + 2 + 2 * j ≠ 7 * N + 8 + j), upd_ne' (by omega : 3 * N + 2 + 2 * j ≠ 5 * N + 8 + j),
    upd_ne' (by omega : 3 * N + 1 + 2 * j ≠ 9 * N + 8 + j), upd_ne' (by omega : 3 * N + 1 + 2 * j ≠ 8 * N + 8 + j),
    upd_ne' (by omega : 3 * N + 1 + 2 * j ≠ 7 * N + 8 + j), upd_ne' (by omega : 3 * N + 1 + 2 * j ≠ 5 * N + 8 + j),
    upd_ne' (by omega : 3 * N + 2 + 2 * j ≠ 10 * N + 8 + j), upd_ne' (by omega : 3 * N + 2 + 2 * j ≠ 9 * N + 8 + j),
    upd_ne' (by omega : 3 * N + 2 + 2 * j ≠ 8 * N + 8 + j), upd_ne' (by omega : 3 * N + 2 + 2 * j ≠ 7 * N + 8 + j),
    upd_ne' (by omega : 3 * N + 2 + 2 * j ≠ 5 * N + 8 + j)]
  simp only [Nat.cast_one]
theorem init_spec {N : ℕ} (J : Instance ℤ N) (mem : ℕ → ℤ)
    (hmem : ∀ a, a < 5 * N + 1 → mem a = memOf (encode J) a)
    (hs : 12 * N + 20 ≤ lim.space) (hw : (16 * N + 100 : ℤ) ≤ lim.word) :
    Ends lim P d bodyInit ⟨frame [(N : ℤ)], mem⟩ (TH N) (fun σ =>
      SArr σ.mem (AL N) (CF N) (CV N) (fun _ => true) J.κ ∧
      SArr σ.mem (TAL N) (TCF N) (TCV N) (fun _ => true) J.κ ∧
      ∀ a, (a < 5 * N + 8 ∨ (6 * N + 8 ≤ a ∧ a < 7 * N + 8) ∨ 12 * N + 8 ≤ a) → σ.mem a = mem a) := by
  have hNw : (N : ℤ) + 1 ≤ lim.word := by omega
  have eAL : AL N = 5 * N + 8 := by unfold AL BASE; ring
  have eCF : CF N = 7 * N + 8 := by unfold CF BASE; ring
  have eCV : CV N = 8 * N + 8 := by unfold CV BASE; ring
  have eTA : TAL N = 9 * N + 8 := by unfold TAL BASE; ring
  have eTF : TCF N = 10 * N + 8 := by unfold TCF BASE; ring
  have eTV : TCV N = 11 * N + 8 := by unfold TCV BASE; ring
  unfold bodyInit
  refine Ends.forL' 0 N 200 (fun j σ => σ.loc 0 = N ∧ σ.loc 1 = j ∧
      (∀ a, (a < 5 * N + 8 ∨ (6 * N + 8 ≤ a ∧ a < 7 * N + 8) ∨ 12 * N + 8 ≤ a) → σ.mem a = mem a) ∧
      ∀ w : Fin N, (w : ℕ) < j → σ.mem (5 * N + 8 + w) = 1 ∧ σ.mem (9 * N + 8 + w) = 1 ∧
        σ.mem (7 * N + 8 + w) = mem (3 * N + 1 + 2 * w) ∧ σ.mem (10 * N + 8 + w) = mem (3 * N + 1 + 2 * w) ∧
        σ.mem (8 * N + 8 + w) = mem (3 * N + 2 + 2 * w) ∧ σ.mem (11 * N + 8 + w) = mem (3 * N + 2 + 2 * w))
    (by simp; omega) (by simp) (Nat.zero_le _) hNw ?_ ?_ ?_ (by simp [forOv, TH]; nlinarith) ?_
  · exact ⟨by simp [State.setv], by simp [State.setv], fun a _ => rfl, fun w hw => by omega⟩
  · rintro j σ - - ⟨h0, h1, -⟩
    exact ⟨h1, trivial, by simp [h0]⟩
  · rintro j σ - hj ⟨h0, h1, hF, hG⟩
    refine Ends.mono (initBody_spec σ j hj h0 h1 hs hw) le_rfl ?_
    rintro σ' ⟨hl, hm⟩
    refine ⟨by rw [hl, h1], by simp [hl, h0], by simp, ?_, ?_⟩
    · intro a ha
      simp only [State.setv_mem, hm]
      rw [upd_ne' (by omega), upd_ne' (by omega), upd_ne' (by omega), upd_ne' (by omega),
        upd_ne' (by omega), upd_ne' (by omega)]
      exact hF a ha
    · intro w hw
      simp only [State.setv_mem, hm]
      have hwl := w.isLt
      have i1 := hF (3 * N + 1 + 2 * w) (by omega)
      have i2 := hF (3 * N + 2 + 2 * w) (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hw | hw
      · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hG w hw
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          rw [upd_ne' (by omega), upd_ne' (by omega), upd_ne' (by omega), upd_ne' (by omega),
            upd_ne' (by omega), upd_ne' (by omega)] <;> assumption
      · subst hw
        have i1' := hF (3 * N + 1 + 2 * w) (by omega)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [upd_ne' (by omega), upd_ne' (by omega), upd_ne' (by omega), upd_ne' (by omega),
            upd_ne' (by omega), upd_eq' (by omega)]
        · rw [upd_ne' (by omega), upd_ne' (by omega), upd_eq' (by omega)]
        · rw [upd_ne' (by omega), upd_ne' (by omega), upd_ne' (by omega), upd_ne' (by omega),
            upd_eq' (by omega), i1]
        · rw [upd_ne' (by omega), upd_eq' (by omega), i1]
        · rw [upd_ne' (by omega), upd_ne' (by omega), upd_ne' (by omega), upd_eq' (by omega), i2]
        · rw [upd_eq' (by omega), i2]
  · rintro σ ⟨h0, h1, hF, hG⟩
    have key : ∀ w : Fin N, (encodeCap (J.κ w)).getD 0 0 = mem (3 * N + 1 + 2 * w) ∧
        (encodeCap (J.κ w)).getD 1 0 = mem (3 * N + 2 + 2 * w) := by
      intro w
      have hwl := w.isLt
      obtain ⟨-, e⟩ := enc_get J
      obtain ⟨-, -, -, e4, e5⟩ := e w
      rw [hmem _ (by omega), hmem _ (by omega), e4, e5]; exact ⟨rfl, rfl⟩
    refine ⟨fun w => ?_, fun w => ?_, hF⟩
    · obtain ⟨g1, -, g3, -, g5, -⟩ := hG w w.isLt
      obtain ⟨k1, k2⟩ := key w
      obtain ⟨c1, c2⟩ := encodeCap_cap (J.κ w)
      rw [eAL, eCF, eCV, g1, g3, g5, ← k1, ← k2]
      exact ⟨by simp, c1, c2⟩
    · obtain ⟨-, g2, -, g4, -, g6⟩ := hG w w.isLt
      obtain ⟨k1, k2⟩ := key w
      obtain ⟨c1, c2⟩ := encodeCap_cap (J.κ w)
      rw [eTA, eTF, eTV, g2, g4, g6, ← k1, ← k2]
      exact ⟨by simp, c1, c2⟩
end
end WSR.MA
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.MA
open Light TwoMasterRoommates.Capped WSR
def innerBody : Stmt :=
  .ite (v 5 =' k 0)
    (.call 63 [v 1, v 2, v 4] 6 ;;
     .ite (v 6 =' k 1)
       (.call 61 [v 1, v 2, v 4] 7 ;; .call 1 [v 1] 3 ;;
        .ite (v 3 =' k 1) (.call 62 [v 1, v 2, v 4] 7 ;; .set 5 (k 1)) .skip)
       .skip)
    .skip
def outerBody : Stmt :=
  .ite (M (adr 5 8 1 2) =' k 1) (.set 5 (k 0) ;; forL 4 (k 0) (v 1) innerBody) .skip
def bodyMain : Stmt :=
  .set 1 (M (k 0)) ;;
  .call 60 [v 1] 9 ;;
  .call 1 [v 1] 3 ;;
  .ite (v 3 =' k 0) (.set 0 (k 0))
    (forL 2 (k 0) (v 1) outerBody ;; .set 0 (k 6 *' v 1 +' k 8))
def BIN (N : ℕ) : ℕ := TDEC N + 2 ^ 14 * (N + 1)
def BOUT (N : ℕ) : ℕ := 13 + (2 + (N * (8 + BIN N) + 4))
section
variable {lim : Limits} {P : Program}
def OutInv (N : ℕ) (J : Instance ℤ N) (j : ℕ) (σ : State) : Prop :=
  σ.loc 1 = N ∧ σ.loc 2 = j ∧ InpIs σ.mem N J ∧ ∃ al mo cap, Comm σ.mem N al mo cap ∧
    SRInv J al mo cap ∧ (∃ M, IsSolution (Emb J al cap) M) ∧ ∀ v : Fin N, (v : ℕ) < j → al v = false
def InInv (N : ℕ) (J : Instance ℤ N) (al : Fin N → Bool) (mo : Fin N → Fin N)
    (cap : Fin N → WithTop ℤ) (x : Fin N) (y : ℕ) (σ : State) : Prop :=
  σ.loc 1 = N ∧ σ.loc 2 = (x : ℕ) ∧ σ.loc 4 = y ∧ InpIs σ.mem N J ∧
  ((σ.loc 5 = 0 ∧ Comm σ.mem N al mo cap ∧
      ∀ y' : Fin N, (y' : ℕ) < y → al y' = true → y' ≠ x → PairOK J cap x y' →
        ¬ ∃ M, IsSolution (Emb J (alStep al x y') (capStep J cap x y')) M) ∨
    (σ.loc 5 = 1 ∧ ∃ y' : Fin N, al y' = true ∧ y' ≠ x ∧ PairOK J cap x y' ∧
      Comm σ.mem N (alStep al x y') (moStep mo x y') (capStep J cap x y') ∧
      ∃ M, IsSolution (Emb J (alStep al x y') (capStep J cap x y')) M))
theorem inner_spec (hb60 : P[60]? = some bodyInit) (hb61 : P[61]? = some bodyTent)
    (hb62 : P[62]? = some bodyCommit) (hb63 : P[63]? = some bodyPairok) (hDec : SpecDecide P)
    {N : ℕ} (J : Instance ℤ N) (al : Fin N → Bool) (mo : Fin N → Fin N) (cap : Fin N → WithTop ℤ)
    (x : Fin N) (o : OkL lim N 1 7) (y : ℕ) (hy : y < N) (σ : State)
    (hI : InInv N J al mo cap x y σ) :
    Ends lim P 1 innerBody σ (BIN N) (fun σ' => σ'.loc 4 = y ∧
      InInv N J al mo cap x (y + 1) (σ'.setv 4 (y + 1))) := by
  obtain ⟨bD, hpD, hD⟩ := hDec
  have hs := OkL.sp o; have hw := OkL.wd o
  have hdep := o.depth
  have hw0 : (1 : ℤ) ≤ lim.word := by omega
  obtain ⟨h1, h2, h4, hIn, hst⟩ := hI
  have yN : (y : ℤ) < N := by exact_mod_cast hy
  unfold innerBody
  refine Ends.iteL (by simp; omega) (by unfold BIN; simp; omega) ?_ ?_
  swap
  · 
    intro hc
    refine Ends.skip' ⟨h4, by simp [State.setv, h1], by simp [State.setv, h2], by simp [State.setv],
      by simpa [State.setv] using hIn, ?_⟩
    rcases hst with ⟨h5, -⟩ | ⟨h5, rest⟩
    · exact absurd (by simp [h5]) hc
    · exact Or.inr ⟨by simp [State.setv, h5], by simpa [State.setv] using rest⟩
  intro hc
  have h5 : σ.loc 5 = 0 := by simpa using hc
  obtain ⟨hC, hall⟩ : Comm σ.mem N al mo cap ∧ ∀ y' : Fin N, (y' : ℕ) < y → al y' = true → y' ≠ x →
      PairOK J cap x y' → ¬ ∃ M, IsSolution (Emb J (alStep al x y') (capStep J cap x y')) M := by
    rcases hst with ⟨-, h⟩ | ⟨h5', -⟩
    · exact h
    · rw [h5] at h5'; exact absurd h5' (by norm_num)
  set yy : Fin N := ⟨y, hy⟩
  have hargs : ([v 1, v 2, v 4].map (·.val σ)) = [(N : ℤ), ((x : ℕ) : ℤ), ((yy : ℕ) : ℤ)] := by
    simp [h1, h2, h4, yy]
  refine Ends.callB (T₁ := 400) (by simp) hb63 (by omega) (by simp [BIN]; omega) ?_
  rw [hargs]
  refine Ends.mono (pairok_spec J al cap σ.mem x yy hIn hC.1 hs hw) le_rfl ?_
  rintro σ1 ⟨hm1, hr1, hiff1⟩
  set τ : State := ⟨Function.update σ.loc 6 (σ1.loc 0), σ1.mem⟩ with hτ
  have t1 : τ.loc 1 = N := by simp [τ, h1]
  have t2 : τ.loc 2 = (x : ℕ) := by simp [τ, h2]
  have t4 : τ.loc 4 = y := by simp [τ, h4]
  have t5 : τ.loc 5 = 0 := by simp [τ, h5]
  have tm : τ.mem = σ.mem := hm1
  refine Ends.iteL (by simp; omega) (by simp [BIN]; omega) ?_ ?_
  swap
  · 
    intro hc6
    have hr0 : σ1.loc 0 ≠ 1 := by simpa [τ] using hc6
    refine Ends.skip' ⟨t4, by simp [State.setv, t1], by simp [State.setv, t2], by simp [State.setv],
      by simpa [State.setv, tm] using hIn, Or.inl ⟨by simp [State.setv, t5], by simpa [State.setv, tm] using hC,
        fun y' hy' ha hne hp => ?_⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy' with hy' | hy'
    · exact hall y' hy' ha hne hp
    · have : y' = yy := Fin.ext hy'
      subst this
      exact absurd (hiff1.2 ⟨hne, ha, hp⟩) hr0
  intro hc6
  have hr1' : σ1.loc 0 = 1 := by simpa [τ] using hc6
  obtain ⟨hne, hay, hp⟩ := hiff1.1 hr1'
  have hargs2 : ([v 1, v 2, v 4].map (·.val τ)) = [(N : ℤ), ((x : ℕ) : ℤ), ((yy : ℕ) : ℤ)] := by
    simp [t1, t2, t4, yy]
  have hInτ : InpIs τ.mem N J := by rw [tm]; exact hIn
  have hCτ : Comm τ.mem N al mo cap := by rw [tm]; exact hC
  refine Ends.callB (T₁ := TH N) (by simp) hb61 (by omega) (by simp [BIN, TH]; omega) ?_
  rw [hargs2]
  refine Ends.mono (tent_spec J al cap τ.mem x yy hInτ hCτ.1 hs hw) le_rfl ?_
  rintro σ2 ⟨hT2, hF2⟩
  set τ2 : State := ⟨Function.update τ.loc 7 (σ2.loc 0), σ2.mem⟩ with hτ2
  have lo2 : ∀ a, a < 9 * N + 8 → τ2.mem a = τ.mem a := rt_lo hF2
  have hIn2 : InpIs τ2.mem N J := inp_frame hInτ fun a ha => lo2 a (by omega)
  have hC2 : Comm τ2.mem N al mo cap := comm_frame hCτ lo2
  have u1 : τ2.loc 1 = N := by simp [τ2, t1]
  have hargs3 : ([v 1].map (·.val τ2)) = [(N : ℤ)] := by simp [u1]
  refine Ends.callB (T₁ := TDEC N) (by simp) hpD (by omega) (by simp [BIN, TH]; omega) ?_
  rw [hargs3]
  refine Ends.mono (hD lim 2 N J (alStep al x yy) (capStep J cap x yy) τ2.mem
    ⟨o.word, o.space, by omega⟩ hIn2 hT2) le_rfl ?_
  rintro σ3 ⟨hr3, hiff3, hF3⟩
  set τ3 : State := ⟨Function.update τ2.loc 3 (σ3.loc 0), σ3.mem⟩ with hτ3
  have lo3 : ∀ a, a < 12 * N + 8 → τ3.mem a = τ2.mem a := frame_lo hF3 _ (dec_frame_lo N)
  have hIn3 : InpIs τ3.mem N J := inp_frame hIn2 fun a ha => lo3 a (by omega)
  have hC3 : Comm τ3.mem N al mo cap := comm_frame hC2 fun a ha => lo3 a (by omega)
  have hT3 : SArr τ3.mem (TAL N) (TCF N) (TCV N) (alStep al x yy) (capStep J cap x yy) :=
    tarr_frame hT2 lo3
  have v1 : τ3.loc 1 = N := by simp [τ3, u1]
  have v2 : τ3.loc 2 = (x : ℕ) := by simp [τ3, τ2, t2]
  have v4 : τ3.loc 4 = y := by simp [τ3, τ2, t4]
  have v5 : τ3.loc 5 = 0 := by simp [τ3, τ2, t5]
  refine Ends.iteL (by simp; omega) (by simp [BIN, TH]; omega) ?_ ?_
  · intro hc3
    have hr3' : σ3.loc 0 = 1 := by simpa [τ3] using hc3
    have hsol := hiff3.1 hr3'
    have hargs4 : ([v 1, v 2, v 4].map (·.val τ3)) = [(N : ℤ), ((x : ℕ) : ℤ), ((yy : ℕ) : ℤ)] := by
      simp [v1, v2, v4, yy]
    refine Ends.callB (T₁ := TH N) (by simp) hb62 (by omega) (by simp [BIN, TH]; omega) ?_
    rw [hargs4]
    refine Ends.mono (commit_spec al (alStep al x yy) mo cap (capStep J cap x yy) τ3.mem x yy
      (Ne.symm hne) hC3 hT3 (fun v hv => ?_) hs hw) le_rfl ?_
    · simp only [alStep] at hv
      by_cases h : v = x ∨ v = yy
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · simp [h] at hv; exact Or.inr (Or.inr hv)
    rintro σ4 ⟨hC4, hF4⟩
    refine Ends.setL (by simp; omega) (by simp [BIN, TH]; omega) ?_
    have lo4 : ∀ a, a < 5 * N + 8 → σ4.mem a = τ3.mem a := frame_lo hF4 _ (by
      intro w hw; simp only [List.mem_singleton] at hw; subst hw; show 5 * N + 8 ≤ AL N; unfold AL BASE; omega)
    refine ⟨by simp [State.setv, v4], by simp [State.setv, v1], by simp [State.setv, v2], by simp [State.setv],
      by simpa [State.setv] using inp_frame hIn3 lo4, Or.inr ⟨by simp [State.setv], yy, hay, hne, hp,
        by simpa [State.setv] using hC4, hsol⟩⟩
  · intro hc3
    have hr3' : σ3.loc 0 ≠ 1 := by simpa [τ3] using hc3
    refine Ends.skip' ⟨v4, by simp [State.setv, v1], by simp [State.setv, v2], by simp [State.setv],
      by simpa [State.setv] using hIn3, Or.inl ⟨by simp [State.setv, v5], by simpa [State.setv] using hC3,
        fun y' hy' ha hne' hp' => ?_⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy' with hy' | hy'
    · exact hall y' hy' ha hne' hp'
    · have : y' = yy := Fin.ext hy'
      subst this
      exact fun h => hr3' (hiff3.2 h)
theorem outer_spec (hb60 : P[60]? = some bodyInit) (hb61 : P[61]? = some bodyTent)
    (hb62 : P[62]? = some bodyCommit) (hb63 : P[63]? = some bodyPairok) (hDec : SpecDecide P)
    {N : ℕ} (J : Instance ℤ N) (o : OkL lim N 1 7) (j : ℕ) (hj : j < N) (σ : State)
    (hI : OutInv N J j σ) :
    Ends lim P 1 outerBody σ (BOUT N) (fun σ' => σ'.loc 2 = j ∧ OutInv N J (j + 1) (σ'.setv 2 (j + 1))) := by
  have hs := OkL.sp o; have hw := OkL.wd o
  have hw0 : (1 : ℤ) ≤ lim.word := by omega
  obtain ⟨h1, h2, hIn, al, mo, cap, hC, hSR, hsol, hpre⟩ := hI
  set x : Fin N := ⟨j, hj⟩
  have eA : 5 * N + 8 + j = AL N + x := by simp [x, AL, BASE]
  have hax : (σ.mem (AL N + x) = 1 ↔ al x = true) := by
    have := (hC.1 x).1; rw [this]; cases al x <;> simp
  unfold outerBody
  refine Ends.iteL ⟨ld_safe σ 5 8 1 2 N j h1 h2 (wbound hw 5 8 j (by omega) le_rfl hj)
    (sbound hs 5 8 j (by omega) le_rfl hj), by simp; omega⟩ (by simp [adr_cost, BOUT]; omega) ?_ ?_
  · intro hc
    rw [Cond.Holds, ld_val σ 5 8 1 2 N j h1 h2, eA] at hc
    have hal : al x = true := hax.1 (by simpa using hc)
    refine Ends.setB (by simp; omega) (by simp [adr_cost, BOUT]; omega) ?_
    have hNw : (N : ℤ) + 1 ≤ lim.word := by omega
    refine Ends.forL' 0 N (BIN N) (InInv N J al mo cap x) (by simp; omega) (by simp) (Nat.zero_le _) hNw
      ?_ ?_ ?_ (by simp [forOv, adr_cost, BOUT]; omega) ?_
    · refine ⟨by simp [State.setv, h1], by simp [State.setv, h2, x], by simp [State.setv],
        by simpa [State.setv] using hIn, Or.inl ⟨by simp [State.setv], by simpa [State.setv] using hC,
          fun y' hy' => by omega⟩⟩
    · rintro y τ - - ⟨t1, -, t4, -⟩
      exact ⟨t4, trivial, by simp [t1]⟩
    · intro y τ _ hy hτ
      exact inner_spec hb60 hb61 hb62 hb63 hDec J al mo cap x o y hy τ hτ
    · rintro τ ⟨t1, t2, t4, tIn, hst⟩
      refine ⟨by simpa using t2, by simp [State.setv, t1], by simp [State.setv], by simpa [State.setv] using tIn, ?_⟩
      rcases hst with ⟨-, -, hall⟩ | ⟨-, y', hay, hne, hp, hC', hsol'⟩
      · exfalso
        obtain ⟨y, hay, hne, hp, hs'⟩ := sr_partner hSR hsol hal
        exact hall y y.isLt hay hne hp hs'
      · refine ⟨alStep al x y', moStep mo x y', capStep J cap x y', by simpa [State.setv] using hC',
          sr_step hSR hal hay (Ne.symm hne) hp, hsol', fun v hv => ?_⟩
        simp only [alStep]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
        · split_ifs
          · rfl
          · exact hpre v hv
        · have : v = x := Fin.ext hv
          simp [this]
  · intro hc
    rw [Cond.Holds, ld_val σ 5 8 1 2 N j h1 h2, eA] at hc
    have hal : al x = false := by
      cases h : al x
      · rfl
      · exact absurd (hax.2 h) (by simpa using hc)
    refine Ends.skip' ⟨h2, by simp [State.setv, h1], by simp [State.setv], by simpa [State.setv] using hIn,
      al, mo, cap, by simpa [State.setv] using hC, hSR, hsol, fun v hv => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
    · exact hpre v hv
    · have : v = x := Fin.ext hv
      rw [this]; exact hal
theorem main_budget (N : ℕ) :
    3 + (3 + TH N) + (3 + TDEC N) + 4 + (2 + (N * (8 + BOUT N) + 4) + 6) ≤ TMAIN N := by
  have e1 : TMAIN N = 8 * ((N + 1) ^ 2 * TDEC N) := by unfold TMAIN TDEC; ring
  have e2 : 2 ^ 16 * (N + 1) ^ 3 ≤ TDEC N := by
    unfold TDEC
    have : (N + 1) ^ 3 ≤ (N + 1) ^ 28 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : (2 : ℕ) ^ 16 ≤ 2 ^ 61 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact Nat.mul_le_mul h2 this
  rw [e1]
  unfold BOUT BIN TH
  generalize TDEC N = T at e2 ⊢
  have hA : 1 ≤ N + 1 := by omega
  have h3 : (N + 1) ^ 3 = (N + 1) * (N + 1) * (N + 1) := by ring
  have h2 : (N + 1) ^ 2 = (N + 1) * (N + 1) := by ring
  rw [h2]
  rw [h3] at e2
  nlinarith [Nat.mul_le_mul (Nat.le_succ N) (Nat.le_succ N), Nat.zero_le T,
    Nat.mul_le_mul_right T (Nat.mul_le_mul (Nat.le_succ N) (Nat.le_succ N)),
    Nat.mul_le_mul_left (N + 1) (Nat.mul_le_mul (Nat.le_succ N) (Nat.le_succ N))]
theorem main_body_spec (hb60 : P[60]? = some bodyInit) (hb61 : P[61]? = some bodyTent)
    (hb62 : P[62]? = some bodyCommit) (hb63 : P[63]? = some bodyPairok) (hDec : SpecDecide P)
    (N : ℕ) (J : Instance ℤ N) (o : OkL lim N 1 7) :
    Ends lim P 1 bodyMain ⟨frame [], memOf (encode J)⟩ (TMAIN N) (fun σ => Reports J (SPACE N) σ) := by
  have hDec' := hDec
  obtain ⟨bD, hpD, hD⟩ := hDec'
  have hs := OkL.sp o; have hw := OkL.wd o
  have hdep := o.depth
  have hw0 : (1 : ℤ) ≤ lim.word := by omega
  have hbud := main_budget N
  obtain ⟨e0, ev⟩ := enc_get J
  have hIn0 : InpIs (memOf (encode J)) N J :=
    ⟨e0, fun v => ⟨(ev v).1, (ev v).2.1, (ev v).2.2.1⟩⟩
  unfold bodyMain
  have hsg := space_ge N
  refine Ends.setB (by simp [Limits.Addr]; omega) (by simp; omega) ?_
  simp only [Expr.val, CharP.cast_eq_zero, Int.toNat_zero, e0]
  set σ1 : State := (⟨frame [], memOf (encode J)⟩ : State).setv 1 N with hσ1
  have l1 : σ1.loc 1 = N := by simp [σ1]
  refine Ends.callB (T₁ := TH N) (by simp) hb60 (by omega) (by simp; omega) ?_
  rw [show ([v 1].map (·.val σ1)) = [(N : ℤ)] by simp [l1]]
  refine Ends.mono (init_spec J σ1.mem (fun a _ => rfl) hs hw) le_rfl ?_
  rintro σ2 ⟨hA2, hT2, hF2⟩
  set τ1 : State := ⟨Function.update σ1.loc 9 (σ2.loc 0), σ2.mem⟩ with hτ1
  have u1 : τ1.loc 1 = N := by simp [τ1, l1]
  have hIn1 : InpIs τ1.mem N J := inp_frame hIn0 fun a ha => hF2 a (Or.inl ha)
  refine Ends.callB (T₁ := TDEC N) (by simp) hpD (by omega) (by simp; omega) ?_
  rw [show ([v 1].map (·.val τ1)) = [(N : ℤ)] by simp [u1]]
  refine Ends.mono (hD lim 2 N J (fun _ => true) J.κ τ1.mem ⟨o.word, o.space, by omega⟩ hIn1 hT2) le_rfl ?_
  rintro σ3 ⟨hr3, hiff3, hF3⟩
  set τ2 : State := ⟨Function.update τ1.loc 3 (σ3.loc 0), σ3.mem⟩ with hτ2
  have lo3 : ∀ a, a < 12 * N + 8 → τ2.mem a = τ1.mem a := frame_lo hF3 _ (dec_frame_lo N)
  have w1 : τ2.loc 1 = N := by simp [τ2, u1]
  refine Ends.iteL (by simp; omega) (by simp; omega) ?_ ?_
  · intro hc
    have h0 : σ3.loc 0 = 0 := by simpa [τ2] using hc
    refine Ends.setL (by simp; omega) (by simp; omega) ?_
    refine Or.inl ⟨by simp, fun hex => ?_⟩
    have := hiff3.2 ((sr_init_emb J).2 hex)
    rw [h0] at this; exact absurd this (by norm_num)
  · intro hc
    have h1' : σ3.loc 0 = 1 := by rcases hr3 with h | h <;> simp_all [τ2]
    have hsol := hiff3.1 h1'
    have hNw : (N : ℤ) + 1 ≤ lim.word := by omega
    refine Ends.forB 0 N (BOUT N) (OutInv N J) (by simp; omega) (by simp) (Nat.zero_le _) hNw ?_ ?_ ?_
      (by simp [forOv]; omega) ?_
    · refine ⟨by simp [State.setv, w1], by simp [State.setv], ?_, fun _ => true, id, J.κ, ⟨?_, fun v hv => by simp at hv⟩,
        sr_init J id, hsol, fun v hv => by omega⟩
      · exact inp_frame hIn1 fun a ha => lo3 a (by omega)
      · refine sarr_frame hA2 fun v => ?_
        have := v.isLt
        simp only [State.setv_mem]
        unfold AL CF CV BASE
        refine ⟨?_, ?_, ?_⟩ <;> rw [lo3 _ (by omega)]
    · rintro j τ - - ⟨t1, t2, -⟩
      exact ⟨t2, trivial, by simp [t1]⟩
    · intro j τ _ hj hτ
      exact outer_spec hb60 hb61 hb62 hb63 hDec J o j hj τ hτ
    · rintro τ ⟨t1, -, -, al, mo, cap, hC, hSR, hsol', hall⟩
      have hall' : ∀ v, al v = false := fun v => hall v v.isLt
      refine Ends.setL (by simp [t1, abs_le]; constructor <;> omega) (by simp [forOv]; omega) ?_
      have hsp := space_ge N
      refine Or.inr ⟨by simp [t1]; omega, by simp [t1]; omega, mo, sr_done hSR hsol' hall', fun v => ?_⟩
      have := hC.2 v (hall' v)
      simp only [State.setv_mem, State.setv_loc, Function.update_self, Expr.val, Op.eval, t1]
      rw [← this]; congr 1; unfold MO BASE; push_cast; omega
end
end WSR.MA
namespace WSR
open Light TwoMasterRoommates.Capped
def progMain : List (ℕ × Stmt) :=
  [(0, MA.bodyMain), (60, MA.bodyInit), (61, MA.bodyTent), (62, MA.bodyCommit), (63, MA.bodyPairok)]
theorem specMain_ok (P : Program) (hb : ∀ p ∈ progMain, P[p.1]? = some p.2) (hDec : SpecDecide P) :
    SpecMain P :=
  ⟨MA.bodyMain, hb (0, MA.bodyMain) (by simp [progMain]), fun lim N J o =>
    MA.main_body_spec (hb (60, MA.bodyInit) (by simp [progMain])) (hb (61, MA.bodyTent) (by simp [progMain]))
      (hb (62, MA.bodyCommit) (by simp [progMain])) (hb (63, MA.bodyPairok) (by simp [progMain])) hDec N J o⟩
end WSR


