-- Prove2me | Definitions.hex_6d.hex_dd.Def_CountingLLL_DetCount_CL_Count
-- name    : CountingLLL_DetCount_CL_Count
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:06:47.063661+00:00
-- url     : https://prove2.me/theorems/6ddd104a-b77e-59ba-86c2-27cf70d86eac
-- title:
--   Counting LLL II, Theorem 1.2 program verification: Count
-- statement:
--   Library unit `Count` of the machine-checked proof of Theorem 1.2 (deterministic approximate counting) of *A Counting and Sampling Lovász Local Lemma II*: a structured program language compiled to the bit-cost oracle RAM, the counting program (truncated 2-tree expansion estimator of Section 4, computed by a depth-first search over the decisions of Algorithm 1), its specifications, and fully proved correctness and cost lemmas. The unit consists of definitions and proved supporting lemmas only; it states no open problems.
-- source:
--   A Counting and Sampling Lovász Local Lemma II, Section 4 (Algorithm 1, Lemmas 4.1-4.3, Proof of Theorem 1.2)

import Definitions.hex_4f.hex_12.Def_CountingLLL_DetCount_CL_Core
section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
variable (Φ : CSP)
section math
open Classical
variable (wl : List (Fin Φ.n))
def posF (f : Fin wl.length → ℕ) (j : ℕ) : ℕ := if h : j < wl.length then f ⟨j, h⟩ else 0
def extF (f : Fin wl.length → ℕ) : Φ.Config := fun v =>
  ⟨posF Φ wl f (wl.idxOf v) % Φ.q v, Nat.mod_lt _ (by have := Φ.two_le_q v; omega)⟩
def boxF : Finset (Fin wl.length → ℕ) :=
  Fintype.piFinset (fun j => Finset.range (Φ.q (wl.get j)))
def resF (σ : Φ.Config) : Fin wl.length → ℕ := fun j => (σ (wl.get j)).val
theorem resF_mem (σ : Φ.Config) : resF Φ wl σ ∈ boxF Φ wl := by
  simp [boxF, resF, Fintype.mem_piFinset]
theorem extF_resF (σ : Φ.Config) (v : Fin Φ.n) (hv : v ∈ wl) :
    extF Φ wl (resF Φ wl σ) v = σ v := by
  have hl : wl.idxOf v < wl.length := List.idxOf_lt_length_of_mem hv
  apply Fin.ext
  simp only [extF, posF, hl, dite_true, resF, List.get_eq_getElem]
  rw [List.getElem_idxOf hl]
  exact Nat.mod_eq_of_lt (σ v).isLt
theorem resF_extF (hnd : wl.Nodup) (f : Fin wl.length → ℕ) (hf : f ∈ boxF Φ wl) :
    resF Φ wl (extF Φ wl f) = f := by
  funext j
  have hj := (Fintype.mem_piFinset.1 hf) j
  simp only [Finset.mem_range] at hj
  have hi : wl.idxOf (wl.get j) = j.val := by
    simpa [List.get_eq_getElem] using hnd.idxOf_getElem j.val j.isLt
  simp only [resF, extF, posF, hi, j.isLt, dite_true]
  exact Nat.mod_eq_of_lt hj
theorem sat_congr (c : Fin Φ.m) (σ τ : Φ.Config) (h : ∀ v ∈ Φ.scope c, σ v = τ v) :
    Φ.Sat c σ ↔ Φ.Sat c τ := by
  unfold CSP.Sat
  have : (fun v : ↥(Φ.scope c) => σ v.1) = (fun v : ↥(Φ.scope c) => τ v.1) :=
    funext fun v => h v.1 v.2
  rw [this]
def ovr (g : Fin wl.length → ℕ) (σ : Φ.Config) : Φ.Config := fun v =>
  if v ∈ wl then extF Φ wl g v else σ v
theorem fiber_card_eq (hnd : wl.Nodup) (f g : Fin wl.length → ℕ) (hf : f ∈ boxF Φ wl)
    (hg : g ∈ boxF Φ wl) :
    (Finset.univ.filter (fun σ => resF Φ wl σ = f)).card =
      (Finset.univ.filter (fun σ => resF Φ wl σ = g)).card := by
  have key : ∀ h, h ∈ boxF Φ wl → ∀ σ, resF Φ wl (ovr Φ wl h σ) = h := by
    intro h hh σ
    rw [← resF_extF Φ wl hnd h hh]
    funext j
    simp [resF, ovr, List.get_eq_getElem, resF_extF Φ wl hnd h hh]
  have back : ∀ h σ, resF Φ wl σ = h → ∀ h', ovr Φ wl h (ovr Φ wl h' σ) = σ := by
    intro h σ hσ h'
    funext v
    by_cases hv : v ∈ wl
    · simp only [ovr, hv, if_true]; rw [← hσ]; exact extF_resF Φ wl σ v hv
    · simp [ovr, hv]
  apply Finset.card_nbij' (ovr Φ wl g) (ovr Φ wl f)
  · intro σ _; simp [key g hg]
  · intro σ _; simp [key f hf]
  · intro σ hσ; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ
    exact back f σ hσ g
  · intro σ hσ; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ
    exact back g σ hσ f
noncomputable def fibK : ℕ :=
  (Finset.univ.filter (fun σ => resF Φ wl σ = resF Φ wl (fun v => ⟨0, by
    have := Φ.two_le_q v; omega⟩))).card
theorem count_fiber (hnd : wl.Nodup) (Pc : Φ.Config → Prop)
    (hP : ∀ σ, Pc σ ↔ Pc (extF Φ wl (resF Φ wl σ))) :
    (Finset.univ.filter Pc).card =
      fibK Φ wl * ((boxF Φ wl).filter (fun f => Pc (extF Φ wl f))).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := resF Φ wl) (t := boxF Φ wl)
    (fun σ _ => resF_mem Φ wl σ)]
  have : ∀ f ∈ boxF Φ wl, ((Finset.univ.filter Pc).filter (fun σ => resF Φ wl σ = f)).card =
      if Pc (extF Φ wl f) then fibK Φ wl else 0 := by
    intro f hf
    split_ifs with hp
    · rw [fibK, ← fiber_card_eq Φ wl hnd f _ hf (resF_mem Φ wl _)]
      congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro h; rw [hP, h]; exact hp
    · rw [Finset.card_eq_zero]
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro h h'; rw [hP, h'] at h; exact hp h
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
theorem card_boxF (hnd : wl.Nodup) :
    (boxF Φ wl).card = ∏ v ∈ wl.toFinset, Φ.q v := by
  rw [boxF, Fintype.card_piFinset, List.prod_toFinset _ hnd]
  simp only [Finset.card_range, List.get_eq_getElem]
  exact Fin.prod_univ_fun_getElem wl Φ.q
noncomputable def NsetP (Pc : Φ.Config → Prop) (i : ℕ) (a : ℕ → ℤ) :
    Finset (Fin wl.length → ℕ) :=
  (boxF Φ wl).filter (fun f => (∀ j : Fin wl.length, j.val < i → (f j : ℤ) = a j.val) ∧
    Pc (extF Φ wl f))
theorem NsetP_zero (Pc : Φ.Config → Prop) (a : ℕ → ℤ) :
    NsetP Φ wl Pc 0 a = (boxF Φ wl).filter (fun f => Pc (extF Φ wl f)) := by
  unfold NsetP; congr 1; ext f; simp
theorem NsetP_congr (Pc : Φ.Config → Prop) (i : ℕ) (a b : ℕ → ℤ) (h : ∀ j < i, a j = b j) :
    NsetP Φ wl Pc i a = NsetP Φ wl Pc i b := by
  unfold NsetP
  apply Finset.filter_congr
  intro f _
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun j hj => (h1 j hj).trans (h j hj), h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun j hj => (h1 j hj).trans (h j hj).symm, h2⟩
theorem NsetP_mono (P Q : Φ.Config → Prop) (hPQ : ∀ σ, P σ → Q σ) (i : ℕ) (a : ℕ → ℤ) :
    (NsetP Φ wl P i a).card ≤ (NsetP Φ wl Q i a).card := by
  apply Finset.card_le_card
  intro f
  simp only [NsetP, Finset.mem_filter]
  rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, hPQ _ h3⟩
theorem NsetP_le_box (P : Φ.Config → Prop) (i : ℕ) (a : ℕ → ℤ) :
    (NsetP Φ wl P i a).card ≤ (boxF Φ wl).card :=
  Finset.card_le_card (Finset.filter_subset _ _)
theorem NsetP_split (Pc : Φ.Config → Prop) (i : ℕ) (hi : i < wl.length) (a : ℕ → ℤ) :
    (NsetP Φ wl Pc i a).card =
      ∑ x ∈ Finset.range (Φ.q (wl[i]'hi)),
        (NsetP Φ wl Pc (i + 1) (Function.update a i (x : ℤ))).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f => f ⟨i, hi⟩)
    (t := Finset.range (Φ.q (wl[i]'hi)))]
  · apply Finset.sum_congr rfl
    intro x _
    congr 1
    ext f
    simp only [NsetP, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hb, h1, h2⟩, h3⟩
      refine ⟨hb, fun j hj => ?_, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · rw [Function.update_of_ne (by omega)]; exact h1 j hj
      · have : j = ⟨i, hi⟩ := Fin.ext hj
        subst this; simp [h3]
    · rintro ⟨hb, h1, h2⟩
      refine ⟨⟨hb, fun j hj => ?_, h2⟩, ?_⟩
      · have := h1 j (by omega); rwa [Function.update_of_ne (by omega)] at this
      · have := h1 ⟨i, hi⟩ (by simp); simp at this; exact_mod_cast this
  · intro f hf
    simp only [NsetP, Finset.coe_filter, Set.mem_ofPred_eq] at hf
    have := (Fintype.mem_piFinset.1 hf.1) ⟨i, hi⟩
    simpa [List.get_eq_getElem] using this
theorem NsetP_len (Pc : Φ.Config → Prop) (a : ℕ → ℤ)
    (hr : ∀ j (hj : j < wl.length), 0 ≤ a j ∧ a j < Φ.q (wl[j]'hj)) :
    (NsetP Φ wl Pc wl.length a).card =
      if Pc (extF Φ wl (fun j => (a j.val).toNat)) then 1 else 0 := by
  have hfa : (fun j : Fin wl.length => (a j.val).toNat) ∈ boxF Φ wl := by
    simp only [boxF, Fintype.mem_piFinset, Finset.mem_range, List.get_eq_getElem]
    intro j; have := hr j.val j.isLt; omega
  have key : ∀ f : Fin wl.length → ℕ,
      (∀ j : Fin wl.length, j.val < wl.length → (f j : ℤ) = a j.val) ↔
        f = fun j => (a j.val).toNat := by
    intro f
    constructor
    · intro h; funext j; have := h j j.isLt; have := hr j.val j.isLt; omega
    · rintro rfl j _; have := hr j.val j.isLt; simp; omega
  split_ifs with hp
  · rw [Finset.card_eq_one]
    refine ⟨fun j => (a j.val).toNat, ?_⟩
    ext f
    simp only [NsetP, Finset.mem_filter, key, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h, _⟩; exact h
    · rintro rfl; exact ⟨hfa, rfl, hp⟩
  · rw [Finset.card_eq_zero]
    ext f
    simp only [NsetP, Finset.mem_filter, key, Finset.notMem_empty, iff_false, not_and]
    rintro _ rfl; exact hp
noncomputable def sigA (a : ℕ → ℤ) : Φ.Config := extF Φ wl (fun j => (a j.val).toNat)
theorem sigA_val (a : ℕ → ℤ) (hr : ∀ j (hj : j < wl.length), 0 ≤ a j ∧ a j < Φ.q (wl[j]'hj))
    (v : Fin Φ.n) (hv : v ∈ wl) : (((sigA Φ wl a v).val : ℕ) : ℤ) = a (wl.idxOf v) := by
  have hl : wl.idxOf v < wl.length := List.idxOf_lt_length_of_mem hv
  have h2 := hr _ hl
  rw [List.getElem_idxOf hl] at h2
  simp only [sigA, extF, posF, hl, dite_true]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega
theorem condProb_count (hnd : wl.Nodup) (T F : Finset (Fin Φ.m))
    (hV : ∀ c ∈ T ∪ F, Φ.scope c ⊆ wl.toFinset) (hZ : 0 < Φ.Z F) :
    0 < ((boxF Φ wl).filter (fun f => Φ.SatAll F (extF Φ wl f))).card ∧
    ((((boxF Φ wl).filter (fun f => Φ.ViolAll T (extF Φ wl f) ∧ Φ.SatAll F (extF Φ wl f))).card
        : ℝ) / (((boxF Φ wl).filter (fun f => Φ.SatAll F (extF Φ wl f))).card : ℝ)) =
      Φ.condProb (Φ.ViolAll T) (Φ.SatAll F) := by
  have agree : ∀ σ, ∀ c ∈ T ∪ F, Φ.Sat c σ ↔ Φ.Sat c (extF Φ wl (resF Φ wl σ)) := by
    intro σ c hc
    apply sat_congr
    intro v hv
    have : v ∈ wl := by simpa using hV c hc hv
    exact (extF_resF Φ wl σ v this).symm
  have hD := count_fiber Φ wl hnd (Φ.SatAll F) (by
    intro σ; unfold CSP.SatAll
    exact forall₂_congr fun c hc => agree σ c (Finset.mem_union_right _ hc))
  have hN := count_fiber Φ wl hnd (fun σ => Φ.ViolAll T σ ∧ Φ.SatAll F σ) (by
    intro σ; unfold CSP.SatAll CSP.ViolAll
    exact and_congr (forall₂_congr fun c hc => not_congr (agree σ c (Finset.mem_union_left _ hc)))
      (forall₂_congr fun c hc => agree σ c (Finset.mem_union_right _ hc)))
  have hZ' : Φ.Z F = (Finset.univ.filter (Φ.SatAll F)).card := rfl
  rw [hZ', hD] at hZ
  have hK : 0 < fibK Φ wl := Nat.pos_of_mul_pos_right hZ
  have hDpos := Nat.pos_of_mul_pos_left hZ
  refine ⟨hDpos, ?_⟩
  unfold CSP.condProb CSP.prob
  rw [hN, hD]
  have : Nonempty Φ.Config := ⟨fun v => ⟨0, by have := Φ.two_le_q v; omega⟩⟩
  have hC : (0 : ℝ) < Fintype.card Φ.Config := by exact_mod_cast Fintype.card_pos
  push_cast
  have : (0 : ℝ) < fibK Φ wl := by exact_mod_cast hK
  have : (0 : ℝ) < ((boxF Φ wl).filter (fun f => Φ.SatAll F (extF Φ wl f))).card := by
    exact_mod_cast hDpos
  field_simp
  congr
end math
structure Ctx (T F : Finset (Fin Φ.m)) (wl : List (Fin Φ.n)) (s : St) : Prop where
  z : s.loc VZ = 0
  o : s.loc VO = 1
  nf : s.loc VNF = F.card
  nt : s.loc VNT = T.card
  nw : s.loc VNW = wl.length
  q : ∀ v : Fin Φ.n, s.arr AQ v.val = Φ.q v
  slen : ∀ c : Fin Φ.m, s.arr ASLEN c.val = (Φ.scope c).card
  soff : ∀ c : Fin Φ.m, 0 ≤ s.arr ASOFF c.val
  soff_le : ∀ c : Fin Φ.m, s.arr ASOFF c.val ≤ Φ.m * Φ.n
  sv : ∀ (c : Fin Φ.m) (j : ℕ) (hj : j < (scopeList Φ c).length),
    s.arr ASV ((s.arr ASOFF c.val).toNat + j) = (((scopeList Φ c)[j]'hj).val : ℤ)
  lf : ListAt s AF1 (sortedZ Φ F)
  lt : ListAt s ATL (sortedZ Φ T)
  lw : ListAt s AWL (wl.map (fun v => (v.val : ℤ)))
  pos : ∀ j (hj : j < wl.length), s.arr APOS (wl[j]'hj).val = j
def RangeA (wl : List (Fin Φ.n)) (a : ℕ → ℤ) (i : ℕ) : Prop :=
  ∀ j (hj : j < wl.length), j < i → 0 ≤ a j ∧ a j < Φ.q (wl[j]'hj)
section prog
open Classical
variable {Φ} {W : ℕ}
theorem Ctx.of {T F : Finset (Fin Φ.m)} {wl : List (Fin Φ.n)} {s t : St} (hC : Ctx Φ T F wl s)
    (harr : ∀ j, j ≠ AVAL → t.arr j = s.arr j)
    (hloc : ∀ i, 4 ≤ i → i < 17 → i ≠ VIDX → t.loc i = s.loc i) : Ctx Φ T F wl t where
  z := by rw [hloc VZ (by decide) (by decide) (by decide)]; exact hC.z
  o := by rw [hloc VO (by decide) (by decide) (by decide)]; exact hC.o
  nf := by rw [hloc VNF (by decide) (by decide) (by decide)]; exact hC.nf
  nt := by rw [hloc VNT (by decide) (by decide) (by decide)]; exact hC.nt
  nw := by rw [hloc VNW (by decide) (by decide) (by decide)]; exact hC.nw
  q := by intro v; rw [harr AQ (by decide)]; exact hC.q v
  slen := by intro c; rw [harr ASLEN (by decide)]; exact hC.slen c
  soff := by intro c; rw [harr ASOFF (by decide)]; exact hC.soff c
  soff_le := by intro c; rw [harr ASOFF (by decide)]; exact hC.soff_le c
  sv := by intro c j hj; rw [harr ASV (by decide), harr ASOFF (by decide)]; exact hC.sv c j hj
  lf := by intro i h; rw [harr AF1 (by decide)]; exact hC.lf i h
  lt := by intro i h; rw [harr ATL (by decide)]; exact hC.lt i h
  lw := by intro i h; rw [harr AWL (by decide)]; exact hC.lw i h
  pos := by intro j hj; rw [harr APOS (by decide)]; exact hC.pos j hj
theorem bl_nonneg_lt {z : ℤ} (h0 : 0 ≤ z) (h : z < 2 ^ W) : bl z ≤ W := by
  unfold bl
  rw [Nat.size_le]
  have h1 : ((z.natAbs : ℕ) : ℤ) < ((2 ^ W : ℕ) : ℤ) := by
    rw [Int.natAbs_of_nonneg h0]; push_cast; exact h
  exact_mod_cast h1
theorem bl_abs_lt {z : ℤ} (h : |z| < 2 ^ W) : bl z ≤ W := by
  unfold bl
  rw [Nat.size_le]
  have h1 : ((z.natAbs : ℕ) : ℤ) < ((2 ^ W : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; push_cast; exact h
  exact_mod_cast h1
theorem q_le_qmax (v : Fin Φ.n) : Φ.q v ≤ Φ.qmax :=
  Finset.le_sup (f := Φ.q) (Finset.mem_univ v)
theorem card_scope_le (c : Fin Φ.m) : (Φ.scope c).card ≤ Φ.kmax :=
  Finset.le_sup (f := fun c => (Φ.scope c).card) (Finset.mem_univ c)
theorem kmax_le_n : Φ.kmax ≤ Φ.n :=
  Finset.sup_le fun c _ => by simpa using Finset.card_le_univ (Φ.scope c)
theorem mn_le : Φ.m * Φ.n + Φ.n + Φ.m ≤ (Φ.m + Φ.n + 4) ^ 4 := by
  have h1 : Φ.m * Φ.n + Φ.n + Φ.m ≤ (Φ.m + Φ.n + 4) ^ 2 := by nlinarith
  have h2 : (Φ.m + Φ.n + 4) ^ 2 ≤ (Φ.m + Φ.n + 4) ^ 4 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega
theorem small_lt (hbig : (Φ.m + Φ.n + 4) ^ 4 < 2 ^ W) (x : ℕ) (hx : x ≤ Φ.m * Φ.n + Φ.n + Φ.m) :
    (x : ℤ) < 2 ^ W := by
  have := (mn_le (Φ := Φ))
  have h : x < 2 ^ W := by omega
  exact_mod_cast h
theorem seq_assoc {A B C : Stmt} {s s' : St}
    (h : Exec Φ W procsHL (.seq (.seq A B) C) s s') : Exec Φ W procsHL (.seq A (.seq B C)) s s' := by
  cases h with
  | seq _ _ _ s₂ _ h1 h2 =>
    cases h1 with
    | seq _ _ _ s₁ _ ha hb => exact .seq _ _ _ _ _ ha (.seq _ _ _ _ _ hb h2)
theorem forUp_rule {i n : ℕ} {body : Stmt} (hi : i < NL) (hn : n < NL) (N : ℕ)
    (hNW : (N : ℤ) < 2 ^ W) (P : ℕ → St → Prop) (s : St)
    (h0 : P 0 ((s.setLoc i 0).tick))
    (hinv : ∀ k t, k ≤ N → P k t → t.loc i = k ∧ t.loc n = N)
    (hbody : ∀ k, k < N → ∀ t, P k t → ∃ t', Exec Φ W procsHL body t t' ∧ t'.loc i = k ∧
      t'.loc VO = 1 ∧ P (k + 1) ((t'.setLoc i ((k : ℤ) + 1)).tick)) :
    ∃ t, P N t ∧ Exec Φ W procsHL (forUp i n body) s { t with ops := t.ops + (N + 1) } := by
  obtain ⟨t, hP, hL⟩ := loop_inv (Φ := Φ) (W := W) (procs := procsHL) (a := i) (b := n)
    (S := .seq body (inc i)) hi hn N P
    (by
      intro k t hk hP
      obtain ⟨h1, h2⟩ := hinv k t hk hP
      rw [h1, h2]; exact Nat.cast_lt)
    (by
      intro k hk t hP
      obtain ⟨t', hb, h1, h2, hP'⟩ := hbody k hk t hP
      have hv : t'.loc i + t'.loc VO = (k : ℤ) + 1 := by rw [h1, h2]
      have hbl : bl (t'.loc i + t'.loc VO) ≤ W := by
        rw [hv]; apply bl_nonneg_lt (by positivity)
        have : ((k : ℤ) + 1) ≤ N := by exact_mod_cast hk
        omega
      refine ⟨_, Exec.seq _ _ _ _ _ hb (Exec.add i i VO t' hi hi (by decide) hbl), ?_⟩
      rw [hv]; exact hP')
    0 _ (Nat.zero_le _) h0
  refine ⟨t, hP, ?_⟩
  have e0 : Exec Φ W procsHL (.lit i 0) s ((s.setLoc i 0).tick) :=
    Exec.lit i 0 s hi (by simp [bl])
  rw [Nat.sub_zero] at hL
  exact Exec.seq _ _ _ _ _ e0 hL
theorem writeQ_spec (T F : Finset (Fin Φ.m)) (wl : List (Fin Φ.n)) (s : St)
    (hC : Ctx Φ T F wl s) (c : Fin Φ.m) (hc : s.loc 22 = c.val) (hsc : Φ.scope c ⊆ wl.toFinset)
    (hbig : (Φ.m + Φ.n + 4) ^ 4 < 2 ^ W) :
    ∃ s', Exec Φ W procsHL (writeQHL 22) s s' ∧
      (∀ j (hj : j < (scopeList Φ c).length),
        s'.raw j = s.arr AVAL (wl.idxOf ((scopeList Φ c)[j]))) ∧
      s'.arr = s.arr ∧ (∀ i, (i < 25 ∨ 31 < i) → s'.loc i = s.loc i) ∧ s'.depth = s.depth ∧
      s'.oracle = s.oracle ∧ s'.ops ≤ s.ops + 4 + 7 * Φ.kmax := by
  have hN : (scopeList Φ c).length = (Φ.scope c).card := by simp [scopeList]
  have hNk : (Φ.scope c).card ≤ Φ.kmax := card_scope_le c
  have hkn := kmax_le_n (Φ := Φ)
  have hoff0 := hC.soff c
  have hoff1 := hC.soff_le c
  have hcn : (s.loc 22).toNat = c.val := by rw [hc]; simp
  set N := (scopeList Φ c).length with hNdef
  have hNW : (N : ℤ) < 2 ^ W := small_lt hbig N (by
    have := Nat.le_mul_of_pos_left Φ.n (show 0 < 1 by omega); omega)
  obtain ⟨s2, e12, h2_25, h2_26, h2loc, h2arr, h2dep, h2or, h2ops⟩ :
      ∃ s2, Exec Φ W procsHL (.seq (.aload 25 ASOFF 22) (.aload 26 ASLEN 22)) s s2 ∧
        s2.loc 25 = s.arr ASOFF c.val ∧ s2.loc 26 = N ∧
        (∀ i, (i < 25 ∨ 31 < i) → s2.loc i = s.loc i) ∧ s2.arr = s.arr ∧
        s2.depth = s.depth ∧ s2.oracle = s.oracle ∧ s2.ops = s.ops + 2 := by
    refine ⟨_, Exec.seq _ _ _ _ _
      (Exec.aload 25 ASOFF 22 s (by decide) (by decide) (by decide) (by decide)
        (by rw [hc]; positivity))
      (Exec.aload 26 ASLEN 22 _ (by decide) (by decide) (by decide) (by decide)
        (by simp +decide [hc])), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp +decide [hcn]
    · simp +decide [hcn, hC.slen c, hN]
    · intro i hi
      simp only [setLoc_loc, tick_loc, Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega)]
    · simp
    · simp
    · simp
    · simp
  obtain ⟨t, hP, hF⟩ := forUp_rule (Φ := Φ) (W := W) (i := 27) (n := 26)
    (body := seqs [.add 28 25 27, .aload 29 ASV 28, .aload 30 APOS 29, .aload 31 AVAL 30,
                     .rstore 27 31]) (by decide) (by decide) N hNW
    (fun k t => t.loc 27 = k ∧ t.loc 26 = N ∧ t.loc 25 = s.arr ASOFF c.val ∧ t.arr = s.arr ∧
      (∀ i, (i < 25 ∨ 31 < i) → t.loc i = s.loc i) ∧ t.depth = s.depth ∧
      t.oracle = s.oracle ∧ t.ops = s.ops + 3 + 6 * k ∧
      (∀ j (hj : j < N), j < k → t.raw j = s.arr AVAL (wl.idxOf ((scopeList Φ c)[j]))))
    s2
    (by
      refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp +decide [h2_26]
      · simp +decide [h2_25]
      · simp [h2arr]
      · intro i hi
        simp only [setLoc_loc, tick_loc, Function.update_apply]
        rw [if_neg (by omega)]; exact h2loc i hi
      · simp [h2dep]
      · simp [h2or]
      · simp [h2ops]
      · intro j _ hj; omega)
    (fun k t _ hP => ⟨hP.1, hP.2.1⟩)
    (by
      intro k hk t hP
      obtain ⟨h27, h26, h25, harr, hloc, hdep, hor, hops, hraw⟩ := hP
      have hv : (scopeList Φ c)[k] ∈ wl := by
        have : (scopeList Φ c)[k] ∈ Φ.scope c := by
          have := List.getElem_mem (l := scopeList Φ c) hk
          unfold scopeList at this
          exact (Finset.mem_sort _).1 this
        simpa using hsc this
      have hidx : wl.idxOf ((scopeList Φ c)[k]) < wl.length := List.idxOf_lt_length_of_mem hv
      have hpos : s.arr APOS ((scopeList Φ c)[k]).val = wl.idxOf ((scopeList Φ c)[k]) := by
        have := hC.pos _ hidx
        rwa [List.getElem_idxOf hidx] at this
      have hsv := hC.sv c k hk
      have hb1 : bl (t.loc 25 + t.loc 27) ≤ W := by
        rw [h25, h27]
        apply bl_nonneg_lt (by positivity)
        have := small_lt hbig (Φ.m * Φ.n + k) (by omega)
        push_cast at this; linarith
      refine ⟨_, Exec.seq _ _ _ _ _ (Exec.add 28 25 27 t (by decide) (by decide) (by decide) hb1) <|
        Exec.seq _ _ _ _ _ (Exec.aload 29 ASV 28 _ (by decide) (by decide) (by decide) (by decide)
          ?a2) <|
        Exec.seq _ _ _ _ _ (Exec.aload 30 APOS 29 _ (by decide) (by decide) (by decide) (by decide)
          ?a3) <|
        Exec.seq _ _ _ _ _ (Exec.aload 31 AVAL 30 _ (by decide) (by decide) (by decide) (by decide)
          ?a4) (Exec.rstore 27 31 _ (by decide) (by decide) ?a5), ?r1, ?r2, ?r3⟩
      case a2 => simp +decide [h25, h27]; positivity
      case a3 =>
        simp +decide [h25, h27, harr, Int.toNat_add_nat hoff0, hsv]
      case a4 =>
        simp +decide [h25, h27, harr, Int.toNat_add_nat hoff0, hsv, hpos]
      case a5 => simp +decide [h27]
      case r1 => simp +decide [h27]
      case r2 => simp +decide; rw [hloc VO (by decide)]; exact hC.o
      case r3 =>
        refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp +decide [h26]
        · simp +decide [h25]
        · simp [harr]
        · intro i hi
          simp only [setLoc_loc, tick_loc, setRaw_loc, Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega)]
          exact hloc i hi
        · simp [hdep]
        · simp [hor]
        · simp [hops]; ring
        · intro j hj hjk
          simp only [setLoc_raw, tick_raw, setRaw_raw, Function.update_apply]
          simp only [setLoc_loc, tick_loc, Function.update_apply, h27]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hjk | hjk
          · rw [if_neg (by omega)]; exact hraw j hj hjk
          · subst hjk
            simp +decide [h25, h27, harr, Int.toNat_add_nat hoff0, hsv, hpos])
  refine ⟨_, seq_assoc (Exec.seq _ _ _ _ _ e12 hF), ?_⟩
  obtain ⟨h27, h26, h25, harr, hloc, hdep, hor, hops, hraw⟩ := hP
  refine ⟨fun j hj => hraw j hj hj, harr, hloc, hdep, hor, ?_⟩
  simp only [hops]
  omega
theorem sortedZ_getElem (S : Finset (Fin Φ.m)) (k : ℕ) (hk : k < (S.sort (· ≤ ·)).length) :
    (sortedZ Φ S)[k]'(by simpa [sortedZ] using hk) = (((S.sort (· ≤ ·))[k]).val : ℤ) := by
  simp [sortedZ]
theorem forall_lt_succ {L k : ℕ} (hk : k < L) (p : (j : ℕ) → j < L → Prop) :
    (∀ j (hj : j < L), j < k + 1 → p j hj) ↔ (∀ j (hj : j < L), j < k → p j hj) ∧ p k hk := by
  constructor
  · intro h; exact ⟨fun j hj hjk => h j hj (by omega), h k hk (by omega)⟩
  · rintro ⟨h1, h2⟩ j hj hjk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with h | rfl
    · exact h1 j hj h
    · exact h2
theorem all_sorted (S : Finset (Fin Φ.m)) (p : Fin Φ.m → Prop) :
    (∀ j (hj : j < (S.sort (· ≤ ·)).length), j < S.card → p ((S.sort (· ≤ ·))[j])) ↔
      ∀ c ∈ S, p c := by
  constructor
  · intro h c hc
    obtain ⟨j, hj, rfl⟩ :=
      List.mem_iff_getElem.1 ((Finset.mem_sort (fun a b : Fin Φ.m => a ≤ b)).2 hc)
    exact h j hj (by simpa using hj)
  · intro h j hj _
    exact h _ ((Finset.mem_sort _).1 (List.getElem_mem hj))
theorem query_val (t : St) (c : Fin Φ.m) (hc : t.loc 22 = c.val) (hz : t.loc VZ = 0)
    (σ : Φ.Config)
    (hraw : ∀ j (hj : j < (scopeList Φ c).length),
      t.raw j = (((σ ((scopeList Φ c)[j])).val : ℕ) : ℤ)) :
    queryVal Φ t 22 VZ = if Φ.Sat c σ then 1 else 0 := by
  unfold queryVal
  have h1 : 0 ≤ t.loc 22 ∧ (t.loc 22).toNat < Φ.m := by rw [hc]; simp
  rw [dif_pos h1]
  have hcc : (⟨(t.loc 22).toNat, h1.2⟩ : Fin Φ.m) = c := by apply Fin.ext; simp [hc]
  rw [hcc]
  have hval : ∀ v ∈ Φ.scope c,
      t.raw (t.loc VZ + (((scopeList Φ c).idxOf v : ℕ) : ℤ)) = (((σ v).val : ℕ) : ℤ) := by
    intro v hv
    have hm : v ∈ scopeList Φ c := by unfold scopeList; exact (Finset.mem_sort _).2 hv
    have hl := List.idxOf_lt_length_of_mem hm
    rw [hz, zero_add, hraw _ hl, List.getElem_idxOf hl]
  have : oracleAnswer Φ c (fun j => t.raw (t.loc VZ + (j : ℤ))) = decide (Φ.Sat c σ) := by
    unfold oracleAnswer
    rw [if_pos (fun v hv => by
      beta_reduce; rw [hval v hv]; exact ⟨by positivity, by exact_mod_cast (σ v).isLt⟩)]
    unfold CSP.Sat
    simp only [Bool.decide_eq_true]
    congr 1
    funext v
    apply Fin.ext
    simp only [hval v.1 v.2, Int.toNat_natCast]
    exact Nat.mod_eq_of_lt (σ v.1).isLt
  rw [this]
  by_cases h : Φ.Sat c σ <;> simp [h]
theorem chk_prefix (T F : Finset (Fin Φ.m)) (wl : List (Fin Φ.n)) (J : ℕ) (hJ1 : 1 ≤ J)
    (hJ : J < NA) (S : Finset (Fin Φ.m)) (t : St) (hC : Ctx Φ T F wl t)
    (hS : ListAt t J (sortedZ Φ S)) (hSV : ∀ c ∈ S, Φ.scope c ⊆ wl.toFinset) (k : ℕ)
    (hk : k < (S.sort (· ≤ ·)).length) (h21 : t.loc 21 = k)
    (hr : RangeA Φ wl (t.arr AVAL) wl.length) (hbig : (Φ.m + Φ.n + 4) ^ 4 < 2 ^ W)
    (D : Stmt) (Q : St → Prop)
    (hD : ∀ u, u.arr = t.arr →
      (∀ i, i ≠ 22 → i ≠ 23 → (i < 25 ∨ 31 < i) → u.loc i = t.loc i) →
      u.loc 23 = (if Φ.Sat ((S.sort (· ≤ ·))[k]) (sigA Φ wl (t.arr AVAL)) then 1 else 0) →
      u.depth = t.depth → u.oracle = t.oracle + 1 → u.ops ≤ t.ops + 6 + 7 * Φ.kmax →
      ∃ u', Exec Φ W procsHL D u u' ∧ Q u') :
    ∃ u', Exec Φ W procsHL
      (.seq (.aload 22 J 21) (.seq (writeQHL 22) (.seq (.query 23 22 VZ) D))) t u' ∧ Q u' := by
  have hcS : (S.sort (· ≤ ·))[k] ∈ S := (Finset.mem_sort _).1 (List.getElem_mem hk)
  have e1 := Exec.aload (Φ := Φ) (W := W) (procs := procsHL) 22 J 21 t (by decide) hJ1 hJ
    (by decide) (by rw [h21]; positivity)
  have hl22 : ((t.setLoc 22 (t.arr J (t.loc 21).toNat)).tick).loc 22 =
      ((S.sort (· ≤ ·))[k]).val := by
    simp only [setLoc_loc, tick_loc, Function.update_self, h21, Int.toNat_natCast]
    rw [hS k (by simpa [sortedZ] using hk), sortedZ_getElem]
  have hC1 : Ctx Φ T F wl ((t.setLoc 22 (t.arr J (t.loc 21).toNat)).tick) :=
    Ctx.of hC (fun j _ => by simp) (fun i hi1 hi2 _ => by
      simp only [setLoc_loc, tick_loc, Function.update_apply]; rw [if_neg (by omega)])
  obtain ⟨t2, e2, hraw2, harr2, hloc2, hdep2, hor2, hops2⟩ :=
    writeQ_spec (W := W) T F wl _ hC1 _ hl22 (hSV _ hcS) hbig
  have hz2 : t2.loc VZ = 0 := by rw [hloc2 VZ (by decide)]; exact hC1.z
  have h22 : t2.loc 22 = ((S.sort (· ≤ ·))[k]).val := by
    rw [hloc2 22 (by decide)]; exact hl22
  have hq : queryVal Φ t2 22 VZ =
      if Φ.Sat ((S.sort (· ≤ ·))[k]) (sigA Φ wl (t.arr AVAL)) then 1 else 0 := by
    apply query_val t2 _ h22 hz2
    intro j hj
    rw [hraw2 j hj]
    have hv : (scopeList Φ (S.sort (· ≤ ·))[k])[j] ∈ wl := by
      have h1 := List.getElem_mem (l := scopeList Φ (S.sort (· ≤ ·))[k]) hj
      unfold scopeList at h1
      have h2 := hSV _ hcS ((Finset.mem_sort _).1 h1)
      unfold scopeList; simpa using h2
    rw [sigA_val Φ wl _ (fun j hj => hr j hj hj) _ hv]
    simp
  have e3 := Exec.query (Φ := Φ) (W := W) (procs := procsHL) 23 22 VZ t2 (by decide) (by decide)
    (by decide) (by rw [hz2])
  obtain ⟨u', eD, hQ⟩ := hD { (t2.setLoc 23 (queryVal Φ t2 22 VZ)).tick with
      oracle := t2.oracle + 1 } (by simp [harr2]) (by
      intro i hi1 hi2 hi
      simp only [setLoc_loc, tick_loc]
      rw [Function.update_of_ne hi2, hloc2 i hi]
      simp only [setLoc_loc, tick_loc]
      rw [Function.update_of_ne hi1])
    (by simp [hq]) (by simp [hdep2]) (by simp [hor2]) (by simp at hops2 ⊢; omega)
  exact ⟨u', Exec.seq _ _ _ _ _ e1 (Exec.seq _ _ _ _ _ e2 (Exec.seq _ _ _ _ _ e3 eD)), hQ⟩
theorem W_pos (hbig : (Φ.m + Φ.n + 4) ^ 4 < 2 ^ W) : 1 ≤ W := by
  by_contra h
  have hW : W = 0 := by omega
  subst hW
  have : 0 < (Φ.m + Φ.n + 4) ^ 4 := by positivity
  simp only [pow_zero] at hbig; omega
theorem bl_one (hbig : (Φ.m + Φ.n + 4) ^ 4 < 2 ^ W) : bl 1 ≤ W := by
  have := W_pos hbig
  simpa [bl] using this
theorem loopF_spec (T F : Finset (Fin Φ.m)) (wl : List (Fin Φ.n)) (u : St)
    (hC : Ctx Φ T F wl u) (hV : ∀ c ∈ T ∪ F, Φ.scope c ⊆ wl.toFinset)
    (hr : RangeA Φ wl (u.arr AVAL) wl.length) (hbig : (Φ.m + Φ.n + 4) ^ 4 < 2 ^ W)
    (h20 : u.loc 20 = 1) :
    ∃ t, Exec Φ W procsHL
      (forUp 21 VNF (seqs [.aload 22 AF1 21, writeQHL 22, .query 23 22 VZ,
        ifZero 23 (.lit 20 0) .skip])) u t ∧
      t.loc 20 = (if Φ.SatAll F (sigA Φ wl (u.arr AVAL)) then 1 else 0) ∧ t.arr = u.arr ∧
      (∀ i, i ≠ 20 → (i < 21 ∨ 31 < i) → t.loc i = u.loc i) ∧ t.depth = u.depth ∧
      t.oracle = u.oracle + F.card ∧ t.ops ≤ u.ops + 2 + F.card * (10 + 7 * Φ.kmax) := by
  set σ := sigA Φ wl (u.arr AVAL) with hσ
  have hFm : F.card ≤ Φ.m := by simpa using Finset.card_le_univ F
  have hFl : (F.sort (· ≤ ·)).length = F.card := Finset.length_sort _
  obtain ⟨tF, hPF, eF⟩ := forUp_rule (Φ := Φ) (W := W) (i := 21) (n := VNF)
    (body := seqs [.aload 22 AF1 21, writeQHL 22, .query 23 22 VZ, ifZero 23 (.lit 20 0) .skip])
    (by decide) (by decide) F.card (small_lt hbig _ (by omega))
    (fun k t => t.loc 21 = k ∧ t.loc VNF = F.card ∧ t.arr = u.arr ∧
      (∀ i, i ≠ 20 → (i < 21 ∨ 31 < i) → t.loc i = u.loc i) ∧ t.depth = u.depth ∧
      t.oracle = u.oracle + k ∧ t.ops ≤ u.ops + 1 + k * (9 + 7 * Φ.kmax) ∧
      t.loc 20 = (if ∀ j (hj : j < (F.sort (· ≤ ·)).length), j < k →
        Φ.Sat ((F.sort (· ≤ ·))[j]) σ then 1 else 0))
    u
    (by
      refine ⟨by simp, ?_, by simp, ?_, by simp, by simp, by simp, ?_⟩
      · simp +decide; exact hC.nf
      · intro i h1 h2
        simp only [setLoc_loc, tick_loc]
        rw [Function.update_of_ne (by omega)]
      · simp +decide [h20])
    (fun k t _ hP => ⟨hP.1, hP.2.1⟩)
    (by
      intro k hk t hP
      obtain ⟨h21, hnf, harr, hloc, hdep, hor, hops, h20⟩ := hP
      have hCt : Ctx Φ T F wl t := Ctx.of hC (fun j _ => by rw [harr])
        (fun i h1 h2 _ => hloc i (by omega) (by omega))
      have hAV : t.arr AVAL = u.arr AVAL := by rw [harr]
      apply chk_prefix T F wl AF1 (by decide) (by decide) F t hCt hCt.lf
        (fun c hc => hV c (Finset.mem_union_right _ hc)) k (by omega) h21
        (by rw [hAV]; exact hr) hbig
      intro v hva hvl hv23 hvd hvo hvops
      rw [hAV, ← hσ] at hv23
      have hvVO : v.loc VO = 1 := by
        rw [hvl VO (by decide) (by decide) (by decide), hloc VO (by decide) (by decide)]; exact hC.o
      have key := forall_lt_succ (by omega : k < (F.sort (· ≤ ·)).length)
        (fun j hj => Φ.Sat ((F.sort (· ≤ ·))[j]) σ)
      by_cases hsat : Φ.Sat ((F.sort (· ≤ ·))[k]) σ
      · rw [if_pos hsat] at hv23
        refine ⟨_, Exec.iteF 23 VO _ _ v v (by decide) (by decide)
          (by rw [hv23, hvVO]; decide) (Exec.skip v), ?_, ?_, ?_⟩
        · simp [hvl 21 (by decide) (by decide) (by decide), h21]
        · simp [hvVO]
        · refine ⟨by simp, ?_, by simp [hva, harr], ?_, by simp [hvd, hdep], ?_, ?_, ?_⟩
          · simp +decide; rw [hvl VNF (by decide) (by decide) (by decide), hnf]
          · intro i h1 h2
            simp only [setLoc_loc, tick_loc]
            rw [Function.update_of_ne (by omega), hvl i (by omega) (by omega) (by omega), hloc i h1 (by omega)]
          · simp [hvo, hor]; push_cast; ring
          · simp; nlinarith
          · simp only [setLoc_loc, tick_loc]
            rw [Function.update_of_ne (by decide), hvl 20 (by decide) (by decide) (by decide), h20]
            simp only [key, hsat, and_true]
      · rw [if_neg hsat] at hv23
        refine ⟨_, Exec.iteT 23 VO _ _ v _ (by decide) (by decide)
          (by rw [hv23, hvVO]; decide) (Exec.lit 20 0 v (by decide) (by simp [bl])), ?_, ?_, ?_⟩
        · simp +decide [hvl 21 (by decide) (by decide) (by decide), h21]
        · simp +decide [hvVO]
        · refine ⟨by simp, ?_, by simp [hva, harr], ?_, by simp [hvd, hdep], ?_, ?_, ?_⟩
          · simp +decide; rw [hvl VNF (by decide) (by decide) (by decide), hnf]
          · intro i h1 h2
            simp only [setLoc_loc, tick_loc]
            rw [Function.update_of_ne (by omega), Function.update_of_ne h1, hvl i (by omega) (by omega) (by omega),
              hloc i h1 (by omega)]
          · simp [hvo, hor]; push_cast; ring
          · simp; nlinarith
          · simp only [setLoc_loc, tick_loc]
            rw [Function.update_of_ne (by decide), Function.update_self]
            simp only [key, hsat, and_false, if_false])
  obtain ⟨h21F, hnfF, harrF, hlocF, hdepF, horF, hopsF, h20F⟩ := hPF
  have hsatF : (∀ j (hj : j < (F.sort (· ≤ ·)).length), j < F.card →
      Φ.Sat ((F.sort (· ≤ ·))[j]) σ) ↔ Φ.SatAll F σ := all_sorted F (fun c => Φ.Sat c σ)
  simp only [hsatF] at h20F
  refine ⟨_, eF, h20F, harrF, hlocF, hdepF, horF, ?_⟩
  simp only; nlinarith
theorem loopT_spec (T F : Finset (Fin Φ.m)) (wl : List (Fin Φ.n)) (u : St)
    (hC : Ctx Φ T F wl u) (hV : ∀ c ∈ T ∪ F, Φ.scope c ⊆ wl.toFinset)
    (hr : RangeA Φ wl (u.arr AVAL) wl.length) (hbig : (Φ.m + Φ.n + 4) ^ 4 < 2 ^ W)
    (h24 : u.loc 24 = 1) :
    ∃ t, Exec Φ W procsHL
      (forUp 21 VNT (seqs [.aload 22 ATL 21, writeQHL 22, .query 23 22 VZ,
        ifPos 23 (.lit 24 0) .skip])) u t ∧
      t.loc 24 = (if Φ.ViolAll T (sigA Φ wl (u.arr AVAL)) then 1 else 0) ∧ t.arr = u.arr ∧
      (∀ i, i ≠ 24 → (i < 21 ∨ 31 < i) → t.loc i = u.loc i) ∧ t.depth = u.depth ∧
      t.oracle = u.oracle + T.card ∧ t.ops ≤ u.ops + 2 + T.card * (10 + 7 * Φ.kmax) := by
  set σ := sigA Φ wl (u.arr AVAL) with hσ
  have hTm : T.card ≤ Φ.m := by simpa using Finset.card_le_univ T
  have hTl : (T.sort (· ≤ ·)).length = T.card := Finset.length_sort _
  obtain ⟨tT, hPT, eT⟩ := forUp_rule (Φ := Φ) (W := W) (i := 21) (n := VNT)
    (body := seqs [.aload 22 ATL 21, writeQHL 22, .query 23 22 VZ, ifPos 23 (.lit 24 0) .skip])
    (by decide) (by decide) T.card (small_lt hbig _ (by omega))
    (fun k t => t.loc 21 = k ∧ t.loc VNT = T.card ∧ t.arr = u.arr ∧
      (∀ i, i ≠ 24 → (i < 21 ∨ 31 < i) → t.loc i = u.loc i) ∧ t.depth = u.depth ∧
      t.oracle = u.oracle + k ∧ t.ops ≤ u.ops + 1 + k * (9 + 7 * Φ.kmax) ∧
      t.loc 24 = (if ∀ j (hj : j < (T.sort (· ≤ ·)).length), j < k →
        ¬ Φ.Sat ((T.sort (· ≤ ·))[j]) σ then 1 else 0))
    u
    (by
      refine ⟨by simp, ?_, by simp, ?_, by simp, by simp, by simp, ?_⟩
      · simp +decide; exact hC.nt
      · intro i h1 h2
        simp only [setLoc_loc, tick_loc]
        rw [Function.update_of_ne (by omega)]
      · simp +decide [h24])
    (fun k t _ hP => ⟨hP.1, hP.2.1⟩)
    (by
      intro k hk t hP
      obtain ⟨h21, hnt, harr, hloc, hdep, hor, hops, h24⟩ := hP
      have hCt : Ctx Φ T F wl t := Ctx.of hC (fun j _ => by rw [harr])
        (fun i h1 h2 _ => hloc i (by omega) (by omega))
      have hAV : t.arr AVAL = u.arr AVAL := by rw [harr]
      apply chk_prefix T F wl ATL (by decide) (by decide) T t hCt hCt.lt
        (fun c hc => hV c (Finset.mem_union_left _ hc)) k (by omega) h21
        (by rw [hAV]; exact hr) hbig
      intro v hva hvl hv23 hvd hvo hvops
      rw [hAV, ← hσ] at hv23
      have hvVO : v.loc VO = 1 := by
        rw [hvl VO (by decide) (by decide) (by decide), hloc VO (by decide) (by decide)]; exact hC.o
      have hvVZ : v.loc VZ = 0 := by
        rw [hvl VZ (by decide) (by decide) (by decide), hloc VZ (by decide) (by decide)]; exact hC.z
      have key := forall_lt_succ (by omega : k < (T.sort (· ≤ ·)).length)
        (fun j hj => ¬ Φ.Sat ((T.sort (· ≤ ·))[j]) σ)
      by_cases hsat : Φ.Sat ((T.sort (· ≤ ·))[k]) σ
      · rw [if_pos hsat] at hv23
        refine ⟨_, Exec.iteT VZ 23 _ _ v _ (by decide) (by decide)
          (by rw [hv23, hvVZ]; decide) (Exec.lit 24 0 v (by decide) (by simp [bl])),
          ?_, ?_, ?_⟩
        · simp +decide [hvl 21 (by decide) (by decide) (by decide), h21]
        · simp +decide [hvVO]
        · refine ⟨by simp, ?_, by simp [hva, harr], ?_, by simp [hvd, hdep], ?_, ?_, ?_⟩
          · simp +decide; rw [hvl VNT (by decide) (by decide) (by decide), hnt]
          · intro i h1 h2
            simp only [setLoc_loc, tick_loc]
            rw [Function.update_of_ne (by omega), Function.update_of_ne h1, hvl i (by omega) (by omega) (by omega),
              hloc i h1 (by omega)]
          · simp [hvo, hor]; push_cast; ring
          · simp; nlinarith
          · simp only [setLoc_loc, tick_loc]
            rw [Function.update_of_ne (by decide), Function.update_self]
            simp only [key, hsat, not_true_eq_false, and_false, if_false]
      · rw [if_neg hsat] at hv23
        refine ⟨_, Exec.iteF VZ 23 _ _ v v (by decide) (by decide)
          (by rw [hv23, hvVZ]; decide) (Exec.skip v), ?_, ?_, ?_⟩
        · simp [hvl 21 (by decide) (by decide) (by decide), h21]
        · simp [hvVO]
        · refine ⟨by simp, ?_, by simp [hva, harr], ?_, by simp [hvd, hdep], ?_, ?_, ?_⟩
          · simp +decide; rw [hvl VNT (by decide) (by decide) (by decide), hnt]
          · intro i h1 h2
            simp only [setLoc_loc, tick_loc]
            rw [Function.update_of_ne (by omega), hvl i (by omega) (by omega) (by omega), hloc i h1 (by omega)]
          · simp [hvo, hor]; push_cast; ring
          · simp; nlinarith
          · simp only [setLoc_loc, tick_loc]
            rw [Function.update_of_ne (by decide), hvl 24 (by decide) (by decide) (by decide), h24]
            simp only [key, hsat, not_false_eq_true, and_true])
  obtain ⟨h21T, hntT, harrT, hlocT, hdepT, horT, hopsT, h24T⟩ := hPT
  have hvT : (∀ j (hj : j < (T.sort (· ≤ ·)).length), j < T.card →
      ¬ Φ.Sat ((T.sort (· ≤ ·))[j]) σ) ↔ Φ.ViolAll T σ := all_sorted T (fun c => ¬ Φ.Sat c σ)
  simp only [hvT] at h24T
  refine ⟨_, eT, h24T, harrT, hlocT, hdepT, horT, ?_⟩
  simp only; nlinarith
theorem eval_spec (T F : Finset (Fin Φ.m)) (wl : List (Fin Φ.n)) (s : St)
    (hC : Ctx Φ T F wl s) (hV : ∀ c ∈ T ∪ F, Φ.scope c ⊆ wl.toFinset)
    (hr : RangeA Φ wl (s.arr AVAL) wl.length) (hbig : (Φ.m + Φ.n + 4) ^ 4 < 2 ^ W)
    (hR0 : 0 ≤ s.loc R0)
    (hR0' : Φ.ViolAll T (sigA Φ wl (s.arr AVAL)) ∧ Φ.SatAll F (sigA Φ wl (s.arr AVAL)) →
      s.loc R0 + 1 < 2 ^ W)
    (hR1 : 0 ≤ s.loc R1) (hR1' : Φ.SatAll F (sigA Φ wl (s.arr AVAL)) → s.loc R1 + 1 < 2 ^ W) :
    ∃ s', Exec Φ W procsHL evalHL s s' ∧
      s'.loc R1 = s.loc R1 + (if Φ.SatAll F (sigA Φ wl (s.arr AVAL)) then 1 else 0) ∧
      s'.loc R0 = s.loc R0 + (if Φ.ViolAll T (sigA Φ wl (s.arr AVAL)) ∧
        Φ.SatAll F (sigA Φ wl (s.arr AVAL)) then 1 else 0) ∧
      s'.arr = s.arr ∧ (∀ i, 2 ≤ i → (i < 20 ∨ 31 < i) → s'.loc i = s.loc i) ∧
      s'.depth = s.depth ∧ s'.oracle ≤ s.oracle + (T.card + F.card) ∧
      s'.ops ≤ s.ops + 10 + (T.card + F.card) * (10 + 7 * Φ.kmax) := by
  set σ := sigA Φ wl (s.arr AVAL) with hσ
  have e20 := Exec.lit (Φ := Φ) (W := W) (procs := procsHL) 20 1 s (by decide) (bl_one hbig)
  have hC0 : Ctx Φ T F wl ((s.setLoc 20 1).tick) := Ctx.of hC (fun _ _ => rfl)
    (fun i h1 h2 _ => by simp only [setLoc_loc, tick_loc]; rw [Function.update_of_ne (by omega)])
  obtain ⟨tF, eF, h20F, harrF, hlocF, hdepF, horF, hopsF⟩ :=
    loopF_spec (W := W) T F wl _ hC0 hV (by simpa using hr) hbig (by simp)
  simp only [setLoc_arr, tick_arr, setLoc_loc, tick_loc, setLoc_depth, tick_depth,
    setLoc_oracle, tick_oracle, setLoc_ops, tick_ops, ← hσ] at h20F harrF hlocF hdepF horF hopsF
  have hlocF' : ∀ i, i ≠ 20 → (i < 21 ∨ 31 < i) → tF.loc i = s.loc i := by
    intro i h1 h2; rw [hlocF i h1 h2, Function.update_of_ne h1]
  have hCF : Ctx Φ T F wl tF := Ctx.of hC (fun j _ => by rw [harrF])
    (fun i h1 h2 _ => hlocF' i (by omega) (by omega))
  have hVZF : tF.loc VZ = 0 := hCF.z
  have hVOF : tF.loc VO = 1 := hCF.o
  have hR1F : tF.loc R1 = s.loc R1 := hlocF' R1 (by decide) (by decide)
  have hR0F : tF.loc R0 = s.loc R0 := hlocF' R0 (by decide) (by decide)
  by_cases hF : Φ.SatAll F σ
  · rw [if_pos hF] at h20F
    have e1 := Exec.add (Φ := Φ) (W := W) (procs := procsHL) R1 R1 VO tF (by decide)
      (by decide) (by decide) (by rw [hR1F, hVOF]; exact bl_nonneg_lt (by omega) (hR1' hF))
    have e2 := Exec.lit (Φ := Φ) (W := W) (procs := procsHL) 24 1
      ((tF.setLoc R1 (tF.loc R1 + tF.loc VO)).tick) (by decide) (bl_one hbig)
    set v0 := (((tF.setLoc R1 (tF.loc R1 + tF.loc VO)).tick).setLoc 24 1).tick with hv0
    have hv0loc : ∀ i, i ≠ 24 → i ≠ R1 → v0.loc i = tF.loc i := by
      intro i h1 h2; simp only [hv0, setLoc_loc, tick_loc]
      rw [Function.update_of_ne h1, Function.update_of_ne h2]
    have hCv : Ctx Φ T F wl v0 := Ctx.of hCF (fun _ _ => rfl)
      (fun i h1 h2 _ => hv0loc i (by omega) (by unfold R1; omega))
    obtain ⟨tT, eT, h24T, harrT, hlocT, hdepT, horT, hopsT⟩ :=
      loopT_spec (W := W) T F wl v0 hCv hV (by simp [hv0, harrF]; exact hr) hbig (by simp [hv0])
    have hAV : v0.arr AVAL = s.arr AVAL := by simp [hv0, harrF]
    rw [hAV, ← hσ] at h24T
    have hR0T : tT.loc R0 = s.loc R0 := by
      rw [hlocT R0 (by decide) (by decide), hv0loc R0 (by decide) (by decide), hR0F]
    have hR1T : tT.loc R1 = s.loc R1 + 1 := by
      rw [hlocT R1 (by decide) (by decide)]; simp only [hv0, setLoc_loc, tick_loc]
      rw [Function.update_of_ne (by decide), Function.update_self, hR1F, hVOF]
    have hVZT : tT.loc VZ = 0 := by
      rw [hlocT VZ (by decide) (by decide), hv0loc VZ (by decide) (by decide)]; exact hVZF
    have hVOT : tT.loc VO = 1 := by
      rw [hlocT VO (by decide) (by decide), hv0loc VO (by decide) (by decide)]; exact hVOF
    have hlocT' : ∀ i, 2 ≤ i → (i < 20 ∨ 31 < i) → tT.loc i = s.loc i := by
      intro i h1 h2
      rw [hlocT i (by omega) (by omega), hv0loc i (by omega) (by unfold R1; omega),
        hlocF' i (by omega) (by omega)]
    obtain ⟨tE, eE, hE0, hE1, hEarr, hEloc, hEdep, hEor, hEops⟩ :
        ∃ tE, Exec Φ W procsHL (ifPos 24 (inc R0) .skip) tT tE ∧
          tE.loc R0 = s.loc R0 + (if Φ.ViolAll T σ then 1 else 0) ∧
          tE.loc R1 = s.loc R1 + 1 ∧ tE.arr = tT.arr ∧
          (∀ i, 2 ≤ i → (i < 20 ∨ 31 < i) → tE.loc i = s.loc i) ∧ tE.depth = tT.depth ∧
          tE.oracle = tT.oracle ∧ tE.ops ≤ tT.ops + 2 := by
      by_cases hvT : Φ.ViolAll T σ
      · rw [if_pos hvT] at h24T
        refine ⟨_, Exec.iteT VZ 24 _ _ tT _ (by decide) (by decide)
          (by rw [h24T, hVZT]; decide)
          (Exec.add R0 R0 VO tT (by decide) (by decide) (by decide)
            (by rw [hR0T, hVOT]; exact bl_nonneg_lt (by omega) (hR0' ⟨hvT, hF⟩))),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hR0T, hVOT, hvT]
        · simp only [tick_loc, setLoc_loc]
          rw [Function.update_of_ne (by decide), hR1T]
        · simp
        · intro i h1 h2
          simp only [tick_loc, setLoc_loc]
          rw [Function.update_of_ne (by unfold R0; omega)]
          exact hlocT' i h1 h2
        · simp
        · simp
        · simp
      · rw [if_neg hvT] at h24T
        refine ⟨_, Exec.iteF VZ 24 _ _ tT tT (by decide) (by decide)
          (by rw [h24T, hVZT]; decide) (Exec.skip _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hR0T, hvT]
        · simp [hR1T]
        · simp
        · intro i h1 h2; simp only [tick_loc]; exact hlocT' i h1 h2
        · simp
        · simp
        · simp
    have eX := seq_assoc (Exec.seq _ _ _ _ _ (Exec.seq _ _ _ _ _ e1 e2) (Exec.seq _ _ _ _ _ eT eE))
    refine ⟨_, Exec.seq _ _ _ _ _ e20 (Exec.seq _ _ _ _ _ eF
      (Exec.iteT VZ 20 _ _ tF _ (by decide) (by decide)
        (by rw [h20F, hVZF]; decide) eX)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hE1, hF]
    · simp [hE0, hF]
    · simp [hEarr, harrT, hv0, harrF]
    · intro i h1 h2; simp [hEloc i h1 h2]
    · simp [hEdep, hdepT, hv0, hdepF]
    · simp [hEor, horT, hv0, horF]; omega
    · simp [hv0] at hopsT
      simp only [tick_ops]; nlinarith
  · rw [if_neg hF] at h20F
    refine ⟨_, Exec.seq _ _ _ _ _ e20 (Exec.seq _ _ _ _ _ eF
      (Exec.iteF VZ 20 _ _ tF tF (by decide) (by decide)
        (by rw [h20F, hVZF]; decide) (Exec.skip _))),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hR1F, hF]
    · simp [hR0F, hF]
    · simp [harrF]
    · intro i h1 h2
      simp only [tick_loc]
      exact hlocF' i (by omega) (by omega)
    · simp [hdepF]
    · simp [horF]
    · simp only [tick_ops]; nlinarith
theorem drop_prod_succ (wl : List (Fin Φ.n)) (i : ℕ) (hi : i < wl.length) :
    ((wl.drop i).map Φ.q).prod = Φ.q (wl[i]'hi) * ((wl.drop (i + 1)).map Φ.q).prod := by
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.prod_cons]
theorem drop_prod_pos (wl : List (Fin Φ.n)) (i : ℕ) : 0 < ((wl.drop i).map Φ.q).prod := by
  apply List.prod_pos
  intro a ha
  obtain ⟨v, _, rfl⟩ := List.mem_map.1 ha
  have := Φ.two_le_q v; omega
noncomputable def cntN (T F : Finset (Fin Φ.m)) (wl : List (Fin Φ.n)) (i : ℕ) (b : ℕ → ℤ) : ℕ :=
  (NsetP Φ wl (fun σ => Φ.ViolAll T σ ∧ Φ.SatAll F σ) i b).card
noncomputable def cntD (F : Finset (Fin Φ.m)) (wl : List (Fin Φ.n)) (i : ℕ) (b : ℕ → ℤ) : ℕ :=
  (NsetP Φ wl (Φ.SatAll F) i b).card
def asgCost (wl : List (Fin Φ.n)) (i : ℕ) : ℕ :=
  ((wl.drop i).map Φ.q).prod * (11 + Φ.m * (10 + 7 * Φ.kmax) + 12 * (wl.length - i))
def asgOr (wl : List (Fin Φ.n)) (i : ℕ) : ℕ := ((wl.drop i).map Φ.q).prod * Φ.m
theorem asgCost_succ (wl : List (Fin Φ.n)) (i : ℕ) (hi : i < wl.length) :
    asgCost wl i = Φ.q (wl[i]'hi) * asgCost wl (i + 1) +
      12 * (Φ.q (wl[i]'hi) * ((wl.drop (i + 1)).map Φ.q).prod) := by
  unfold asgCost
  rw [drop_prod_succ wl i hi]
  have : wl.length - i = wl.length - (i + 1) + 1 := by omega
  rw [this]; ring
theorem asgOr_succ (wl : List (Fin Φ.n)) (i : ℕ) (hi : i < wl.length) :
    asgOr wl i = Φ.q (wl[i]'hi) * asgOr wl (i + 1) := by
  unfold asgOr; rw [drop_prod_succ wl i hi]; ring
def AsgSpec (T F : Finset (Fin Φ.m)) (wl : List (Fin Φ.n)) (W i : ℕ) : Prop :=
  ∀ s : St, i ≤ wl.length → Ctx Φ T F wl s → s.loc VIDX = i →
    RangeA Φ wl (s.arr AVAL) i → 0 ≤ s.loc R0 → 0 ≤ s.loc R1 →
    s.loc R0 + cntN T F wl i (s.arr AVAL) < 2 ^ W →
    s.loc R1 + cntD F wl i (s.arr AVAL) < 2 ^ W →
    s.depth + (wl.length - i) + 1 < 2 ^ W →
    ∃ s', Exec Φ W procsHL (.call PASSIGN) s s' ∧
      s'.loc R0 = s.loc R0 + cntN T F wl i (s.arr AVAL) ∧
      s'.loc R1 = s.loc R1 + cntD F wl i (s.arr AVAL) ∧
      (∀ j, j ≠ AVAL → s'.arr j = s.arr j) ∧ (∀ j < i, s'.arr AVAL j = s.arr AVAL j) ∧
      (∀ l, NR ≤ l → s'.loc l = s.loc l) ∧ s'.depth = s.depth ∧
      s'.ops ≤ s.ops + 1 + asgCost wl i ∧ s'.oracle ≤ s.oracle + asgOr wl i
theorem assign_leaf (T F : Finset (Fin Φ.m)) (wl : List (Fin Φ.n))
    (hV : ∀ c ∈ T ∪ F, Φ.scope c ⊆ wl.toFinset) (hTF : T.card + F.card ≤ Φ.m)
    (hbig : (Φ.m + Φ.n + 4) ^ 4 < 2 ^ W) : AsgSpec T F wl W wl.length := by
  intro s _ hC hidx hr hR0 hR1 hR0' hR1' hdep
  have hproc : procsHL[PASSIGN]? = some assignHL := rfl
  have hC1 : Ctx Φ T F wl { s with depth := s.depth + 1 } :=
    Ctx.of hC (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  have hr' : ∀ j (hj : j < wl.length), 0 ≤ s.arr AVAL j ∧ s.arr AVAL j < Φ.q (wl[j]'hj) :=
    fun j hj => hr j hj hj
  have hcN : cntN T F wl wl.length (s.arr AVAL) = _ :=
    NsetP_len Φ wl (fun σ => Φ.ViolAll T σ ∧ Φ.SatAll F σ) (s.arr AVAL) hr'
  have hcD : cntD F wl wl.length (s.arr AVAL) = _ :=
    NsetP_len Φ wl (Φ.SatAll F) (s.arr AVAL) hr'
  obtain ⟨t, eE, hE1, hE0, hEarr, hEloc, hEdep, hEor, hEops⟩ :=
    eval_spec (W := W) T F wl { s with depth := s.depth + 1 } hC1 hV hr hbig hR0
      (fun h => by
        have : cntN T F wl wl.length (s.arr AVAL) = 1 := by rw [hcN]; exact if_pos h
        rw [this] at hR0'; exact_mod_cast hR0')
      hR1
      (fun h => by
        have : cntD F wl wl.length (s.arr AVAL) = 1 := by rw [hcD]; exact if_pos h
        rw [this] at hR1'; exact_mod_cast hR1')
  have hcond : ¬ ({ s with depth := s.depth + 1 } : St).loc VIDX <
      ({ s with depth := s.depth + 1 } : St).loc VNW := by
    show ¬ s.loc VIDX < s.loc VNW; rw [hidx, hC.nw]; exact lt_irrefl _
  refine ⟨_, Exec.call PASSIGN assignHL s t.tick hproc (by omega)
    (Exec.iteF VIDX VNW _ _ _ t (by decide) (by decide) hcond eE), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [retSt_loc, if_pos (by decide)]
    simp only [tick_loc, hE0, hcN]
    unfold sigA
    split_ifs <;> simp
  · rw [retSt_loc, if_pos (by decide)]
    simp only [tick_loc, hE1, hcD]
    unfold sigA
    split_ifs <;> simp
  · intro j _; simp [hEarr]
  · intro j _; simp [hEarr]
  · intro l hl; rw [retSt_loc, if_neg (by omega)]
  · simp
  · simp only [retSt_ops, tick_ops, asgCost, List.drop_length, List.map_nil, List.prod_nil,
      one_mul, Nat.sub_self, mul_zero, add_zero]
    have : (T.card + F.card) * (10 + 7 * Φ.kmax) ≤ Φ.m * (10 + 7 * Φ.kmax) :=
      Nat.mul_le_mul_right _ hTF
    simp only at hEops; omega
  · simp only [retSt_oracle, tick_oracle, asgOr, List.drop_length, List.map_nil, List.prod_nil,
      one_mul]
    simp only at hEor; omega
def AsgInv (T F : Finset (Fin Φ.m)) (wl : List (Fin Φ.n)) (s : St) (i qi x : ℕ) (t : St) :
    Prop :=
  t.loc 19 = x ∧ t.loc 18 = qi ∧ t.loc VIDX = i ∧
  (∀ l, 4 ≤ l → l < 17 → l ≠ VIDX → t.loc l = s.loc l) ∧
  (∀ j, j ≠ AVAL → t.arr j = s.arr j) ∧ (∀ j < i, t.arr AVAL j = s.arr AVAL j) ∧
  t.depth = s.depth + 1 ∧
  t.loc R0 = s.loc R0 +
    ((∑ y ∈ Finset.range x, cntN T F wl (i + 1) (Function.update (s.arr AVAL) i (y : ℤ)) : ℕ) : ℤ) ∧
  t.loc R1 = s.loc R1 +
    ((∑ y ∈ Finset.range x, cntD F wl (i + 1) (Function.update (s.arr AVAL) i (y : ℤ)) : ℕ) : ℤ) ∧
  t.ops ≤ s.ops + 3 + x * (5 + asgCost wl (i + 1)) ∧
  t.oracle ≤ s.oracle + x * asgOr wl (i + 1)
theorem assign_iter (T F : Finset (Fin Φ.m)) (wl : List (Fin Φ.n))
    (hbig : (Φ.m + Φ.n + 4) ^ 4 < 2 ^ W) (hlen : wl.length ≤ Φ.n)
    (i : ℕ) (hi : i < wl.length) (IH : AsgSpec T F wl W (i + 1)) (s : St)
    (hC : Ctx Φ T F wl s) (hr : RangeA Φ wl (s.arr AVAL) i)
    (hR0 : 0 ≤ s.loc R0) (hR1 : 0 ≤ s.loc R1)
    (hR0' : s.loc R0 + cntN T F wl i (s.arr AVAL) < 2 ^ W)
    (hR1' : s.loc R1 + cntD F wl i (s.arr AVAL) < 2 ^ W)
    (hdep : s.depth + (wl.length - i) + 1 < 2 ^ W)
    (x : ℕ) (hx : x < Φ.q (wl[i]'hi)) (t : St)
    (hP : AsgInv T F wl s i (Φ.q (wl[i]'hi)) x t) :
    ∃ t', Exec Φ W procsHL (seqs [.astore AVAL VIDX 19, inc VIDX, .call PASSIGN,
        .sub VIDX VIDX VO]) t t' ∧ t'.loc 19 = x ∧ t'.loc VO = 1 ∧
      AsgInv T F wl s i (Φ.q (wl[i]'hi)) (x + 1) ((t'.setLoc 19 ((x : ℤ) + 1)).tick) := by
  obtain ⟨h19, h18, hvidx, hloc, harr, havl, hdept, hR0t, hR1t, hopst, hort⟩ := hP
  have splitN : cntN T F wl i (s.arr AVAL) = ∑ y ∈ Finset.range (Φ.q (wl[i]'hi)),
      cntN T F wl (i + 1) (Function.update (s.arr AVAL) i (y : ℤ)) :=
    NsetP_split Φ wl _ i hi _
  have splitD : cntD F wl i (s.arr AVAL) = ∑ y ∈ Finset.range (Φ.q (wl[i]'hi)),
      cntD F wl (i + 1) (Function.update (s.arr AVAL) i (y : ℤ)) :=
    NsetP_split Φ wl _ i hi _
  have hVOt : t.loc VO = 1 := by
    rw [hloc VO (by decide) (by decide) (by decide)]; exact hC.o
  have ei1 := Exec.astore (Φ := Φ) (W := W) (procs := procsHL) AVAL VIDX 19 t
    (by decide) (by decide) (by decide) (by decide) (by rw [hvidx]; positivity)
  have hb2 : bl (((t.setArr AVAL (t.loc VIDX).toNat (t.loc 19)).tick).loc VIDX +
      ((t.setArr AVAL (t.loc VIDX).toNat (t.loc 19)).tick).loc VO) ≤ W := by
    show bl (t.loc VIDX + t.loc VO) ≤ W
    rw [hvidx, hVOt]
    have := small_lt hbig (i + 1) (by omega)
    exact bl_nonneg_lt (by positivity) (by exact_mod_cast this)
  have ei2 := Exec.add (Φ := Φ) (W := W) (procs := procsHL) VIDX VIDX VO
    ((t.setArr AVAL (t.loc VIDX).toNat (t.loc 19)).tick) (by decide) (by decide) (by decide) hb2
  obtain ⟨t2, e12, h2arr, h2av, h2loc, h2vidx, h2dep, h2ops, h2or⟩ :
      ∃ t2, Exec Φ W procsHL (.seq (.astore AVAL VIDX 19) (inc VIDX)) t t2 ∧
        (∀ j, j ≠ AVAL → t2.arr j = s.arr j) ∧
        t2.arr AVAL = Function.update (t.arr AVAL) i (x : ℤ) ∧
        (∀ l, l ≠ VIDX → t2.loc l = t.loc l) ∧ t2.loc VIDX = i + 1 ∧
        t2.depth = s.depth + 1 ∧ t2.ops = t.ops + 2 ∧ t2.oracle = t.oracle := by
    refine ⟨_, Exec.seq _ _ _ _ _ ei1 ei2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj; simp [Function.update_of_ne hj, harr j hj]
    · simp [hvidx, h19]
    · intro l hl; simp only [setLoc_loc, tick_loc, setArr_loc]; rw [Function.update_of_ne hl]
    · simp [hvidx, hVOt]
    · simp [hdept]
    · simp
    · simp
  have h2avl : ∀ j < i + 1, t2.arr AVAL j = Function.update (s.arr AVAL) i (x : ℤ) j := by
    intro j hj
    rw [h2av]
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]; exact havl j (by omega)
  have hC2 : Ctx Φ T F wl t2 := Ctx.of hC h2arr (fun l h1 h2 h3 => by
    rw [h2loc l h3]; exact hloc l h1 h2 h3)
  have hcongN : cntN T F wl (i + 1) (t2.arr AVAL) =
      cntN T F wl (i + 1) (Function.update (s.arr AVAL) i (x : ℤ)) := by
    unfold cntN; rw [NsetP_congr Φ wl _ _ _ _ h2avl]
  have hcongD : cntD F wl (i + 1) (t2.arr AVAL) =
      cntD F wl (i + 1) (Function.update (s.arr AVAL) i (x : ℤ)) := by
    unfold cntD; rw [NsetP_congr Φ wl _ _ _ _ h2avl]
  have hsumN : ∑ y ∈ Finset.range (x + 1),
      cntN T F wl (i + 1) (Function.update (s.arr AVAL) i (y : ℤ)) ≤
        cntN T F wl i (s.arr AVAL) := by
    rw [splitN]
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
  have hsumD : ∑ y ∈ Finset.range (x + 1),
      cntD F wl (i + 1) (Function.update (s.arr AVAL) i (y : ℤ)) ≤
        cntD F wl i (s.arr AVAL) := by
    rw [splitD]
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
  rw [Finset.sum_range_succ] at hsumN hsumD
  have hR0t2 : t2.loc R0 = t.loc R0 := h2loc R0 (by decide)
  have hR1t2 : t2.loc R1 = t.loc R1 := h2loc R1 (by decide)
  have hsum0 : (0 : ℤ) ≤ ((∑ y ∈ Finset.range x,
      cntN T F wl (i + 1) (Function.update (s.arr AVAL) i (y : ℤ)) : ℕ) : ℤ) := by positivity
  have hsum1 : (0 : ℤ) ≤ ((∑ y ∈ Finset.range x,
      cntD F wl (i + 1) (Function.update (s.arr AVAL) i (y : ℤ)) : ℕ) : ℤ) := by positivity
  obtain ⟨u, eu, hu0, hu1, huarr, huav, huloc, hudep, huops, huor⟩ :=
    IH t2 (by omega) hC2 h2vidx
      (by
        intro j hj hji
        rw [h2avl j hji]
        by_cases hjj : j = i
        · subst hjj; simp; omega
        · rw [Function.update_of_ne hjj]; exact hr j hj (by omega))
      (by rw [hR0t2, hR0t]; linarith) (by rw [hR1t2, hR1t]; linarith)
      (by
        rw [hR0t2, hR0t, hcongN]
        have h' := (Nat.cast_le (α := ℤ)).2 hsumN
        push_cast at h' ⊢
        linarith)
      (by
        rw [hR1t2, hR1t, hcongD]
        have h' := (Nat.cast_le (α := ℤ)).2 hsumD
        push_cast at h' ⊢
        linarith)
      (by rw [h2dep]; omega)
  have huVIDX : u.loc VIDX = i + 1 := by rw [huloc VIDX (by decide), h2vidx]
  have huVO : u.loc VO = 1 := by
    rw [huloc VO (by decide), h2loc VO (by decide)]; exact hVOt
  have ei4 := Exec.sub (Φ := Φ) (W := W) (procs := procsHL) VIDX VIDX VO u (by decide)
    (by decide) (by decide) (by
      rw [huVIDX, huVO]; simp only [add_sub_cancel_right]
      exact bl_nonneg_lt (by positivity) (small_lt hbig i (by omega)))
  refine ⟨_, seq_assoc (Exec.seq _ _ _ _ _ e12 (Exec.seq _ _ _ _ _ eu ei4)), ?_, ?_, ?_⟩
  · simp only [setLoc_loc, tick_loc]
    rw [Function.update_of_ne (by decide), huloc 19 (by decide), h2loc 19 (by decide), h19]
  · simp only [setLoc_loc, tick_loc]
    rw [Function.update_of_ne (by decide)]; exact huVO
  · refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [setLoc_loc, tick_loc]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        huloc 18 (by decide), h2loc 18 (by decide), h18]
    · simp only [setLoc_loc, tick_loc]
      rw [Function.update_of_ne (by decide), Function.update_self, huVIDX, huVO]; ring
    · intro l h1 h2 h3
      simp only [setLoc_loc, tick_loc]
      rw [Function.update_of_ne (by omega), Function.update_of_ne h3,
        huloc l (by unfold NR; omega), h2loc l h3]
      exact hloc l h1 h2 h3
    · intro j hj; simp only [setLoc_arr, tick_arr]; rw [huarr j hj]; exact h2arr j hj
    · intro j hj; simp only [setLoc_arr, tick_arr]
      rw [huav j (by omega), h2avl j (by omega), Function.update_of_ne (by omega)]
    · simp only [setLoc_depth, tick_depth]; rw [hudep, h2dep]
    · simp only [setLoc_loc, tick_loc]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hu0, hR0t2,
        hR0t, Finset.sum_range_succ, hcongN]
      push_cast; ring
    · simp only [setLoc_loc, tick_loc]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hu1, hR1t2,
        hR1t, Finset.sum_range_succ, hcongD]
      push_cast; ring
    · simp only [setLoc_ops, tick_ops]
      have e : (x + 1) * (5 + asgCost wl (i + 1)) = x * (5 + asgCost wl (i + 1)) + 5 +
        asgCost wl (i + 1) := by ring
      rw [e]; omega
    · simp only [setLoc_oracle, tick_oracle]
      have e : (x + 1) * asgOr wl (i + 1) = x * asgOr wl (i + 1) + asgOr wl (i + 1) := by ring
      rw [e]; omega
theorem assign_step (T F : Finset (Fin Φ.m)) (wl : List (Fin Φ.n))
    (hbig : (Φ.m + Φ.n + 4) ^ 4 < 2 ^ W) (hqm : Φ.qmax < 2 ^ W) (hlen : wl.length ≤ Φ.n)
    (i : ℕ) (hi : i < wl.length) (IH : AsgSpec T F wl W (i + 1)) : AsgSpec T F wl W i := by
  intro s _ hC hidx hr hR0 hR1 hR0' hR1' hdep
  have hproc : procsHL[PASSIGN]? = some assignHL := rfl
  have hqi2 : 2 ≤ Φ.q (wl[i]'hi) := Φ.two_le_q _
  have hqiW : ((Φ.q (wl[i]'hi) : ℕ) : ℤ) < 2 ^ W := by
    have := q_le_qmax (Φ := Φ) (wl[i]'hi)
    have h : Φ.q (wl[i]'hi) < 2 ^ W := by omega
    exact_mod_cast h
  obtain ⟨s3, e12, h3_18, h3loc, h3arr, h3dep, h3or, h3ops⟩ :
      ∃ s3, Exec Φ W procsHL (.seq (.aload 17 AWL VIDX) (.aload 18 AQ 17))
        { s with depth := s.depth + 1 } s3 ∧ s3.loc 18 = Φ.q (wl[i]'hi) ∧
        (∀ l, l ≠ 17 → l ≠ 18 → s3.loc l = s.loc l) ∧ s3.arr = s.arr ∧
        s3.depth = s.depth + 1 ∧ s3.oracle = s.oracle ∧ s3.ops = s.ops + 2 := by
    have hw : s.arr AWL i = ((wl[i]'hi).val : ℤ) := by
      rw [hC.lw i (by simpa using hi)]; simp
    refine ⟨_, Exec.seq _ _ _ _ _
      (Exec.aload 17 AWL VIDX _ (by decide) (by decide) (by decide) (by decide)
        (by show 0 ≤ s.loc VIDX; rw [hidx]; positivity))
      (Exec.aload 18 AQ 17 _ (by decide) (by decide) (by decide) (by decide) ?_),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hidx, hw]
    · simp [hidx, hw, hC.q]
    · intro l h1 h2
      simp only [setLoc_loc, tick_loc]
      rw [Function.update_of_ne h2, Function.update_of_ne h1]
    · simp
    · simp
    · simp
    · simp
  obtain ⟨tL, hPL, eL⟩ := forUp_rule (Φ := Φ) (W := W) (i := 19) (n := 18)
    (body := seqs [.astore AVAL VIDX 19, inc VIDX, .call PASSIGN, .sub VIDX VIDX VO])
    (by decide) (by decide) (Φ.q (wl[i]'hi)) hqiW
    (AsgInv T F wl s i (Φ.q (wl[i]'hi))) s3
    (by
      refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, by simp [h3dep], ?_, ?_, ?_, ?_⟩
      · simp only [setLoc_loc, tick_loc]; rw [Function.update_of_ne (by decide), h3_18]
      · simp only [setLoc_loc, tick_loc]
        rw [Function.update_of_ne (by decide), h3loc VIDX (by decide) (by decide), hidx]
      · intro l h1 h2 h3
        simp only [setLoc_loc, tick_loc]
        rw [Function.update_of_ne (by omega), h3loc l (by omega) (by omega)]
      · intro j _; simp [h3arr]
      · intro j _; simp [h3arr]
      · simp only [setLoc_loc, tick_loc]
        rw [Function.update_of_ne (by decide), h3loc R0 (by decide) (by decide)]; simp
      · simp only [setLoc_loc, tick_loc]
        rw [Function.update_of_ne (by decide), h3loc R1 (by decide) (by decide)]; simp
      · simp [h3ops]
      · simp [h3or])
    (fun x t _ hP => ⟨hP.1, hP.2.1⟩)
    (fun x hx t hP => assign_iter T F wl hbig hlen i hi IH s hC hr hR0 hR1 hR0' hR1' hdep x hx t hP)
  obtain ⟨h19, h18, hvidx, hloc, harr, havl, hdept, hR0t, hR1t, hopst, hort⟩ := hPL
  have hcond : ({ s with depth := s.depth + 1 } : St).loc VIDX <
      ({ s with depth := s.depth + 1 } : St).loc VNW := by
    show s.loc VIDX < s.loc VNW; rw [hidx, hC.nw]; exact_mod_cast hi
  have eB := seq_assoc (Exec.seq _ _ _ _ _ e12 eL)
  have splitN : cntN T F wl i (s.arr AVAL) = ∑ y ∈ Finset.range (Φ.q (wl[i]'hi)),
      cntN T F wl (i + 1) (Function.update (s.arr AVAL) i (y : ℤ)) :=
    NsetP_split Φ wl _ i hi _
  have splitD : cntD F wl i (s.arr AVAL) = ∑ y ∈ Finset.range (Φ.q (wl[i]'hi)),
      cntD F wl (i + 1) (Function.update (s.arr AVAL) i (y : ℤ)) :=
    NsetP_split Φ wl _ i hi _
  refine ⟨_, Exec.call PASSIGN assignHL s _ hproc (by omega)
    (Exec.iteT VIDX VNW _ _ _ _ (by decide) (by decide) hcond eB),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [retSt_loc, if_pos (by decide)]
    show tL.loc R0 = _
    rw [hR0t, splitN]
  · rw [retSt_loc, if_pos (by decide)]
    show tL.loc R1 = _
    rw [hR1t, splitD]
  · intro j hj; exact harr j hj
  · intro j hj; exact havl j hj
  · intro l hl; rw [retSt_loc, if_neg (by omega)]
  · simp
  · simp only [retSt_ops, tick_ops]
    rw [asgCost_succ wl i hi]
    have hP1 := drop_prod_pos wl (i + 1)
    have h1 : Φ.q (wl[i]'hi) ≤ Φ.q (wl[i]'hi) * ((wl.drop (i + 1)).map Φ.q).prod :=
      Nat.le_mul_of_pos_right _ hP1
    have e : Φ.q (wl[i]'hi) * (5 + asgCost wl (i + 1)) =
        5 * Φ.q (wl[i]'hi) + Φ.q (wl[i]'hi) * asgCost wl (i + 1) := by ring
    rw [e] at hopst
    omega
  · simp only [retSt_oracle, tick_oracle]
    rw [asgOr_succ wl i hi]
    exact hort
theorem assign_spec (T F : Finset (Fin Φ.m)) (wl : List (Fin Φ.n))
    (hV : ∀ c ∈ T ∪ F, Φ.scope c ⊆ wl.toFinset) (hTF : T.card + F.card ≤ Φ.m)
    (hbig : (Φ.m + Φ.n + 4) ^ 4 < 2 ^ W) (hqm : Φ.qmax < 2 ^ W) (hlen : wl.length ≤ Φ.n) :
    ∀ d i, wl.length - i = d → i ≤ wl.length → AsgSpec T F wl W i := by
  intro d
  induction d with
  | zero =>
    intro i hd hi
    have : i = wl.length := by omega
    subst this
    exact assign_leaf T F wl hV hTF hbig
  | succ d ih =>
    intro i hd hi
    exact assign_step T F wl hbig hqm hlen i (by omega) (ih (i + 1) (by omega) (by omega))
theorem big_of_cap {Lt : ℕ} (hcap : capBits Φ Lt ≤ W) :
    (Φ.m + Φ.n + 4) ^ 4 < 2 ^ W ∧ Φ.qmax < 2 ^ W := by
  have h1 : Nat.size (idxB Φ Lt) ≤ W := by unfold capBits at hcap; omega
  have h2 : Φ.qmax ≤ W := by
    unfold capBits at hcap
    have : Φ.qmax ≤ (Φ.m + Φ.n + 1) * (costMax Φ Lt + Φ.qmax + 2) := by nlinarith
    omega
  have hW : W < 2 ^ W := Nat.lt_two_pow_self
  constructor
  · have h3 : idxB Φ Lt < 2 ^ W :=
      lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) h1)
    have h4 : (Φ.m + Φ.n + 4) ^ 4 ≤ idxB Φ Lt := by
      unfold idxB; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  · omega
theorem count_core (Lt : ℕ) :
  ∀ (T F : Finset (Fin Φ.m)) (wl : List (Fin Φ.n)) (s : St),
    Lay Φ s → ListAt s ATL (sortedZ Φ T) → s.loc VNT = T.card →
    ListAt s AF1 (sortedZ Φ F) → s.loc VNF = F.card →
    wl.Nodup → wl.toFinset = (T ∪ F).biUnion Φ.scope →
    s.loc VNW = wl.length → ListAt s AWL (wl.map (fun v => (v.val : ℤ))) →
    (∀ j (hj : j < wl.length), s.arr APOS (wl[j]'hj).val = j) →
    capBits Φ Lt ≤ W → (∏ v ∈ (T ∪ F).biUnion Φ.scope, Φ.q v) + 2 ≤ W →
    s.depth + Φ.n + 3 < 2 ^ W →
    |s.loc R0| < 2 ^ W → |s.loc R1| < 2 ^ W → Disjoint T F →
    ∃ s', Exec Φ W procsHL countHL s s' ∧
      s'.loc 38 = s.loc R0 ∧ s'.loc 39 = s.loc R1 ∧
      0 ≤ s'.loc 40 ∧ s'.loc 40 ≤ s'.loc 41 ∧
      s'.loc 41 ≤ ((∏ v ∈ (T ∪ F).biUnion Φ.scope, Φ.q v : ℕ) : ℤ) ∧
      (0 < Φ.Z F → 0 < s'.loc 41 ∧
        (s'.loc 40 : ℝ) / (s'.loc 41 : ℝ) = Φ.condProb (Φ.ViolAll T) (Φ.SatAll F)) ∧
      (∀ j, j ≠ AVAL → s'.arr j = s.arr j) ∧
      (∀ i, i ∉ [R0, R1, 2, 3, VIDX, 38, 39, 40, 41] → s'.loc i = s.loc i) ∧
      s'.depth = s.depth ∧
      s'.ops ≤ s.ops + 64 * (∏ v ∈ (T ∪ F).biUnion Φ.scope, Φ.q v) * (Φ.m + Φ.n + 2) *
        (Φ.kmax + 1) ∧
      s'.oracle ≤ s.oracle + (∏ v ∈ (T ∪ F).biUnion Φ.scope, Φ.q v) * (Φ.m + 1) := by
  intro T F wl s hL hlt hnt hlf hnf hnd hwl hnw hlw hpos hcap hQW hdepth hA0 hA1 hTF
  obtain ⟨hbig, hqm⟩ := big_of_cap hcap
  have hC : Ctx Φ T F wl s :=
    { z := hL.z, o := hL.o, nf := hnf, nt := hnt, nw := hnw, q := hL.q, slen := hL.slen,
      soff := hL.soff, soff_le := hL.soff_le, sv := hL.sv, lf := hlf, lt := hlt, lw := hlw,
      pos := hpos }
  have hV : ∀ c ∈ T ∪ F, Φ.scope c ⊆ wl.toFinset := by
    intro c hc; rw [hwl]; exact Finset.subset_biUnion_of_mem _ hc
  have hTFc : T.card + F.card ≤ Φ.m := by
    rw [← Finset.card_union_of_disjoint hTF]; simpa using Finset.card_le_univ (T ∪ F)
  have hlen : wl.length ≤ Φ.n := by
    rw [← List.toFinset_card_of_nodup hnd]; simpa using Finset.card_le_univ wl.toFinset
  set Q := ∏ v ∈ (T ∪ F).biUnion Φ.scope, Φ.q v with hQ
  have hQprod : ((wl.drop 0).map Φ.q).prod = Q := by
    rw [List.drop_zero, hQ, ← hwl, List.prod_toFinset _ hnd]
  have hQbox : (boxF Φ wl).card = Q := by rw [card_boxF Φ wl hnd, hwl]
  have hQpos : 1 ≤ Q := by rw [← hQprod]; exact drop_prod_pos wl 0
  have hQ2 : (Q : ℤ) < 2 ^ W := by
    have : Q < 2 ^ W := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num)
      (by omega))
    exact_mod_cast this
  have hz : s.loc VZ = 0 := hL.z
  have e1 := Exec.add (Φ := Φ) (W := W) (procs := procsHL) 38 R0 VZ s (by decide) (by decide)
    (by decide) (by rw [hz, add_zero]; exact bl_abs_lt hA0)
  set s1 := (s.setLoc 38 (s.loc R0 + s.loc VZ)).tick with hs1
  have e2 := Exec.add (Φ := Φ) (W := W) (procs := procsHL) 39 R1 VZ s1 (by decide) (by decide)
    (by decide) (by
      simp only [hs1, setLoc_loc, tick_loc]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hz, add_zero]
      exact bl_abs_lt hA1)
  set s2 := (s1.setLoc 39 (s1.loc R1 + s1.loc VZ)).tick with hs2
  have e3 := Exec.lit (Φ := Φ) (W := W) (procs := procsHL) R0 0 s2 (by decide) (by simp [bl])
  have e4 := Exec.lit (Φ := Φ) (W := W) (procs := procsHL) R1 0 ((s2.setLoc R0 0).tick)
    (by decide) (by simp [bl])
  have e5 := Exec.lit (Φ := Φ) (W := W) (procs := procsHL) VIDX 0
    ((((s2.setLoc R0 0).tick).setLoc R1 0).tick) (by decide) (by simp [bl])
  set s5 := (((((s2.setLoc R0 0).tick).setLoc R1 0).tick).setLoc VIDX 0).tick with hs5
  have h5loc : ∀ i, i ≠ 38 → i ≠ 39 → i ≠ R0 → i ≠ R1 → i ≠ VIDX → s5.loc i = s.loc i := by
    intro i h1 h2 h3 h4 h5
    simp only [hs5, hs2, hs1, setLoc_loc, tick_loc]
    rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3,
      Function.update_of_ne h2, Function.update_of_ne h1]
  have h5_38 : s5.loc 38 = s.loc R0 := by
    simp only [hs5, hs2, hs1, setLoc_loc, tick_loc]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_self, hz, add_zero]
  have h5_39 : s5.loc 39 = s.loc R1 := by
    simp only [hs5, hs2, hs1, setLoc_loc, tick_loc]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_self,
      Function.update_of_ne (by decide), Function.update_of_ne (by decide), hz, add_zero]
  have h5R0 : s5.loc R0 = 0 := by
    simp only [hs5, setLoc_loc, tick_loc]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_self]
  have h5R1 : s5.loc R1 = 0 := by
    simp only [hs5, setLoc_loc, tick_loc]
    rw [Function.update_of_ne (by decide), Function.update_self]
  have h5V : s5.loc VIDX = 0 := by simp only [hs5, setLoc_loc, tick_loc, Function.update_self]
  have h5arr : s5.arr = s.arr := by simp [hs5, hs2, hs1]
  have h5dep : s5.depth = s.depth := by simp [hs5, hs2, hs1]
  have h5or : s5.oracle = s.oracle := by simp [hs5, hs2, hs1]
  have h5ops : s5.ops = s.ops + 5 := by simp [hs5, hs2, hs1]
  have hC5 : Ctx Φ T F wl s5 := Ctx.of hC (fun j _ => by rw [h5arr])
    (fun i h1 h2 h3 => h5loc i (by omega) (by omega) (by unfold R0; omega)
      (by unfold R1; omega) h3)
  have hNle : ∀ b, cntN T F wl 0 b ≤ Q := fun b => by
    rw [← hQbox]; exact NsetP_le_box Φ wl _ 0 b
  have hDle : ∀ b, cntD F wl 0 b ≤ Q := fun b => by
    rw [← hQbox]; exact NsetP_le_box Φ wl _ 0 b
  obtain ⟨u, eu, hu0, hu1, huarr, -, huloc, hudep, huops, huor⟩ :=
    assign_spec (W := W) T F wl hV hTFc hbig hqm hlen (wl.length - 0) 0 rfl (Nat.zero_le _) s5
      (Nat.zero_le _) hC5 h5V (fun j _ h => absurd h (Nat.not_lt_zero _)) (by rw [h5R0]) (by rw [h5R1])
      (by rw [h5R0, zero_add]; have := hNle (s5.arr AVAL); push_cast; omega)
      (by rw [h5R1, zero_add]; have := hDle (s5.arr AVAL); push_cast; omega)
      (by rw [h5dep]; omega)
  rw [h5R0, zero_add] at hu0
  rw [h5R1, zero_add] at hu1
  unfold asgCost at huops
  unfold asgOr at huor
  rw [hQprod] at huops huor
  have huVZ : u.loc VZ = 0 := by
    rw [huloc VZ (by decide), h5loc VZ (by decide) (by decide) (by decide) (by decide)
      (by decide), hz]
  have e7 := Exec.add (Φ := Φ) (W := W) (procs := procsHL) 40 R0 VZ u (by decide) (by decide)
    (by decide) (by
      rw [hu0, huVZ, add_zero]
      exact bl_nonneg_lt (by positivity) (by
        have := hNle (s5.arr AVAL); have : (cntN T F wl 0 (s5.arr AVAL) : ℤ) ≤ Q := by
          exact_mod_cast this
        linarith))
  set u7 := (u.setLoc 40 (u.loc R0 + u.loc VZ)).tick with hu7
  have e8 := Exec.add (Φ := Φ) (W := W) (procs := procsHL) 41 R1 VZ u7 (by decide) (by decide)
    (by decide) (by
      simp only [hu7, setLoc_loc, tick_loc]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hu1, huVZ,
        add_zero]
      exact bl_nonneg_lt (by positivity) (by
        have := hDle (s5.arr AVAL); have : (cntD F wl 0 (s5.arr AVAL) : ℤ) ≤ Q := by
          exact_mod_cast this
        linarith))
  set sf := (u7.setLoc 41 (u7.loc R1 + u7.loc VZ)).tick with hsf
  have hf40 : sf.loc 40 = cntN T F wl 0 (s5.arr AVAL) := by
    simp only [hsf, hu7, setLoc_loc, tick_loc]
    rw [Function.update_of_ne (by decide), Function.update_self, hu0, huVZ, add_zero]
  have hf41 : sf.loc 41 = cntD F wl 0 (s5.arr AVAL) := by
    simp only [hsf, hu7, setLoc_loc, tick_loc]
    rw [Function.update_self, Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), hu1, huVZ, add_zero]
  have hfloc : ∀ i, i ≠ 40 → i ≠ 41 → sf.loc i = u.loc i := by
    intro i h1 h2
    simp only [hsf, hu7, setLoc_loc, tick_loc]
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have hND : cntN T F wl 0 (s5.arr AVAL) ≤ cntD F wl 0 (s5.arr AVAL) :=
    NsetP_mono Φ wl _ _ (fun σ h => h.2) 0 _
  refine ⟨sf, Exec.seq _ _ _ _ _ e1 <| Exec.seq _ _ _ _ _ e2 <| Exec.seq _ _ _ _ _ e3 <|
    Exec.seq _ _ _ _ _ e4 <| Exec.seq _ _ _ _ _ e5 <| Exec.seq _ _ _ _ _ eu <|
    Exec.seq _ _ _ _ _ e7 e8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfloc 38 (by decide) (by decide), huloc 38 (by decide), h5_38]
  · rw [hfloc 39 (by decide) (by decide), huloc 39 (by decide), h5_39]
  · rw [hf40]; positivity
  · rw [hf40, hf41]; exact_mod_cast hND
  · rw [hf41]; exact_mod_cast hDle _
  · intro hZ
    obtain ⟨hpos', hratio⟩ := condProb_count Φ wl hnd T F hV hZ
    rw [hf40, hf41]
    unfold cntN cntD
    rw [NsetP_zero, NsetP_zero]
    refine ⟨by exact_mod_cast hpos', ?_⟩
    push_cast
    rw [← hratio]
    congr
  · intro j hj; simp only [hsf, hu7, setLoc_arr, tick_arr]; rw [huarr j hj, h5arr]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨h0, h1, h2, h3, h4, h38, h39, h40, h41⟩ := hi
    rw [hfloc i h40 h41, huloc i (by unfold NR R0 R1 at *; omega),
      h5loc i h38 h39 h0 h1 h4]
  · simp [hsf, hu7, hudep, h5dep]
  · simp only [hsf, hu7, setLoc_ops, tick_ops]
    rw [h5ops, Nat.sub_zero] at huops
    have hX : 11 + Φ.m * (10 + 7 * Φ.kmax) + 12 * wl.length + 8 ≤
        64 * (Φ.m + Φ.n + 2) * (Φ.kmax + 1) := by
      have a1 : Φ.m * (10 + 7 * Φ.kmax) ≤ 64 * (Φ.m * (Φ.kmax + 1)) := by
        calc Φ.m * (10 + 7 * Φ.kmax) ≤ Φ.m * (64 * (Φ.kmax + 1)) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = 64 * (Φ.m * (Φ.kmax + 1)) := by ring
      have a2 : Φ.n + 2 ≤ (Φ.n + 2) * (Φ.kmax + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have e : 64 * (Φ.m + Φ.n + 2) * (Φ.kmax + 1) =
          64 * (Φ.m * (Φ.kmax + 1)) + 64 * ((Φ.n + 2) * (Φ.kmax + 1)) := by ring
      omega
    have hY := Nat.mul_le_mul_left Q hX
    have hZ : Q * (11 + Φ.m * (10 + 7 * Φ.kmax) + 12 * wl.length) + 8 ≤
        Q * (11 + Φ.m * (10 + 7 * Φ.kmax) + 12 * wl.length + 8) := by
      rw [Nat.mul_add Q _ 8]; omega
    have e : Q * (64 * (Φ.m + Φ.n + 2) * (Φ.kmax + 1)) =
        64 * Q * (Φ.m + Φ.n + 2) * (Φ.kmax + 1) := by ring
    linarith
  · simp only [hsf, hu7, setLoc_oracle, tick_oracle]
    rw [h5or] at huor
    have := Nat.mul_le_mul_left Q (Nat.le_succ Φ.m)
    linarith
end prog
theorem count_spec (W Lt : ℕ) : CountSpec Φ W Lt := count_core Lt
end CountingLLL.DetCount.HL
end


