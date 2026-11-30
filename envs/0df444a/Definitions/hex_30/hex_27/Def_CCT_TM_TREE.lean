-- Prove2me | Definitions.hex_30.hex_27.Def_CCT_TM_TREE
-- name    : CCT_TM_TREE
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:18:13.106681+00:00
-- url     : https://prove2.me/theorems/30272493-d5f9-4a6b-a686-65d832f319f8
-- title:
--   Verified postorder tree sums with retained-mass marks
-- statement:
--   A verified word program that, given guide parents $\mathrm{par}(v)\in[0,n]$ forming a tree rooted at a dummy vertex $n$ and masses $b(v)$, marks exactly the vertices with $t<s(v)$, where $s(v)=b(v)+\sum_{\mathrm{par}(u)=v}\mathrm{ret}(u)$ and $\mathrm{ret}(v)=0$ if $t<s(v)$ and $s(v)$ otherwise (the mass-separator rule of Section 2), in $O(n)$ steps.
--
--   **Formalization Note** Support unit for the verified terminal machine (`terminal_machine_realization`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (STOC 2027 paper 665), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/665.pdf, Section 2 (2.1 forming parts, 2.2 common predecessors, 2.3 mass separators), word-RAM implementation for terminal_machine_realization.

import Definitions.hex_6d.hex_69.Def_CCT_TM_BASE

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def TreeSpec' (tree : Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA →
    Fin NV → HS) : Prop :=
  ∀ (K : ℕ) (pa bm mk s1 s2 s3 s4 s5 : Fin NA) (vt : Fin NV),
    [pa, bm, mk, s1, s2, s3, s4, s5].Nodup → 30 ≤ vt.val →
    ∀ (A : ISt) (n t : ℕ) (par bb : ℕ → ℕ) (dep : ℕ → ℕ), A.v vN = n → A.v vNP1 = n + 1 →
      A.v vt = t → A.v vONE = 1 →
      (∀ v < n, A.a pa v = par v ∧ par v ≤ n ∧ (par v < n → dep (par v) < dep v)) →
      (∀ v < n, A.a bm v = bb v) → Room K (4 * n + 8) → 4 * (∑ v ∈ Finset.range n, bb v) + 8 ≤ K →
      4 * t + 8 ≤ K →
      IRuns K (tree pa bm mk s1 s2 s3 s4 s5 vt) A (5000 * (n + 1))
        (fun B => Fr (scratchV 30) [mk, s1, s2, s3, s4, s5] A B ∧
          ∃ ret : ℕ → ℕ,
            let s : ℕ → ℕ := fun v =>
              (if v = n then 0 else bb v) + ∑ u ∈ (Finset.range n).filter (fun u => par u = v), ret u
            (∀ v ≤ n, ret v = if t < s v then 0 else s v) ∧
            ∀ v < n, B.a mk v = if t < s v then 1 else 0)

def tr_ch (n : ℕ) (par : ℕ → ℕ) (x : ℕ) : List ℕ := (List.range n).filter (fun u => par u = x)

def tr_bfs (n : ℕ) (par : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [n]
  | h + 1 => tr_bfs n par h ++ tr_ch n par ((tr_bfs n par h).getD h 0)

variable (n : ℕ) (par : ℕ → ℕ)

theorem tr_mem_ch {x u : ℕ} : u ∈ tr_ch n par x ↔ u < n ∧ par u = x := by
  simp [tr_ch]

theorem tr_ch_nodup (x : ℕ) : (tr_ch n par x).Nodup := (List.nodup_range).filter _

theorem tr_bfs_prefix {i h : ℕ} (hih : i ≤ h) : tr_bfs n par i <+: tr_bfs n par h := by
  induction h with
  | zero => have : i = 0 := by omega
            subst this; exact List.prefix_refl _
  | succ h ih =>
    rcases Nat.eq_or_lt_of_le hih with e | lt
    · subst e; exact List.prefix_refl _
    · exact (ih (by omega)).trans (List.prefix_append _ _)

theorem tr_bfs_getD {i h j : ℕ} (hih : i ≤ h) (hj : j < (tr_bfs n par i).length) :
    (tr_bfs n par h).getD j 0 = (tr_bfs n par i).getD j 0 := by
  obtain ⟨l, hl⟩ := tr_bfs_prefix n par hih
  rw [← hl, List.getD_append _ _ _ _ hj]

theorem tr_bfs_len_mono {i h : ℕ} (hih : i ≤ h) :
    (tr_bfs n par i).length ≤ (tr_bfs n par h).length :=
  (tr_bfs_prefix n par hih).length_le

def tr_valid (h : ℕ) : Prop := ∀ i < h, i < (tr_bfs n par i).length

theorem tr_valid_lt {h : ℕ} (hv : tr_valid n par h) {i : ℕ} (hi : i < h) :
    i < (tr_bfs n par h).length :=
  lt_of_lt_of_le (hv i hi) (tr_bfs_len_mono n par hi.le)

theorem tr_bfs_mem (h : ℕ) (hv : tr_valid n par h) (u : ℕ) :
    u ∈ tr_bfs n par h ↔ u = n ∨ (u < n ∧ ∃ i < h, (tr_bfs n par h).getD i 0 = par u) := by
  induction h with
  | zero => simp [tr_bfs]
  | succ h ih =>
    have hv' : tr_valid n par h := fun i hi => hv i (by omega)
    have hh : h < (tr_bfs n par h).length := hv h (by omega)
    have gd : ∀ i < h + 1, (tr_bfs n par (h + 1)).getD i 0 = (tr_bfs n par h).getD i 0 := by
      intro i hi
      exact tr_bfs_getD n par (Nat.le_succ h) (by have := tr_valid_lt n par hv' (i := i); omega)
    show u ∈ tr_bfs n par h ++ _ ↔ _
    rw [List.mem_append, ih hv', tr_mem_ch]
    constructor
    · rintro ((rfl | ⟨hu, i, hi, e⟩) | ⟨hu, e⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hu, i, by omega, by rw [gd i (by omega)]; exact e⟩
      · exact Or.inr ⟨hu, h, by omega, by rw [gd h (by omega)]; exact e.symm⟩
    · rintro (rfl | ⟨hu, i, hi, e⟩)
      · exact Or.inl (Or.inl rfl)
      · rw [gd i hi] at e
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact Or.inl (Or.inr ⟨hu, i, hi, e⟩)
        · exact Or.inr ⟨hu, e.symm⟩

theorem tr_nodup_getD {l : List ℕ} (hl : l.Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (e : l.getD i 0 = l.getD j 0) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at e
  exact (hl.getElem_inj_iff).1 e

theorem tr_bfs_nodup (h : ℕ) (hv : tr_valid n par h) : (tr_bfs n par h).Nodup := by
  induction h with
  | zero => simp [tr_bfs]
  | succ h ih =>
    have hv' : tr_valid n par h := fun i hi => hv i (by omega)
    have hh : h < (tr_bfs n par h).length := hv h (by omega)
    show (tr_bfs n par h ++ _).Nodup
    rw [List.nodup_append]
    refine ⟨ih hv', tr_ch_nodup n par _, ?_⟩
    intro u hu w hw
    rintro rfl
    rw [tr_mem_ch] at hw
    rcases (tr_bfs_mem n par h hv' u).1 hu with rfl | ⟨_, i, hi, e⟩
    · omega
    · rw [hw.2] at e
      have := tr_nodup_getD (ih hv') (tr_valid_lt n par hv' hi) hh e
      omega

theorem tr_bfs_le (h : ℕ) (hv : tr_valid n par h) : ∀ u ∈ tr_bfs n par h, u ≤ n := by
  intro u hu
  rcases (tr_bfs_mem n par h hv u).1 hu with rfl | ⟨hu, _⟩ <;> omega

theorem tr_bfs_len_le (h : ℕ) (hv : tr_valid n par h) : (tr_bfs n par h).length ≤ n + 1 := by
  classical
  have hs : (tr_bfs n par h).toFinset ⊆ Finset.range (n + 1) := by
    intro u hu
    rw [List.mem_toFinset] at hu
    rw [Finset.mem_range]; have := tr_bfs_le n par h hv u hu; omega
  have := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup (tr_bfs_nodup n par h hv), Finset.card_range] at this
  exact this

theorem tr_bfs_getD0 (h : ℕ) : (tr_bfs n par h).getD 0 0 = n := by
  rw [tr_bfs_getD n par (Nat.zero_le h) (by simp [tr_bfs])]; rfl

theorem tr_bfs_len_pos (h : ℕ) : 1 ≤ (tr_bfs n par h).length := by
  have := tr_bfs_len_mono n par (Nat.zero_le h); simp [tr_bfs] at this; omega

theorem tr_bfs_complete (dep : ℕ → ℕ)
    (hpar : ∀ v < n, par v ≤ n ∧ (par v < n → dep (par v) < dep v))
    (h : ℕ) (hv : tr_valid n par h) (hend : (tr_bfs n par h).length = h) :
    ∀ v ≤ n, v ∈ tr_bfs n par h := by
  have key : ∀ k, ∀ v < n, dep v = k → v ∈ tr_bfs n par h := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv' hk
      have h1 : 1 ≤ h := by have := tr_bfs_len_pos n par h; omega
      rw [tr_bfs_mem n par h hv]
      right; refine ⟨hv', ?_⟩
      obtain ⟨hp1, hp2⟩ := hpar v hv'
      rcases Nat.eq_or_lt_of_le hp1 with e | lt
      · exact ⟨0, h1, by rw [tr_bfs_getD0, e]⟩
      · have hm := ih (dep (par v)) (by rw [← hk]; exact hp2 lt) (par v) lt rfl
        obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
        refine ⟨i, by omega, ?_⟩
        rw [List.getD_eq_getElem _ _ hi]; exact e
  intro v hv'
  rcases Nat.eq_or_lt_of_le hv' with e | lt
  · rw [tr_bfs_mem n par h hv]; exact Or.inl e
  · exact key _ v lt rfl

theorem tr_bfs_len_eq (dep : ℕ → ℕ)
    (hpar : ∀ v < n, par v ≤ n ∧ (par v < n → dep (par v) < dep v))
    (h : ℕ) (hv : tr_valid n par h) (hend : (tr_bfs n par h).length = h) :
    (tr_bfs n par h).length = n + 1 := by
  classical
  have hle := tr_bfs_len_le n par h hv
  have hs : Finset.range (n + 1) ⊆ (tr_bfs n par h).toFinset := by
    intro u hu
    rw [List.mem_toFinset]; rw [Finset.mem_range] at hu
    exact tr_bfs_complete n par dep hpar h hv hend u (by omega)
  have := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup (tr_bfs_nodup n par h hv), Finset.card_range] at this
  omega

theorem tr_bfs_order (h : ℕ) (hv : tr_valid n par h) {v j i : ℕ} (hvn : v < n)
    (hj : j < (tr_bfs n par h).length) (hjv : (tr_bfs n par h).getD j 0 = v)
    (hi : i < (tr_bfs n par h).length) (hip : (tr_bfs n par h).getD i 0 = par v) : i < j := by
  have hnd := tr_bfs_nodup n par h hv
  have hmem : v ∈ tr_bfs n par h := by
    rw [← hjv, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
  rcases (tr_bfs_mem n par h hv v).1 hmem with rfl | ⟨_, i', hi', e'⟩
  · omega
  have hii : i = i' := tr_nodup_getD hnd hi (tr_valid_lt n par hv hi') (hip.trans e'.symm)
  subst hii

  have hvi : i < (tr_bfs n par i).length := hv i hi'
  have hv1 : tr_valid n par (i + 1) := fun k hk => hv k (by omega)
  have hnot : v ∉ tr_bfs n par i := by
    intro hin
    have hnd1 := tr_bfs_nodup n par (i + 1) hv1
    show False
    have : (tr_bfs n par i ++ tr_ch n par ((tr_bfs n par i).getD i 0)).Nodup := hnd1
    rw [List.nodup_append] at this
    refine this.2.2 v hin v ?_ rfl
    rw [tr_mem_ch]
    refine ⟨hvn, ?_⟩
    rw [← tr_bfs_getD n par (le_of_lt hi') hvi]; exact e'.symm
  by_contra hcon
  push Not at hcon
  have hjlt : j < (tr_bfs n par i).length := lt_of_le_of_lt hcon hvi
  apply hnot
  rw [← hjv, tr_bfs_getD n par (le_of_lt hi') hjlt, List.getD_eq_getElem _ _ hjlt]
  exact List.getElem_mem _

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def tr_vH : Fin NV := 8
def tr_vTl : Fin NV := 9
def tr_vX : Fin NV := 10
def tr_vJ : Fin NV := 11
def tr_vV : Fin NV := 12
def tr_vA : Fin NV := 13
def tr_vB : Fin NV := 14
def tr_vCnt : Fin NV := 15
def tr_vI : Fin NV := 16
def tr_vC : Fin NV := 17
def tr_vT : Fin NV := 18
def tr_vR : Fin NV := 19
def tr_vD : Fin NV := 20
def tr_vS : Fin NV := 21
def tr_vP : Fin NV := 22
def tr_vRun : Fin NV := 23
def tr_vK : Fin NV := 24
def tr_vZ : Fin NV := 25
def tr_vRt : Fin NV := 26
def tr_vI2 : Fin NV := 27
def tr_vC2 : Fin NV := 28

def tr_inner (s2 s4 : Fin NA) : HS :=
  seqs [.add tr_vJ tr_vA tr_vI, .aget tr_vV s2 tr_vJ, .ite tr_vV (.setc tr_vV 0) .skip, .aset s4 tr_vTl tr_vV,
        .add tr_vTl tr_vTl vONE]

def tr_bfsBody (s1 s2 s4 : Fin NA) : HS :=
  seqs [.aget tr_vX s4 tr_vH, .add tr_vH tr_vH vONE, .aget tr_vA s1 tr_vX, .add tr_vT tr_vX vONE, .aget tr_vB s1 tr_vT,
        .sub tr_vCnt tr_vB tr_vA, hfor tr_vI tr_vC tr_vCnt vONE (tr_inner s2 s4), ltI tr_vH tr_vTl tr_vRun tr_vD]

def tr_bfsProg (s1 s2 s4 : Fin NA) : HS :=
  seqs [.setc tr_vZ 0, .aset s4 tr_vZ vN, .setc tr_vH 0, .setc tr_vTl 1, ltI tr_vH tr_vTl tr_vRun tr_vD,
        .loop tr_vRun (tr_bfsBody s1 s2 s4)]

def tr_initCs (s3 : Fin NA) : HS := seqs [.setc tr_vZ 0, hfor tr_vI tr_vC vNP1 vONE (.aset s3 tr_vI tr_vZ)]

def tr_proc (pa bm mk s3 : Fin NA) (vt : Fin NV) : HS :=
  seqs [.aget tr_vS bm tr_vX, .aget tr_vT s3 tr_vX, .add tr_vS tr_vS tr_vT, ltI vt tr_vS tr_vR tr_vD,
        .ite tr_vR (seqs [.setc tr_vT 1, .aset mk tr_vX tr_vT, .setc tr_vRt 0])
                (seqs [.setc tr_vT 0, .aset mk tr_vX tr_vT, .mov tr_vRt tr_vS]),
        .aget tr_vP pa tr_vX, .aget tr_vT s3 tr_vP, .add tr_vT tr_vT tr_vRt, ltI vt tr_vT tr_vR tr_vD,
        .ite tr_vR (.add tr_vT vt vONE) .skip, .aset s3 tr_vP tr_vT]

def tr_revBody (pa bm mk s3 s4 : Fin NA) (vt : Fin NV) : HS :=
  seqs [.sub tr_vK vN tr_vI2, .aget tr_vX s4 tr_vK, ltI tr_vX vN tr_vR tr_vD, .ite tr_vR (tr_proc pa bm mk s3 vt) .skip]

def treeProg (csr : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → HS)
    (pa bm mk s1 s2 s3 s4 s5 : Fin NA) (vt : Fin NV) : HS :=
  seqs [csr pa s1 s2 s3 vN vNP1, tr_initCs s3, tr_bfsProg s1 s2 s4,
        hfor tr_vI2 tr_vC2 vNP1 vONE (tr_revBody pa bm mk s3 s4 vt)]

def tr_fr (A B : ISt) (ws : List (Fin NA)) : Prop :=
  (∀ x : Fin NV, 30 ≤ x.val → B.v x = A.v x) ∧ (∀ t, t ∉ ws → B.a t = A.a t) ∧ B.e = A.e

theorem tr_fr_refl (A : ISt) (ws : List (Fin NA)) : tr_fr A A ws := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem tr_fr_trans {A B C : ISt} {ws : List (Fin NA)} (h1 : tr_fr A B ws) (h2 : tr_fr B C ws) :
    tr_fr A C ws :=
  ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), fun t ht => (h2.2.1 t ht).trans (h1.2.1 t ht),
   h2.2.2.trans h1.2.2⟩

theorem tr_fr_setv {A B : ISt} {ws : List (Fin NA)} (h : tr_fr A B ws) (x : Fin NV) (hx : x.val < 30)
    (w : ℤ) : tr_fr A (B.setv x w) ws := by
  refine ⟨fun y hy => ?_, h.2.1, h.2.2⟩
  have : y ≠ x := by intro e; subst e; omega
  simp only [ISt.setv_v, if_neg this]; exact h.1 y hy

theorem tr_fr_seta {A B : ISt} {ws : List (Fin NA)} (h : tr_fr A B ws) (t : Fin NA) (ht : t ∈ ws)
    (k : ℕ) (w : ℤ) : tr_fr A (B.seta t k w) ws := by
  refine ⟨h.1, fun s hs => ?_, h.2.2⟩
  have : s ≠ t := by intro e; subst e; exact hs ht
  funext l; simp only [ISt.seta_a, this, false_and, if_false]; exact congrFun (h.2.1 s hs) l

theorem tr_fr_mono {A B : ISt} {ws ws' : List (Fin NA)} (h : tr_fr A B ws) (hs : ws ⊆ ws') :
    tr_fr A B ws' := ⟨h.1, fun t ht => h.2.1 t (fun h' => ht (hs h')), h.2.2⟩

theorem tr_iwin {K : ℕ} {i : ℤ} {N : ℕ} (hR : Room K N) (h0 : 0 ≤ i) (hi : i ≤ N) : IWin K i := by
  unfold IWin Room at *; constructor
  · exact h0
  · push_cast; omega

theorem tr_abs {K : ℕ} {z : ℤ} {N : ℕ} (hR : Room K N) (h : |z| ≤ N) : |z| ≤ (K : ℤ) := by
  unfold Room at hR; have : (N : ℤ) ≤ K := by exact_mod_cast (by omega : N ≤ K)
  omega

theorem tr_fr_of {A C C' : ISt} {ws : List (Fin NA)} (h : tr_fr A C ws)
    (hv : ∀ z : Fin NV, 30 ≤ z.val → C'.v z = C.v z) (ha : ∀ t, t ∉ ws → C'.a t = C.a t)
    (he : C'.e = C.e) : tr_fr A C' ws :=
  ⟨fun z hz => (hv z hz).trans (h.1 z hz), fun t ht => (ha t ht).trans (h.2.1 t ht), he.trans h.2.2⟩

theorem tr_absn {K : ℕ} {z : ℤ} {N : ℕ} (hR : Room K N) (h0 : -(N : ℤ) ≤ z) (h1 : z ≤ N) :
    |z| ≤ (K : ℤ) := by
  unfold Room at hR; have : (N : ℤ) ≤ K := by exact_mod_cast (by omega : N ≤ K)
  rw [abs_le]; constructor <;> omega

theorem tr_toNat (v : ℤ) : (if v < 0 then (0 : ℤ) else v) = ((v.toNat : ℕ) : ℤ) := by
  split_ifs with h <;> omega

structure tr_csr (B : ISt) (n : ℕ) (par : ℕ → ℕ) (s1 s2 : Fin NA) : Prop where
  st0 : ∀ c ≤ n + 1, 0 ≤ B.a s1 c ∧ B.a s1 c ≤ n
  stle : ∀ c ≤ n, B.a s1 c ≤ B.a s1 (c + 1)
  ord : ∀ c ≤ n, (List.range' (B.a s1 c).toNat ((B.a s1 (c + 1)).toNat - (B.a s1 c).toNat)).map
      (fun j => (B.a s2 j).toNat) = tr_ch n par c

theorem tr_csr_of (B : ISt) (n : ℕ) (par : ℕ → ℕ) (s1 s2 : Fin NA)
    (hst : ∀ c ≤ n + 1, B.a s1 c = (((List.range n).filter (fun i => par i < c)).length : ℤ))
    (hord : ∀ c < n + 1, (List.range' (B.a s1 c).toNat ((B.a s1 (c + 1)).toNat - (B.a s1 c).toNat)).map
      (fun j => (B.a s2 j).toNat) = (List.range n).filter (fun i => par i = c)) :
    tr_csr B n par s1 s2 := by
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => hord c (by omega)⟩
  · rw [hst c hc]; constructor
    · positivity
    · have := List.length_filter_le (fun i => decide (par i < c)) (List.range n)
      simp only [List.length_range] at this; exact_mod_cast this
  · rw [hst c (by omega), hst (c + 1) (by omega)]
    have : ((List.range n).filter (fun i => par i < c)).length ≤
        ((List.range n).filter (fun i => par i < c + 1)).length :=
      (List.monotone_filter_right _ (by intro a h; simp at *; omega)).length_le
    exact_mod_cast this

theorem tr_range_get (a m : ℕ) (f : ℕ → ℤ) (l : List ℕ)
    (h : (List.range' a m).map (fun j => (f j).toNat) = l) :
    l.length = m ∧ ∀ k < m, l.getD k 0 = (f (a + k)).toNat := by
  subst h
  refine ⟨by simp, fun k hk => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp [List.getElem_range']

theorem tr_inner_step (K n : ℕ) (s2 s4 : Fin NA) (h24 : s2 ≠ s4) (A0 : ISt) (L ch : List ℕ)
    (a k : ℕ) (hR : Room K (4 * n + 8)) (hk : k < ch.length) (hsz : L.length + ch.length ≤ n + 1)
    (hord : ch.getD k 0 = (A0.a s2 (a + k)).toNat) (hak : a + k ≤ n)
    (C : ISt) (hfr : tr_fr A0 C [s4]) (hA : C.v tr_vA = a) (hI : C.v tr_vI = k)
    (hT : C.v tr_vTl = (L.length + k : ℕ)) (hone : C.v vONE = 1)
    (hq : ∀ j < L.length + k, C.a s4 j = (L ++ ch).getD j 0) :
    IRuns K (tr_inner s2 s4) C 69 (fun C' => tr_fr A0 C' [s4] ∧
      (∀ z : Fin NV, z ≠ tr_vJ → z ≠ tr_vV → z ≠ tr_vTl → C'.v z = C.v z) ∧
      C'.v tr_vTl = (L.length + (k + 1) : ℕ) ∧
      ∀ j < L.length + (k + 1), C'.a s4 j = (L ++ ch).getD j 0) := by
  unfold Room at hR
  unfold tr_inner
  have hs2 : C.a s2 = A0.a s2 := hfr.2.1 s2 (by simpa using h24)
  refine IRuns.seqs_cons (c1 := 1) (c2 := 68) (P1 := (· = _))
    (IRuns.add tr_vJ tr_vA tr_vI C (by rw [hA, hI]; exact tr_absn (N := 4 * n + 8) hR (by omega) (by omega)))
    (fun C1 e1 => ?_)
  subst e1
  have e : C.v tr_vA + C.v tr_vI = ((a + k : ℕ) : ℤ) := by rw [hA, hI]; push_cast; ring
  rw [e]
  refine IRuns.seqs_cons (c1 := 30) (c2 := 38) (P1 := (· = _))
    (IRuns.aget tr_vV s2 tr_vJ _ (by simp; exact tr_iwin (N := 4 * n + 8) hR (by omega) (by omega)))
    (fun C2 e2 => ?_)
  subst e2
  simp only [ISt.setv_v, if_true, ISt.setv_a, Int.toNat_natCast, hs2]
  set C2 := ((C.setv tr_vJ ((a + k : ℕ) : ℤ)).setv tr_vV (A0.a s2 (a + k))) with hC2
  refine IRuns.seqs_cons (c1 := 7) (c2 := 31)
    (P1 := fun C3 => C3.a = C2.a ∧ C3.e = C2.e ∧ C3.v tr_vV = (((A0.a s2 (a + k)).toNat : ℕ) : ℤ) ∧
      ∀ z, z ≠ tr_vV → C3.v z = C2.v z) ?_ (fun C3 h3 => ?_)
  · refine (IRuns.ite (ca := cC 0) (cb := 0)
      (fun hc => (IRuns.setc tr_vV 0 _ (by simp)).mono (le_refl _) (fun C3 e3 => ?_))
      (fun hc => (IRuns.skip _).mono (le_refl _) (fun C3 e3 => ?_))).mono (by simp [cC_0]) (fun _ h => h)
    · subst e3
      simp only [hC2, ISt.setv_v, if_true] at hc
      refine ⟨rfl, rfl, ?_, fun z hz => by simp [hz]⟩
      simp only [ISt.setv_v, if_true]; omega
    · subst e3
      simp only [hC2, ISt.setv_v, if_true] at hc
      refine ⟨rfl, rfl, ?_, fun z hz => rfl⟩
      simp only [hC2, ISt.setv_v, if_true]; omega
  obtain ⟨h3a, h3e, h3v, h3o⟩ := h3
  have hTl3 : C3.v tr_vTl = (L.length + k : ℕ) := by rw [h3o _ (by decide)]; simp +decide [hC2, hT]
  refine IRuns.seqs_cons (c1 := 30) (c2 := 1) (P1 := (· = _))
    (IRuns.aset s4 tr_vTl tr_vV C3 (by rw [hTl3]; exact tr_iwin (N := 4 * n + 8) hR (by omega) (by omega)))
    (fun C4 e4 => ?_)
  subst e4
  have hone3 : C3.v vONE = 1 := by rw [h3o _ (by decide)]; simp +decide [hC2, hone]
  refine IRuns.seqs_cons (c1 := 1) (c2 := 0) (P1 := (· = _))
    (IRuns.add tr_vTl tr_vTl vONE _ (by
      simp only [ISt.seta_v, hTl3, hone3]; exact tr_absn (N := 4 * n + 8) hR (by omega) (by push_cast; omega)))
    (fun C5 e5 => ?_)
  subst e5
  refine (IRuns.seqs_nil _).mono (le_refl _) (fun C6 e6 => ?_)
  subst e6
  simp only [ISt.seta_v, hTl3, hone3, Int.toNat_natCast]
  refine ⟨tr_fr_of hfr (fun z hz => ?_) (fun t ht => ?_) (by simp [h3e, hC2]), fun z h1 h2 h3 => ?_,
    by simp; push_cast; ring, fun j hj => ?_⟩
  · have n1 : z ≠ tr_vTl := by intro e; subst e; revert hz; decide
    have n2 : z ≠ tr_vV := by intro e; subst e; revert hz; decide
    have n3 : z ≠ tr_vJ := by intro e; subst e; revert hz; decide
    simp only [ISt.setv_v, if_neg n1, ISt.seta_v, h3o z n2, hC2, if_neg n2, if_neg n3]
  · have : t ≠ s4 := by simpa using ht
    funext l; simp only [ISt.setv_a, ISt.seta_a, this, false_and, if_false, h3a, hC2]
  · simp only [ISt.setv_v, if_neg h3, ISt.seta_v, h3o z h2, hC2, if_neg h2, if_neg h1]
  · simp only [ISt.setv_a, ISt.seta_a, true_and]
    by_cases hjk : j = L.length + k
    · subst hjk; rw [if_pos rfl, h3v, List.getD_append_right _ _ _ _ (by omega)]
      simp only [Nat.add_sub_cancel_left, hord]
    · rw [if_neg hjk, h3a, hC2]; simp only [ISt.setv_a]; exact hq j (by omega)

def tr_binv (n : ℕ) (par : ℕ → ℕ) (A0 : ISt) (s4 : Fin NA) (h : ℕ) (B : ISt) : Prop :=
  tr_fr A0 B [s4] ∧ tr_valid n par h ∧ B.v tr_vH = (h : ℤ) ∧
  B.v tr_vTl = ((tr_bfs n par h).length : ℤ) ∧
  (∀ j < (tr_bfs n par h).length, B.a s4 j = ((tr_bfs n par h).getD j 0 : ℤ)) ∧
  B.v tr_vRun = if h < (tr_bfs n par h).length then -1 else 0

theorem tr_getD_mem {l : List ℕ} {j : ℕ} (hj : j < l.length) : l.getD j 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _

theorem tr_body_step (K n : ℕ) (par : ℕ → ℕ) (s1 s2 s4 : Fin NA) (h14 : s1 ≠ s4) (h24 : s2 ≠ s4)
    (A0 : ISt) (hR : Room K (4 * n + 8)) (hone : A0.v vONE = 1) (hc : tr_csr A0 n par s1 s2)
    (h : ℕ) (B : ISt) (hB : tr_binv n par A0 s4 h B) (hlt : h < (tr_bfs n par h).length) :
    IRuns K (tr_bfsBody s1 s2 s4) B
      (123 + 76 * (tr_ch n par ((tr_bfs n par h).getD h 0)).length) (tr_binv n par A0 s4 (h + 1)) := by
  obtain ⟨hfr, hv, hH, hTl, hq, -⟩ := hB
  set L := tr_bfs n par h with hL
  set x := L.getD h 0 with hx
  set ch := tr_ch n par x with hch
  have hv1 : tr_valid n par (h + 1) := fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact hv i hi
    · exact hlt
  have hbfs1 : tr_bfs n par (h + 1) = L ++ ch := rfl
  have hsz : L.length + ch.length ≤ n + 1 := by
    have := tr_bfs_len_le n par (h + 1) hv1; rw [hbfs1, List.length_append] at this; exact this
  have hxn : x ≤ n := tr_bfs_le n par h hv x (tr_getD_mem hlt)
  have hone' : B.v vONE = 1 := by rw [hfr.1 vONE (by decide), hone]
  have hs1 : B.a s1 = A0.a s1 := hfr.2.1 s1 (by simpa using h14)
  obtain ⟨ha0, ha1⟩ := hc.st0 x (by omega)
  obtain ⟨hb0, hb1⟩ := hc.st0 (x + 1) (by omega)
  have hab := hc.stle x hxn
  obtain ⟨hlen, hget⟩ := tr_range_get _ _ _ _ (hc.ord x hxn)
  rw [← hch] at hlen hget
  set a := (A0.a s1 x).toNat with ha
  set b := (A0.a s1 (x + 1)).toNat with hb
  have haz : A0.a s1 x = (a : ℤ) := by omega
  have hbz : A0.a s1 (x + 1) = (b : ℤ) := by omega
  have hab' : a ≤ b := by omega
  have hbn : b ≤ n := by omega
  unfold Room at hR
  unfold tr_bfsBody
  refine IRuns.mono (c := 30 + (1 + (30 + (1 + (30 + (1 + ((ch.length * (69 + 7) + 10) + (20 + 0))))))))
    ?_ (by omega) (fun _ h => h)

  refine IRuns.seqs_cons (P1 := (· = _))
    (IRuns.aget tr_vX s4 tr_vH B (by rw [hH]; exact tr_iwin (N := 4 * n + 8) hR (by omega) (by omega)))
    (fun B1 e1 => ?_)
  subst e1
  rw [hH, Int.toNat_natCast, hq h hlt, ← hx]

  refine IRuns.seqs_cons (P1 := (· = _))
    (IRuns.add tr_vH tr_vH vONE _ (by
      simp +decide only [↓reduceIte, ISt.setv_v, hH, hone']
      exact tr_absn (N := 4 * n + 8) hR (by omega) (by omega)))
    (fun B2 e2 => ?_)
  subst e2

  refine IRuns.seqs_cons (P1 := (· = _))
    (IRuns.aget tr_vA s1 tr_vX _ (by
      simp +decide only [↓reduceIte, ISt.setv_v, ↓reduceIte]
      exact tr_iwin (N := 4 * n + 8) hR (by omega) (by omega)))
    (fun B3 e3 => ?_)
  subst e3

  refine IRuns.seqs_cons (P1 := (· = _))
    (IRuns.add tr_vT tr_vX vONE _ (by
      simp +decide only [↓reduceIte, ISt.setv_v, hone']
      exact tr_absn (N := 4 * n + 8) hR (by omega) (by omega)))
    (fun B4 e4 => ?_)
  subst e4

  refine IRuns.seqs_cons (P1 := (· = _))
    (IRuns.aget tr_vB s1 tr_vT _ (by
      simp +decide only [↓reduceIte, ISt.setv_v, hone']
      exact tr_iwin (N := 4 * n + 8) hR (by omega) (by omega)))
    (fun B5 e5 => ?_)
  subst e5

  refine IRuns.seqs_cons (P1 := (· = _))
    (IRuns.sub tr_vCnt tr_vB tr_vA _ (by
      simp +decide only [↓reduceIte, ISt.setv_v, ISt.setv_a, hone', hs1, Int.toNat_natCast]
      rw [show ((x : ℤ) + 1).toNat = x + 1 by omega, hbz, haz]
      exact tr_absn (N := 4 * n + 8) hR (by omega) (by omega)))
    (fun B6 e6 => ?_)
  have hx1 : ((x : ℤ) + 1).toNat = x + 1 := by omega
  have v6 : ∀ z : Fin NV, B6.v z = if z = tr_vCnt then (b : ℤ) - a else if z = tr_vB then (b : ℤ)
      else if z = tr_vT then (x : ℤ) + 1 else if z = tr_vA then (a : ℤ) else if z = tr_vH then (h : ℤ) + 1
      else if z = tr_vX then (x : ℤ) else B.v z := by
    intro z; rw [e6]
    simp +decide only [↓reduceIte, ISt.setv_v, ISt.setv_a, hone', hs1, Int.toNat_natCast, hx1, hbz,
      haz, hH]
  have a6 : B6.a = B.a := by rw [e6]; rfl

  let Inv : ℕ → ISt → Prop := fun k C =>
    tr_fr A0 C [s4] ∧ C.v tr_vH = (h : ℤ) + 1 ∧ C.v tr_vA = a ∧ C.v tr_vTl = (L.length + k : ℕ) ∧
      ∀ j < L.length + k, C.a s4 j = (L ++ ch).getD j 0
  have hfr6 : tr_fr A0 B6 [s4] := by
    rw [e6]
    repeat' apply tr_fr_setv
    all_goals first | exact hfr | decide
  have hI0 : Inv 0 B6 := by
    refine ⟨hfr6, by rw [v6]; simp +decide, by rw [v6]; simp +decide, ?_, fun j hj => ?_⟩
    · rw [v6]; simp +decide [hTl]
    · rw [a6, hq j (by omega), List.getD_append _ _ _ _ (by omega)]
  have hloop := ifor_runs_le (K := K) tr_vI tr_vC tr_vCnt vONE (by decide) (by decide) (by decide)
    (tr_inner s2 s4) ch.length 69 Inv B6 (by rw [v6]; simp +decide; omega) (by rw [v6]; simp +decide [hone'])
    (by decide) (by decide) (by omega)
    (fun k C w hC => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hC
      exact ⟨⟨tr_fr_setv h1 _ (by decide) _, by simp +decide [h2], by simp +decide [h3],
        by simp +decide [h4], fun j hj => by simp only [ISt.setv_a]; exact h5 j hj⟩,
        ⟨tr_fr_setv h1 _ (by decide) _, by simp +decide [h2], by simp +decide [h3],
        by simp +decide [h4], fun j hj => by simp only [ISt.setv_a]; exact h5 j hj⟩⟩)
    hI0
    (fun k hk C hC hi hcc ho => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hC
      refine (tr_inner_step K n s2 s4 h24 A0 L ch a k (by unfold Room; omega) hk hsz
        (hget k (by omega)) (by omega) C h1 h3 hi h4 ho h5).mono (le_refl _) (fun C' hC' => ?_)
      obtain ⟨g1, g2, g3, g4⟩ := hC'
      refine ⟨⟨g1, by rw [g2 _ (by decide) (by decide) (by decide), h2],
        by rw [g2 _ (by decide) (by decide) (by decide), h3], g3, g4⟩, ?_, ?_, ?_⟩
      · rw [g2 _ (by decide) (by decide) (by decide), hi]
      · rw [g2 _ (by decide) (by decide) (by decide), hcc]
      · rw [g2 _ (by decide) (by decide) (by decide), ho])
  refine IRuns.seqs_cons (c1 := ch.length * (69 + 7) + 10) (c2 := 20) hloop (fun B7 h7 => ?_)
  obtain ⟨h71, h72, h73, h74, h75⟩ := h7

  have hbfsl : (tr_bfs n par (h + 1)).length = L.length + ch.length := by
    rw [hbfs1, List.length_append]
  refine IRuns.mono (c := 20 + 0) ?_ (le_refl _) (fun _ h => h)
  refine IRuns.seqs_cons (P1 := _)
    (ltI_runs tr_vH tr_vTl tr_vRun tr_vD B7 (by
      rw [h72, h74]; exact tr_absn (N := 4 * n + 8) hR (by push_cast; omega) (by push_cast; omega))
      (by omega)) (fun B8 h8 => ?_)
  refine (IRuns.seqs_nil _).mono (by omega) (fun B9 e9 => ?_)
  subst e9
  obtain ⟨h81, ⟨h8a, h8e, h8v⟩⟩ := h8
  refine ⟨tr_fr_of h71 (fun z hz => h8v z (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      constructor <;> (intro e; subst e; revert hz; decide)))
    (fun t _ => by rw [h8a]) h8e, hv1, ?_, ?_, ?_, ?_⟩
  · rw [h8v _ (by decide), h72]; push_cast; ring_nf
  · rw [h8v _ (by decide), h74, hbfsl]
  · intro j hj; rw [h8a, hbfs1]; exact h75 j (by rw [hbfsl] at hj; exact hj)
  · rw [h81, h72, h74, hbfsl]
    by_cases hc : h + 1 < L.length + ch.length
    · rw [if_pos (by push_cast; omega), if_pos hc]
    · rw [if_neg (by push_cast; omega), if_neg hc]

theorem tr_valid_le (n : ℕ) (par : ℕ → ℕ) (h : ℕ) (hv : tr_valid n par h) :
    h ≤ (tr_bfs n par h).length := by
  rcases h with _ | h
  · omega
  · exact tr_valid_lt n par hv (Nat.lt_succ_self h)

theorem tr_bfs_runs (K n : ℕ) (par : ℕ → ℕ) (s1 s2 s4 : Fin NA) (h14 : s1 ≠ s4) (h24 : s2 ≠ s4)
    (A0 : ISt) (hR : Room K (4 * n + 8)) (hn : A0.v vN = n) (hone : A0.v vONE = 1)
    (hc : tr_csr A0 n par s1 s2) :
    IRuns K (tr_bfsProg s1 s2 s4) A0 (300 * (n + 1)) (fun B => tr_fr A0 B [s4] ∧
      ∃ H, tr_valid n par H ∧ (tr_bfs n par H).length = H ∧
        ∀ j < H, B.a s4 j = ((tr_bfs n par H).getD j 0 : ℤ)) := by
  have hR' := hR
  unfold Room at hR'
  unfold tr_bfsProg
  let μ : ISt → ℕ := fun B => 130 * (2 * (n + 1) - (B.v tr_vH).toNat - (B.v tr_vTl).toNat)
  refine IRuns.mono (c := cC 0 + (30 + (cC 0 + (cC 1 + (20 + ((130 * (2 * n + 1) + 5) + 0))))))
    ?_ (by rw [cC_0, cC_1]; omega) (fun _ h => h)
  refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.setc tr_vZ 0 A0 (by simp)) (fun A1 e1 => ?_)
  subst e1
  refine IRuns.seqs_cons (P1 := (· = _))
    (IRuns.aset s4 tr_vZ vN _ (by simp; exact tr_iwin (N := 4 * n + 8) hR (le_refl _) (by omega)))
    (fun A2 e2 => ?_)
  subst e2
  refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.setc tr_vH 0 _ (by simp)) (fun A3 e3 => ?_)
  subst e3
  refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.setc tr_vTl 1 _ (by simp; omega)) (fun A4 e4 => ?_)
  subst e4
  simp +decide only [↓reduceIte, ISt.setv_v, hn, Int.toNat_zero]
  set A4 := ((((A0.setv tr_vZ 0).seta s4 0 (n : ℤ)).setv tr_vH 0).setv tr_vTl 1) with hA4
  have v4 : ∀ z : Fin NV, A4.v z = if z = tr_vTl then 1 else if z = tr_vH then 0 else if z = tr_vZ then 0
      else A0.v z := by intro z; simp [hA4]
  refine IRuns.seqs_cons (P1 := _)
    (ltI_runs tr_vH tr_vTl tr_vRun tr_vD A4 (by rw [v4, v4]; simp +decide; omega) (by omega)) (fun A5 h5 => ?_)
  obtain ⟨h5r, h5a, h5e, h5v⟩ := h5
  have hI5 : tr_binv n par A0 s4 0 A5 := by
    refine ⟨tr_fr_of (tr_fr_refl A0 [s4]) (fun z hz => ?_) (fun t ht => ?_) (by rw [h5e]; rfl),
      fun i hi => absurd hi (Nat.not_lt_zero _), ?_, ?_, ?_, ?_⟩
    · have n1 : z ∉ [tr_vRun, tr_vD] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        constructor <;> (intro e; subst e; revert hz; decide)
      rw [h5v z n1, v4]
      have : z ≠ tr_vTl := by intro e; subst e; revert hz; decide
      have : z ≠ tr_vH := by intro e; subst e; revert hz; decide
      have : z ≠ tr_vZ := by intro e; subst e; revert hz; decide
      simp [*]
    · have : t ≠ s4 := by simpa using ht
      rw [h5a]; funext l; simp [hA4, this]
    · rw [h5v _ (by decide), v4]; simp +decide
    · rw [h5v _ (by decide), v4]; simp +decide [tr_bfs]
    · intro j hj; simp [tr_bfs] at hj; subst hj; rw [h5a]; simp [hA4, tr_bfs]
    · rw [h5r, v4, v4]; simp +decide [tr_bfs]
  have hloop := iloop_pot (K := K) tr_vRun (tr_bfsBody s1 s2 s4) (fun B => ∃ h, tr_binv n par A0 s4 h B) μ
    (fun B ⟨h, hB⟩ hrun => by
      have hlt : h < (tr_bfs n par h).length := by
        by_contra hh; rw [hB.2.2.2.2.2, if_neg hh] at hrun; exact absurd hrun (by norm_num)
      refine ⟨_, (tr_body_step K n par s1 s2 s4 h14 h24 A0 hR hone hc h B hB hlt).mono (le_refl _)
        (fun B' hB' => ⟨⟨h + 1, hB'⟩, ?_⟩)⟩
      have hv1 := hB'.2.1
      have hle := tr_bfs_len_le n par (h + 1) hv1
      have hbl : (tr_bfs n par (h + 1)).length = (tr_bfs n par h).length +
          (tr_ch n par ((tr_bfs n par h).getD h 0)).length := by
        show (tr_bfs n par h ++ _).length = _; rw [List.length_append]
      simp only [μ, hB'.2.2.1, hB'.2.2.2.1, hB.2.2.1, hB.2.2.2.1, Int.toNat_natCast]
      rw [hbl] at hle ⊢
      omega)
  refine IRuns.seqs_cons (c1 := 130 * (2 * n + 1) + 5) (c2 := 0)
    ((hloop A5 ⟨0, hI5⟩).mono (by
      simp only [μ]; rw [h5v _ (by decide), h5v _ (by decide), v4, v4]; simp +decide; omega)
      (fun _ h => h)) (fun B hB => ?_)
  refine (IRuns.seqs_nil _).mono (le_refl _) (fun B' e => ?_)
  subst e
  obtain ⟨⟨H, hB⟩, hrun⟩ := hB
  have hge : (tr_bfs n par H).length ≤ H := by
    by_contra hh; rw [hB.2.2.2.2.2, if_pos (by omega)] at hrun; exact hrun (by norm_num)
  have hlen : (tr_bfs n par H).length = H := le_antisymm hge (tr_valid_le n par H hB.2.1)
  exact ⟨hB.1, H, hB.2.1, hlen, fun j hj => hB.2.2.2.2.1 j (by omega)⟩

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

structure tr_ord (n : ℕ) (par : ℕ → ℕ) (L : List ℕ) : Prop where
  len : L.length = n + 1
  nodup : L.Nodup
  le : ∀ u ∈ L, u ≤ n
  comp : ∀ v ≤ n, v ∈ L
  order : ∀ v < n, ∀ i j, i < n + 1 → j < n + 1 → L.getD j 0 = v → L.getD i 0 = par v → i < j
  parle : ∀ v < n, par v ≤ n

theorem tr_ord_bfs (n : ℕ) (par : ℕ → ℕ) (dep : ℕ → ℕ)
    (hpar : ∀ v < n, par v ≤ n ∧ (par v < n → dep (par v) < dep v))
    (H : ℕ) (hv : tr_valid n par H) (hend : (tr_bfs n par H).length = H) :
    tr_ord n par (tr_bfs n par H) := by
  have hl := tr_bfs_len_eq n par dep hpar H hv hend
  refine ⟨hl, tr_bfs_nodup n par H hv, tr_bfs_le n par H hv, tr_bfs_complete n par dep hpar H hv hend,
    fun v hvn i j hi hj hjv hip => ?_, fun v hv => (hpar v hv).1⟩
  exact tr_bfs_order n par H hv hvn (by omega) hjv (by omega) hip

def tr_D (L : List ℕ) (n i : ℕ) : Finset ℕ := (Finset.Ico (n + 1 - i) (n + 1)).image (fun j => L.getD j 0)

def tr_cs (n : ℕ) (par rtg : ℕ → ℕ) (D : Finset ℕ) (y : ℕ) : ℕ :=
  ∑ u ∈ (Finset.range n).filter (fun u => par u = y ∧ u ∈ D), rtg u

def tr_sv (n : ℕ) (par bb rtg : ℕ → ℕ) (u : ℕ) : ℕ :=
  bb u + ∑ w ∈ (Finset.range n).filter (fun w => par w = u), rtg w

def tr_g (t s : ℕ) : ℕ := if t < s then 0 else s

variable {n : ℕ} {par : ℕ → ℕ} {L : List ℕ}

theorem tr_mem_D (i u : ℕ) : u ∈ tr_D L n i ↔ ∃ j, n + 1 - i ≤ j ∧ j < n + 1 ∧ L.getD j 0 = u := by
  simp only [tr_D, Finset.mem_image, Finset.mem_Ico, and_assoc]

theorem tr_D_zero : tr_D L n 0 = ∅ := by simp [tr_D]

theorem tr_D_succ {i : ℕ} (hi : i < n + 1) :
    tr_D L n (i + 1) = insert (L.getD (n - i) 0) (tr_D L n i) := by
  have : Finset.Ico (n + 1 - (i + 1)) (n + 1) = insert (n - i) (Finset.Ico (n + 1 - i) (n + 1)) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  simp only [tr_D, this, Finset.image_insert]

theorem tr_pos (ho : tr_ord n par L) {u : ℕ} (hu : u ≤ n) : ∃ j < n + 1, L.getD j 0 = u := by
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 (ho.comp u hu)
  exact ⟨j, by rw [← ho.len]; exact hj, by rw [List.getD_eq_getElem _ _ hj, e]⟩

theorem tr_inj (ho : tr_ord n par L) {i j : ℕ} (hi : i < n + 1) (hj : j < n + 1)
    (e : L.getD i 0 = L.getD j 0) : i = j :=
  tr_nodup_getD ho.nodup (by rw [ho.len]; exact hi) (by rw [ho.len]; exact hj) e

theorem tr_D_full (ho : tr_ord n par L) {u : ℕ} (hu : u ≤ n) : u ∈ tr_D L n (n + 1) := by
  obtain ⟨j, hj, e⟩ := tr_pos ho hu
  exact (tr_mem_D _ _).2 ⟨j, by omega, hj, e⟩

theorem tr_x_notmem (ho : tr_ord n par L) {i : ℕ} (hi : i < n + 1) :
    L.getD (n - i) 0 ∉ tr_D L n i := by
  rw [tr_mem_D]; rintro ⟨j, h1, h2, e⟩
  have := tr_inj ho h2 (by omega) e; omega

theorem tr_child_mem (ho : tr_ord n par L) {i : ℕ} (hi : i < n + 1) {w : ℕ} (hw : w < n)
    (hp : par w = L.getD (n - i) 0) : w ∈ tr_D L n i := by
  obtain ⟨j, hj, e⟩ := tr_pos ho hw.le
  have := ho.order w hw (n - i) j (by omega) hj e hp.symm
  exact (tr_mem_D _ _).2 ⟨j, by omega, hj, e⟩

theorem tr_par_notmem (ho : tr_ord n par L) {i : ℕ} (hi : i < n + 1) (hx : L.getD (n - i) 0 < n) :
    par (L.getD (n - i) 0) ∉ tr_D L n i := by
  rw [tr_mem_D]; rintro ⟨j, h1, h2, e⟩
  have := ho.order _ hx j (n - i) h2 (by omega) rfl e; omega

theorem tr_cs_insert (rtg : ℕ → ℕ) (D : Finset ℕ) {x : ℕ} (hxD : x ∉ D) (hx : x < n) (r y : ℕ) :
    tr_cs n par (Function.update rtg x r) (insert x D) y =
      tr_cs n par rtg D y + if par x = y then r else 0 := by
  unfold tr_cs
  rw [Finset.sum_filter, Finset.sum_filter]
  have : ∀ u ∈ Finset.range n, (if par u = y ∧ u ∈ insert x D then Function.update rtg x r u else 0) =
      (if par u = y ∧ u ∈ D then rtg u else 0) + if u = x then (if par x = y then r else 0) else 0 := by
    intro u _
    by_cases hux : u = x
    · subst hux; simp [hxD]
    · simp [hux, Function.update_of_ne hux]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) x,
    if_pos (Finset.mem_range.2 hx)]

theorem tr_cs_insert_n (rtg : ℕ → ℕ) (D : Finset ℕ) (y : ℕ) :
    tr_cs n par rtg (insert n D) y = tr_cs n par rtg D y := by
  unfold tr_cs
  congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2, h3 | h3⟩
    · omega
    · exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, Or.inr h3⟩

theorem tr_sv_update (bb rtg : ℕ → ℕ) {x u : ℕ} (h : par x ≠ u) (r : ℕ) :
    tr_sv n par bb (Function.update rtg x r) u = tr_sv n par bb rtg u := by
  unfold tr_sv; congr 1
  refine Finset.sum_congr rfl (fun w hw => ?_)
  have : w ≠ x := by rintro rfl; exact h (Finset.mem_filter.1 hw).2
  rw [Function.update_of_ne this]

theorem tr_sv_children (bb rtg : ℕ → ℕ) (D : Finset ℕ) {x : ℕ} (hxD : x ∉ D)
    (hch : ∀ w < n, par w = x → w ∈ D) (r : ℕ) :
    tr_sv n par bb (Function.update rtg x r) x = bb x + tr_cs n par rtg D x := by
  unfold tr_sv tr_cs; congr 1
  have e : (Finset.range n).filter (fun w => par w = x) =
      (Finset.range n).filter (fun w => par w = x ∧ w ∈ D) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, hch w h1 h2⟩
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
  rw [e]
  refine Finset.sum_congr rfl (fun w hw => ?_)
  have : w ≠ x := by rintro rfl; exact hxD (Finset.mem_filter.1 hw).2.2
  rw [Function.update_of_ne this]

def tr_rdata (n t : ℕ) (par bb : ℕ → ℕ) (L : List ℕ) (i : ℕ) (cs mk : ℕ → ℤ) : Prop :=
  ∃ rtg : ℕ → ℕ,
    (∀ y ≤ n, cs y = ((min (tr_cs n par rtg (tr_D L n i) y) (t + 1) : ℕ) : ℤ)) ∧
    ∀ u < n, u ∈ tr_D L n i → rtg u = tr_g t (tr_sv n par bb rtg u) ∧
      mk u = if t < tr_sv n par bb rtg u then 1 else 0

theorem tr_rdata_zero (n t : ℕ) (par bb : ℕ → ℕ) (L : List ℕ) (cs mk : ℕ → ℤ)
    (h0 : ∀ y ≤ n, cs y = 0) : tr_rdata n t par bb L 0 cs mk :=
  ⟨fun _ => 0, fun y hy => by simp [h0 y hy, tr_cs, tr_D_zero],
    fun u _ hu => by simp [tr_D_zero] at hu⟩

theorem tr_rdata_skip {t : ℕ} {bb : ℕ → ℕ} {i : ℕ} {cs mk : ℕ → ℤ}
    (hi : i < n + 1) (hx : L.getD (n - i) 0 = n) (h : tr_rdata n t par bb L i cs mk) :
    tr_rdata n t par bb L (i + 1) cs mk := by
  obtain ⟨rtg, h1, h2⟩ := h
  refine ⟨rtg, fun y hy => by rw [tr_D_succ hi, hx, tr_cs_insert_n]; exact h1 y hy, fun u hu hm => ?_⟩
  rw [tr_D_succ hi, hx, Finset.mem_insert] at hm
  rcases hm with e | hm
  · omega
  · exact h2 u hu hm

theorem tr_rdata_step {t : ℕ} {bb : ℕ → ℕ} {i : ℕ} {cs mk : ℕ → ℤ} (ho : tr_ord n par L)
    (hi : i < n + 1) (hx : L.getD (n - i) 0 < n) (h : tr_rdata n t par bb L i cs mk) :
    ∃ m : ℕ, cs (L.getD (n - i) 0) = (m : ℤ) ∧ m ≤ t + 1 ∧
      ∃ cp : ℕ, cs (par (L.getD (n - i) 0)) = (cp : ℤ) ∧ cp ≤ t + 1 ∧
      tr_rdata n t par bb L (i + 1)
        (Function.update cs (par (L.getD (n - i) 0))
          ((min (cp + tr_g t (bb (L.getD (n - i) 0) + m)) (t + 1) : ℕ) : ℤ))
        (Function.update mk (L.getD (n - i) 0) (if t < bb (L.getD (n - i) 0) + m then 1 else 0)) := by
  obtain ⟨rtg, h1, h2⟩ := h
  set x := L.getD (n - i) 0 with hxdef
  have hxD : x ∉ tr_D L n i := tr_x_notmem ho hi
  have hpD : par x ∉ tr_D L n i := tr_par_notmem ho hi hx
  have hch : ∀ w < n, par w = x → w ∈ tr_D L n i := fun w hw hp => tr_child_mem ho hi hw hp
  have hpx : par x ≠ x := by intro e; exact hpD (by rw [e]; exact hch x hx e)
  have hpn : par x ≤ n := ho.parle x hx
  set S := tr_cs n par rtg (tr_D L n i) x with hS
  set Sp := tr_cs n par rtg (tr_D L n i) (par x) with hSp
  refine ⟨min S (t + 1), h1 x hx.le, min_le_right _ _, min Sp (t + 1), h1 (par x) hpn,
    min_le_right _ _, ?_⟩
  set r := tr_g t (bb x + min S (t + 1)) with hr
  refine ⟨Function.update rtg x r, fun y hy => ?_, fun u hu hm => ?_⟩
  · rw [tr_D_succ hi, ← hxdef, tr_cs_insert rtg _ hxD hx]
    by_cases hyp : y = par x
    · subst hyp; rw [Function.update_self, if_pos rfl, ← hSp]; congr 1; omega
    · rw [Function.update_of_ne hyp, if_neg (Ne.symm hyp), h1 y hy, add_zero]
  · rw [tr_D_succ hi, ← hxdef, Finset.mem_insert] at hm
    rcases hm with e | hm
    · subst e
      rw [tr_sv_children bb rtg _ hxD hch, Function.update_self, Function.update_self, ← hS, hr]
      unfold tr_g
      by_cases h3 : t < bb x + S
      · have h4 : t < bb x + min S (t + 1) := by omega
        simp only [if_pos h3, if_pos h4, and_self]
      · have h4 : ¬ t < bb x + min S (t + 1) := by omega
        have h5 : min S (t + 1) = S := by omega
        simp only [if_neg h3, if_neg h4, h5, and_self]
    · have hux : u ≠ x := by rintro rfl; exact hxD hm
      have hpu : par x ≠ u := by rintro e; exact hpD (e ▸ hm)
      rw [tr_sv_update bb rtg hpu, Function.update_of_ne hux, Function.update_of_ne hux]
      exact h2 u hu hm

theorem tr_rdata_final {t : ℕ} {bb : ℕ → ℕ} {cs mk : ℕ → ℤ} (ho : tr_ord n par L)
    (h : tr_rdata n t par bb L (n + 1) cs mk) :
    ∃ ret : ℕ → ℕ,
      let s : ℕ → ℕ := fun v =>
        (if v = n then 0 else bb v) + ∑ u ∈ (Finset.range n).filter (fun u => par u = v), ret u
      (∀ v ≤ n, ret v = if t < s v then 0 else s v) ∧
      ∀ v < n, mk v = if t < s v then 1 else 0 := by
  obtain ⟨rtg, -, h2⟩ := h
  let ret : ℕ → ℕ := fun v =>
    if v = n then tr_g t (∑ u ∈ (Finset.range n).filter (fun u => par u = n), rtg u) else rtg v
  have hsum : ∀ v, ∑ u ∈ (Finset.range n).filter (fun u => par u = v), ret u =
      ∑ u ∈ (Finset.range n).filter (fun u => par u = v), rtg u := by
    intro v
    refine Finset.sum_congr rfl (fun u hu => ?_)
    have : u ≠ n := by have := (Finset.mem_range.1 (Finset.mem_filter.1 hu).1); omega
    simp only [ret, if_neg this]
  refine ⟨ret, ?_⟩
  intro s
  have hs : ∀ v < n, s v = tr_sv n par bb rtg v := by
    intro v hv
    have : v ≠ n := by omega
    simp only [s, if_neg this, hsum]; rfl
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rcases Nat.lt_or_ge v n with hv' | hv'
    · have := (h2 v hv' (tr_D_full ho hv)).1
      simp only [ret, if_neg (show v ≠ n by omega), hs v hv', this]; rfl
    · have e : v = n := by omega
      subst e
      simp only [ret, s, if_true, hsum, zero_add]; rfl
  · rw [hs v hv]; exact (h2 v hv (tr_D_full ho hv.le)).2

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem tr_g_le (t s : ℕ) : tr_g t s ≤ t := by unfold tr_g; split_ifs <;> omega

theorem tr_absK {K : ℕ} {z : ℤ} (h0 : -(K : ℤ) ≤ z) (h1 : z ≤ K) : |z| ≤ (K : ℤ) := abs_le.2 ⟨h0, h1⟩

theorem tr_hi_setv {C : ISt} (x : Fin NV) (hx : x.val < 27) (w : ℤ) :
    ∀ z : Fin NV, 27 ≤ z.val → (C.setv x w).v z = C.v z := by
  intro z hz
  have : z ≠ x := by intro e; subst e; omega
  simp [this]

theorem tr_vonly_hi {C C' : ISt} {r d : Fin NV} (hr : r.val < 27) (hd : d.val < 27)
    (h : VOnly [r, d] C C') : ∀ z : Fin NV, 27 ≤ z.val → C'.v z = C.v z := by
  intro z hz
  refine h.2.2 z ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  constructor <;> (intro e; subst e; omega)

theorem tr_proc_runs (K : ℕ) (pa bm mk s3 : Fin NA) (vt : Fin NV) (hvt : 30 ≤ vt.val)
    (hms : mk ≠ s3) (hpm : pa ≠ mk) (n t x p m cp Bb : ℕ) (bbx : ℕ)
    (hR : Room K (4 * n + 8)) (hBb : 4 * Bb + 8 ≤ K) (ht : 4 * t + 8 ≤ K)
    (hxn : x < n) (hpn : p ≤ n) (hm : m ≤ t + 1) (hcp : cp ≤ t + 1) (hbx : bbx ≤ Bb)
    (D0 : ISt) (hX : D0.v tr_vX = x) (hvtv : D0.v vt = t) (hone : D0.v vONE = 1)
    (hbm : D0.a bm x = bbx) (hcs : D0.a s3 x = m) (hpa : D0.a pa x = p) (hcsp : D0.a s3 p = cp) :
    IRuns K (tr_proc pa bm mk s3 vt) D0 239 (fun C' =>
      C'.a = ((D0.seta mk x (if t < bbx + m then 1 else 0)).seta s3 p
        ((min (cp + tr_g t (bbx + m)) (t + 1) : ℕ) : ℤ)).a ∧ C'.e = D0.e ∧
      ∀ z : Fin NV, 27 ≤ z.val → C'.v z = D0.v z) := by
  have hR' := hR
  unfold Room at hR'
  have hvt27 : 27 ≤ vt.val := by omega
  have hv1 : 27 ≤ vONE.val := by decide
  have hwx : IWin K (x : ℤ) := tr_iwin (N := 4 * n + 8) hR (by omega) (by omega)
  have hwp : IWin K (p : ℤ) := tr_iwin (N := 4 * n + 8) hR (by omega) (by omega)
  have hrt := tr_g_le t (bbx + m)
  have hvtW : vt ∉ [tr_vR, tr_vD] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    constructor <;> (intro e; subst e; revert hvt; decide)
  unfold tr_proc
  refine IRuns.mono (c := 30 + (30 + (1 + (20 + ((max (cC 1 + (30 + (cC 0 + 0)))
      (cC 0 + (30 + (2 + 0))) + 5) + (30 + (30 + (1 + (20 + ((max 1 0 + 5) + (30 + 0))))))))))) ?_
    (by simp [cC_0, cC_1]) (fun _ h => h)

  refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.aget tr_vS bm tr_vX D0 (by rw [hX]; exact hwx))
    (fun D1 e1 => ?_)
  subst e1
  rw [hX, Int.toNat_natCast, hbm]

  refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.aget tr_vT s3 tr_vX _ (by simp +decide [hX]; exact hwx))
    (fun D2 e2 => ?_)
  subst e2
  simp +decide only [↓reduceIte, ISt.setv_v, ISt.setv_a, hX, Int.toNat_natCast, hcs]

  refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.add tr_vS tr_vS tr_vT _ (by
      simp +decide only [↓reduceIte, ISt.setv_v]
      exact tr_absK (by push_cast; omega) (by push_cast; omega)))
    (fun D3 e3 => ?_)
  subst e3
  simp +decide only [↓reduceIte, ISt.setv_v]
  set D3 := ((D0.setv tr_vS (bbx : ℤ)).setv tr_vT (m : ℤ)).setv tr_vS ((bbx : ℤ) + m) with hD3
  have h3v : ∀ z : Fin NV, 27 ≤ z.val → D3.v z = D0.v z := by
    intro z hz; rw [hD3, tr_hi_setv _ (by decide) _ z hz, tr_hi_setv _ (by decide) _ z hz,
      tr_hi_setv _ (by decide) _ z hz]
  have h3S : D3.v tr_vS = (bbx : ℤ) + m := by simp [hD3]

  refine IRuns.seqs_cons (P1 := _) (ltI_runs vt tr_vS tr_vR tr_vD D3 (by
      rw [h3v vt hvt27, hvtv, h3S]
      exact tr_absK (by push_cast; omega) (by push_cast; omega)) (by omega)) (fun D4 h4 => ?_)
  obtain ⟨h4r, h4a, h4e, h4v⟩ := h4
  have h4hi : ∀ z : Fin NV, 27 ≤ z.val → D4.v z = D0.v z := fun z hz =>
    (tr_vonly_hi (by decide) (by decide) ⟨h4a, h4e, h4v⟩ z hz).trans (h3v z hz)
  have h4X : D4.v tr_vX = x := by rw [h4v _ (by decide), hD3]; simp +decide [hX]
  have h4S : D4.v tr_vS = (bbx : ℤ) + m := by rw [h4v _ (by decide), h3S]
  rw [h3v vt hvt27, hvtv, h3S] at h4r

  refine IRuns.seqs_cons (P1 := fun D5 => D5.a = (D4.seta mk x (if t < bbx + m then 1 else 0)).a ∧
      D5.e = D4.e ∧ D5.v tr_vRt = (tr_g t (bbx + m) : ℤ) ∧
      ∀ z : Fin NV, z ≠ tr_vT → z ≠ tr_vRt → D5.v z = D4.v z) ?_ (fun D5 h5 => ?_)
  · refine IRuns.ite (fun hc => ?_) (fun hc => ?_)
    · have hlt : t < bbx + m := by
        by_contra hh; rw [h4r, if_neg (by push_cast; omega)] at hc; exact absurd hc (by norm_num)
      refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.setc tr_vT 1 D4 (by simp; omega)) (fun E1 e1 => ?_)
      subst e1
      refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.aset mk tr_vX tr_vT _ (by simp +decide [h4X]; exact hwx))
        (fun E2 e2 => ?_)
      subst e2
      refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.setc tr_vRt 0 _ (by simp)) (fun E3 e3 => ?_)
      subst e3
      refine (IRuns.seqs_nil _).mono (le_refl _) (fun E4 e4 => ?_)
      subst e4
      refine ⟨?_, rfl, ?_, fun z hz1 hz2 => ?_⟩
      · simp +decide only [↓reduceIte, ISt.setv_v, ISt.setv_a, ISt.seta_v, h4X, Int.toNat_natCast,
          if_pos hlt]; rfl
      · simp [tr_g, hlt]
      · simp only [ISt.setv_v, ISt.seta_v]
        rw [if_neg hz2, if_neg hz1]
    · have hlt : ¬ t < bbx + m := by
        intro hh; rw [h4r, if_pos (by push_cast; omega)] at hc; exact hc (by norm_num)
      refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.setc tr_vT 0 D4 (by simp)) (fun E1 e1 => ?_)
      subst e1
      refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.aset mk tr_vX tr_vT _ (by simp +decide [h4X]; exact hwx))
        (fun E2 e2 => ?_)
      subst e2
      refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.mov tr_vRt tr_vS _) (fun E3 e3 => ?_)
      subst e3
      refine (IRuns.seqs_nil _).mono (le_refl _) (fun E4 e4 => ?_)
      subst e4
      refine ⟨?_, rfl, ?_, fun z hz1 hz2 => ?_⟩
      · simp +decide only [↓reduceIte, ISt.setv_v, ISt.setv_a, ISt.seta_v, h4X, Int.toNat_natCast,
          if_neg hlt]; rfl
      · simp +decide only [↓reduceIte, ISt.setv_v, ISt.seta_v, h4S, tr_g, if_neg hlt]; push_cast; ring
      · simp only [ISt.setv_v, ISt.seta_v]
        rw [if_neg hz2, if_neg hz1]
  obtain ⟨h5a, h5e, h5rt, h5v⟩ := h5
  have h5hi : ∀ z : Fin NV, 27 ≤ z.val → D5.v z = D0.v z := fun z hz =>
    (h5v z (by intro e; subst e; revert hz; decide) (by intro e; subst e; revert hz; decide)).trans
      (h4hi z hz)
  have h5X : D5.v tr_vX = x := by rw [h5v _ (by decide) (by decide), h4X]
  have h5a3 : D5.a s3 = D0.a s3 := by
    rw [h5a]; funext l; simp only [ISt.seta_a, Ne.symm hms, false_and, if_false, h4a, hD3, ISt.setv_a]
  have h5apa : D5.a pa = D0.a pa := by
    rw [h5a]; funext l; simp only [ISt.seta_a, hpm, false_and, if_false, h4a, hD3, ISt.setv_a]

  refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.aget tr_vP pa tr_vX D5 (by rw [h5X]; exact hwx))
    (fun D6 e6 => ?_)
  subst e6
  rw [h5X, Int.toNat_natCast, h5apa, hpa]

  refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.aget tr_vT s3 tr_vP _ (by simp +decide; exact hwp))
    (fun D7 e7 => ?_)
  subst e7
  simp +decide only [↓reduceIte, ISt.setv_v, ISt.setv_a, Int.toNat_natCast, h5a3, hcsp]

  have h6rt : (D5.setv tr_vP (p : ℤ)).v tr_vRt = (tr_g t (bbx + m) : ℤ) := by simp +decide [h5rt]
  refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.add tr_vT tr_vT tr_vRt _ (by
      simp +decide only [↓reduceIte, ISt.setv_v, h5rt]
      exact tr_absK (by push_cast; omega) (by push_cast; omega)))
    (fun D8 e8 => ?_)
  subst e8
  simp +decide only [↓reduceIte, ISt.setv_v, h5rt]
  set D8 := ((D5.setv tr_vP (p : ℤ)).setv tr_vT (cp : ℤ)).setv tr_vT ((cp : ℤ) + (tr_g t (bbx + m) : ℤ))
    with hD8
  have h8hi : ∀ z : Fin NV, 27 ≤ z.val → D8.v z = D0.v z := by
    intro z hz; rw [hD8, tr_hi_setv _ (by decide) _ z hz, tr_hi_setv _ (by decide) _ z hz,
      tr_hi_setv _ (by decide) _ z hz, h5hi z hz]
  have h8T : D8.v tr_vT = (cp : ℤ) + (tr_g t (bbx + m) : ℤ) := by simp [hD8]
  have h8P : D8.v tr_vP = (p : ℤ) := by simp +decide [hD8]

  refine IRuns.seqs_cons (P1 := _) (ltI_runs vt tr_vT tr_vR tr_vD D8 (by
      rw [h8hi vt hvt27, hvtv, h8T]
      exact tr_absK (by push_cast; omega) (by push_cast; omega)) (by omega)) (fun D9 h9 => ?_)
  obtain ⟨h9r, h9a, h9e, h9v⟩ := h9
  rw [h8hi vt hvt27, hvtv, h8T] at h9r

  refine IRuns.seqs_cons (P1 := fun D10 => D10.a = D9.a ∧ D10.e = D9.e ∧
      D10.v tr_vT = ((min (cp + tr_g t (bbx + m)) (t + 1) : ℕ) : ℤ) ∧
      ∀ z : Fin NV, z ≠ tr_vT → D10.v z = D9.v z) ?_ (fun D10 h10 => ?_)
  · refine IRuns.ite (fun hc => ?_) (fun hc => ?_)
    · have hlt : t < cp + tr_g t (bbx + m) := by
        by_contra hh; rw [h9r, if_neg (by push_cast; omega)] at hc; exact absurd hc (by norm_num)
      refine (IRuns.add tr_vT vt vONE D9 (by
        rw [h9v vt hvtW,
          h9v vONE (by decide), h8hi vt hvt27, h8hi vONE hv1, hvtv, hone]
        exact tr_absK (by push_cast; omega) (by push_cast; omega))).mono (le_refl _) (fun D10 e10 => ?_)
      subst e10
      refine ⟨rfl, rfl, ?_, fun z hz => by simp [hz]⟩
      simp only [ISt.setv_v, if_true]
      rw [h9v vt hvtW,
          h9v vONE (by decide), h8hi vt hvt27, h8hi vONE hv1, hvtv, hone]
      rw [show min (cp + tr_g t (bbx + m)) (t + 1) = t + 1 by omega]; push_cast; ring
    · have hlt : ¬ t < cp + tr_g t (bbx + m) := by
        intro hh; rw [h9r, if_pos (by push_cast; omega)] at hc; exact hc (by norm_num)
      refine (IRuns.skip D9).mono (by omega) (fun D10 e10 => ?_)
      subst e10
      refine ⟨rfl, rfl, ?_, fun z _ => rfl⟩
      rw [h9v _ (by decide), h8T, show min (cp + tr_g t (bbx + m)) (t + 1) = cp + tr_g t (bbx + m) by
        omega]; push_cast; ring
  obtain ⟨h10a, h10e, h10T, h10v⟩ := h10
  have h10P : D10.v tr_vP = (p : ℤ) := by rw [h10v _ (by decide), h9v _ (by decide), h8P]

  refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.aset s3 tr_vP tr_vT D10 (by rw [h10P]; exact hwp))
    (fun D11 e11 => ?_)
  subst e11
  refine (IRuns.seqs_nil _).mono (le_refl _) (fun D12 e12 => ?_)
  subst e12
  rw [h10P, Int.toNat_natCast, h10T]
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · funext s l
    simp only [ISt.seta_a, h10a, h9a, hD8, ISt.setv_a, h5a, h4a, hD3]
  · simp only [ISt.seta_e, h10e, h9e, hD8, ISt.setv_e, h5e, h4e, hD3]
  · simp only [ISt.seta_v]
    rw [h10v z (by intro e; subst e; revert hz; decide), tr_vonly_hi (by decide) (by decide)
      ⟨h9a, h9e, h9v⟩ z hz, h8hi z hz]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def tr_rinv (n t : ℕ) (par bb : ℕ → ℕ) (L : List ℕ) (R0 : ISt) (mk s3 : Fin NA) (i : ℕ) (C : ISt) :
    Prop :=
  (∀ z : Fin NV, 30 ≤ z.val → C.v z = R0.v z) ∧ (∀ s, s ≠ mk → s ≠ s3 → C.a s = R0.a s) ∧
    C.e = R0.e ∧ tr_rdata n t par bb L i (C.a s3) (C.a mk)

theorem tr_seta_self (A : ISt) (t : Fin NA) (k : ℕ) (w : ℤ) :
    (A.seta t k w).a t = Function.update (A.a t) k w := by
  funext l; simp [ISt.seta_a, Function.update_apply]

theorem tr_seta_ne (A : ISt) {t s : Fin NA} (h : s ≠ t) (k : ℕ) (w : ℤ) : (A.seta t k w).a s = A.a s := by
  funext l; simp [ISt.seta_a, h]

theorem tr_rev_step (K : ℕ) (pa bm mk s3 s4 : Fin NA) (vt : Fin NV) (hvt : 30 ≤ vt.val)
    (hms : mk ≠ s3) (hpm : pa ≠ mk) (hps : pa ≠ s3) (hbm : bm ≠ mk) (hbs : bm ≠ s3) (h4m : s4 ≠ mk)
    (h43 : s4 ≠ s3) (n t Bb : ℕ) (par bb : ℕ → ℕ) (L : List ℕ)
    (hR : Room K (4 * n + 8)) (hBb : 4 * Bb + 8 ≤ K) (ht : 4 * t + 8 ≤ K) (hbb : ∀ v < n, bb v ≤ Bb)
    (ho : tr_ord n par L) (R0 : ISt) (hvN : R0.v vN = n) (hvt0 : R0.v vt = t) (hone : R0.v vONE = 1)
    (hpa : ∀ v < n, R0.a pa v = par v) (hbmv : ∀ v < n, R0.a bm v = bb v)
    (hq : ∀ j < n + 1, R0.a s4 j = L.getD j 0)
    (i : ℕ) (hi : i < n + 1) (C : ISt) (hC : tr_rinv n t par bb L R0 mk s3 i C) (hI : C.v tr_vI2 = i) :
    IRuns K (tr_revBody pa bm mk s3 s4 vt) C 295 (fun C' => tr_rinv n t par bb L R0 mk s3 (i + 1) C' ∧
      ∀ z : Fin NV, 27 ≤ z.val → C'.v z = C.v z) := by
  obtain ⟨hcv, hca, hce, hcd⟩ := hC
  have hR' := hR
  unfold Room at hR'
  have hvt27 : 27 ≤ vt.val := by omega
  have hCN : C.v vN = n := by rw [hcv vN (by decide), hvN]
  have hCt : C.v vt = t := by rw [hcv vt hvt, hvt0]
  have hC1 : C.v vONE = 1 := by rw [hcv vONE (by decide), hone]
  set x := L.getD (n - i) 0 with hx
  have hxn : x ≤ n := ho.le x (tr_getD_mem (by rw [ho.len]; omega))
  unfold tr_revBody
  refine IRuns.mono (c := 1 + (30 + (20 + ((max 239 0 + 5) + 0)))) ?_ (by simp) (fun _ h => h)

  refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.sub tr_vK vN tr_vI2 C (by
      rw [hCN, hI]; exact tr_absK (by push_cast; omega) (by push_cast; omega))) (fun C1 e1 => ?_)
  subst e1
  rw [hCN, hI, show (n : ℤ) - i = ((n - i : ℕ) : ℤ) by push_cast [show i ≤ n by omega]; ring]

  refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.aget tr_vX s4 tr_vK _ (by
      simp; exact tr_iwin (N := 4 * n + 8) hR (by omega) (by omega))) (fun C2 e2 => ?_)
  subst e2
  simp only [ISt.setv_v, if_true, ISt.setv_a, Int.toNat_natCast]
  rw [hca s4 h4m h43, hq _ (by omega), ← hx]
  set C2 := (C.setv tr_vK ((n - i : ℕ) : ℤ)).setv tr_vX (x : ℤ) with hC2
  have h2hi : ∀ z : Fin NV, 27 ≤ z.val → C2.v z = C.v z := by
    intro z hz; rw [hC2, tr_hi_setv _ (by decide) _ z hz, tr_hi_setv _ (by decide) _ z hz]

  refine IRuns.seqs_cons (P1 := _) (ltI_runs tr_vX vN tr_vR tr_vD C2 (by
      rw [h2hi vN (by decide), hCN]; simp only [hC2, ISt.setv_v, if_true]
      exact tr_absK (by push_cast; omega) (by push_cast; omega)) (by omega)) (fun C3 h3 => ?_)
  obtain ⟨h3r, h3a, h3e, h3v⟩ := h3
  have h3hi : ∀ z : Fin NV, 27 ≤ z.val → C3.v z = C.v z := fun z hz =>
    (tr_vonly_hi (by decide) (by decide) ⟨h3a, h3e, h3v⟩ z hz).trans (h2hi z hz)
  have h3X : C3.v tr_vX = x := by rw [h3v _ (by decide)]; simp [hC2]
  rw [h2hi vN (by decide), hCN] at h3r
  simp only [hC2, ISt.setv_v, if_true] at h3r
  have h3A : C3.a = C.a := by rw [h3a, hC2]; rfl
  have h3E : C3.e = C.e := by rw [h3e, hC2]; rfl

  refine IRuns.seqs_cons (c1 := max 239 0 + 5) (c2 := 0) (P1 := fun C' =>
      tr_rinv n t par bb L R0 mk s3 (i + 1) C' ∧ ∀ z : Fin NV, 27 ≤ z.val → C'.v z = C.v z)
    (IRuns.ite (fun hc => ?_) (fun hc => ?_)) (fun C' h' => (IRuns.seqs_nil _).mono (le_refl _)
      (fun _ e => e ▸ h'))
  · have hxl : x < n := by
      by_contra hh; rw [h3r, if_neg (by push_cast; omega)] at hc; exact absurd hc (by norm_num)
    obtain ⟨m, hm, hmt, cp, hcp, hcpt, hnew⟩ := tr_rdata_step ho hi hxl hcd
    rw [← hx] at hm hcp hnew
    have hpn : par x ≤ n := ho.parle x hxl
    refine (tr_proc_runs K pa bm mk s3 vt hvt hms hpm n t x (par x) m cp Bb (bb x) hR hBb ht hxl hpn
      hmt hcpt (hbb x hxl) C3 h3X (by rw [h3hi vt hvt27, hCt]) (by rw [h3hi vONE (by decide), hC1])
      (by rw [h3A, hca bm hbm hbs, hbmv x hxl]) (by rw [h3A, hm])
      (by rw [h3A, hca pa hpm hps, hpa x hxl]) (by rw [h3A, hcp])).mono (le_refl _) (fun C' hC' => ?_)
    obtain ⟨g1, g2, g3⟩ := hC'
    refine ⟨⟨fun z hz => by rw [g3 z (by omega), h3hi z (by omega), hcv z hz], fun s h1 h2 => ?_,
      by rw [g2, h3E, hce], ?_⟩, fun z hz => by rw [g3 z hz, h3hi z hz]⟩
    · rw [g1, tr_seta_ne _ h2, tr_seta_ne _ h1, h3A, hca s h1 h2]
    · rw [g1, tr_seta_self, tr_seta_ne _ hms, tr_seta_ne _ (Ne.symm hms), tr_seta_self, h3A]
      exact hnew
  · have hxe : x = n := by
      by_contra hh; rw [h3r, if_pos (by push_cast; omega)] at hc; exact hc (by norm_num)
    refine (IRuns.skip _).mono (by omega) (fun C' e => ?_)
    subst e
    refine ⟨⟨fun z hz => by rw [h3hi z (by omega), hcv z hz], fun s h1 h2 => by rw [h3A, hca s h1 h2],
      by rw [h3E, hce], ?_⟩, h3hi⟩
    rw [h3A]
    exact tr_rdata_skip hi (by rw [← hx]; exact hxe) hcd

theorem tr_rev_runs (K : ℕ) (pa bm mk s3 s4 : Fin NA) (vt : Fin NV) (hvt : 30 ≤ vt.val)
    (hms : mk ≠ s3) (hpm : pa ≠ mk) (hps : pa ≠ s3) (hbm : bm ≠ mk) (hbs : bm ≠ s3) (h4m : s4 ≠ mk)
    (h43 : s4 ≠ s3) (n t Bb : ℕ) (par bb : ℕ → ℕ) (L : List ℕ)
    (hR : Room K (4 * n + 8)) (hBb : 4 * Bb + 8 ≤ K) (ht : 4 * t + 8 ≤ K) (hbb : ∀ v < n, bb v ≤ Bb)
    (ho : tr_ord n par L) (R0 : ISt) (hvN : R0.v vN = n) (hvt0 : R0.v vt = t) (hone : R0.v vONE = 1)
    (hnp1 : R0.v vNP1 = n + 1)
    (hpa : ∀ v < n, R0.a pa v = par v) (hbmv : ∀ v < n, R0.a bm v = bb v)
    (hq : ∀ j < n + 1, R0.a s4 j = L.getD j 0) (h0 : ∀ y ≤ n, R0.a s3 y = 0) :
    IRuns K (hfor tr_vI2 tr_vC2 vNP1 vONE (tr_revBody pa bm mk s3 s4 vt)) R0 ((n + 1) * (295 + 7) + 10)
      (tr_rinv n t par bb L R0 mk s3 (n + 1)) := by
  have hR' := hR
  unfold Room at hR'
  refine ifor_runs_le (K := K) tr_vI2 tr_vC2 vNP1 vONE (by decide) (by decide) (by decide) _ (n + 1) 295
    (tr_rinv n t par bb L R0 mk s3) R0 (by rw [hnp1]; push_cast; ring) hone (by decide) (by decide)
    (by omega) (fun k B w hB => ?_) ⟨fun _ _ => rfl, fun _ _ _ => rfl, rfl, tr_rdata_zero _ _ _ _ _ _ _ h0⟩
    (fun k hk B hB hi hc ho1 => ?_)
  · obtain ⟨h1, h2, h3, h4⟩ := hB
    have f : ∀ x : Fin NV, x.val < 30 → ∀ z : Fin NV, 30 ≤ z.val → (B.setv x w).v z = R0.v z := by
      intro x hx z hz
      have : z ≠ x := by intro e; subst e; omega
      simp only [ISt.setv_v, if_neg this]; exact h1 z hz
    exact ⟨⟨f tr_vI2 (by decide), h2, h3, h4⟩, ⟨f tr_vC2 (by decide), h2, h3, h4⟩⟩
  · refine (tr_rev_step K pa bm mk s3 s4 vt hvt hms hpm hps hbm hbs h4m h43 n t Bb par bb L hR hBb ht hbb
      ho R0 hvN hvt0 hone hpa hbmv hq k hk B hB hi).mono (le_refl _) (fun C' hC' => ?_)
    obtain ⟨g1, g2⟩ := hC'
    exact ⟨g1, by rw [g2 _ (by decide), hi], by rw [g2 _ (by decide), hc],
      by rw [g2 _ (by decide), ho1]⟩

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem tr_mem_scratch (x : Fin NV) (k : ℕ) : x ∈ scratchV k ↔ x.val < k := by
  simp [scratchV]

theorem tr_init_runs (K n : ℕ) (s3 : Fin NA) (B : ISt) (hR : Room K (4 * n + 8))
    (hnp1 : B.v vNP1 = n + 1) (hone : B.v vONE = 1) :
    IRuns K (tr_initCs s3) B (cC 0 + ((n + 1) * (30 + 7) + 10 + 0)) (fun B' =>
      tr_fr B B' [s3] ∧ ∀ y < n + 1, B'.a s3 y = 0) := by
  have hR' := hR
  unfold Room at hR'
  unfold tr_initCs
  refine IRuns.seqs_cons (P1 := (· = _)) (IRuns.setc tr_vZ 0 B (by simp)) (fun B1 e1 => ?_)
  subst e1
  refine IRuns.seqs_cons (P1 := fun C => tr_fr B C [s3] ∧ ∀ y < n + 1, C.a s3 y = 0) ?_
    (fun C h => (IRuns.seqs_nil _).mono (le_refl _) (fun _ e => e ▸ h))
  refine (ifor_runs_le (K := K) tr_vI tr_vC vNP1 vONE (by decide) (by decide) (by decide) _ (n + 1) 30
    (fun k C => tr_fr B C [s3] ∧ C.v tr_vZ = 0 ∧ ∀ y < k, C.a s3 y = 0) (B.setv tr_vZ 0)
    (by simp +decide [hnp1]) (by simp +decide [hone]) (by decide) (by decide) (by omega)
    (fun k C w hC => ⟨⟨tr_fr_setv hC.1 _ (by decide) _, by simp +decide [hC.2.1], hC.2.2⟩,
      ⟨tr_fr_setv hC.1 _ (by decide) _, by simp +decide [hC.2.1], hC.2.2⟩⟩)
    ⟨tr_fr_setv (tr_fr_refl B _) _ (by decide) _, by simp, fun y hy => absurd hy (Nat.not_lt_zero _)⟩
    (fun k hk C hC hi hc ho => ?_)).mono (le_refl _) (fun C h => ⟨h.1, h.2.2⟩)
  have hw : IWin K (k : ℤ) := tr_iwin (N := 4 * n + 8) hR (by omega) (by omega)
  refine (IRuns.aset s3 tr_vI tr_vZ C (by rw [hi]; exact hw)).mono (le_refl _) (fun C' e => ?_)
  subst e
  refine ⟨⟨tr_fr_seta hC.1 _ (by simp) _ _, hC.2.1, fun y hy => ?_⟩, hi, hc, ho⟩
  rw [hi, Int.toNat_natCast]
  simp only [ISt.seta_a, true_and]
  by_cases hyk : y = k
  · rw [if_pos hyk, hC.2.1]
  · rw [if_neg hyk]; exact hC.2.2 y (by omega)

def tr_cost (n : ℕ) : ℕ :=
  500 * (n + (n + 1) + 1) + ((cC 0 + ((n + 1) * (30 + 7) + 10 + 0)) +
    (300 * (n + 1) + (((n + 1) * (295 + 7) + 10) + 0)))

theorem tr_cost_le (n : ℕ) : tr_cost n ≤ 5000 * (n + 1) := by
  unfold tr_cost; simp only [cC_0]; omega

theorem tree_ok (csr : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → HS) (hc : CSRSpec csr) :
    TreeSpec' (treeProg csr) := by
  intro K pa bm mk s1 s2 s3 s4 s5 vt hnd hvt A n t par bb dep hvN hvNP1 hvt0 hone hpar hbm hR hBb ht
  have hR' := hR
  unfold Room at hR'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnd
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, ⟨b1, b2, b3, b4, b5, b6⟩, ⟨c1, c2, c3, c4, c5⟩,
    ⟨d1, d2, d3, d4⟩, ⟨e1, e2, e3⟩, ⟨f1, f2⟩, g1⟩ := hnd
  have hpar' : ∀ v < n, par v ≤ n ∧ (par v < n → dep (par v) < dep v) := fun v hv =>
    (hpar v hv).2
  unfold treeProg
  refine IRuns.mono (c := tr_cost n) ?_ (tr_cost_le n) (fun _ h => h)
  unfold tr_cost

  refine IRuns.seqs_cons (hc K pa s1 s2 s3 vN vNP1 (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        and_true]
      exact ⟨⟨a3, a4, a5⟩, ⟨d1, d2⟩, e1, not_false⟩) (by decide) (by decide) A n (n + 1) par hvN
      (by rw [hvNP1]; push_cast; ring) hone
      (fun i hi => ⟨(hpar i hi).1, by have := (hpar i hi).2.1; omega⟩)
      (by unfold Room; omega)) (fun B1 h1 => ?_)
  obtain ⟨⟨f1v, f1a, f1e⟩, hst, hord⟩ := h1
  have h1hi : ∀ z : Fin NV, 30 ≤ z.val → B1.v z = A.v z := fun z hz =>
    f1v z (by rw [tr_mem_scratch]; omega)
  have h1a : ∀ s, s ∉ [s1, s2, s3] → B1.a s = A.a s := f1a

  refine IRuns.seqs_cons (tr_init_runs K n s3 B1 hR (by rw [h1hi _ (by decide), hvNP1])
    (by rw [h1hi _ (by decide), hone])) (fun B2 h2 => ?_)
  obtain ⟨f2, hz⟩ := h2
  have h2s : ∀ s, s ≠ s3 → B2.a s = B1.a s := fun s hs => f2.2.1 s (by simpa using hs)
  have hcsr : tr_csr B2 n par s1 s2 := by
    refine tr_csr_of B2 n par s1 s2 (fun c hc' => ?_) (fun c hc' => ?_)
    · rw [h2s s1 d2]; exact hst c hc'
    · rw [h2s s1 d2, h2s s2 e1]; exact hord c hc'

  refine IRuns.seqs_cons (tr_bfs_runs K n par s1 s2 s4 d3 e2 B2 hR
    (by rw [f2.1 _ (by decide), h1hi _ (by decide), hvN])
    (by rw [f2.1 _ (by decide), h1hi _ (by decide), hone]) hcsr) (fun B3 h3 => ?_)
  obtain ⟨f3, H, hv, hend, hq⟩ := h3
  have ho : tr_ord n par (tr_bfs n par H) := tr_ord_bfs n par dep hpar' H hv hend
  have hH : H = n + 1 := by rw [← hend]; exact ho.len
  subst hH
  have h3s : ∀ s, s ≠ s4 → B3.a s = B2.a s := fun s hs => f3.2.1 s (by simpa using hs)
  have hv3 : ∀ z : Fin NV, 30 ≤ z.val → B3.v z = A.v z := fun z hz => by
    rw [f3.1 z hz, f2.1 z hz, h1hi z hz]
  have ha3 : ∀ s, s ∉ [s1, s2, s3, s4] → B3.a s = A.a s := fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
    rw [h3s s hs.2.2.2, h2s s hs.2.2.1, h1a s (by simp [hs.1, hs.2.1, hs.2.2.1])]
  have hpa3 : B3.a pa = A.a pa := ha3 pa (by simp [a3, a4, a5, a6])
  have hbm3 : B3.a bm = A.a bm := ha3 bm (by simp [b2, b3, b4, b5])

  set Bb := ∑ v ∈ Finset.range n, bb v with hBbdef
  have hbb : ∀ v < n, bb v ≤ Bb := fun v hv =>
    Finset.single_le_sum (f := bb) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hv)
  refine IRuns.seqs_cons (tr_rev_runs K pa bm mk s3 s4 vt hvt c3 a2 a5 b1 b4 (Ne.symm c4) (Ne.symm f1)
    n t Bb par bb (tr_bfs n par (n + 1)) hR hBb ht hbb ho B3 (by rw [hv3 _ (by decide), hvN])
    (by rw [hv3 vt hvt, hvt0]) (by rw [hv3 _ (by decide), hone]) (by rw [hv3 _ (by decide), hvNP1])
    (fun v hv => by rw [hpa3]; exact (hpar v hv).1) (fun v hv => by rw [hbm3]; exact hbm v hv)
    (fun j hj => hq j hj) (fun y hy => by rw [h3s s3 f1]; exact hz y (by omega)))
    (fun B4 h4 => ?_)
  refine (IRuns.seqs_nil _).mono (le_refl _) (fun B5 e5 => ?_)
  subst e5
  obtain ⟨g4v, g4a, g4e, g4d⟩ := h4
  refine ⟨⟨fun x hx => ?_, fun s hs => ?_, ?_⟩, tr_rdata_final ho g4d⟩
  · rw [tr_mem_scratch] at hx
    rw [g4v x (by omega), hv3 x (by omega)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
    rw [g4a s hs.1 hs.2.2.2.1, ha3 s (by simp [hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1])]
  · rw [g4e, f3.2.2, f2.2.2, f1e]

end ChenCapacityTerminals.Exact.HV

end


