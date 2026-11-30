-- Prove2me | Definitions.hex_12.hex_21.Def_WSR_PGL1
-- name    : WSR_PGL1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T22:50:29.505266+00:00
-- url     : https://prove2.me/theorems/1221f47f-e756-58aa-93c2-7927a6beded1
-- title:
--   Two-master roommates program verification unit WSR_PGL1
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
namespace WSR.GL
open Light TwoMasterRoommates.Capped WSR
variable {N : ℕ}
theorem le_foldl_max (l : List ℤ) : ∀ b : ℤ, b ≤ l.foldl max b ∧ ∀ a ∈ l, a ≤ l.foldl max b := by
  induction l with
  | nil => intro b; simp
  | cons c l ih =>
    intro b
    obtain ⟨h1, h2⟩ := ih (max b c)
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact le_trans (le_max_right _ _) h1
    · exact h2 a ha
theorem foldl_max_le (l : List ℤ) (c : ℤ) (hl : ∀ a ∈ l, a ≤ c) :
    ∀ b : ℤ, b ≤ c → l.foldl max b ≤ c := by
  induction l with
  | nil => intro b hb; simpa using hb
  | cons d l ih =>
    intro b hb
    simp only [List.foldl_cons]
    exact ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) _
      (max_le hb (hl d (List.mem_cons_self)))
theorem le_maxRank (f : Fin N → ℤ) (x : Fin N) : f x ≤ maxRank f := by
  unfold maxRank
  apply (le_foldl_max _ _).2
  rw [Finset.mem_toList]
  unfold attained
  classical
  exact Finset.mem_image_of_mem f (Finset.mem_univ x)
theorem maxRank_le (f : Fin N → ℤ) (c : ℤ) (hc : -1 ≤ c) (h : ∀ x, f x ≤ c) : maxRank f ≤ c := by
  unfold maxRank
  apply foldl_max_le _ _ _ _ hc
  intro a ha
  rw [Finset.mem_toList] at ha
  unfold attained at ha
  classical
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
  exact h x
theorem maxRank_eq (f : Fin N → ℤ) (m : ℤ) (hN : 0 < N) (hf : ∀ x, 0 ≤ f x)
    (h1 : 0 ≤ m) (h2 : ∀ x, f x ≤ m) (h3 : m = 0 ∨ ∃ x, m = f x) : maxRank f = m := by
  apply le_antisymm (maxRank_le f m (by omega) h2)
  rcases h3 with h | ⟨x, rfl⟩
  · rw [h]; exact le_trans (hf ⟨0, hN⟩) (le_maxRank f _)
  · exact le_maxRank f x
def Succ (D : Instance ℤ N) (s t : BatchState N) : Prop :=
  ∃ (I : ℤ) (teb tz hl ht : Option (ActualEdge N)) (q2 : ℕ),
    t = succE s (localInstance D s) I teb tz hl ht q2 ∧
    ABatchE (localInstance D s) s I teb tz hl ht q2
def lev (s : BatchState N) : ℤ := s.i + s.j
abbrev Reach (D : Instance ℤ N) (s : BatchState N) : Prop :=
  Relation.ReflTransGen (BatchArc D) (init D) s
theorem loc_a_lt {D : Instance ℤ N} (hD : DenseWF N D) (s : BatchState N) (v : Fin N) :
    (localInstance D s).a v < N := by
  unfold localInstance; split
  · exact (hD.2.1 v).2
  · exact (hD.2.2.1 v).2
theorem loc_b_lt {D : Instance ℤ N} (hD : DenseWF N D) (s : BatchState N) (v : Fin N) :
    (localInstance D s).b v < N := by
  unfold localInstance; split
  · exact (hD.2.2.1 v).2
  · exact (hD.2.1 v).2
theorem loc_a_nn {D : Instance ℤ N} (hD : DenseWF N D) (s : BatchState N) (v : Fin N) :
    0 ≤ (localInstance D s).a v := by
  unfold localInstance; split
  · exact (hD.2.1 v).1
  · exact (hD.2.2.1 v).1
theorem loc_b_nn {D : Instance ℤ N} (hD : DenseWF N D) (s : BatchState N) (v : Fin N) :
    0 ≤ (localInstance D s).b v := by
  unfold localInstance; split
  · exact (hD.2.2.1 v).1
  · exact (hD.2.1 v).1
theorem abp_facts {F : Instance ℤ N} {s : BatchState N} {I : ℤ}
    {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} (h : ABatchP F s I teb tz hl ht q2) :
    StateBounds F s ∧ s.i < I ∧ I ≤ maxRank F.a ∧ q2 ≤ N ∧
      (thE F s I teb tz hl ht).card ≤ 2 := by
  unfold ABatchP at h
  obtain ⟨h1, h2, h3, h4, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h22, -⟩ := h
  exact ⟨h1, h2, h3, h4, h22⟩
theorem succ_props {D : Instance ℤ N} (hD : DenseWF N D) {s t : BatchState N}
    (h : Succ D s t) : Valid N t ∧ lev s < lev t := by
  obtain ⟨I, teb, tz, hl, ht, q2, rfl, hE, -⟩ := h
  obtain ⟨hsb, hiI, hI, hq2, hc⟩ := abp_facts hE
  have hma : maxRank (localInstance D s).a ≤ N :=
    maxRank_le _ _ (by omega) (fun v => (loc_a_lt hD s v).le)
  have hmb : maxRank (localInstance D s).b ≤ N :=
    maxRank_le _ _ (by omega) (fun v => (loc_b_lt hD s v).le)
  obtain ⟨hs1, -, hs3, hs4, -⟩ := hsb
  refine ⟨⟨?_, ?_, ?_, ?_, hq2, hc⟩, ?_⟩ <;> simp only [succE, lev] <;> omega
theorem init_valid (D : Instance ℤ N) : Valid N (init D) := by
  simp [Valid, init]
theorem reach_valid {D : Instance ℤ N} (hD : DenseWF N D) {s : BatchState N} (h : Reach D s) :
    Valid N s := by
  induction h with
  | refl => exact init_valid D
  | tail _ hab _ => exact (succ_props hD ((arc_iff D hD _ _).1 hab)).1
theorem valid_lev {s : BatchState N} (h : Valid N s) : -2 ≤ lev s ∧ lev s ≤ 2 * N := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h
  simp only [lev]; omega
def S1 (N : ℕ) : ℕ := EC N * HC N
def S2 (N : ℕ) : ℕ := EC N * S1 N
def S3 (N : ℕ) : ℕ := EC N * S2 N
def RB (N : ℕ) : ℕ := (N + 1) * S3 N
def oc (s : BatchState N) : ℕ := if s.orientA then 1 else 0
noncomputable def rcode (N : ℕ) (s : BatchState N) : ℕ :=
  (((s.q * EC N + ecode N s.ea) * EC N + ecode N s.eb) * EC N + ecode N s.z) * HC N + hcode N s.h
noncomputable def key (N : ℕ) (s : BatchState N) : ℕ :=
  (oc s * (N + 2) + (s.i + 1).toNat) * RB N + rcode N s
theorem gidx_eq (s : BatchState N) :
    gidx N s = ((oc s * (N + 2) + (s.i + 1).toNat) * (N + 2) + (s.j + 1).toNat) * RB N +
      rcode N s := by
  unfold gidx rcode RB S3 S2 S1 oc; ring
theorem GSZ_eq (N : ℕ) : GSZ N = 2 * (N + 2) * (N + 2) * RB N := by
  unfold GSZ RB S3 S2 S1; ring
theorem radix_inj {a b a' b' R : ℕ} (hb : b < R) (hb' : b' < R) (h : a * R + b = a' * R + b') :
    a = a' ∧ b = b' := by
  have hR : 0 < R := by omega
  have e1 : (a * R + b) / R = a := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hb]; simp
  have e2 : (a' * R + b') / R = a' := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hb']; simp
  have e3 : a = a' := by rw [← e1, ← e2, h]
  subst e3; exact ⟨rfl, by omega⟩
theorem radix_lt {a b R A : ℕ} (hb : b < R) (ha : a < A) : a * R + b < A * R := by
  have : (a + 1) * R ≤ A * R := Nat.mul_le_mul_right _ ha
  nlinarith
theorem ecode_lt (e : Option (ActualEdge N)) : ecode N e < EC N := by
  unfold EC
  cases e with
  | none => simp [ecode]
  | some e =>
    simp only [ecode]
    have h1 := e.1.isLt; have h2 := e.2.isLt
    have : (e.1 : ℕ) * N + e.2 < N * N := by
      have := radix_lt (a := (e.1 : ℕ)) (b := (e.2 : ℕ)) (R := N) (A := N) h2 h1
      linarith
    omega
theorem hc1_le (h : Finset (Fin N)) : hc1 N h ≤ N ∧ 0 ≤ hc1 N h := by
  unfold hc1; split
  · constructor
    · have := (h.min' ‹_›).isLt; omega
    · positivity
  · simp
theorem hc2_le (h : Finset (Fin N)) : hc2 N h ≤ N ∧ 0 ≤ hc2 N h := by
  unfold hc2; split
  · rename_i hh
    constructor
    · have := (h.max' hh.1).isLt; omega
    · positivity
  · simp
theorem hcode_lt (h : Finset (Fin N)) : hcode N h < HC N := by
  unfold hcode HC
  obtain ⟨a1, a2⟩ := hc1_le h
  obtain ⟨b1, b2⟩ := hc2_le h
  have e1 : (hc1 N h).toNat ≤ N := by omega
  have e2 : (hc2 N h).toNat ≤ N := by omega
  exact radix_lt (by omega) (by omega)
theorem rcode_lt {s : BatchState N} (hs : Valid N s) : rcode N s < RB N := by
  unfold rcode RB S3 S2 S1
  have hq : s.q < N + 1 := by have := hs.2.2.2.2.1; omega
  have a1 := radix_lt (R := EC N) (ecode_lt s.ea) hq
  have a2 := radix_lt (R := EC N) (ecode_lt s.eb) a1
  have a3 := radix_lt (R := EC N) (ecode_lt s.z) a2
  have a4 := radix_lt (R := HC N) (hcode_lt s.h) a3
  calc _ < (N + 1) * EC N * EC N * EC N * HC N := a4
    _ = _ := by ring
theorem valid_i {s : BatchState N} (hs : Valid N s) : (s.i + 1).toNat < N + 2 := by
  have := hs.1; have := hs.2.1; omega
theorem valid_j {s : BatchState N} (hs : Valid N s) : (s.j + 1).toNat < N + 2 := by
  have := hs.2.2.1; have := hs.2.2.2.1; omega
theorem oc_lt (s : BatchState N) : oc s < 2 := by unfold oc; split <;> omega
theorem gidx_lt {s : BatchState N} (hs : Valid N s) : gidx N s < GSZ N := by
  rw [gidx_eq, GSZ_eq]
  have a1 := radix_lt (R := N + 2) (valid_i hs) (oc_lt s)
  have a2 := radix_lt (R := N + 2) (valid_j hs) a1
  have a3 := radix_lt (R := RB N) (rcode_lt hs) a2
  calc _ < 2 * (N + 2) * (N + 2) * RB N := a3
    _ = _ := by ring
theorem key_lt {s : BatchState N} (hs : Valid N s) : key N s < 2 * (N + 2) * RB N := by
  unfold key
  have a1 := radix_lt (R := N + 2) (valid_i hs) (oc_lt s)
  have a3 := radix_lt (R := RB N) (rcode_lt hs) a1
  calc _ < 2 * (N + 2) * RB N := a3
    _ = _ := by ring
end WSR.GL
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.GL
open Light TwoMasterRoommates.Capped WSR
variable {N : ℕ}
theorem EC_pos (N : ℕ) : 0 < EC N := by unfold EC; omega
theorem HC_pos (N : ℕ) : 0 < HC N := by unfold HC; positivity
theorem S1_pos (N : ℕ) : 0 < S1 N := by unfold S1; exact Nat.mul_pos (EC_pos N) (HC_pos N)
theorem S2_pos (N : ℕ) : 0 < S2 N := by unfold S2; exact Nat.mul_pos (EC_pos N) (S1_pos N)
theorem S3_pos (N : ℕ) : 0 < S3 N := by unfold S3; exact Nat.mul_pos (EC_pos N) (S2_pos N)
theorem RB_pos (N : ℕ) : 0 < RB N := by unfold RB; exact Nat.mul_pos (by omega) (S3_pos N)
theorem mr_div {X y R : ℕ} (h : y < R) : (X * R + y) / R = X := by
  have hR : 0 < R := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt h]; simp
theorem mr_mod {X y R : ℕ} (h : y < R) : (X * R + y) % R = y := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
def dh (N r : ℕ) : ℕ := r % HC N
def dzz (N r : ℕ) : ℕ := r / HC N % EC N
def deb (N r : ℕ) : ℕ := r / HC N / EC N % EC N
def dea (N r : ℕ) : ℕ := r / HC N / EC N / EC N % EC N
def dq (N r : ℕ) : ℕ := r / HC N / EC N / EC N / EC N
def dh1 (N r : ℕ) : ℕ := dh N r / (N + 1)
def dh2 (N r : ℕ) : ℕ := dh N r % (N + 1)
theorem r_expand (r : ℕ) :
    r = (((dq N r * EC N + dea N r) * EC N + deb N r) * EC N + dzz N r) * HC N + dh N r := by
  unfold dq dea deb dzz dh
  simp only [Nat.div_add_mod']
theorem dh_expand (r : ℕ) : dh N r = dh1 N r * (N + 1) + dh2 N r := by
  unfold dh1 dh2; exact (Nat.div_add_mod' _ _).symm
theorem divS1 (r : ℕ) : r / S1 N = r / HC N / EC N := by
  rw [Nat.div_div_eq_div_mul]; unfold S1; rw [Nat.mul_comm]
theorem divS2 (r : ℕ) : r / S2 N = r / HC N / EC N / EC N := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; unfold S2 S1; congr 1; ring
theorem divS3 (r : ℕ) : r / S3 N = r / HC N / EC N / EC N / EC N := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  unfold S3 S2 S1; congr 1; ring
theorem top_q (r : ℕ) : r / S3 N = dq N r := by rw [divS3]; rfl
theorem top_a (r : ℕ) : r % S3 N / S2 N = dea N r := by
  have : S3 N = EC N * S2 N := rfl
  rw [this, Nat.mod_mul_left_div_self, divS2]; rfl
theorem top_b (r : ℕ) : r % S2 N / S1 N = deb N r := by
  have : S2 N = EC N * S1 N := rfl
  rw [this, Nat.mod_mul_left_div_self, divS1]; rfl
theorem top_z (r : ℕ) : r % S1 N / HC N = dzz N r := by
  have : S1 N = EC N * HC N := rfl
  rw [this, Nat.mod_mul_left_div_self]; rfl
theorem rem32 (r : ℕ) : r % S3 N % S2 N = r % S2 N :=
  Nat.mod_mod_of_dvd r ⟨EC N, by unfold S3; ring⟩
theorem rem21 (r : ℕ) : r % S2 N % S1 N = r % S1 N :=
  Nat.mod_mod_of_dvd r ⟨EC N, by unfold S2; ring⟩
theorem rem1h (r : ℕ) : r % S1 N % HC N = dh N r :=
  Nat.mod_mod_of_dvd r ⟨EC N, by unfold S1; ring⟩
theorem sub_div_mul (r s : ℕ) : (r : ℤ) - ((r / s : ℕ) : ℤ) * (s : ℤ) = ((r % s : ℕ) : ℤ) := by
  have h := Nat.div_add_mod' r s
  have h' : ((r / s * s + r % s : ℕ) : ℤ) = (r : ℤ) := by rw [h]
  rw [Nat.cast_add, Nat.cast_mul] at h'
  linarith
theorem dq_lt {r : ℕ} (hr : r < RB N) : dq N r < N + 1 := by
  rw [← top_q]; unfold RB at hr
  exact (Nat.div_lt_iff_lt_mul (S3_pos N)).2 (by linarith)
theorem dea_lt (r : ℕ) : dea N r < EC N := by unfold dea; exact Nat.mod_lt _ (EC_pos N)
theorem deb_lt (r : ℕ) : deb N r < EC N := by unfold deb; exact Nat.mod_lt _ (EC_pos N)
theorem dzz_lt (r : ℕ) : dzz N r < EC N := by unfold dzz; exact Nat.mod_lt _ (EC_pos N)
theorem dh_lt (r : ℕ) : dh N r < HC N := by unfold dh; exact Nat.mod_lt _ (HC_pos N)
theorem dh1_le (r : ℕ) : dh1 N r ≤ N := by
  unfold dh1
  have := dh_lt (N := N) r; unfold HC at this
  have : dh N r / (N + 1) < N + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 this
  omega
theorem dh2_le (r : ℕ) : dh2 N r ≤ N := by
  unfold dh2; have := Nat.mod_lt (dh N r) (show 0 < N + 1 by omega); omega
theorem digits_of {q a b z h r : ℕ} (ha : a < EC N) (hb : b < EC N) (hz : z < EC N) (hh : h < HC N)
    (hr : r = (((q * EC N + a) * EC N + b) * EC N + z) * HC N + h) :
    dq N r = q ∧ dea N r = a ∧ deb N r = b ∧ dzz N r = z ∧ dh N r = h := by
  have e1 : r / HC N = ((q * EC N + a) * EC N + b) * EC N + z := by rw [hr]; exact mr_div hh
  have e2 : r / HC N / EC N = (q * EC N + a) * EC N + b := by rw [e1]; exact mr_div hz
  have e3 : r / HC N / EC N / EC N = q * EC N + a := by rw [e2]; exact mr_div hb
  have e4 : r / HC N / EC N / EC N / EC N = q := by rw [e3]; exact mr_div ha
  refine ⟨e4, ?_, ?_, ?_, by unfold dh; rw [hr]; exact mr_mod hh⟩
  · unfold dea; rw [e3]; exact mr_mod ha
  · unfold deb; rw [e2]; exact mr_mod hb
  · unfold dzz; rw [e1]; exact mr_mod hz
def edec (N x : ℕ) : Option (ActualEdge N) :=
  if h : 0 < x ∧ x < N * N + 1 then
    some (⟨(x - 1) / N, by
        have hN : 0 < N := by
          rcases Nat.eq_zero_or_pos N with h0 | h0
          · subst h0; omega
          · exact h0
        exact (Nat.div_lt_iff_lt_mul hN).2 (by have := h.2; omega)⟩,
      ⟨(x - 1) % N, by
        have hN : 0 < N := by
          rcases Nat.eq_zero_or_pos N with h0 | h0
          · subst h0; omega
          · exact h0
        exact Nat.mod_lt _ hN⟩)
  else none
theorem edec_ecode (e : Option (ActualEdge N)) : edec N (ecode N e) = e := by
  cases e with
  | none => simp [edec, ecode]
  | some e =>
    have hlt := ecode_lt (N := N) (some e)
    unfold EC at hlt
    simp only [ecode] at hlt ⊢
    have h2 := e.2.isLt
    unfold edec
    rw [dif_pos ⟨by omega, hlt⟩]
    have hx : 1 + (e.1 : ℕ) * N + e.2 - 1 = (e.1 : ℕ) * N + e.2 := by omega
    simp only [hx, mr_div h2, mr_mod h2]
theorem ecode_edec {x : ℕ} (hx : x < EC N) : ecode N (edec N x) = x := by
  unfold EC at hx
  unfold edec
  split
  · rename_i h
    simp only [ecode]
    have := Nat.div_add_mod' (x - 1) N
    omega
  · rename_i h
    simp only [ecode]
    omega
theorem eU_edec {x : ℕ} (hx : x < EC N) :
    eU N (edec N x) = if x = 0 then (N : ℤ) else (((x - 1) / N : ℕ) : ℤ) := by
  unfold EC at hx
  unfold edec
  split
  · rename_i h; simp [eU, show x ≠ 0 by omega]
  · rename_i h; simp [eU, show x = 0 by omega]
theorem eV_edec {x : ℕ} (hx : x < EC N) :
    eV N (edec N x) = if x = 0 then (N : ℤ) else (((x - 1) % N : ℕ) : ℤ) := by
  unfold EC at hx
  unfold edec
  split
  · rename_i h; simp [eV, show x ≠ 0 by omega]
  · rename_i h; simp [eV, show x = 0 by omega]
def hset (N h1 h2 : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun x => (x : ℕ) = h1 ∨ (x : ℕ) = h2
def HPat (N h1 h2 : ℕ) : Prop := h1 ≤ N ∧ h2 ≤ N ∧ (h2 = N ∨ h1 < h2)
theorem hset_props {h1 h2 : ℕ} (hp : HPat N h1 h2) :
    (hset N h1 h2).card ≤ 2 ∧ hc1 N (hset N h1 h2) = h1 ∧ hc2 N (hset N h1 h2) = h2 := by
  obtain ⟨a1, a2, a3⟩ := hp
  rcases Nat.lt_or_ge h1 N with b1 | b1
  · rcases Nat.lt_or_ge h2 N with b2 | b2
    · 
      have hlt : h1 < h2 := by omega
      have hne : (⟨h1, b1⟩ : Fin N) ≠ ⟨h2, b2⟩ := by intro h; simp at h; omega
      have hs : hset N h1 h2 = {⟨h1, b1⟩, ⟨h2, b2⟩} := by
        ext x; simp [hset, Fin.ext_iff]
      have hc : (hset N h1 h2).card = 2 := by rw [hs, Finset.card_pair hne]
      have hne' : (hset N h1 h2).Nonempty := by rw [hs]; simp
      refine ⟨by omega, ?_, ?_⟩
      · unfold hc1; rw [dif_pos hne']
        have : (hset N h1 h2).min' hne' = ⟨h1, b1⟩ := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (by rw [hs]; simp)
          · apply Finset.le_min'; intro y hy; rw [hs] at hy; simp at hy
            rcases hy with rfl | rfl <;> simp [Fin.le_def] <;> omega
        rw [this]
      · unfold hc2; rw [dif_pos ⟨hne', by omega⟩]
        have : (hset N h1 h2).max' hne' = ⟨h2, b2⟩ := by
          apply le_antisymm
          · apply Finset.max'_le; intro y hy; rw [hs] at hy; simp at hy
            rcases hy with rfl | rfl <;> simp [Fin.le_def] <;> omega
          · exact Finset.le_max' _ _ (by rw [hs]; simp)
        rw [this]
    · 
      have e2 : h2 = N := by omega
      rw [e2]
      have hs : hset N h1 N = {⟨h1, b1⟩} := by
        ext x; simp [hset, Fin.ext_iff]; have := x.isLt; omega
      have hne' : (hset N h1 N).Nonempty := by rw [hs]; simp
      refine ⟨by rw [hs]; simp, ?_, ?_⟩
      · unfold hc1; rw [dif_pos hne']; simp [hs]
      · unfold hc2; rw [dif_neg]; rintro ⟨-, h⟩; rw [hs] at h; simp at h
  · have e1 : h1 = N := by omega
    have e2 : h2 = N := by omega
    rw [e1, e2]
    have hs : hset N N N = ∅ := by
      ext x; simp [hset]; have := x.isLt; omega
    refine ⟨by rw [hs]; simp, ?_, ?_⟩
    · unfold hc1; rw [dif_neg]; rw [hs]; simp
    · unfold hc2; rw [dif_neg]; rintro ⟨h, -⟩; rw [hs] at h; simp at h
theorem hcode_hset {h1 h2 : ℕ} (hp : HPat N h1 h2) : hcode N (hset N h1 h2) = h1 * (N + 1) + h2 := by
  obtain ⟨-, e1, e2⟩ := hset_props hp
  unfold hcode; rw [e1, e2]; simp
theorem hset_hc {h : Finset (Fin N)} (hc : h.card ≤ 2) :
    HPat N (hc1 N h).toNat (hc2 N h).toNat ∧ hset N (hc1 N h).toNat (hc2 N h).toNat = h := by
  have hcases : h.card = 0 ∨ h.card = 1 ∨ h.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0; subst h0
    have e1 : hc1 N (∅ : Finset (Fin N)) = N := by unfold hc1; simp
    have e2 : hc2 N (∅ : Finset (Fin N)) = N := by unfold hc2; simp
    rw [e1, e2]; simp only [Int.toNat_natCast]
    refine ⟨⟨le_rfl, le_rfl, Or.inl rfl⟩, ?_⟩
    ext x; simp [hset]; have := x.isLt; omega
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    have e1 : hc1 N ({a} : Finset (Fin N)) = (a : ℕ) := by unfold hc1; simp
    have e2 : hc2 N ({a} : Finset (Fin N)) = N := by unfold hc2; simp
    rw [e1, e2]; simp only [Int.toNat_natCast]
    refine ⟨⟨a.isLt.le, le_rfl, Or.inl rfl⟩, ?_⟩
    ext x; simp [hset, Fin.ext_iff]; have := x.isLt; omega
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
    have key : ∀ a b : Fin N, a < b →
        HPat N (hc1 N {a, b}).toNat (hc2 N {a, b}).toNat ∧
          hset N (hc1 N {a, b}).toNat (hc2 N {a, b}).toNat = {a, b} := by
      intro a b hlt
      have hp : HPat N a b := ⟨a.isLt.le, b.isLt.le, Or.inr hlt⟩
      have hs : hset N a b = {a, b} := by ext x; simp [hset, Fin.ext_iff]
      obtain ⟨-, e1, e2⟩ := hset_props hp
      rw [hs] at e1 e2
      rw [e1, e2]; simp only [Int.toNat_natCast]
      exact ⟨hp, hs⟩
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b hlt
    · rw [Finset.pair_comm]; exact key b a hlt
noncomputable def mkS (N o d1 d2 r : ℕ) : BatchState N :=
  ⟨decide (o = 1), (d1 : ℤ) - 1, (d2 : ℤ) - 1, dq N r, edec N (dea N r), edec N (deb N r),
    edec N (dzz N r), hset N (dh1 N r) (dh2 N r)⟩
theorem mkS_props {o d1 d2 r : ℕ} (ho : o < 2) (h1 : d1 < N + 2) (h2 : d2 < N + 2)
    (hr : r < RB N) (hp : HPat N (dh1 N r) (dh2 N r)) :
    Valid N (mkS N o d1 d2 r) ∧ oc (mkS N o d1 d2 r) = o ∧
      ((mkS N o d1 d2 r).i + 1).toNat = d1 ∧ ((mkS N o d1 d2 r).j + 1).toNat = d2 ∧
      rcode N (mkS N o d1 d2 r) = r ∧ lev (mkS N o d1 d2 r) = (d1 : ℤ) + d2 - 2 := by
  obtain ⟨hc, -, -⟩ := hset_props hp
  have hq := dq_lt hr
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hc⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [mkS, oc, lev]
  all_goals try omega
  · interval_cases o <;> simp
  · unfold rcode
    simp only [ecode_edec (dea_lt r), ecode_edec (deb_lt r), ecode_edec (dzz_lt r),
      hcode_hset hp]
    rw [← dh_expand]; exact (r_expand r).symm
theorem enc_mk {s : BatchState N} (hs : Valid N s) :
    HPat N (dh1 N (rcode N s)) (dh2 N (rcode N s)) ∧
      s = mkS N (oc s) (s.i + 1).toNat (s.j + 1).toNat (rcode N s) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hs
  obtain ⟨hp, hh⟩ := hset_hc g6
  obtain ⟨d1, d2, d3, d4, d5⟩ := digits_of (N := N) (q := s.q) (ecode_lt s.ea) (ecode_lt s.eb)
    (ecode_lt s.z) (hcode_lt s.h) (rfl : rcode N s = _)
  have hc2l := (hc2_le s.h).1
  have e1 : dh1 N (rcode N s) = (hc1 N s.h).toNat := by
    unfold dh1; rw [d5]; unfold hcode; exact mr_div (by omega)
  have e2 : dh2 N (rcode N s) = (hc2 N s.h).toNat := by
    unfold dh2; rw [d5]; unfold hcode; exact mr_mod (by omega)
  refine ⟨by rw [e1, e2]; exact hp, ?_⟩
  simp only [mkS]
  rw [e1, e2, hh, d1, d2, d3, d4, edec_ecode, edec_ecode, edec_ecode]
  obtain ⟨o, i, j, q, ea, eb, z, h⟩ := s
  simp only [oc] at *
  congr 1
  · cases o <;> simp
  · omega
  · omega
theorem gidx_inj {s s' : BatchState N} (hs : Valid N s) (hs' : Valid N s')
    (h : gidx N s = gidx N s') : s = s' := by
  rw [gidx_eq, gidx_eq] at h
  obtain ⟨h1, h2⟩ := radix_inj (rcode_lt hs) (rcode_lt hs') h
  obtain ⟨h3, h4⟩ := radix_inj (valid_j hs) (valid_j hs') h1
  obtain ⟨h5, h6⟩ := radix_inj (valid_i hs) (valid_i hs') h3
  rw [(enc_mk hs).2, (enc_mk hs').2, h5, h6, h4, h2]
end WSR.GL
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.GL
open Light TwoMasterRoommates.Capped WSR
variable {N : ℕ}
theorem gtab_congr {mem : ℕ → ℤ} {S S' : BatchState N → Prop}
    (h : ∀ t, Valid N t → (S t ↔ S' t)) (hg : GTab mem N S) : GTab mem N S' := by
  intro t ht
  obtain ⟨h1, h2⟩ := hg t ht
  exact ⟨h1, h2.trans (h t ht)⟩
def Cur (D : Instance ℤ N) (L : ℤ) (K : ℕ) (t : BatchState N) : Prop :=
  t = init D ∨ (∃ s, Reach D s ∧ Valid N s ∧ lev s < L ∧ Succ D s t) ∨
  (∃ s, Reach D s ∧ Valid N s ∧ lev s = L ∧ key N s < K ∧ Succ D s t)
theorem cur_reach {D : Instance ℤ N} (hD : DenseWF N D) {L : ℤ} {K : ℕ} {t : BatchState N}
    (ht : Valid N t) (hl : lev t ≤ L) : Cur D L K t ↔ Reach D t := by
  constructor
  · rintro (rfl | ⟨s, hs, -, -, hst⟩ | ⟨s, hs, -, -, -, hst⟩)
    · exact Relation.ReflTransGen.refl
    · exact hs.tail ((arc_iff D hD s t).2 hst)
    · exact hs.tail ((arc_iff D hD s t).2 hst)
  · intro h
    rcases Relation.ReflTransGen.cases_tail h with h0 | ⟨c, hc, hct⟩
    · exact Or.inl h0
    · have hsu := (arc_iff D hD c t).1 hct
      have := (succ_props hD hsu).2
      exact Or.inr (Or.inl ⟨c, hc, reach_valid hD hc, by omega, hsu⟩)
theorem cur_init (D : Instance ℤ N) {t : BatchState N} (_ : Valid N t) :
    Cur D (-2) 0 t ↔ t = init D := by
  constructor
  · rintro (h | ⟨s, -, hs, hl, -⟩ | ⟨s, -, -, -, hk, -⟩)
    · exact h
    · have := valid_lev hs; omega
    · omega
  · exact Or.inl
theorem cur_level (D : Instance ℤ N) (L : ℤ) (t : BatchState N) :
    Cur D L (2 * (N + 2) * RB N) t ↔ Cur D (L + 1) 0 t := by
  constructor
  · rintro (h | ⟨s, a, b, c, e⟩ | ⟨s, a, b, c, -, e⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨s, a, b, by omega, e⟩)
    · exact Or.inr (Or.inl ⟨s, a, b, by omega, e⟩)
  · rintro (h | ⟨s, a, b, c, e⟩ | ⟨s, -, -, -, hk, -⟩)
    · exact Or.inl h
    · rcases lt_or_eq_of_le (show lev s ≤ L by omega) with h1 | h1
      · exact Or.inr (Or.inl ⟨s, a, b, h1, e⟩)
      · exact Or.inr (Or.inr ⟨s, a, b, h1, key_lt b, e⟩)
    · omega
theorem cur_skip (D : Instance ℤ N) {L : ℤ} {K K' : ℕ} (hKK : K ≤ K')
    (h : ∀ s, Valid N s → lev s = L → K ≤ key N s → key N s < K' → False) (t : BatchState N) :
    Cur D L K' t ↔ Cur D L K t := by
  constructor
  · rintro (h0 | h1 | ⟨s, a, b, c, d, e⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · rcases lt_or_ge (key N s) K with hk | hk
      · exact Or.inr (Or.inr ⟨s, a, b, c, hk, e⟩)
      · exact (h s b c hk d).elim
  · rintro (h0 | h1 | ⟨s, a, b, c, d, e⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨s, a, b, c, by omega, e⟩)
theorem key_dec {s : BatchState N} (hs : Valid N s) {B r : ℕ} (hr : r < RB N)
    (h : key N s = B * RB N + r) : oc s * (N + 2) + (s.i + 1).toNat = B ∧ rcode N s = r :=
  radix_inj (rcode_lt hs) hr h
theorem key_block {s : BatchState N} (hs : Valid N s) {B : ℕ} (h1 : B * RB N ≤ key N s)
    (h2 : key N s < (B + 1) * RB N) : oc s * (N + 2) + (s.i + 1).toNat = B := by
  have e : key N s = (oc s * (N + 2) + (s.i + 1).toNat) * RB N + rcode N s := rfl
  have hr := rcode_lt hs
  rw [e] at h1 h2
  have hR := RB_pos N
  have a : oc s * (N + 2) + (s.i + 1).toNat < B + 1 := by
    by_contra hc; push Not at hc
    have := Nat.mul_le_mul_right (RB N) hc; omega
  have b : B ≤ oc s * (N + 2) + (s.i + 1).toNat := by
    by_contra hc; push Not at hc
    have := Nat.mul_le_mul_right (RB N) (show oc s * (N + 2) + (s.i + 1).toNat + 1 ≤ B by omega)
    rw [Nat.add_mul] at this; omega
  omega
theorem blk_digits {o d1 : ℕ} (ho : o < 2) (h1 : d1 < N + 2) {s : BatchState N} (hs : Valid N s)
    (h : oc s * (N + 2) + (s.i + 1).toNat = o * (N + 2) + d1) :
    oc s = o ∧ (s.i + 1).toNat = d1 := by
  have := radix_inj (R := N + 2) (valid_i hs) h1 h
  exact this
theorem key_unique {L : ℤ} {o d1 r : ℕ} (ho : o < 2) (h1 : d1 < N + 2) (hr : r < RB N)
    {s : BatchState N} (hs : Valid N s) (hl : lev s = L) (hk : key N s = (o * (N + 2) + d1) * RB N + r) :
    HPat N (dh1 N r) (dh2 N r) ∧ (0 ≤ L + 2 - d1 ∧ L + 2 - d1 < N + 2) ∧
      s = mkS N o d1 (L + 2 - d1).toNat r := by
  obtain ⟨hb, hrc⟩ := key_dec hs hr hk
  obtain ⟨ho', hi'⟩ := blk_digits ho h1 hs hb
  obtain ⟨hp, he⟩ := enc_mk hs
  have hj := valid_j hs
  have hvi := hs.1
  have hvj := hs.2.2.1
  unfold lev at hl
  rw [hrc] at hp
  refine ⟨hp, ⟨by omega, by omega⟩, ?_⟩
  rw [he, ho', hi', hrc]
  congr 1
  omega
theorem cur_step (D : Instance ℤ N) {L : ℤ} {o d1 r : ℕ} (ho : o < 2) (h1 : d1 < N + 2)
    (hr : r < RB N) (t : BatchState N) :
    Cur D L ((o * (N + 2) + d1) * RB N + r + 1) t ↔ Cur D L ((o * (N + 2) + d1) * RB N + r) t ∨
      (HPat N (dh1 N r) (dh2 N r) ∧ (0 ≤ L + 2 - d1 ∧ L + 2 - d1 < N + 2) ∧
        Reach D (mkS N o d1 (L + 2 - d1).toNat r) ∧ Succ D (mkS N o d1 (L + 2 - d1).toNat r) t) := by
  constructor
  · rintro (h0 | h1' | ⟨s, a, b, c, d, e⟩)
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr (Or.inl h1'))
    · rcases lt_or_ge (key N s) ((o * (N + 2) + d1) * RB N + r) with hk | hk
      · exact Or.inl (Or.inr (Or.inr ⟨s, a, b, c, hk, e⟩))
      · have hk' : key N s = (o * (N + 2) + d1) * RB N + r := by omega
        obtain ⟨hp, hd, rfl⟩ := key_unique ho h1 hr b c hk'
        exact Or.inr ⟨hp, hd, a, e⟩
  · rintro ((h0 | h1' | ⟨s, a, b, c, d, e⟩) | ⟨hp, hd, a, e⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1')
    · exact Or.inr (Or.inr ⟨s, a, b, c, by omega, e⟩)
    · have hd2 : (L + 2 - d1).toNat < N + 2 := by omega
      obtain ⟨hv, hoc, hi, hj, hrc, hlv⟩ := mkS_props ho h1 hd2 hr hp
      refine Or.inr (Or.inr ⟨_, a, hv, by rw [hlv]; omega, ?_, e⟩)
      unfold key; rw [hoc, hi, hrc]; omega
theorem cur_block_skip (D : Instance ℤ N) {L : ℤ} {o d1 : ℕ} (ho : o < 2) (h1 : d1 < N + 2)
    (hd : L + 2 - d1 < 0 ∨ N + 2 ≤ L + 2 - d1) (t : BatchState N) :
    Cur D L ((o * (N + 2) + d1 + 1) * RB N) t ↔ Cur D L ((o * (N + 2) + d1) * RB N) t := by
  apply cur_skip D (Nat.mul_le_mul_right _ (by omega))
  intro s hs hl hk1 hk2
  have hb := key_block hs hk1 hk2
  obtain ⟨-, hi⟩ := blk_digits ho h1 hs hb
  have := valid_j hs
  have := hs.1; have := hs.2.2.1
  unfold lev at hl
  omega
end WSR.GL
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.GL
open Light TwoMasterRoommates.Capped WSR
def divpB : Stmt :=
  .set 2 (k 0) ;;
  .while (.lt ((v 2 +' k 1) *' v 1) (v 0 +' k 1)) (.set 2 (v 2 +' k 1)) ;;
  .set 0 (v 2)
def iDivp : ℕ := 25
def edecS (e U V : ℕ) : Stmt :=
  .ite (.eq (v e) (k 0)) (.seq (.set U (v 0)) (.set V (v 0)))
    (.seq (.call iDivp [v e -' k 1, v 0] U) (.set V (v e -' k 1 -' v U *' v 0)))
def gtE : Expr :=
  k 52 *' v 0 +' k 40 +' k 8 *' (v 0 +' k 4) *' ((k 3 *' v 0 +' k 5) *' (k 3 *' v 0 +' k 5))
def setupS : Stmt :=
  .set 1 gtE ;;
  .set 3 (v 0 *' v 0 +' k 1) ;;
  .set 4 ((v 0 +' k 1) *' (v 0 +' k 1)) ;;
  .set 8 (v 3 *' v 4) ;;
  .set 7 (v 3 *' v 8) ;;
  .set 6 (v 3 *' v 7) ;;
  .set 5 ((v 0 +' k 1) *' v 6) ;;
  .set 2 (k 2 *' (v 0 +' k 2) *' (v 0 +' k 2) *' v 5)
def clearS : Stmt := forL 31 (k 0) (v 2) (.store (v 1 +' v 31) (k 0))
def initE : Expr := (v 0 +' k 2) *' (v 0 +' k 2) *' v 5 +' v 0 *' (v 0 +' k 1) +' v 0
def initS : Stmt := .store (v 1 +' initE) (k 1)
def decS : Stmt :=
  .call iDivp [v 13, v 6] 15 ;;
  .set 16 (v 13 -' v 15 *' v 6) ;;
  .call iDivp [v 16, v 7] 17 ;;
  .set 16 (v 16 -' v 17 *' v 7) ;;
  .call iDivp [v 16, v 8] 18 ;;
  .set 16 (v 16 -' v 18 *' v 8) ;;
  .call iDivp [v 16, v 4] 19 ;;
  .set 20 (v 16 -' v 19 *' v 4) ;;
  .call iDivp [v 20, v 0 +' k 1] 27 ;;
  .set 28 (v 20 -' v 27 *' (v 0 +' k 1))
def pushArgs : List Expr :=
  [v 0, v 10, v 11 -' k 1, v 12 -' k 1, v 15, v 21, v 22, v 23, v 24, v 25, v 26, v 27, v 28]
def goS : Stmt :=
  edecS 17 21 22 ;; edecS 18 23 24 ;; edecS 19 25 26 ;; .call iPush pushArgs 30
def flagS : Stmt :=
  .ite (.eq (v 28) (v 0)) (.set 29 (k 1)) (.ite (.lt (v 27) (v 28)) (.set 29 (k 1)) .skip)
def tailS : Stmt :=
  .set 29 (k 0) ;; flagS ;;
  .ite (.eq (v 29) (k 1)) (.ite (.eq (.load (v 1 +' v 14 +' v 13)) (k 1)) goS .skip) .skip
def rBodyS : Stmt := decS ;; tailS
def baseE : Expr := ((v 10 *' (v 0 +' k 2) +' v 11) *' (v 0 +' k 2) +' v 12) *' v 5
def blockS : Stmt := .set 14 baseE ;; forL 13 (k 0) (v 5) rBodyS
def dBodyS : Stmt :=
  .set 12 (v 9 -' v 11) ;;
  .ite (.lt (v 12) (k 0)) .skip (.ite (.lt (v 12) (v 0 +' k 2)) blockS .skip)
def dLoopS : Stmt := forL 11 (k 0) (v 0 +' k 2) dBodyS
def oLoopS : Stmt := forL 10 (k 0) (k 2) dLoopS
def levelS : Stmt := forL 9 (k 0) (k 2 *' v 0 +' k 3) oLoopS
def daE : Expr := k 13 *' v 0 +' k 8
def dbE : Expr := k 14 *' v 0 +' k 8
def maxS (x : ℕ) (arr : Expr) : Stmt :=
  .set x (k 0) ;;
  forL 34 (k 0) (v 0) (.ite (.lt (v x) (.load (arr +' v 34))) (.set x (.load (arr +' v 34))) .skip)
def idx1E : Expr :=
  ((v 0 +' k 2 +' v 32 +' k 1) *' (v 0 +' k 2) +' v 33 +' k 1) *' v 5 +' v 0 *' (v 0 +' k 1) +' v 0
def idx0E : Expr :=
  ((v 33 +' k 1) *' (v 0 +' k 2) +' v 32 +' k 1) *' v 5 +' v 0 *' (v 0 +' k 1) +' v 0
def acceptS : Stmt :=
  maxS 32 daE ;; maxS 33 dbE ;;
  .set 30 (k 0) ;;
  .ite (.eq (.load (v 1 +' idx1E)) (k 1)) (.set 30 (k 1)) .skip ;;
  .ite (.eq (.load (v 1 +' idx0E)) (k 1)) (.set 30 (k 1)) .skip ;;
  .set 0 (v 30)
def globB : Stmt := setupS ;; clearS ;; initS ;; levelS ;; acceptS
def progGlob : List (ℕ × Stmt) := [(iGlob, globB), (iDivp, divpB)]
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem divp_spec (c st B : ℕ) (mem : ℕ → ℤ) (hst : 0 < st) (hB : c < B * st)
    (hw : ((c + st + 2 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d divpB ⟨frame [(c : ℤ), (st : ℤ)], mem⟩ (14 * B + 30)
      (fun σ => σ.loc 0 = ((c / st : ℕ) : ℤ) ∧ σ.mem = mem) := by
  have hq : c / st < B := (Nat.div_lt_iff_lt_mul hst).2 hB
  have hle : c / st * st ≤ c := Nat.div_mul_le_self c st
  have hlt : c < (c / st + 1) * st := by
    rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hst
  push_cast at hw
  unfold divpB
  refine Ends.setB (by simp; omega) (by simp) ?_
  refine Ends.whileB (I := fun i σ => σ.loc 0 = c ∧ σ.loc 1 = st ∧ σ.loc 2 = i ∧ σ.mem = mem)
    (c / st) 4 (by simp [State.setv, frame]) ?_ ?_ ?_
  · simp; omega
  · rintro i σ hi ⟨h0, h1, h2, h3⟩
    have e1 : (i + 1) * st ≤ c := le_trans (Nat.mul_le_mul_right _ (by omega)) hle
    have e1' : ((i : ℤ) + 1) * st ≤ c := by exact_mod_cast e1
    have e2 : (0 : ℤ) ≤ ((i : ℤ) + 1) * st := by positivity
    have e3 : (i : ℤ) + 1 ≤ c := by
      have : i + 1 ≤ (i + 1) * st := Nat.le_mul_of_pos_right _ hst
      exact_mod_cast le_trans this e1
    refine ⟨?_, ?_, ?_⟩
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, h0, h1, h2, abs_le, Nat.cast_one,
        Nat.cast_zero, Nat.cast_ofNat]
      constructorm* _ ∧ _ <;> first | trivial | omega
    · simp [h0, h1, h2]; omega
    · refine Ends.setL (by simp [h2, abs_le]; omega) (by simp) ?_
      simp [State.setv, h0, h1, h2, h3]
  · rintro σ ⟨h0, h1, h2, h3⟩
    have e1 : (((c / st : ℕ) : ℤ) + 1) * st ≤ c + st := by
      have : (c / st + 1) * st ≤ c + st := by rw [Nat.add_mul, one_mul]; omega
      exact_mod_cast this
    have e2 : (0 : ℤ) ≤ (((c / st : ℕ) : ℤ) + 1) * st := by positivity
    have e3 : (c : ℤ) < (((c / st : ℕ) : ℤ) + 1) * st := by exact_mod_cast hlt
    have e4 : (0 : ℤ) ≤ ((c / st : ℕ) : ℤ) := by positivity
    have e5 : ((c / st : ℕ) : ℤ) ≤ c := by exact_mod_cast Nat.div_le_self c st
    refine ⟨?_, ?_, ?_⟩
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, h0, h1, h2, abs_le, Nat.cast_one,
        Nat.cast_zero, Nat.cast_ofNat]
      constructorm* _ ∧ _ <;> first | trivial | omega
    · simp only [Cond.Holds, Expr.val, Op.eval, h0, h1, h2, Nat.cast_one]; omega
    · refine Ends.setL (by simp) (by simp; omega) ?_
      simp [State.setv, h2, h3]
end
theorem sizes (N : ℕ) :
    N ≤ GT N ∧ GT N + GSZ N + 8 = SPACE N ∧ RB N ≤ GSZ N ∧ S3 N ≤ RB N ∧ S2 N ≤ S3 N ∧
      S1 N ≤ S2 N ∧ HC N ≤ S1 N ∧ EC N ≤ S1 N ∧ N + 1 ≤ HC N ∧ 14 * N + 8 ≤ GT N := by
  have hE := EC_pos N; have hH := HC_pos N
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold GT KMS KB BASE; omega
  · rw [GSZ_eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · exact Nat.le_mul_of_pos_left _ hE
  · exact Nat.le_mul_of_pos_left _ hE
  · exact Nat.le_mul_of_pos_left _ hE
  · exact Nat.le_mul_of_pos_right _ hH
  · unfold HC; exact Nat.le_mul_of_pos_right _ (by omega)
  · unfold GT KMS KB BASE; omega
theorem gt_eq (N : ℕ) : (GT N : ℤ) = 52 * N + 40 + 8 * (N + 4) * ((3 * N + 5) * (3 * N + 5)) := by
  unfold GT KMS KMSZ KB KM BASE; push_cast; ring
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem edec_spec {N : ℕ} (hP : P[iDivp]? = some divpB) (hd : d < lim.depth)
    {e U V : ℕ} (hU0 : U ≠ 0) (hUe : U ≠ e) (hV0 : V ≠ 0) (hVe : V ≠ e) (hUV : U ≠ V)
    (σ : State) (x : ℕ) (hx : x < EC N) (hN : 0 < N) (he : σ.loc e = x) (h0 : σ.loc 0 = N)
    (hw : ((2 * N * N + 8 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (edecS e U V) σ (14 * (N * N + N + 3) + 60) (fun σ' =>
      σ'.loc U = eU N (edec N x) ∧ σ'.loc V = eV N (edec N x) ∧
      (∀ y, y ≠ U → y ≠ V → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem) := by
  have hxE : x < EC N := hx
  unfold EC at hx
  push_cast at hw
  have hw2 : 2 * ((N : ℤ) * N) + 8 ≤ lim.word := by linarith
  have hNN : (0 : ℤ) ≤ (N : ℤ) * N := by positivity
  have hNle : (N : ℤ) ≤ (N : ℤ) * N := by nlinarith
  have hxw : (x : ℤ) ≤ (N : ℤ) * N := by exact_mod_cast (show x ≤ N * N by omega)
  unfold edecS
  refine Ends.iteL (by simp; omega) (by simp) ?_ ?_
  · intro hc
    simp [he] at hc
    subst hc
    refine Ends.setB (by simp) (by simp) ?_
    refine Ends.setL (by simp) (by simp) ?_
    refine ⟨?_, ?_, ?_, rfl⟩
    · simp [State.setv, Function.update_apply, hUV, h0, eU, edec]
    · simp [State.setv, Function.update_apply, h0, eV, edec, hV0, Ne.symm hUV]
    · intro y hy1 hy2; simp [State.setv, Function.update_apply, hy1, hy2]
  · intro hc
    simp [he] at hc
    have hx1 : 1 ≤ x := by omega
    have hxN : x - 1 < N * N := by omega
    have hval : ((x : ℤ) - 1) = ((x - 1 : ℕ) : ℤ) := by push_cast [hx1]; ring
    refine Ends.callB (T₁ := 14 * N + 30) ?_ hP hd ?_ ?_
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · simp only [Expr.Safe, Expr.val, Op.eval, he, Nat.cast_one, abs_le]
        constructorm* _ ∧ _ <;> first | trivial | omega
      · simp
    · simp; nlinarith
    · simp only [List.map, Expr.val, Op.eval, he, h0, Nat.cast_one]
      rw [hval]
      refine Ends.mono (divp_spec (x - 1) N N σ.mem hN hxN (by push_cast; omega)) le_rfl ?_
      rintro σ' ⟨r1, r2⟩
      have hdv : (((x - 1) / N : ℕ) : ℤ) * N ≤ ((x - 1 : ℕ) : ℤ) := by
        exact_mod_cast Nat.div_mul_le_self (x - 1) N
      have hdv0 : (0 : ℤ) ≤ (((x - 1) / N : ℕ) : ℤ) * N := by positivity
      have hsub := sub_div_mul (x - 1) N
      refine Ends.setL ?_ (by simp; omega) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, if_neg hUe.symm,
          if_neg (Ne.symm hU0), if_pos rfl, ↓reduceIte, he, h0, r1, Nat.cast_one, abs_le]
        constructorm* _ ∧ _ <;> first | trivial | omega
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [State.setv, Function.update_apply, if_neg hUV, if_pos rfl, ↓reduceIte]
          rw [r1, eU_edec hxE, if_neg hc]
        · simp only [State.setv, Function.update_apply, if_pos rfl, ↓reduceIte, Expr.val, Op.eval,
            if_neg hUe.symm, if_neg (Ne.symm hU0), he, h0, r1, Nat.cast_one]
          rw [eV_edec hxE, if_neg hc, hval]; linarith
        · intro y hy1 hy2; simp [State.setv, Function.update_apply, hy1, hy2]
        · simp [State.setv, r2]
end
end WSR.GL
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.GL
open Light TwoMasterRoommates.Capped WSR
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem setBv {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {e : Expr} {s : Stmt} {a : ℤ}
    (hs : e.Safe lim σ) (hv : e.val σ = a) (hT : e.cost + 1 ≤ T)
    (h : Ends lim P d s (σ.setv x a) (T - (e.cost + 1)) Q) :
    Ends lim P d (.seq (.set x e) s) σ T Q := by
  rw [← hv] at h; exact Ends.setB hs hT h
theorem setLv {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {e : Expr} {a : ℤ}
    (hs : e.Safe lim σ) (hv : e.val σ = a) (hT : e.cost + 1 ≤ T) (h : Q (σ.setv x a)) :
    Ends lim P d (.set x e) σ T Q := by
  rw [← hv] at h; exact Ends.setL hs hT h
theorem callDivK {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {a b : Expr} {s : Stmt}
    (hP : P[iDivp]? = some divpB) (hd : d < lim.depth) (c st B : ℕ)
    (ha : a.Safe lim σ) (hb : b.Safe lim σ) (hav : a.val σ = c) (hbv : b.val σ = st)
    (hst : 0 < st) (hB : c < B * st) (hw : ((c + st + 2 : ℕ) : ℤ) ≤ lim.word)
    (hT : a.cost + b.cost + 2 + (14 * B + 30) ≤ T)
    (h : Ends lim P d s ⟨Function.update σ.loc x ((c / st : ℕ) : ℤ), σ.mem⟩
      (T - (a.cost + b.cost + 2 + (14 * B + 30))) Q) :
    Ends lim P d (.seq (.call iDivp [a, b] x) s) σ T Q := by
  refine Ends.callB (T₁ := 14 * B + 30) ?_ hP hd (by simp; omega) ?_
  · intro e he; simp at he; rcases he with rfl | rfl
    · exact ha
    · exact hb
  · simp only [List.map, hav, hbv]
    refine Ends.mono (divp_spec c st B σ.mem hst hB hw) le_rfl ?_
    rintro σ' ⟨r1, r2⟩
    rw [r1, r2]
    exact Ends.mono h (by simp) (fun _ h => h)
end
def BaseL (N : ℕ) (l : ℕ → ℤ) : Prop :=
  l 0 = N ∧ l 1 = GT N ∧ l 2 = GSZ N ∧ l 3 = EC N ∧ l 4 = HC N ∧ l 5 = RB N ∧ l 6 = S3 N ∧
    l 7 = S2 N ∧ l 8 = S1 N
theorem BaseL.upd {N : ℕ} {l : ℕ → ℤ} (h : BaseL N l) {x : ℕ} (hx : 9 ≤ x) (a : ℤ) :
    BaseL N (Function.update l x a) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [Function.update_of_ne (by omega)] <;> assumption
theorem BaseL.of_eq {N : ℕ} {l l' : ℕ → ℤ} (h : BaseL N l) (he : ∀ x, x < 15 → l' x = l x) :
    BaseL N l' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨by rw [he 0 (by omega)]; exact h0, by rw [he 1 (by omega)]; exact h1,
    by rw [he 2 (by omega)]; exact h2, by rw [he 3 (by omega)]; exact h3,
    by rw [he 4 (by omega)]; exact h4, by rw [he 5 (by omega)]; exact h5,
    by rw [he 6 (by omega)]; exact h6, by rw [he 7 (by omega)]; exact h7,
    by rw [he 8 (by omega)]; exact h8⟩
def MI {N : ℕ} (mem0 : ℕ → ℤ) (D : Instance ℤ N) (L : ℤ) (K : ℕ) (m : ℕ → ℤ) : Prop :=
  GTab m N (Cur D L K) ∧ Frame mem0 m [RG N, RC N, RKA N]
theorem frame_trans {m1 m2 m3 : ℕ → ℤ} {W : List (ℕ × ℕ)} (h1 : Frame m1 m2 W) (h2 : Frame m2 m3 W) :
    Frame m1 m3 W := fun a ha => (h2 a ha).trans (h1 a ha)
theorem dense_frame {N : ℕ} {D : Instance ℤ N} {m1 m2 : ℕ → ℤ} (h : DenseArr m1 N D)
    (hf : Frame m1 m2 [RG N, RC N, RKA N]) : DenseArr m2 N D := by
  have hlt : ∀ a, a < BASE N + 11 * N → m2 a = m1 a := by
    intro a ha
    apply hf
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · left; unfold RG GT KMS KB BASE; simp only; unfold BASE at ha; omega
    · left; unfold RC CSCR; simp only; omega
    · left; unfold RKA KB; simp only; omega
  intro v
  have hv := v.isLt
  obtain ⟨a1, a2, a3, a4⟩ := h v
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlt _ (by unfold DIS; omega)]; exact a1
  · rw [hlt _ (by unfold DA; omega)]; exact a2
  · rw [hlt _ (by unfold DB; omega)]; exact a3
  · rw [hlt _ (by unfold DK; omega)]; exact a4
theorem word_facts {lim : Limits} {N : ℕ} (hw : (2 ^ 20 * ((SPACE N : ℤ) + 1)) ≤ lim.word) :
    4 * (SPACE N : ℤ) + 1000 ≤ lim.word := by
  have : (0 : ℤ) ≤ SPACE N := by positivity
  linarith
def Bd (N : ℕ) : ℕ := N * N + N + 3
theorem szZ (N : ℕ) :
    (GT N : ℤ) + GSZ N + 8 = SPACE N ∧ (N : ℤ) ≤ GT N ∧ (RB N : ℤ) ≤ GSZ N ∧ (S3 N : ℤ) ≤ RB N ∧
      (S2 N : ℤ) ≤ S3 N ∧ (S1 N : ℤ) ≤ S2 N ∧ (HC N : ℤ) ≤ S1 N ∧ (EC N : ℤ) ≤ S1 N ∧
      (N : ℤ) + 1 ≤ HC N ∧ (Bd N : ℤ) ≤ GT N ∧ 14 * (N : ℤ) + 8 ≤ GT N := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := sizes N
  have hb : Bd N ≤ GT N := by
    unfold Bd GT KMS KMSZ KB KM BASE; nlinarith
  refine ⟨by exact_mod_cast a2, by exact_mod_cast a1, by exact_mod_cast a3, by exact_mod_cast a4,
    by exact_mod_cast a5, by exact_mod_cast a6, by exact_mod_cast a7, by exact_mod_cast a8,
    by exact_mod_cast a9, by exact_mod_cast hb, by exact_mod_cast a10⟩
theorem Bd_ge (N : ℕ) : EC N ≤ Bd N ∧ N + 1 ≤ Bd N ∧ N ≤ Bd N := by
  unfold Bd EC; omega
def DecP (N r : ℕ) (σ σ' : State) : Prop :=
  (∀ x, x < 15 → σ'.loc x = σ.loc x) ∧ σ'.loc 15 = dq N r ∧ σ'.loc 17 = dea N r ∧
    σ'.loc 18 = deb N r ∧ σ'.loc 19 = dzz N r ∧ σ'.loc 20 = dh N r ∧ σ'.loc 27 = dh1 N r ∧
    σ'.loc 28 = dh2 N r ∧ σ'.mem = σ.mem
def TDecS (N : ℕ) : ℕ := 70 * Bd N + 225
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem dpairK (hP : P[iDivp]? = some divpB) (hd : d < lim.depth) {σ : State} {T' : ℕ}
    {Q : State → Prop} {a x y : ℕ} {sE : Expr} {rest : Stmt} (c st B : ℕ)
    (hxa : x ≠ a) (ha : σ.loc a = c)
    (hS0 : sE.Safe lim σ ∧ sE.val σ = st)
    (hS : ∀ q : ℤ, sE.Safe lim ⟨Function.update σ.loc x q, σ.mem⟩ ∧
      sE.val ⟨Function.update σ.loc x q, σ.mem⟩ = st)
    (hc : sE.cost ≤ 3) (hst : 0 < st) (hB : c < B * st)
    (hw : ((c + st + 2 : ℕ) : ℤ) ≤ lim.word)
    (h : Ends lim P d rest
      ⟨Function.update (Function.update σ.loc x ((c / st : ℕ) : ℤ)) y ((c % st : ℕ) : ℤ), σ.mem⟩
      T' Q) :
    Ends lim P d (.seq (.call iDivp [v a, sE] x) (.seq (.set y (v a -' v x *' sE)) rest)) σ
      (14 * B + 45 + T') Q := by
  have hle : c / st * st ≤ c := Nat.div_mul_le_self c st
  have hleZ : ((c / st : ℕ) : ℤ) * (st : ℤ) ≤ c := by exact_mod_cast hle
  have hnn : (0 : ℤ) ≤ ((c / st : ℕ) : ℤ) * (st : ℤ) := by positivity
  have e := sub_div_mul c st
  have hwc : (c : ℤ) + st + 2 ≤ lim.word := by exact_mod_cast hw
  refine callDivK hP hd c st B (by simp [Expr.Safe]) hS0.1 (by simp [Expr.val, ha]) hS0.2
    hst hB hw (by simp [Expr.cost]; omega) ?_
  obtain ⟨s1, s2⟩ := hS ((c / st : ℕ) : ℤ)
  refine setBv (a := ((c % st : ℕ) : ℤ)) ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, abs_le, s2, if_neg hxa.symm,
      ↓reduceIte, ha, s1, true_and]
    have : (0 : ℤ) ≤ ((c / st : ℕ) : ℤ) * (st : ℤ) := hnn
    constructor <;> constructor <;> omega
  · simp only [Expr.val, Op.eval, Function.update_apply, s2, if_neg hxa.symm, ↓reduceIte, ha]
    exact e
  · exact Ends.mono h (by simp [Expr.cost]; omega) (fun _ h => h)
theorem dpairL (hP : P[iDivp]? = some divpB) (hd : d < lim.depth) {σ : State}
    {Q : State → Prop} {a x y : ℕ} {sE : Expr} (c st B : ℕ)
    (hxa : x ≠ a) (ha : σ.loc a = c)
    (hS0 : sE.Safe lim σ ∧ sE.val σ = st)
    (hS : ∀ q : ℤ, sE.Safe lim ⟨Function.update σ.loc x q, σ.mem⟩ ∧
      sE.val ⟨Function.update σ.loc x q, σ.mem⟩ = st)
    (hc : sE.cost ≤ 3) (hst : 0 < st) (hB : c < B * st)
    (hw : ((c + st + 2 : ℕ) : ℤ) ≤ lim.word)
    (h : Q ⟨Function.update (Function.update σ.loc x ((c / st : ℕ) : ℤ)) y ((c % st : ℕ) : ℤ),
      σ.mem⟩) :
    Ends lim P d (.seq (.call iDivp [v a, sE] x) (.set y (v a -' v x *' sE))) σ
      (14 * B + 45) Q := by
  have hle : c / st * st ≤ c := Nat.div_mul_le_self c st
  have hleZ : ((c / st : ℕ) : ℤ) * (st : ℤ) ≤ c := by exact_mod_cast hle
  have hnn : (0 : ℤ) ≤ ((c / st : ℕ) : ℤ) * (st : ℤ) := by positivity
  have e := sub_div_mul c st
  have hwc : (c : ℤ) + st + 2 ≤ lim.word := by exact_mod_cast hw
  refine callDivK hP hd c st B (by simp [Expr.Safe]) hS0.1 (by simp [Expr.val, ha]) hS0.2
    hst hB hw (by simp [Expr.cost]; omega) ?_
  obtain ⟨s1, s2⟩ := hS ((c / st : ℕ) : ℤ)
  refine Ends.mono (T := (v a -' v x *' sE).cost + 1) (Q := Q) ?_ (by simp [Expr.cost]; omega)
    (fun _ h => h)
  refine setLv (a := ((c % st : ℕ) : ℤ)) ?_ ?_ le_rfl ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, abs_le, s2, if_neg hxa.symm,
      ↓reduceIte, ha, s1, true_and]
    constructor <;> constructor <;> omega
  · simp only [Expr.val, Op.eval, Function.update_apply, s2, if_neg hxa.symm, ↓reduceIte, ha]
    exact e
  · exact h
end
theorem decS_ok {lim : Limits} {P : Program} {d N : ℕ} (hP : P[iDivp]? = some divpB)
    (hd : d < lim.depth) (hW : (2 ^ 20 * ((SPACE N : ℤ) + 1)) ≤ lim.word)
    (σ : State) (hB : BaseL N σ.loc) (r : ℕ) (h13 : σ.loc 13 = r) (hr : r < RB N) :
    Ends lim P d decS σ (TDecS N) (DecP N r σ) := by
  obtain ⟨b0, -, -, -, b4, -, b6, b7, b8⟩ := hB
  have hw := word_facts hW
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, -, -⟩ := szZ N
  have hSp : (0 : ℤ) ≤ SPACE N := by positivity
  obtain ⟨bd1, bd2, -⟩ := Bd_ge N
  have hr' : r < Bd N * S3 N := by
    have : RB N = (N + 1) * S3 N := rfl
    have := Nat.mul_le_mul_right (S3 N) bd2; omega
  have m1 : r % S3 N < Bd N * S2 N := by
    have := Nat.mod_lt r (S3_pos N)
    have : S3 N = EC N * S2 N := rfl
    have := Nat.mul_le_mul_right (S2 N) bd1; omega
  have m2 : r % S2 N < Bd N * S1 N := by
    have := Nat.mod_lt r (S2_pos N)
    have : S2 N = EC N * S1 N := rfl
    have := Nat.mul_le_mul_right (S1 N) bd1; omega
  have m3 : r % S1 N < Bd N * HC N := by
    have := Nat.mod_lt r (S1_pos N)
    have : S1 N = EC N * HC N := rfl
    have := Nat.mul_le_mul_right (HC N) bd1; omega
  have m4 : dh N r < Bd N * (N + 1) := by
    have := dh_lt (N := N) r
    have : HC N = (N + 1) * (N + 1) := rfl
    have := Nat.mul_le_mul_right (N + 1) bd2; omega
  have l1 : r % S3 N < S3 N := Nat.mod_lt r (S3_pos N)
  have l2 : r % S2 N < S2 N := Nat.mod_lt r (S2_pos N)
  have l3 : r % S1 N < S1 N := Nat.mod_lt r (S1_pos N)
  have l4 : dh N r < HC N := dh_lt r
  have hRZ : (r : ℤ) < RB N := by exact_mod_cast hr
  have l1Z : ((r % S3 N : ℕ) : ℤ) < S3 N := by exact_mod_cast l1
  have l2Z : ((r % S2 N : ℕ) : ℤ) < S2 N := by exact_mod_cast l2
  have l3Z : ((r % S1 N : ℕ) : ℤ) < S1 N := by exact_mod_cast l3
  have l4Z : ((dh N r : ℕ) : ℤ) < HC N := by exact_mod_cast l4
  unfold decS TDecS
  have hT : 70 * Bd N + 225 = 14 * Bd N + 45 + (14 * Bd N + 45 + (14 * Bd N + 45 +
      (14 * Bd N + 45 + (14 * Bd N + 45))))  := by ring
  rw [hT]
  refine dpairK hP hd r (S3 N) (Bd N) (by decide) h13 ⟨trivial, by simp [Expr.val, b6]⟩
    (fun q => ⟨trivial, by simp [Expr.val, Function.update_apply, b6]⟩) (by simp [Expr.cost])
    (S3_pos N) hr' (by push_cast; omega) ?_
  refine dpairK hP hd (r % S3 N) (S2 N) (Bd N) (by decide) (by simp) ⟨trivial, by
      simp [Expr.val, Function.update_apply, b7]⟩
    (fun q => ⟨trivial, by simp [Expr.val, Function.update_apply, b7]⟩) (by simp [Expr.cost])
    (S2_pos N) m1 (by push_cast; omega) ?_
  rw [rem32, top_a]
  refine dpairK hP hd (r % S2 N) (S1 N) (Bd N) (by decide) (by simp) ⟨trivial, by
      simp [Expr.val, Function.update_apply, b8]⟩
    (fun q => ⟨trivial, by simp [Expr.val, Function.update_apply, b8]⟩) (by simp [Expr.cost])
    (S1_pos N) m2 (by push_cast; omega) ?_
  rw [rem21, top_b]
  refine dpairK hP hd (r % S1 N) (HC N) (Bd N) (by decide) (by simp) ⟨trivial, by
      simp [Expr.val, Function.update_apply, b4]⟩
    (fun q => ⟨trivial, by simp [Expr.val, Function.update_apply, b4]⟩) (by simp [Expr.cost])
    (HC_pos N) m3 (by push_cast; omega) ?_
  rw [rem1h, top_z]
  have sE0 : ∀ l : ℕ → ℤ, l 0 = N → ∀ m, (v 0 +' k 1).Safe lim ⟨l, m⟩ ∧
      (v 0 +' k 1).val ⟨l, m⟩ = ((N + 1 : ℕ) : ℤ) := by
    intro l hl m
    refine ⟨⟨trivial, ?_, ?_⟩, ?_⟩
    · show ((1 : ℕ) : ℤ) ≤ lim.word; push_cast; omega
    · show |(l 0 + ((1 : ℕ) : ℤ))| ≤ lim.word; rw [hl, abs_le]; push_cast; constructor <;> omega
    · show l 0 + ((1 : ℕ) : ℤ) = _; rw [hl]; push_cast; ring
  refine dpairL hP hd (dh N r) (N + 1) (Bd N) (by decide) (by simp) (sE0 _ (by simp [b0]) _)
    (fun q => sE0 _ (by simp [Function.update_apply, b0]) _) (by simp [Expr.cost]) (by omega) m4
    (by push_cast; omega) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro x hx
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
  all_goals simp [Function.update_apply, top_q]
  all_goals rfl
end WSR.GL
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.GL
open Light TwoMasterRoommates.Capped WSR
theorem word_N {lim : Limits} {N : ℕ} (hW : (2 ^ 20 * ((SPACE N : ℤ) + 1)) ≤ lim.word) :
    ((2 * N * N + 8 : ℕ) : ℤ) ≤ lim.word ∧ (N : ℤ) + 3 ≤ lim.word ∧ (GT N : ℤ) + GSZ N + 8 ≤ lim.word := by
  have hw := word_facts hW
  obtain ⟨z1, z2, -⟩ := szZ N
  have hg := gt_eq N
  have hN : (0 : ℤ) ≤ N := by positivity
  have hG : (0 : ℤ) ≤ GSZ N := by positivity
  refine ⟨?_, by linarith, by linarith⟩
  push_cast
  nlinarith
def TGo (N : ℕ) : ℕ := 3 * (14 * Bd N + 60) + 19 + TPUSH N
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem goS_ok {N : ℕ} (hP : P[iDivp]? = some divpB) (hPu : SpecPush P) (hok : OkL lim N d 5)
    (hN : 0 < N) {D : Instance ℤ N} (hD : DenseWF N D) {S : BatchState N → Prop}
    (σ : State) (hDA : DenseArr σ.mem N D) (hG : GTab σ.mem N S)
    {o d1 d2 r : ℕ} (ho : o < 2) (h1 : d1 < N + 2) (h2 : d2 < N + 2) (hr : r < RB N)
    (hp : HPat N (dh1 N r) (dh2 N r))
    (l0 : σ.loc 0 = N) (l10 : σ.loc 10 = o) (l11 : σ.loc 11 = d1) (l12 : σ.loc 12 = d2)
    (l15 : σ.loc 15 = dq N r) (l17 : σ.loc 17 = dea N r) (l18 : σ.loc 18 = deb N r)
    (l19 : σ.loc 19 = dzz N r) (l27 : σ.loc 27 = dh1 N r) (l28 : σ.loc 28 = dh2 N r) :
    Ends lim P d goS σ (TGo N) (fun σ' => (∀ x, x < 15 → σ'.loc x = σ.loc x) ∧
      GTab σ'.mem N (fun t => S t ∨ Succ D (mkS N o d1 d2 r) t) ∧
      Frame σ.mem σ'.mem [RG N, RC N, RKA N]) := by
  obtain ⟨pb, hpb, hpush⟩ := hPu
  have hd : d < lim.depth := by have := hok.depth; omega
  obtain ⟨hwN, hw3, -⟩ := word_N hok.word
  have hBd : 14 * (N * N + N + 3) + 60 = 14 * Bd N + 60 := rfl
  unfold goS TGo
  refine Ends.seqB (T₁ := 14 * Bd N + 60) (by omega) ?_
  refine Ends.mono (edec_spec hP hd (by decide) (by decide) (by decide) (by decide) (by decide)
    σ (dea N r) (dea_lt r) hN l17 l0 hwN) (by rw [hBd]) ?_
  rintro σ1 ⟨u1, v1, o1, m1⟩
  refine Ends.seqB (T₁ := 14 * Bd N + 60) (by omega) ?_
  refine Ends.mono (edec_spec hP hd (by decide) (by decide) (by decide) (by decide) (by decide)
    σ1 (deb N r) (deb_lt r) hN (by rw [o1 _ (by decide) (by decide)]; exact l18)
    (by rw [o1 _ (by decide) (by decide)]; exact l0) hwN) (by rw [hBd]) ?_
  rintro σ2 ⟨u2, v2, o2, m2⟩
  refine Ends.seqB (T₁ := 14 * Bd N + 60) (by omega) ?_
  refine Ends.mono (edec_spec hP hd (by decide) (by decide) (by decide) (by decide) (by decide)
    σ2 (dzz N r) (dzz_lt r) hN
    (by rw [o2 _ (by decide) (by decide), o1 _ (by decide) (by decide)]; exact l19)
    (by rw [o2 _ (by decide) (by decide), o1 _ (by decide) (by decide)]; exact l0) hwN)
    (by rw [hBd]) ?_
  rintro σ3 ⟨u3, v3, o3, m3⟩
  have g : ∀ y, y ≠ 21 → y ≠ 22 → y ≠ 23 → y ≠ 24 → y ≠ 25 → y ≠ 26 → σ3.loc y = σ.loc y := by
    intro y a1 a2 a3 a4 a5 a6
    rw [o3 y a5 a6, o2 y a3 a4, o1 y a1 a2]
  have g0 : σ3.loc 0 = N := by rw [g 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l0
  have g10 : σ3.loc 10 = o := by rw [g 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l10
  have g11 : σ3.loc 11 = d1 := by rw [g 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l11
  have g12 : σ3.loc 12 = d2 := by rw [g 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l12
  have g15 : σ3.loc 15 = dq N r := by rw [g 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l15
  have g27 : σ3.loc 27 = dh1 N r := by rw [g 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l27
  have g28 : σ3.loc 28 = dh2 N r := by rw [g 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l28
  have g21 : σ3.loc 21 = eU N (edec N (dea N r)) := by
    rw [o3 _ (by decide) (by decide), o2 _ (by decide) (by decide)]; exact u1
  have g22 : σ3.loc 22 = eV N (edec N (dea N r)) := by
    rw [o3 _ (by decide) (by decide), o2 _ (by decide) (by decide)]; exact v1
  have g23 : σ3.loc 23 = eU N (edec N (deb N r)) := by
    rw [o3 _ (by decide) (by decide)]; exact u2
  have g24 : σ3.loc 24 = eV N (edec N (deb N r)) := by
    rw [o3 _ (by decide) (by decide)]; exact v2
  have hm : σ3.mem = σ.mem := by rw [m3, m2, m1]
  have hv := (mkS_props ho h1 h2 hr hp).1
  obtain ⟨-, hc1, hc2⟩ := hset_props hp
  have hA : pushArgs.map (·.val σ3) = stArgs N (mkS N o d1 d2 r) := by
    simp only [pushArgs, stArgs, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [Expr.val, Op.eval, g0, g10, g11, g12, g15, g21, g22, g23, g24, u3, v3,
      g27, g28, mkS, hc1, hc2, Nat.cast_one]
    interval_cases o <;> simp
  have hTT : TPUSH N + 19 = (pushArgs.map Expr.cost).sum + 2 + TPUSH N := by
    simp [pushArgs, Expr.cost]; omega
  rw [show 3 * (14 * Bd N + 60) + 19 + TPUSH N -
      (14 * Bd N + 60) - (14 * Bd N + 60) - (14 * Bd N + 60) = (pushArgs.map Expr.cost).sum + 2 +
      TPUSH N by rw [← hTT]; omega]
  refine Ends.call' ?_ hpb hd ?_
  · intro e he
    simp only [pushArgs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Expr.Safe, Expr.val, Op.eval, abs_le, g11, g12, Nat.cast_one]
    all_goals refine ⟨True.intro, ?_, ?_, ?_⟩ <;> push_cast <;> omega
  · rw [hA, hm]
    have hok' : OkL lim N (d + 1) 4 := ⟨hok.word, hok.space, by have := hok.depth; omega⟩
    refine Ends.mono (hpush lim (d + 1) N D σ.mem (mkS N o d1 d2 r) S hok' hDA hD hv hG) le_rfl ?_
    rintro σ' ⟨hg, hf⟩
    refine ⟨?_, hg, hf⟩
    intro x hx
    simp only [Function.update_apply, if_neg (show x ≠ 30 by omega)]
    exact g x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem flag_ok {N : ℕ} (σ : State) {h1 h2 : ℕ} (hw : (N : ℤ) + 3 ≤ lim.word)
    (l0 : σ.loc 0 = N) (l27 : σ.loc 27 = h1) (l28 : σ.loc 28 = h2) (l29 : σ.loc 29 = 0)
    (a1 : h1 ≤ N) (a2 : h2 ≤ N) :
    Ends lim P d flagS σ 10 (fun σ' => (σ'.loc 29 = 1 ↔ HPat N h1 h2) ∧
      (∀ y, y ≠ 29 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem) := by
  unfold flagS
  refine Ends.iteL (by simp [Cond.Safe]) (by simp [Cond.cost, Expr.cost]) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, l0, l28] at hc
    refine Ends.setL (by simp; omega) (by simp) ?_
    refine ⟨?_, ?_, rfl⟩
    · simp only [State.setv_loc, Function.update_self, Expr.val, Nat.cast_one, true_iff]
      exact ⟨a1, a2, Or.inl (by exact_mod_cast hc)⟩
    · intro y hy; simp [Function.update_apply, hy]
  · intro hc
    simp only [Cond.Holds, Expr.val, l0, l28] at hc
    refine Ends.iteL (by simp [Cond.Safe]) (by simp [Cond.cost, Expr.cost]) ?_ ?_
    · intro hc2
      simp only [Cond.Holds, Expr.val, l27, l28] at hc2
      refine Ends.setL (by simp; omega) (by simp) ?_
      refine ⟨?_, ?_, rfl⟩
      · simp only [State.setv_loc, Function.update_self, Expr.val, Nat.cast_one, true_iff]
        exact ⟨a1, a2, Or.inr (by exact_mod_cast hc2)⟩
      · intro y hy; simp [Function.update_apply, hy]
    · intro hc2
      simp only [Cond.Holds, Expr.val, l27, l28] at hc2
      refine Ends.skip' ⟨?_, fun _ _ => rfl, rfl⟩
      rw [l29]
      constructor
      · intro h; exact absurd h (by norm_num)
      · rintro ⟨-, -, h | h⟩
        · exact absurd (by rw [h]) hc
        · exact absurd (by exact_mod_cast h) hc2
end
end WSR.GL
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.GL
open Light TwoMasterRoommates.Capped WSR
def TTail (N : ℕ) : ℕ := TGo N + 40
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem tail_ok {N : ℕ} (hP : P[iDivp]? = some divpB) (hPu : SpecPush P) (hok : OkL lim N d 5)
    (hN : 0 < N) {D : Instance ℤ N} (hD : DenseWF N D) {mem0 : ℕ → ℤ} (hDA0 : DenseArr mem0 N D)
    {L : ℤ} {o d1 d2 r : ℕ} (ho : o < 2) (h1 : d1 < N + 2) (h2 : d2 < N + 2) (hr : r < RB N)
    (hL : L + 2 - d1 = d2)
    (σ : State) (hB : BaseL N σ.loc)
    (l10 : σ.loc 10 = o) (l11 : σ.loc 11 = d1) (l12 : σ.loc 12 = d2) (l13 : σ.loc 13 = r)
    (l14 : σ.loc 14 = ((((o * (N + 2) + d1) * (N + 2) + d2) * RB N : ℕ) : ℤ))
    (l15 : σ.loc 15 = dq N r) (l17 : σ.loc 17 = dea N r) (l18 : σ.loc 18 = deb N r)
    (l19 : σ.loc 19 = dzz N r) (l27 : σ.loc 27 = dh1 N r) (l28 : σ.loc 28 = dh2 N r)
    (hM : MI mem0 D L ((o * (N + 2) + d1) * RB N + r) σ.mem) :
    Ends lim P d tailS σ (TTail N) (fun σ' => (∀ x, x < 15 → σ'.loc x = σ.loc x) ∧
      MI mem0 D L ((o * (N + 2) + d1) * RB N + r + 1) σ'.mem) := by
  obtain ⟨b0, b1, -⟩ := hB
  obtain ⟨-, hw3, hwG⟩ := word_N hok.word
  have hDA : DenseArr σ.mem N D := dense_frame hDA0 hM.2
  have hTn : (L + 2 - (d1 : ℤ)).toNat = d2 := by omega
  have hstep : ∀ t, Cur D L ((o * (N + 2) + d1) * RB N + r + 1) t ↔
      Cur D L ((o * (N + 2) + d1) * RB N + r) t ∨ (HPat N (dh1 N r) (dh2 N r) ∧
        (0 ≤ L + 2 - d1 ∧ L + 2 - d1 < N + 2) ∧ Reach D (mkS N o d1 d2 r) ∧
          Succ D (mkS N o d1 d2 r) t) := by
    intro t; have := cur_step D (L := L) ho h1 hr t; rw [hTn] at this; exact this
  unfold tailS TTail
  refine Ends.setB (by simp [Expr.Safe]; omega) (by simp [Expr.cost]) ?_
  refine Ends.seqB (T₁ := 10) (by simp [Expr.cost, TGo]) ?_
  refine Ends.mono (flag_ok (h1 := dh1 N r) (h2 := dh2 N r) _ hw3
    (by simp [Function.update_apply, b0]) (by simp [Function.update_apply, l27])
    (by simp [Function.update_apply, l28]) (by simp [Expr.val]) (dh1_le r) (dh2_le r)) le_rfl ?_
  rintro σf ⟨hf, of, mf⟩
  have gf : ∀ y, y ≠ 29 → σf.loc y = σ.loc y := by
    intro y hy; rw [of y hy]; simp [Function.update_apply, hy]
  have mf' : σf.mem = σ.mem := by rw [mf]; rfl
  refine Ends.iteL (by simp [Cond.Safe]; omega) (by simp [Cond.cost, Expr.cost]) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, Nat.cast_one] at hc
    have hp := hf.1 hc
    obtain ⟨hv, hoc, hi, hj, hrc, hlv⟩ := mkS_props ho h1 h2 hr hp
    have hgi : gidx N (mkS N o d1 d2 r) = ((o * (N + 2) + d1) * (N + 2) + d2) * RB N + r := by
      rw [gidx_eq, hoc, hi, hj, hrc]
    have hglt := gidx_lt hv
    have haddr : σf.loc 1 + σf.loc 14 + σf.loc 13 = ((GT N + gidx N (mkS N o d1 d2 r) : ℕ) : ℤ) := by
      rw [gf 1 (by decide), gf 14 (by decide), gf 13 (by decide), b1, l14, l13, hgi]; push_cast; ring
    have hsp := hok.space
    have hGZ : ((GT N + gidx N (mkS N o d1 d2 r) : ℕ) : ℤ) < GT N + GSZ N := by
      push_cast; exact_mod_cast (show GT N + gidx N (mkS N o d1 d2 r) < GT N + GSZ N by omega)
    have hSP : GT N + GSZ N + 8 = SPACE N := rfl
    have hcell := hM.1 _ hv
    rw [← mf'] at hcell
    have hlevL : lev (mkS N o d1 d2 r) ≤ L := by rw [hlv]; omega
    have hcr := cur_reach hD (K := (o * (N + 2) + d1) * RB N + r) hv hlevL
    refine Ends.iteL ?_ (by simp [Cond.cost, Expr.cost]) ?_ ?_
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, abs_le, Limits.Addr]
      rw [show σf.loc 1 + σf.loc 14 + σf.loc 13 = ((GT N + gidx N (mkS N o d1 d2 r) : ℕ) : ℤ)
        from haddr]
      have e1 : (0 : ℤ) ≤ σf.loc 1 := by rw [gf 1 (by decide), b1]; positivity
      have e2 : (0 : ℤ) ≤ σf.loc 14 := by rw [gf 14 (by decide), l14]; positivity
      have e3 : (0 : ℤ) ≤ σf.loc 13 := by rw [gf 13 (by decide), l13]; positivity
      have e4 : σf.loc 1 + σf.loc 14 ≤ ((GT N + gidx N (mkS N o d1 d2 r) : ℕ) : ℤ) := by
        rw [← haddr]; omega
      refine ⟨⟨⟨⟨trivial, trivial, by omega, by omega⟩, trivial, by omega, by omega⟩,
        by positivity, ?_⟩, by push_cast; omega⟩
      have : ((SPACE N : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
      push_cast at hGZ ⊢; omega
    · intro hc2
      simp only [Cond.Holds, Expr.val, Op.eval, Nat.cast_one] at hc2
      rw [haddr, Int.toNat_natCast] at hc2
      have hreach : Reach D (mkS N o d1 d2 r) := hcr.1 (hcell.2.1 hc2)
      refine Ends.mono (goS_ok hP hPu hok hN hD σf (by rw [mf']; exact hDA)
        (by rw [mf']; exact hM.1) ho h1 h2 hr hp
        (by rw [gf 0 (by decide)]; exact b0) (by rw [gf 10 (by decide)]; exact l10)
        (by rw [gf 11 (by decide)]; exact l11) (by rw [gf 12 (by decide)]; exact l12)
        (by rw [gf 15 (by decide)]; exact l15) (by rw [gf 17 (by decide)]; exact l17)
        (by rw [gf 18 (by decide)]; exact l18) (by rw [gf 19 (by decide)]; exact l19)
        (by rw [gf 27 (by decide)]; exact l27) (by rw [gf 28 (by decide)]; exact l28))
        (by simp [Cond.cost, Expr.cost]) ?_
      rintro σ' ⟨hl, hg, hfr⟩
      refine ⟨fun x hx => by rw [hl x hx, gf x (by omega)], ?_, ?_⟩
      · refine gtab_congr (fun t _ => ?_) hg
        rw [hstep t]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨hp, by omega, hreach, h⟩
        · rintro (h | ⟨-, -, -, h⟩)
          · exact Or.inl h
          · exact Or.inr h
      · rw [mf'] at hfr; exact frame_trans hM.2 hfr
    · intro hc2
      simp only [Cond.Holds, Expr.val, Op.eval, Nat.cast_one] at hc2
      rw [haddr, Int.toNat_natCast] at hc2
      have hnr : ¬ Reach D (mkS N o d1 d2 r) := fun h => hc2 (hcell.2.2 (hcr.2 h))
      refine Ends.skip' ⟨fun x hx => gf x (by omega), ?_, ?_⟩
      · refine gtab_congr (fun t _ => ?_) (by rw [mf']; exact hM.1)
        rw [hstep t]
        constructor
        · exact Or.inl
        · rintro (h | ⟨-, -, h, -⟩)
          · exact h
          · exact absurd h hnr
      · rw [mf']; exact hM.2
  · intro hc
    simp only [Cond.Holds, Expr.val, Nat.cast_one] at hc
    have hnp : ¬ HPat N (dh1 N r) (dh2 N r) := fun h => hc (hf.2 h)
    refine Ends.skip' ⟨fun x hx => gf x (by omega), ?_, ?_⟩
    · refine gtab_congr (fun t _ => ?_) (by rw [mf']; exact hM.1)
      rw [hstep t]
      constructor
      · exact Or.inl
      · rintro (h | ⟨h, -⟩)
        · exact h
        · exact absurd h hnp
    · rw [mf']; exact hM.2
def TRB (N : ℕ) : ℕ := TDecS N + TTail N
theorem rbody_ok {N : ℕ} (hP : P[iDivp]? = some divpB) (hPu : SpecPush P) (hok : OkL lim N d 5)
    (hN : 0 < N) {D : Instance ℤ N} (hD : DenseWF N D) {mem0 : ℕ → ℤ} (hDA0 : DenseArr mem0 N D)
    {L : ℤ} {o d1 d2 r : ℕ} (ho : o < 2) (h1 : d1 < N + 2) (h2 : d2 < N + 2) (hr : r < RB N)
    (hL : L + 2 - d1 = d2)
    (σ : State) (hB : BaseL N σ.loc)
    (l10 : σ.loc 10 = o) (l11 : σ.loc 11 = d1) (l12 : σ.loc 12 = d2) (l13 : σ.loc 13 = r)
    (l14 : σ.loc 14 = ((((o * (N + 2) + d1) * (N + 2) + d2) * RB N : ℕ) : ℤ))
    (hM : MI mem0 D L ((o * (N + 2) + d1) * RB N + r) σ.mem) :
    Ends lim P d rBodyS σ (TRB N) (fun σ' => (∀ x, x < 15 → σ'.loc x = σ.loc x) ∧
      MI mem0 D L ((o * (N + 2) + d1) * RB N + r + 1) σ'.mem) := by
  have hd : d < lim.depth := by have := hok.depth; omega
  unfold rBodyS TRB
  refine Ends.seqB (T₁ := TDecS N) (by omega) ?_
  refine Ends.mono (decS_ok hP hd hok.word σ hB r l13 hr) le_rfl ?_
  rintro σd ⟨e, q15, q17, q18, q19, -, q27, q28, md⟩
  rw [show TDecS N + TTail N - TDecS N = TTail N by omega]
  refine Ends.mono (tail_ok hP hPu hok hN hD hDA0 ho h1 h2 hr hL σd (hB.of_eq e)
    (by rw [e 10 (by omega)]; exact l10) (by rw [e 11 (by omega)]; exact l11)
    (by rw [e 12 (by omega)]; exact l12) (by rw [e 13 (by omega)]; exact l13)
    (by rw [e 14 (by omega)]; exact l14) q15 q17 q18 q19 q27 q28 (by rw [md]; exact hM))
    le_rfl ?_
  rintro σ' ⟨hl, hm⟩
  exact ⟨fun x hx => by rw [hl x hx, e x hx], hm⟩
end
end WSR.GL


