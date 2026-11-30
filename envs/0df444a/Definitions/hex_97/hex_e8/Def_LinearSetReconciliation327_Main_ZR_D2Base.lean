-- Prove2me | Definitions.hex_97.hex_e8.Def_LinearSetReconciliation327_Main_ZR_D2Base
-- name    : LinearSetReconciliation327_Main_ZR_D2Base
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:32:50.002052+00:00
-- url     : https://prove2.me/theorems/97e8aa8e-0762-5a67-ae68-b6e38e96e0aa
-- title:
--   Theorem 6.5 library chunk D2Base
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_8b.hex_2f.Def_LinearSetReconciliation327_Main_ZR_Calls2

set_option maxHeartbeats 4000000

section
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main Finset
def sCol : ℕ := 3
def sNX : ℕ := 4
def sNE : ℕ := 5
def scal (E : RAMEnv) (k : ℕ) : ℕ := vbOf E + k
def scalE (k : ℕ) : Ex := .add (.det (.c dVB)) (.c k)
structure Lay where
  PR : ℕ
  CW : ℕ
  CF : ℕ
  MM : ℕ
  BP : ℕ
  BD : ℕ
  JL : ℕ
  PL : ℕ
  SYN : ℕ
  XL : ℕ
  EL : ℕ
  top : ℕ
def lay (E : RAMEnv) : Lay :=
  let d := E.det dD
  let ell := E.det dEll
  let B := E.det dB
  let t := E.det dT
  let PR := E.det dFree
  let CW := PR + d * ell
  let CF := CW + d
  let MM := CF + d
  let BP := MM + d
  let BD := BP + d
  let JL := BD + d
  let PL := JL + d
  let SYN := PL + d
  let XL := SYN + ell + 1
  let EL := XL + d * B
  ⟨PR, CW, CF, MM, BP, BD, JL, PL, SYN, XL, EL, EL + t⟩
def listAt (m : ℕ → ℕ) (base len : ℕ) : List ℕ := (List.range len).map fun i => m (base + i)
def cK : ℕ := 1000000
def rsM (E : RAMEnv) : ℕ := E.det dRSmax
section Ghost
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
namespace M2
variable (D : M2 F)
noncomputable abbrev sch : RowScheme := D.P.scheme D.b D.ι
noncomputable def cbitN (x : Finset ℕ) (j : Fin D.P.d) (s : ℕ) : ZMod 2 :=
  if h : s < D.P.ell then D.sch.code j (D.lr.2 j) (D.sch.rowOf D.lr x j) ⟨s, h⟩ else 0
noncomputable def zPre (x : Finset ℕ) (j : Fin D.P.d) (s : ℕ) : List (ZMod 2) :=
  D.sch.truePrefix j (D.lr.2 j) (D.sch.rowOf D.lr x j) s
noncomputable def candA (x : Finset ℕ) (j : Fin D.P.d) (a : ℕ) : Option (Finset ℕ) :=
  D.P.cand D.b D.ι j.val (D.lr.2 j) (D.zPre x j (a * D.P.w)) a
noncomputable def cwA (j : Fin D.P.d) (a : ℕ) (C : Finset ℕ) : ℕ :=
  if h : a < D.P.B then encF D.b (((D.lr.2 j ⟨a, h⟩ : Fˣ) : F) * TopParams.power D.ι (2 * a + 1) C)
  else 0
noncomputable def dsc (x : Finset ℕ) (j : Fin D.P.d) (a a' : ℕ) : ℕ :=
  if h : a' < D.P.B then
    encF D.b ((((D.lr.2 j ⟨a', h⟩ : Fˣ) : F))⁻¹ * D.P.wordOf D.b (D.zPre x j (a * D.P.w)) a')
  else 0
noncomputable def synA (x : Finset ℕ) (j : Fin D.P.d) (a : ℕ) : Fin (a * D.P.w) → ZMod 2 :=
  pinBits D.b fun i : Fin a =>
    if h : i.val < D.P.B then
      (((D.lr.2 j ⟨i.val, h⟩ : Fˣ) : F))⁻¹ * D.P.wordOf D.b (D.zPre x j (a * D.P.w)) i.val
    else 0
noncomputable def xhat (x : Finset ℕ) : Finset ℕ := D.sch.exactEstimate D.lr x ∅
noncomputable def yAt (y : Fin D.Mtot → ZMod 2) (x : Finset ℕ) (s : ℕ) : Fin D.Mtot → ZMod 2 :=
  y + ∑ s' : Fin D.P.ell, if s'.val < s then
    embedBlock (M := D.Mtot) (boOf D.Ms s'.val)
      (D.Hs s' (vecOf D.P.d (D.sch.exactP D.lr x ∅ s'))) else 0
end M2
def suppV {N : ℕ} (v : Fin N → ZMod 2) : Finset ℕ := (univ.filter fun i => v i = 1).image Fin.val
def BlocksOK (D : M2 F) (x : Finset ℕ) (y : Fin D.Mtot → ZMod 2) : Prop :=
  (∀ s : Fin D.P.ell, blockOf y (boOf D.Ms s.val) (D.Ms s) = D.Hs s (D.colVec x s)) ∧
  blockOf y D.boCR D.R = D.Hcr (vecOf D.P.n x)
def ChildGood (progs : List Program) (E : RAMEnv) (D : M2 F) (x : Finset ℕ) (s : Fin D.P.ell) :
    Prop :=
  ∃ s' : RAMState, HaltsWithin (progs.getD kHdec []) (D.Ecs s)
      ((tplAt E.det (kapChild s.val)).fuelDec : ℝ)
      (decoderStart (D.Ws s) (D.Hs s (vecOf D.P.d (D.sch.exactChildInput D.lr x ∅ s)))
        (D.hintList x s)) s' ∧
    OutputsSupport s' (vecOf D.P.d (D.sch.exactChildInput D.lr x ∅ s))
def CRGood (progs : List Program) (E : RAMEnv) (D : M2 F) (x : Finset ℕ) : Prop :=
  ∃ s' : RAMState, HaltsWithin (progs.getD kCdec []) D.Ecr
      ((tplAt E.det (kapCR D.P.ell D.P.B)).fuelDec : ℝ)
      (decoderStart D.Wcr (D.Hcr (vecOf D.P.n (symmDiff x (D.xhat x)))) []) s' ∧
    OutputsSupport s' (vecOf D.P.n (symmDiff x (D.xhat x)))
noncomputable def fpCap (E : RAMEnv) (D : M2 F) : ℕ :=
  E.det dFree + 2 ^ 19 * (D.P.d + 2) * (D.P.ell + D.P.B + 2) *
    (D.P.n + D.P.resid + E.det dRSmax + 2)
def PayOK (E : RAMEnv) (D : M2 F) (m : ℕ → ℕ) (y' : Fin D.Mtot → ZMod 2) : Prop :=
  ∀ a < wordsOf E.W D.Mtot, m a = packMem E.W y' a
structure Base2 (E : RAMEnv) (D : M2 F) (m : ℕ → ℕ) (h : ℕ) : Prop where
  pay : ∃ y' : Fin D.Mtot → ZMod 2, PayOK E D m y'
  fp_lo : (lay E).top ≤ m (fpCell E)
  fp_hi : m (fpCell E) ≤ h
  fresh : Fresh m (m (fpCell E))
def ZOK (E : RAMEnv) (D : M2 F) (x : Finset ℕ) (m : ℕ → ℕ) (s : ℕ) : Prop :=
  ∀ (j : Fin D.P.d) (s' : ℕ), s' < s → s' < D.P.ell →
    m ((lay E).PR + j.val * D.P.ell + s') = (D.cbitN x j s').val
def WordOK (E : RAMEnv) (D : M2 F) (x : Finset ℕ) (m : ℕ → ℕ) (a k : ℕ) : Prop :=
  ∀ j : Fin D.P.d,
    (D.candA x j a = none → m ((lay E).CF + j.val) = 0) ∧
    ∀ C, D.candA x j a = some C →
      m ((lay E).CF + j.val) = 1 ∧ m ((lay E).CW + j.val) = D.cwA j a C ∧
      (m ((lay E).MM + j.val) = 0 ↔
        ∀ k' < k, ((D.cwA j a C / 2 ^ k' % 2 : ℕ) : ZMod 2) = D.cbitN x j (a * D.P.w + k'))
def XLB (E : RAMEnv) (D : M2 F) (m : ℕ → ℕ) : Prop :=
  m (scal E sNX) ≤ D.P.d * D.P.B ∧ ∀ i < m (scal E sNX), m ((lay E).XL + i) < D.P.n
def ELB (E : RAMEnv) (D : M2 F) (m : ℕ → ℕ) : Prop :=
  m (scal E sNE) ≤ D.P.resid ∧ ∀ i < m (scal E sNE), m ((lay E).EL + i) < D.P.n
def XLOK (E : RAMEnv) (D : M2 F) (x : Finset ℕ) (m : ℕ → ℕ) : Prop :=
  (listAt m (lay E).XL (m (scal E sNX))).Nodup ∧
  ∀ v, v ∈ listAt m (lay E).XL (m (scal E sNX)) ↔ v ∈ D.xhat x
def ELOK (E : RAMEnv) (D : M2 F) (x : Finset ℕ) (m : ℕ → ℕ) : Prop :=
  (listAt m (lay E).EL (m (scal E sNE))).Nodup ∧
  ∀ v, v ∈ listAt m (lay E).EL (m (scal E sNE)) ↔ v ∈ symmDiff x (D.xhat x)
end Ghost
section Math
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
theorem togglesWithin_cast {N Mb Mb' : ℕ} (e : Mb = Mb')
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin Mb → ZMod 2)) :
    ∃ H' : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin Mb' → ZMod 2),
      (∀ (P : Program) (Ec : RAMEnv) (T : ℝ), TogglesWithin P Ec H T → TogglesWithin P Ec H' T) ∧
      ∀ (M bo : ℕ) (v : Fin N → ZMod 2),
        embedBlock (M := M) bo (H' v) = embedBlock (M := M) bo (H v) := by
  subst e; exact ⟨H, fun _ _ _ h => h, fun _ _ _ => rfl⟩
theorem packMem_blockOf_congr (W : ℕ) {M : ℕ} (y : Fin M → ZMod 2) (bo : ℕ) {Mb Mb' : ℕ}
    (e : Mb = Mb') : packMem W (blockOf y bo Mb) = packMem W (blockOf y bo Mb') := by
  subst e; rfl
end Math
end LinearSetReconciliation327.Main.Z
end

section
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main Finset
section Math
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
theorem rowLen_eq (n d j : ℕ) (hj : j < d) : rowLen n d j = (n + d - 1 - j) / d := by
  unfold rowLen
  have hd : 0 < d := by omega
  have key : (range n).filter (fun p => p % d = j) =
      (range ((n + d - 1 - j) / d)).image (fun v => v * d + j) := by
    ext p
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hp, hpj⟩
      have h1 := Nat.div_add_mod' p d
      refine ⟨p / d, ?_, by omega⟩
      apply (Nat.le_div_iff_mul_le hd).mpr
      rw [Nat.succ_mul]; omega
    · rintro ⟨v, hv, rfl⟩
      have h2 := (Nat.le_div_iff_mul_le hd).mp hv
      rw [Nat.succ_mul] at h2
      refine ⟨by omega, ?_⟩
      rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hj
  rw [key, card_image_of_injective _ (fun a b h => by
    have h' : a * d + j = b * d + j := h
    exact Nat.eq_of_mul_eq_mul_right hd (by omega)), card_range]
theorem lt_of_lt_rowLen (n d j v : ℕ) (hj : j < d) (hv : v < rowLen n d j) : v * d + j < n := by
  rw [rowLen_eq n d j hj] at hv
  have hd : 0 < d := by omega
  have h2 := (Nat.le_div_iff_mul_le hd).mp hv
  rw [Nat.succ_mul] at h2
  omega
theorem step_halted (P : Program) (E : RAMEnv) (s : RAMState) (h : Halted P s) :
    step P E s = s := by
  unfold Halted at h
  split at h
  · rename_i heq; simp only [step, heq]
  · exact h.elim
theorem first_halt_eq (P : Program) (E : RAMEnv) (T : ℝ) (c0 s' : RAMState)
    (hH : HaltsWithin P E T c0 s') (kk : ℕ) (hk : Halted P ((step P E)^[kk] c0))
    (hfirst : ∀ j < kk, ¬ Halted P ((step P E)^[j] c0)) :
    (step P E)^[kk] c0 = s' ∧ (kk : ℝ) ≤ T := by
  obtain ⟨k, hkT, hks, hhalt⟩ := hH
  have hfix : ∀ i, (step P E)^[kk + i] c0 = (step P E)^[kk] c0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, step_halted P E _ hk]
  have hle : kk ≤ k := by
    by_contra hlt
    push Not at hlt
    exact hfirst k hlt (hks ▸ hhalt)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact ⟨(hfix i).symm.trans hks, le_trans (by exact_mod_cast hle) hkT⟩
theorem outputsSupport_vecOf_iff (N : ℕ) (S : Finset ℕ) (hS : S ⊆ range N) (s : RAMState)
    (h : OutputsSupport s (vecOf N S)) : (outList s).Nodup ∧ ∀ v, v ∈ outList s ↔ v ∈ S := by
  refine ⟨h.1, fun v => ?_⟩
  rw [h.2 v]
  constructor
  · rintro ⟨i, rfl, hi⟩
    unfold vecOf at hi
    by_contra hc
    rw [if_neg hc] at hi
    exact zero_ne_one hi
  · intro hv
    exact ⟨⟨v, mem_range.mp (hS hv)⟩, rfl, by simp [vecOf, hv]⟩
theorem outputsSupport_supp (N : ℕ) (v : Fin N → ZMod 2) (s : RAMState)
    (h : OutputsSupport s v) : (outList s).Nodup ∧ ∀ u, u ∈ outList s ↔ u ∈ suppV v := by
  refine ⟨h.1, fun u => ?_⟩
  rw [h.2 u]
  unfold suppV
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl, hi⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, rfl, hi⟩
theorem zPre_getD (D : M2 F) (x : Finset ℕ) (j : Fin D.P.d) (s p : ℕ) :
    (D.zPre x j s).getD p 0 = if p < s then D.cbitN x j p else 0 := by
  unfold M2.zPre RowScheme.truePrefix M2.cbitN
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take]
  by_cases hp : p < s
  · rw [if_pos hp, if_pos hp]
    by_cases hpl : p < D.P.ell
    · rw [dif_pos hpl]
      rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hpl)]
      simp
    · rw [dif_neg hpl]
      have e : D.sch.ℓ = D.P.ell := rfl
      rw [List.getElem?_eq_none (by rw [List.length_finRange]; omega)]
      simp
  · rw [if_neg hp, if_neg hp]
    simp
theorem colVec_eq_cbitN (D : M2 F) (x : Finset ℕ) (s : Fin D.P.ell) (j : Fin D.P.d) :
    D.colVec x s j = D.cbitN x j s.val := by
  unfold M2.cbitN M2.colVec
  rw [dif_pos s.isLt]
  rfl
theorem mem_rowsWhere (sch : RowScheme) (P : Fin sch.m → Prop) (v : ℕ) :
    v ∈ sch.rowsWhere P ↔ ∃ h : v < sch.m, P ⟨v, h⟩ := by
  unfold RowScheme.rowsWhere
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i.isLt, hi⟩
  · rintro ⟨h, hp⟩; exact ⟨⟨v, h⟩, hp, rfl⟩
theorem cand_congr_words (P : TopParams) (hd : 1 ≤ P.d) (b : Module.Basis (Fin P.w) (ZMod 2) F)
    (ι : ℕ → F) (hι : P.IsAddress ι) (j : ℕ) (α : Fin P.B → Fˣ) (z z' : List (ZMod 2)) (i : ℕ)
    (hi : i ≤ P.B) (h : ∀ a < i, P.wordOf b z a = P.wordOf b z' a) :
    P.cand b ι j α z i = P.cand b ι j α z' i := by
  have hP : ∀ S, CandPred P b ι j α z i S ↔ CandPred P b ι j α z' i S := by
    intro S
    unfold CandPred
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun a ha => by rw [h3 a ha, h a.val ha]⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun a ha => by rw [h3 a ha, h a.val ha]⟩
  cases hc : P.cand b ι j α z' i with
  | none =>
    rw [cand_eq_none_iff P hd b ι hι j α z' i hi] at hc
    rw [cand_eq_none_iff P hd b ι hι j α z i hi]
    rintro ⟨S, hS⟩
    exact hc ⟨S, (hP S).mp hS⟩
  | some S =>
    rw [cand_eq_some_iff P hd b ι hι j α z' i hi] at hc
    rw [cand_eq_some_iff P hd b ι hι j α z i hi]
    exact (hP S).mpr hc
theorem predictTop_eq (P : TopParams) (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F)
    (j : ℕ) (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (sv : ℕ) (hz : z.length = sv)
    (hsv : sv < P.ell) :
    P.predictTop b ι j α z =
      (P.cand b ι j α z (P.wordIdx ⟨sv, hsv⟩).val).bind fun C =>
        if ∀ k' : Fin P.w, k'.val < (P.bitIdx ⟨sv, hsv⟩).val →
            b.repr ((α (P.wordIdx ⟨sv, hsv⟩) : F) *
              TopParams.power ι (2 * (P.wordIdx ⟨sv, hsv⟩).val + 1) C) k' =
              z.getD ((P.wordIdx ⟨sv, hsv⟩).val * P.w + k'.val) 0
        then some (b.repr ((α (P.wordIdx ⟨sv, hsv⟩) : F) *
              TopParams.power ι (2 * (P.wordIdx ⟨sv, hsv⟩).val + 1) C) (P.bitIdx ⟨sv, hsv⟩))
        else none := by
  subst hz
  unfold TopParams.predictTop
  rw [dif_pos hsv]
theorem encF_bit (w : ℕ) (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) (k : Fin w) :
    encF b z / 2 ^ (k : ℕ) % 2 = (b.repr z k).val :=
  enc_bit b z k
theorem exactPred_word (D : M2 F) (hd : 1 ≤ D.P.d) (hw : 1 ≤ D.P.w) (hι : D.P.IsAddress D.ι)
    (x : Finset ℕ) (s : Fin D.P.ell) (j : Fin D.P.d) :
    D.sch.exactPred D.lr x ∅ s j =
      match D.candA x j (s.val / D.P.w) with
      | none => none
      | some C =>
          if ∀ k' < s.val % D.P.w, ((D.cwA j (s.val / D.P.w) C / 2 ^ k' % 2 : ℕ) : ZMod 2) =
              D.cbitN x j (s.val / D.P.w * D.P.w + k')
          then some ((D.cwA j (s.val / D.P.w) C / 2 ^ (s.val % D.P.w) % 2 : ℕ) : ZMod 2)
          else none := by
  have hsl : s.val < D.P.ell := s.isLt
  have haB : s.val / D.P.w < D.P.B := (D.P.wordIdx s).isLt
  have hkw : s.val % D.P.w < D.P.w := Nat.mod_lt _ hw
  have hdm := Nat.div_add_mod' s.val D.P.w
  have hlen : (D.sch.truePrefix j (D.lr.2 j) (D.sch.rowOf D.lr x j) s.val).length = s.val := by
    simp only [RowScheme.truePrefix, List.length_map, List.length_take, List.length_finRange]
    exact Nat.min_eq_left (le_of_lt hsl)
  have hz : ∀ p, (D.sch.truePrefix j (D.lr.2 j) (D.sch.rowOf D.lr x j) s.val).getD p 0 =
      if p < s.val then D.cbitN x j p else 0 := zPre_getD D x j s.val
  have hcand : D.P.cand D.b D.ι j.val (D.lr.2 j)
      (D.sch.truePrefix j (D.lr.2 j) (D.sch.rowOf D.lr x j) s.val) (s.val / D.P.w) =
      D.candA x j (s.val / D.P.w) := by
    unfold M2.candA
    apply cand_congr_words D.P hd D.b D.ι hι _ _ _ _ _ haB.le
    intro a' ha'
    unfold TopParams.wordOf
    refine sum_congr rfl fun k _ => ?_
    have hlt : a' * D.P.w + k.val < s.val / D.P.w * D.P.w := by
      have h1 : (a' + 1) * D.P.w ≤ s.val / D.P.w * D.P.w := Nat.mul_le_mul_right _ ha'
      rw [add_mul, one_mul] at h1
      have := k.isLt; omega
    have e2 := zPre_getD D x j (s.val / D.P.w * D.P.w) (a' * D.P.w + k.val)
    rw [hz, e2, if_pos (by omega), if_pos hlt]
  show D.P.predictTop D.b D.ι j.val (D.lr.2 j)
      (D.sch.truePrefix j (D.lr.2 j) (D.sch.rowOf D.lr x j) s.val) = _
  rw [predictTop_eq D.P D.b D.ι j.val (D.lr.2 j) _ s.val hlen hsl]
  simp only [TopParams.wordIdx, TopParams.bitIdx]
  rw [hcand]
  generalize D.candA x j (s.val / D.P.w) = oc
  cases oc with
  | none => rfl
  | some C =>
    simp only [Option.bind_some]
    have hcw : D.cwA j (s.val / D.P.w) C = encF D.b (((D.lr.2 j ⟨s.val / D.P.w, haB⟩ : Fˣ) : F) *
        TopParams.power D.ι (2 * (s.val / D.P.w) + 1) C) := by
      unfold M2.cwA; rw [dif_pos haB]
    have hbit : ∀ k' (hk' : k' < D.P.w),
        ((D.cwA j (s.val / D.P.w) C / 2 ^ k' % 2 : ℕ) : ZMod 2) =
          D.b.repr (((D.lr.2 j ⟨s.val / D.P.w, haB⟩ : Fˣ) : F) *
            TopParams.power D.ι (2 * (s.val / D.P.w) + 1) C) ⟨k', hk'⟩ := by
      intro k' hk'
      rw [hcw, encF_bit D.P.w D.b _ ⟨k', hk'⟩, ZMod.natCast_zmod_val]
    have hiff : (∀ k' : Fin D.P.w, k'.val < s.val % D.P.w →
          D.b.repr (((D.lr.2 j ⟨s.val / D.P.w, haB⟩ : Fˣ) : F) *
            TopParams.power D.ι (2 * (s.val / D.P.w) + 1) C) k' =
          (D.sch.truePrefix j (D.lr.2 j) (D.sch.rowOf D.lr x j) s.val).getD
            (s.val / D.P.w * D.P.w + k'.val) 0) ↔
        (∀ k' < s.val % D.P.w, ((D.cwA j (s.val / D.P.w) C / 2 ^ k' % 2 : ℕ) : ZMod 2) =
          D.cbitN x j (s.val / D.P.w * D.P.w + k')) := by
      constructor
      · intro H k' hk'
        have := H ⟨k', by omega⟩ hk'
        dsimp only at this
        rw [hz, if_pos (by omega)] at this
        rw [hbit k' (by omega)]; exact this
      · intro H k' hk'
        have := H k'.val hk'
        rw [hz, if_pos (by omega)]
        rw [hbit k'.val k'.isLt] at this; exact this
    exact if_congr hiff (by rw [hbit _ hkw]) rfl
theorem mem_hintList (D : M2 F) (x : Finset ℕ) (s : Fin D.P.ell) (v : ℕ) :
    v ∈ D.hintList x s ↔ ∃ h : v < D.P.d, D.sch.exactPred D.lr x ∅ s ⟨v, h⟩ = none := by
  unfold M2.hintList
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, of_decide_eq_true (List.mem_filter.mp hi).2⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨v, h⟩, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hp⟩, rfl⟩
theorem hintList_eq (D : M2 F) (x : Finset ℕ) (s : Fin D.P.ell) :
    D.hintList x s = (List.range D.P.d).filter fun v =>
      decide (∃ h : v < D.P.d, D.sch.exactPred D.lr x ∅ s ⟨v, h⟩ = none) := by
  unfold M2.hintList
  rw [← List.map_coe_finRange_eq_range, List.filter_map]
  congr 1
  apply List.filter_congr
  intro i _
  apply decide_eq_decide.mpr
  exact ⟨fun h => ⟨i.isLt, h⟩, fun ⟨_, h⟩ => h⟩
theorem vecOf_symmDiff (N : ℕ) (A B : Finset ℕ) :
    vecOf N (symmDiff A B) = vecOf N A + vecOf N B := by
  funext i
  simp only [vecOf, Pi.add_apply, mem_symmDiff]
  by_cases ha : i.val ∈ A <;> by_cases hb : i.val ∈ B <;> simp [ha, hb] <;> decide
theorem vecOf_exactChildInput (D : M2 F) (x : Finset ℕ) (s : Fin D.P.ell) :
    vecOf D.P.d (D.sch.exactChildInput D.lr x ∅ s) =
      D.colVec x s + vecOf D.P.d (D.sch.exactP D.lr x ∅ s) := by
  unfold RowScheme.exactChildInput
  rw [vecOf_symmDiff]
  congr 1
  funext j
  unfold vecOf RowScheme.column M2.colVec
  split_ifs with hm
  · obtain ⟨_, h⟩ := (mem_rowsWhere _ _ _).mp hm
    exact h.symm
  · have h : ¬ (D.P.scheme D.b D.ι).code j (D.lr.2 j) ((D.P.scheme D.b D.ι).rowOf D.lr x j) s = 1 :=
      fun h' => hm ((mem_rowsWhere _ _ _).mpr ⟨j.isLt, h'⟩)
    rcases zmod2_cases ((D.P.scheme D.b D.ι).code j (D.lr.2 j)
      ((D.P.scheme D.b D.ι).rowOf D.lr x j) s) with h0 | h0
    · exact h0.symm
    · exact absurd h0 h
theorem vecOf_insert (N : ℕ) (S : Finset ℕ) (j : Fin N) (hj : j.val ∉ S) :
    vecOf N (insert j.val S) = vecOf N S + Pi.single j 1 := by
  funext i
  simp only [vecOf, Pi.add_apply, mem_insert]
  by_cases hij : i = j
  · subst hij; simp [hj]
  · have : i.val ≠ j.val := fun e => hij (Fin.ext e)
    simp [this, Pi.single_apply, hij]
theorem embedBlock_add {M Mb : ℕ} (bo : ℕ) (u v : Fin Mb → ZMod 2) :
    embedBlock (M := M) bo (u + v) = embedBlock bo u + embedBlock bo v := by
  funext p
  simp only [embedBlock, Pi.add_apply]
  split_ifs <;> simp
theorem blockOf_add {M : ℕ} (u v : Fin M → ZMod 2) (bo Mb : ℕ) :
    blockOf (u + v) bo Mb = blockOf u bo Mb + blockOf v bo Mb := by
  funext q
  simp only [blockOf, Pi.add_apply]
  split_ifs <;> simp
theorem blockOf_embedBlock_self {M Mb : ℕ} (bo : ℕ) (hb : bo + Mb ≤ M) (v : Fin Mb → ZMod 2) :
    blockOf (embedBlock (M := M) bo v) bo Mb = v := by
  funext q
  have h1 : bo + q.val < M := by have := q.isLt; omega
  unfold blockOf embedBlock
  rw [dif_pos h1, dif_pos (by constructor <;> simp)]
  congr 1
  ext; simp
theorem boOf_add_le {L : ℕ} (Ms : Fin L → ℕ) (s : Fin L) (u : ℕ) (hu : s.val < u) :
    boOf Ms s.val + Ms s ≤ boOf Ms u := by
  unfold boOf
  have e : Ms s = ∑ t : Fin L, if t = s then Ms t else 0 := by simp
  rw [e, ← sum_add_distrib]
  apply sum_le_sum
  intro t _
  by_cases h2 : t = s
  · subst h2; simp [hu]
  · have : t.val ≠ s.val := fun e => h2 (Fin.ext e)
    rw [if_neg h2]
    split_ifs <;> omega
theorem boOf_succ_le (D : M2 F) (s : Fin D.P.ell) : boOf D.Ms s.val + D.Ms s ≤ D.boCR :=
  boOf_add_le D.Ms s D.P.ell s.isLt
theorem yAt_zero (D : M2 F) (y : Fin D.Mtot → ZMod 2) (x : Finset ℕ) : D.yAt y x 0 = y := by
  unfold M2.yAt
  simp
theorem yAt_succ (D : M2 F) (y : Fin D.Mtot → ZMod 2) (x : Finset ℕ) (s : Fin D.P.ell) :
    D.yAt y x (s.val + 1) = D.yAt y x s.val +
      embedBlock (boOf D.Ms s.val) (D.Hs s (vecOf D.P.d (D.sch.exactP D.lr x ∅ s))) := by
  unfold M2.yAt
  rw [add_assoc]
  congr 1
  have e : embedBlock (M := D.Mtot) (boOf D.Ms s.val)
      (D.Hs s (vecOf D.P.d (D.sch.exactP D.lr x ∅ s))) =
      ∑ s' : Fin D.P.ell, if s' = s then embedBlock (M := D.Mtot) (boOf D.Ms s'.val)
        (D.Hs s' (vecOf D.P.d (D.sch.exactP D.lr x ∅ s'))) else 0 := by
    rw [sum_ite_eq']; simp
  rw [e, ← sum_add_distrib]
  refine sum_congr rfl fun s' _ => ?_
  by_cases h2 : s' = s
  · subst h2; simp
  · have : s'.val ≠ s.val := fun e => h2 (Fin.ext e)
    rw [if_neg h2, add_zero]
    by_cases h1 : s'.val < s.val
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]
theorem yAt_apply_eq (D : M2 F) (y : Fin D.Mtot → ZMod 2) (x : Finset ℕ) (s : ℕ) (p : Fin D.Mtot)
    (hp : ∀ s' : Fin D.P.ell, s'.val < s → boOf D.Ms s'.val + D.Ms s' ≤ p.val) :
    D.yAt y x s p = y p := by
  unfold M2.yAt
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero, add_zero]
  intro s' _
  by_cases h : s'.val < s
  · rw [if_pos h]
    unfold embedBlock
    rw [dif_neg]
    have := hp s' h
    omega
  · rw [if_neg h]; rfl
theorem blockOf_yAt_child (D : M2 F) (y : Fin D.Mtot → ZMod 2) (x : Finset ℕ) (s : Fin D.P.ell) :
    blockOf (D.yAt y x s.val) (boOf D.Ms s.val) (D.Ms s) = blockOf y (boOf D.Ms s.val) (D.Ms s) := by
  funext q
  unfold blockOf
  split_ifs with h
  · apply yAt_apply_eq
    intro s' hs'
    have := boOf_add_le D.Ms s' s.val hs'
    simp only
    omega
  · rfl
theorem blockOf_yAt_CR (D : M2 F) (y : Fin D.Mtot → ZMod 2) (x : Finset ℕ) (s : ℕ) :
    blockOf (D.yAt y x s) D.boCR D.R = blockOf y D.boCR D.R := by
  funext q
  unfold blockOf
  split_ifs with h
  · apply yAt_apply_eq
    intro s' _
    have := boOf_add_le D.Ms s' D.P.ell s'.isLt
    have e : D.boCR = boOf D.Ms D.P.ell := rfl
    simp only
    omega
  · rfl
theorem mem_xhat_iff (D : M2 F) (hd : 1 ≤ D.P.d) (x : Finset ℕ) (i : ℕ) :
    i ∈ D.xhat x ↔ ∃ (j : Fin D.P.d) (v : ℕ) (h : v * D.P.d + j.val < D.P.n),
      v ∈ (D.candA x j D.P.B).getD ∅ ∧ i = (D.lr.1.symm ⟨v * D.P.d + j.val, h⟩).val := by
  have hd0 : 0 < D.P.d := hd
  have hmem : ∀ q : Fin D.P.n,
      (q.val / D.sch.m ∈ (if h : q.val % D.sch.m < D.sch.m then
        D.sch.final ⟨q.val % D.sch.m, h⟩ (D.lr.2 ⟨q.val % D.sch.m, h⟩)
          (D.sch.rowOf D.lr ∅ ⟨q.val % D.sch.m, h⟩)
          (D.sch.truePrefix ⟨q.val % D.sch.m, h⟩ (D.lr.2 ⟨q.val % D.sch.m, h⟩)
            (D.sch.rowOf D.lr x ⟨q.val % D.sch.m, h⟩) D.sch.ℓ) else ∅)) ↔
      q.val / D.P.d ∈ (D.candA x ⟨q.val % D.P.d, Nat.mod_lt _ hd0⟩ D.P.B).getD ∅ := by
    intro q
    have hm : q.val % D.sch.m < D.sch.m := Nat.mod_lt _ hd0
    rw [dif_pos hm]
    exact Iff.rfl
  unfold M2.xhat RowScheme.exactEstimate RowScheme.assembled assemble
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i', hi', rfl⟩
    have hi'' := (hmem (D.lr.1 i')).mp hi'
    have hdm := Nat.div_add_mod' (D.lr.1 i').val D.P.d
    refine ⟨⟨(D.lr.1 i').val % D.P.d, Nat.mod_lt _ hd0⟩, (D.lr.1 i').val / D.P.d,
      by simp only; rw [hdm]; exact (D.lr.1 i').isLt, hi'', ?_⟩
    have e : (⟨(D.lr.1 i').val / D.P.d * D.P.d + (D.lr.1 i').val % D.P.d, by
        rw [hdm]; exact (D.lr.1 i').isLt⟩ : Fin D.P.n) = D.lr.1 i' := Fin.ext hdm
    exact (congrArg Fin.val ((congrArg D.lr.1.symm e).trans (D.lr.1.symm_apply_apply i'))).symm
  · rintro ⟨j, v, h, hv, rfl⟩
    refine ⟨D.lr.1.symm ⟨v * D.P.d + j.val, h⟩, ?_, rfl⟩
    rw [Equiv.apply_symm_apply]
    refine (hmem _).mpr ?_
    have e1 : (v * D.P.d + j.val) % D.P.d = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt j.isLt
    have e2 : (v * D.P.d + j.val) / D.P.d = v := by
      rw [Nat.mul_comm, Nat.mul_add_div hd0, Nat.div_eq_of_lt j.isLt, add_zero]
    show (v * D.P.d + j.val) / D.P.d ∈
      (D.candA x ⟨(v * D.P.d + j.val) % D.P.d, Nat.mod_lt _ hd0⟩ D.P.B).getD ∅
    have ej : (⟨(v * D.P.d + j.val) % D.P.d, Nat.mod_lt _ hd0⟩ : Fin D.P.d) = j := Fin.ext e1
    rw [ej, e2]
    exact hv
theorem candA_sub (D : M2 F) (hd : 1 ≤ D.P.d) (hι : D.P.IsAddress D.ι) (x : Finset ℕ)
    (j : Fin D.P.d) (a : ℕ) (ha : a ≤ D.P.B) (C : Finset ℕ) (h : D.candA x j a = some C) :
    C ⊆ range (rowLen D.P.n D.P.d j.val) ∧ C.card ≤ a := by
  have := (cand_eq_some_iff D.P hd D.b D.ι hι j.val (D.lr.2 j) _ a ha C).mp h
  exact ⟨this.1, this.2.1⟩
theorem synA_eq_candSyn (D : M2 F) (x : Finset ℕ) (j : Fin D.P.d) (a : ℕ) (ha : a ≤ D.P.B) :
    D.synA x j a = pinBits D.b (candSyn D.P D.b (D.lr.2 j) (D.zPre x j (a * D.P.w)) a ha) := by
  unfold M2.synA candSyn
  congr 1
  funext i
  rw [dif_pos (lt_of_lt_of_le i.isLt ha), Units.val_inv_eq_inv_val]
theorem candA_of_pin (D : M2 F) (hd : 1 ≤ D.P.d) (hι : D.P.IsAddress D.ι) (x : Finset ℕ)
    (j : Fin D.P.d) (a : ℕ) (ha : a ≤ D.P.B) (v : Fin D.P.N → ZMod 2)
    (hv : (univ.filter fun i => v i = 1).card ≤ a)
    (hsyn : pinBits D.b (pin D.ι a v) = D.synA x j a) :
    D.candA x j a = if suppV v ⊆ range (rowLen D.P.n D.P.d j.val) then some (suppV v) else none := by
  rw [synA_eq_candSyn D x j a ha] at hsyn
  exact cand_of_decode D.P hd D.b D.ι hι j.val (D.lr.2 j) (D.zPre x j (a * D.P.w)) a ha v hv hsyn
theorem candA_none_of_pin (D : M2 F) (hd : 1 ≤ D.P.d) (hι : D.P.IsAddress D.ι) (x : Finset ℕ)
    (j : Fin D.P.d) (a : ℕ) (ha : a ≤ D.P.B)
    (h : ¬ ∃ v : Fin D.P.N → ZMod 2, (univ.filter fun i => v i = 1).card ≤ a ∧
      pinBits D.b (pin D.ι a v) = D.synA x j a) :
    D.candA x j a = none := by
  rw [synA_eq_candSyn D x j a ha] at h
  exact cand_none_of_no_decode D.P hd D.b D.ι hι j.val (D.lr.2 j) (D.zPre x j (a * D.P.w)) a ha h
theorem synA_bit (D : M2 F) (x : Finset ℕ) (j : Fin D.P.d) (a : ℕ) (ha : a ≤ D.P.B) (p : ℕ)
    (hp : p < a * D.P.w) :
    ((D.synA x j a ⟨p, hp⟩).val : ℕ) = D.dsc x j a (p / D.P.w) / 2 ^ (p % D.P.w) % 2 := by
  have hwpos : 0 < D.P.w := by
    rcases Nat.eq_zero_or_pos D.P.w with h | h
    · rw [h, mul_zero] at hp; omega
    · exact h
  have hpa : p / D.P.w < a := by
    rw [Nat.div_lt_iff_lt_mul hwpos]; exact hp
  have hpB : p / D.P.w < D.P.B := lt_of_lt_of_le hpa ha
  have hk : p % D.P.w < D.P.w := Nat.mod_lt _ hwpos
  unfold M2.dsc
  rw [dif_pos hpB, encF_bit D.P.w D.b _ ⟨p % D.P.w, hk⟩]
  unfold M2.synA pinBits
  have e1 : (finProdFinEquiv.symm (⟨p, hp⟩ : Fin (a * D.P.w))).1 = ⟨p / D.P.w, hpa⟩ := rfl
  have e2 : (finProdFinEquiv.symm (⟨p, hp⟩ : Fin (a * D.P.w))).2 = ⟨p % D.P.w, hk⟩ := rfl
  rw [e1, e2]
  simp only
  rw [dif_pos hpB]
theorem encF_wordOf_zPre (D : M2 F) (x : Finset ℕ) (j : Fin D.P.d) (a a' : ℕ) (h : a' < a) :
    encF D.b (D.P.wordOf D.b (D.zPre x j (a * D.P.w)) a') =
      ∑ k ∈ range D.P.w, (D.cbitN x j (a' * D.P.w + k)).val * 2 ^ k := by
  have := D.P.enc_wordOf D.b (D.zPre x j (a * D.P.w)) a'
  change enc D.b _ = _
  rw [this, ← Fin.sum_univ_eq_sum_range (fun k => (D.cbitN x j (a' * D.P.w + k)).val * 2 ^ k)]
  refine sum_congr rfl fun k _ => ?_
  have hlt : a' * D.P.w + k.val < a * D.P.w := by
    have h1 : (a' + 1) * D.P.w ≤ a * D.P.w := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at h1
    have := k.isLt; omega
  rw [zPre_getD, if_pos hlt]
theorem encF_lt (D : M2 F) (z : F) : encF D.b z < 2 ^ D.P.w :=
  enc_lt D.b z
theorem encF_add (D : M2 F) (u v : F) : encF D.b (u + v) = encF D.b u ^^^ encF D.b v :=
  enc_add D.b u v
theorem encF_list_sum (D : M2 F) (L : List ℕ) (f : ℕ → F) :
    encF D.b (L.map f).sum = L.foldl (fun acc v => acc ^^^ encF D.b (f v)) 0 := by
  have gen : ∀ (L : List ℕ) (acc : ℕ), L.foldl (fun acc v => acc ^^^ encF D.b (f v)) acc =
      acc ^^^ encF D.b (L.map f).sum := by
    intro L
    induction L with
    | nil =>
      intro acc
      have : encF D.b (0 : F) = 0 := enc_zero D.b
      simp [this]
    | cons v L ih =>
      intro acc
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, encF_add, Nat.xor_assoc]
  rw [gen, Nat.zero_xor]
theorem symmDiff_xhat (x xh : Finset ℕ) : symmDiff xh (symmDiff x xh) = x := by
  rw [symmDiff_comm x xh, symmDiff_symmDiff_cancel_left]
end Math
end LinearSetReconciliation327.Main.Z
end


