-- Prove2me | Definitions.hex_88.hex_a9.Def_DSubmissionAdaptiveNativeLinearChargedPencil
-- name    : DSubmissionAdaptiveNativeLinearChargedPencil
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:52:23.107663+00:00
-- url     : https://prove2.me/theorems/88a92200-ed57-5c7a-b153-95cbcb4bc130
-- title:
--   D module Submission.AdaptiveNative.LinearChargedPencil
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_ba.hex_59.Def_DSubmissionAdaptiveNativeLinearChargedCoefficientsRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Equality rectangles through a pair of packed labels

For each support, projection gives its unique fixed-word key. Two labels hit
the same rectangle exactly when they agree on this support. Counting such
supports gives the binomial factor in the physical pencil. -/

namespace AdaptiveDFT.LinearChargedPencil
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearChargedMembersRAM (project)
open LinearChargedCoefficientsRAM (P coeff)
open SparseMiddleGradesRAM (encode)
noncomputable section

def agreements (q : ℕ) : ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, _ => ∅
  | n+1, x, y => if x%q=y%q then insert n (agreements q n (x/q) (y/q)) else agreements q n (x/q) (y/q)

theorem matches_subset (q n x y : ℕ) : agreements q n x y⊆range n := by
  induction n generalizing x y with
  | zero => simp [agreements]
  | succ n ih =>
    rw [agreements,Finset.range_add_one]
    split
    · exact Finset.insert_subset_insert n (ih ..)
    · exact (ih ..).trans (Finset.subset_insert ..)

theorem digit_eq {q a b x y : ℕ} (hq : 0<q) :
    q*a+x%q=q*b+y%q ↔ a=b ∧ x%q=y%q := by
  constructor
  · intro h
    have h₁ := congrArg (· /q) h
    have h₂ := congrArg (· %q) h
    simp [Nat.mul_add_div hq,Nat.div_eq_of_lt (Nat.mod_lt _ hq)] at h₁ h₂
    exact ⟨h₁,h₂⟩
  · rintro ⟨rfl,h⟩
    rw [h]

theorem same_key (q n x y : ℕ) (hq : 0<q) (D : Finset ℕ) :
    (project q (encode D) n x).1=(project q (encode D) n y).1 ↔
      D∩range n⊆agreements q n x y := by
  induction n generalizing x y with
  | zero => simp [project]
  | succ n ih =>
    let E := agreements q n (x/q) (y/q)
    have hen : n∉E := fun hn => (Nat.lt_irrefl n) (Finset.mem_range.mp ((matches_subset ..) hn))
    have hprev : D∩range n⊆insert n E ↔ D∩range n⊆E := by
      constructor
      · intro h z hz
        have hzn := Finset.mem_range.mp (Finset.mem_inter.mp hz).2
        exact (Finset.mem_insert.mp (h hz)).resolve_left (by omega)
      · intro h
        exact h.trans (Finset.subset_insert ..)
    by_cases hn : n∈D <;> by_cases hxy : x%q=y%q
    · simp [project,agreements,LinearChargedDescriptorsRAM.selected_eq_zero,hn,hxy,Finset.range_add_one,
        Finset.inter_insert_of_mem hn,ih,Nat.ne_of_gt hq,Finset.insert_subset_insert_iff (by simp : n∉D∩range n)]
    · simp [project,agreements,LinearChargedDescriptorsRAM.selected_eq_zero,hn,hxy,Finset.range_add_one,
        Finset.inter_insert_of_mem hn,digit_eq hq,ih,Finset.insert_subset_iff,hen,E] at *
    · simpa [project,agreements,LinearChargedDescriptorsRAM.selected_eq_zero,hn,hxy,Finset.range_add_one,
        Finset.inter_insert_of_notMem hn,ih,E] using hprev.symm
    · simp [project,agreements,LinearChargedDescriptorsRAM.selected_eq_zero,hn,hxy,Finset.range_add_one,
        Finset.inter_insert_of_notMem hn,ih]

/-- Read the coefficient and both membership predicates from the actual
closed program at the support rank and fixed-word index of the first label. -/
theorem prepared_pair (q n x y t : ℕ) (hq : 0<q) (hx : x<q^n) (hy : y<q^n)
    (ht : t≤n/2) (D : Finset ℕ) (hD : D⊆range n) (hcard : D.card=t) :
    let g := (project q (encode D) n x).1
    let B := ((run LinearChargedCoefficientsRAM.prepared (n,q)).val.2).look t LinearChargedCoefficientsRAM.Weighted.blank
    ∃ a : Fin (SparseMiddleGradesRAM.grade n t).len,
      let R := B.2.look (q^t*a.val+g) LinearChargedDescriptorsRAM.Desc.blank
      B.1=coeff n t ∧ R.1=(encode D,g) ∧
      (∃ u : Fin (q^(n-t)), R.2.look u 0=x) ∧
      ((∃ u : Fin (q^(n-t)), R.2.look u 0=y) ↔ D⊆agreements q n x y) := by
  intro g B
  have hg := (LinearChargedDescriptorsRAM.project_bounds q (encode D) n x hq hx).1
  rw [LinearChargedDescriptorsRAM.fixedCount_encode,Finset.inter_eq_left.mpr hD,hcard] at hg
  obtain ⟨a,ha⟩ := LinearChargedDescriptorsRAM.fiber q n t hq D hD hcard g hg
  refine ⟨a,?_⟩
  have hb : B=(coeff n t,LinearChargedDescriptorsRAM.layer q n t) := by
    dsimp only [B]
    rw [(LinearChargedCoefficientsRAM.prepared_ok q n hq).result]
    simp [LinearChargedCoefficientsRAM.weighted,Tape.look_tab,show t<n/2+1 by omega]
  rw [hb]
  obtain ⟨hk,hrow⟩ := ha x hx
  have hrow' := (ha y hy).2
  refine ⟨rfl,hk,hrow.mp rfl,hrow'.symm.trans ?_⟩
  change (project q (encode D) n y).1=(project q (encode D) n x).1 ↔ D⊆agreements q n x y
  rw [eq_comm,same_key q n x y hq,Finset.inter_eq_left.mpr hD]

/-- For an arbitrary ordered label pair, count the physical equality
supports whose shared member bank contains both labels at this layer. -/
theorem common_keys (q n x y t : ℕ) (hq : 0<q) :
    (((range n).powersetCard t).filter (fun D =>
      (project q (encode D) n x).1=(project q (encode D) n y).1)).card=(agreements q n x y).card.choose t := by
  rw [←Finset.card_powersetCard]
  congr 1
  ext D
  simp only [Finset.mem_filter,Finset.mem_powersetCard,same_key q n x y hq]
  constructor
  · rintro ⟨⟨hD,ht⟩,h⟩
    exact ⟨(Finset.inter_eq_left.mpr hD) ▸ h,ht⟩
  · rintro ⟨h,ht⟩
    exact ⟨⟨h.trans (matches_subset ..),ht⟩,Finset.inter_subset_left.trans h⟩

theorem equal_labels (q n x y : ℕ) (hq : 0<q) (hx : x<q^n) (hy : y<q^n) :
    agreements q n x y=range n ↔ x=y := by
  induction n generalizing x y with
  | zero =>
    have hx' : x=0 := by simpa using hx
    have hy' : y=0 := by simpa using hy
    simp [hx',hy',agreements]
  | succ n ih =>
    rw [pow_succ] at hx hy
    have hprev := ih (x/q) (y/q) ((Nat.div_lt_iff_lt_mul hq).2 hx) ((Nat.div_lt_iff_lt_mul hq).2 hy)
    have hnot : n∉agreements q n (x/q) (y/q) := fun hn => (Nat.lt_irrefl n) (mem_range.mp ((matches_subset ..) hn))
    have hre : q*(x/q)+x%q=x := Nat.div_add_mod x q
    have hse : q*(y/q)+y%q=y := Nat.div_add_mod y q
    rw [agreements,Finset.range_add_one]
    by_cases h : x%q=y%q
    · have hins : insert n (agreements q n (x/q) (y/q))=insert n (range n) ↔ agreements q n (x/q) (y/q)=range n := by
        constructor
        · intro he
          simpa [Finset.erase_insert hnot] using congrArg (fun z : Finset ℕ => z.erase n) he
        · exact congrArg (insert n)
      rw [if_pos h,hins,hprev]
      exact ⟨fun he => hre.symm.trans ((congrArg₂ (fun a b => q*a+b) he h).trans hse),fun he => congrArg (· /q) he⟩
    · rw [if_neg h]
      constructor
      · intro he
        exact (hnot (he ▸ Finset.mem_insert_self ..)).elim
      · intro he
        exact (h (congrArg (· %q) he)).elim

/-- The counted charged part plus its free odd-distance contribution is
the identity matrix on physical ambient label addresses. -/
theorem pencil (q n x y : ℕ) (hq : 0<q) (hx : x<q^n) (hy : y<q^n) :
    let s := n-(agreements q n x y).card
    (∑ t ∈ range (n/2+1),
      ((((range n).powersetCard t).filter (fun D =>
        (project q (encode D) n x).1=(project q (encode D) n y).1)).card:ℂ)*coeff n t) +
      (if Odd s then -P n s else 0)=if x=y then 1 else 0 := by
  intro s
  have h := matches_subset q n x y
  have hc := Finset.card_le_card h
  rw [Finset.card_range] at hc
  have he : s=0 ↔ x=y := by
    rw [←equal_labels q n x y hq hx hy]
    constructor
    · intro hs
      exact Finset.eq_of_subset_of_card_le h (by rw [Finset.card_range]; dsimp [s] at hs; omega)
    · intro hz
      simp [s,hz]
  simp_rw [common_keys q n x y _ hq]
  have hsub : n-s=(agreements q n x y).card := Nat.sub_sub_self hc
  simpa only [hsub,he] using LinearChargedCoefficientsRAM.pencil_identity n s (Nat.sub_le ..)

end
end AdaptiveDFT.LinearChargedPencil


