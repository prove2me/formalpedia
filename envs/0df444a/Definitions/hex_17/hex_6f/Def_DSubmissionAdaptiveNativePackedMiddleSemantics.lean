-- Prove2me | Definitions.hex_17.hex_6f.Def_DSubmissionAdaptiveNativePackedMiddleSemantics
-- name    : DSubmissionAdaptiveNativePackedMiddleSemantics
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:41:24.167474+00:00
-- url     : https://prove2.me/theorems/176f5a23-7710-50b8-b013-a8364c5576f5
-- title:
--   D module Submission.AdaptiveNative.PackedMiddleSemantics
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_19.hex_39.Def_DSubmissionAdaptiveNativeGradeBoundaryLinkRAM
import Definitions.hex_9c.hex_e2.Def_DSubmissionAdaptiveNativeMiddleLayer
import Definitions.hex_36.hex_db.Def_DSubmissionAdaptiveNativeSparseMiddleBoundary
import Definitions.hex_76.hex_03.Def_DSubmissionAdaptiveNativeQueryGradeDirectoryRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The occupied physical grade traversal and the middle-layer identity

The packed mask directory assigns the row used by the numeric callback.
The adjacent operator contract is pointwise on arbitrary input banks.
The two actual loop recurrences then realize the integer middle-layer
identity on each label, without a second evaluation of the callbacks.
-/

namespace AdaptiveDFT.PackedMiddleSemantics
open OAI.PowerSaving OAI.PowerSaving.RAM
open MiddleGradeInjectionRAM (Data Rectangular PortB coefficient addBank)
open MiddleGradeTraversalRAM (down up)
open SparseMiddleGradesRAM (grade subsets masks encode)
open SparseMiddleRoutingRAM (directory directory_hit)
open SparseMiddleBoundary (mask)
open Finset
noncomputable section

abbrev Row (V : ℕ) := Fin V → ℂ
abbrev Query (V : ℕ) := Module.End ℂ (Row V)

def rank {k : ℕ} (s : Finset (Fin k)) :=
  (directory (2^k) (grade k s.card)).look (mask s) 0 - 1

theorem rank_ok {k : ℕ} (s : Finset (Fin k)) :
    rank s < k.choose s.card ∧ (grade k s.card).look (rank s) 0=mask s := by
  let S := s.map Fin.valEmbedding
  have hS : S ⊆ range k := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact mem_range.mpr j.isLt
  have hC : S.card=s.card := card_map _
  have hm : mask s ∈ masks k s.card :=
    List.mem_map.mpr ⟨S,(SparseMiddleGradesRAM.mem_subsets k s.card S).2 ⟨hS,hC⟩,rfl⟩
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hm
  have hI : i < (grade k s.card).len := hi
  have he : (grade k s.card).look i 0=mask s := by
    rw [SparseMiddleGradesRAM.grade,SparseMiddleGradesRAM.tape,
      Tape.look_tab,if_pos hi,List.getElem?_eq_getElem hi]
    exact eq
  have h := directory_hit (grade k s.card) hI (SparseMiddleGradesRAM.grade_bound _ _ _)
    (fun j hj => SparseMiddleGradesRAM.grade_unique _ _ j hj i hI)
  have hr : rank s = i := by rw [rank,←he,h,Nat.add_sub_cancel]
  rw [hr]
  exact ⟨hi.trans_eq (SparseMiddleGradesRAM.masks_length _ _),he⟩

theorem map_subset {k : ℕ} (s : Finset (Fin k)) : s.map Fin.valEmbedding ⊆ range k := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact mem_range.mpr j.isLt

/-- Every occupied row index of the physical grade has a mathematical subset. -/
theorem rank_surj (k r i : ℕ) (hi : i<k.choose r) :
    ∃ s : Finset (Fin k), s.card=r ∧ rank s=i := by
  have hI : i<(subsets k r).length := by rwa [SparseMiddleGradesRAM.subsets_length]
  let z := (subsets k r)[i]'hI
  have hz := (SparseMiddleGradesRAM.mem_subsets k r z).mp (List.getElem_mem hI)
  let s := z.preimage (Fin.val : Fin k → ℕ) Fin.val_injective.injOn
  have hm : s.map Fin.valEmbedding = z := by
    apply Finset.ext
    intro n
    constructor
    · intro hn
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hn
      exact mem_preimage.mp hj
    · intro hn
      let j : Fin k := ⟨n,mem_range.mp (hz.1 hn)⟩
      exact mem_map.mpr ⟨j,mem_preimage.mpr hn,rfl⟩
  have hC : s.card=r :=
    (card_map Fin.valEmbedding).symm.trans (by rw [hm,hz.2])
  have hg : (grade k r).look i 0 = mask s := by
    have hi' : i<(masks k r).length := by rwa [SparseMiddleGradesRAM.masks_length]
    rw [SparseMiddleGradesRAM.grade,SparseMiddleGradesRAM.tape,Tape.look_tab,
      if_pos hi',List.getElem?_eq_getElem hi',mask,hm]
    simp only [masks,List.getElem_map,z]
    rfl
  have hp := rank_ok s
  rw [hC] at hp
  refine ⟨s,hC,?_⟩
  apply SparseMiddleGradesRAM.grade_unique k r
  · rw [SparseMiddleGradesRAM.grade_len]; exact hp.1
  · rwa [SparseMiddleGradesRAM.grade_len]
  · exact hp.2.trans hg.symm

/-- The already compiled descending one-based rank table hits precisely
the queries absent from the destination subset. -/
theorem descending_rank {k r : ℕ} (s : Finset (Fin k)) (j : Fin k) (hs : s.card=r) :
    (QueryGradeDirectoryRAM.ranks (2^k) (2^j.val) (grade k (r+1)) (grade k r)).look (rank s) 0 =
      if j∈s then 0 else rank (insert j s)+1 := by
  have hS := rank_ok s
  rw [hs] at hS
  have hb : rank s<(grade k r).len := by simpa [SparseMiddleGradesRAM.grade_len] using hS.1
  by_cases hj : j∈s
  · rw [if_pos hj]
    apply QueryGradeDirectoryRAM.ranks_miss _ _ _ _ _ hb
    intro i hi he
    have hi' : i<k.choose (r+1) := by simpa [SparseMiddleGradesRAM.grade_len] using hi
    obtain ⟨u,hu,hr⟩ := rank_surj k (r+1) i hi'
    have hU := rank_ok u
    rw [hu,hr] at hU
    rw [hU.2,hS.2] at he
    exact ((SparseMiddleBoundary.neighbor_descendEdge j s u hs hu).mp he.symm).1 hj
  · rw [if_neg hj]
    have hC : (insert j s).card=r+1 := by rw [card_insert_of_notMem hj,hs]
    have hU := rank_ok (insert j s)
    rw [hC] at hU
    apply QueryGradeDirectoryRAM.ranks_hit _ _ _ _ _ _ hb (by simpa [SparseMiddleGradesRAM.grade_len] using hU.1)
    rw [hS.2,hU.2]
    exact ((SparseMiddleBoundary.neighbor_descendEdge j s (insert j s) hs hC).mpr ⟨hj,rfl⟩).symm

/-- The ascending one-based rank table transposes the same matching. -/
theorem ascending_rank {k r : ℕ} (s : Finset (Fin k)) (j : Fin k) (hs : s.card=r+1) :
    (QueryGradeDirectoryRAM.ranks (2^k) (2^j.val) (grade k r) (grade k (r+1))).look (rank s) 0 =
      if j∈s then rank (s.erase j)+1 else 0 := by
  have hS := rank_ok s
  rw [hs] at hS
  have hb : rank s<(grade k (r+1)).len := by simpa [SparseMiddleGradesRAM.grade_len] using hS.1
  by_cases hj : j∈s
  · rw [if_pos hj]
    have hC : (s.erase j).card=r := by rw [card_erase_of_mem hj,hs]; omega
    have hU := rank_ok (s.erase j)
    rw [hC] at hU
    apply QueryGradeDirectoryRAM.ranks_hit _ _ _ _ _ _ hb (by simpa [SparseMiddleGradesRAM.grade_len] using hU.1)
    rw [hS.2,hU.2]
    exact ((SparseMiddleBoundary.neighbor_ascendEdge j (s.erase j) s hC hs).mpr
      ⟨notMem_erase j s,insert_erase hj⟩).symm
  · rw [if_neg hj]
    apply QueryGradeDirectoryRAM.ranks_miss _ _ _ _ _ hb
    intro i hi he
    have hi' : i<k.choose r := by simpa [SparseMiddleGradesRAM.grade_len] using hi
    obtain ⟨u,hu,hr⟩ := rank_surj k r i hi'
    have hU := rank_ok u
    rw [hu,hr] at hU
    rw [hU.2,hS.2] at he
    have h := ((SparseMiddleBoundary.neighbor_ascendEdge j u s hu hs).mp he.symm).2
    exact hj (h ▸ mem_insert_self j u)

theorem mask_compl {k : ℕ} (s : Finset (Fin k)) :
    mask sᶜ = 2^k-1-mask s := by
  have hM : sᶜ.map Fin.valEmbedding = (range k) \ s.map Fin.valEmbedding := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact mem_sdiff.mpr ⟨mem_range.mpr j.isLt, fun hs =>
        (mem_compl.mp hj) ((mem_map' Fin.valEmbedding).mp hs)⟩
    · intro hi
      obtain ⟨hr,hs⟩ := mem_sdiff.mp hi
      let j : Fin k := ⟨i,mem_range.mp hr⟩
      exact mem_map.mpr ⟨j, mem_compl.mpr (fun hj => hs (mem_map.mpr ⟨j,hj,rfl⟩)),rfl⟩
  have hw (k : ℕ) : encode (range k)+1 = 2^k := by
    induction k with
    | zero => simp [encode]
    | succ k ih => simp only [encode,sum_range_succ,pow_succ] at *; omega
  have hsum : encode ((range k) \ s.map Fin.valEmbedding) + encode (s.map Fin.valEmbedding) =
      encode (range k) := by
    unfold encode
    exact sum_sdiff (map_subset s)
  unfold mask
  rw [hM]
  have hk := hw k
  omega

/-- The numeric middle complement tape matches complement of the actual
subset at that rank. This uses the directory produced by the planner. -/
theorem complement_rank (t : ℕ) (s : Finset (Fin (2*t))) (hs : s.card=t) :
    (MiddleGaugeReadoutRAM.complementTable (2^(2*t)) (grade (2*t) t)).look (rank s) 0 =
      rank sᶜ := by
  have hsc : (sᶜ : Finset (Fin (2*t))).card=t := by
    rw [card_compl,Fintype.card_fin,hs]; omega
  have hS := rank_ok s
  have hC := rank_ok sᶜ
  rw [hs] at hS
  rw [hsc] at hC
  have hG : rank s < (grade (2*t) t).len := by rw [SparseMiddleGradesRAM.grade_len]; exact hS.1
  have hGC : rank sᶜ < (grade (2*t) t).len := by rw [SparseMiddleGradesRAM.grade_len]; exact hC.1
  obtain ⟨hI,hE⟩ := MiddleGaugeReadoutRAM.complement_target t (rank s) hG
  apply SparseMiddleGradesRAM.grade_unique (2*t) t _ hI _ hGC
  rw [hE,hS.2,hC.2,mask_compl]

/-- Read the physical row indexed by its mathematical query subset. -/
def read {k V : ℕ} (U : Data) (l : ℕ) (s : Finset (Fin k)) : Row V :=
  fun x => (((U.look l (Tape.empty _)).look (rank s) (Tape.empty _)).look x.val 0)

/-- What a compiled physical boundary must implement at each adjacent
pair of grades. The label acts only as a bank index. -/
structure Adjacent (route : Handler (PortB .left)) (t W V : ℕ) (Q : Fin (2*t) → Query V) : Prop where
  down : ∀ r<t, ∀ X : Data, Rectangular W ((2*t).choose (r+1)) V X →
    let Z := (route ((r+1,r),X)).val
    Rectangular W ((2*t).choose r) V Z ∧
      ∀ l<W, ∀ s : Finset (Fin (2*t)), s.card=r →
        read (V := V) Z l s = ∑ j ∈ sᶜ, Q j • read (V := V) X l (insert j s)
  up : ∀ r<t, ∀ X : Data, Rectangular W ((2*t).choose r) V X →
    let Z := (route ((r,r+1),X)).val
    Rectangular W ((2*t).choose (r+1)) V Z ∧
      ∀ l<W, ∀ s : Finset (Fin (2*t)), s.card=r+1 →
        read (V := V) Z l s = ∑ j ∈ s, Q j • read (V := V) X l (s.erase j)

/-- Row operator using the executor's one-based rank convention. An index
of zero means the edge is absent and contributes nothing. -/
def rankedRow {k V : ℕ} (Q : Fin k → Query V) (src dst : ℕ) (X : Data) (l i : ℕ) : Row V :=
  ∑ j : Fin k,
    let index := (QueryGradeDirectoryRAM.ranks (2^k) (2^j.val) (grade k src) (grade k dst)).look i 0
    if index=0 then 0 else Q j • fun x => ((X.look l (Tape.empty _)).look (index-1) (Tape.empty _)).look x.val 0

/-- A boundary proof can use the packed rank directories exactly as passed
to the rectangle compiler. Both directions yield the abstract subset sum. -/
theorem adjacent_from_ranked {t W V : ℕ} (route : Handler (PortB .left))
    (Q : Fin (2*t) → Query V)
    (h : ∀ r<t, ∀ src dst, (src=r+1 ∧ dst=r) ∨ (src=r ∧ dst=r+1) →
      ∀ X : Data, Rectangular W ((2*t).choose src) V X →
        let Z := (route ((src,dst),X)).val
        Rectangular W ((2*t).choose dst) V Z ∧ ∀ l<W, ∀ i<(2*t).choose dst,
          (fun x : Fin V => ((Z.look l (Tape.empty _)).look i (Tape.empty _)).look x.val 0) =
            rankedRow Q src dst X l i) : Adjacent route t W V Q := by
  constructor
  · intro r hr X hx
    obtain ⟨hshape,hrow⟩ := h r hr (r+1) r (Or.inl ⟨rfl,rfl⟩) X hx
    refine ⟨hshape,?_⟩
    intro l hl s hs
    have hI := (rank_ok s).1
    rw [hs] at hI
    change (fun x : Fin V => (((route ((r+1,r),X)).val.look l (Tape.empty _)).look
      (rank s) (Tape.empty _)).look x.val 0) = _
    rw [hrow l hl (rank s) hI,rankedRow]
    simp_rw [descending_rank s _ hs]
    have hSum : (∑ j ∈ sᶜ, Q j • read (V := V) X l (insert j s)) =
        ∑ j, if j∉s then Q j • read (V := V) X l (insert j s) else 0 := by
      rw [←sum_filter,show univ.filter (fun j => j∉s) = sᶜ by ext j; simp]
    rw [hSum]
    apply sum_congr rfl
    intro j _
    by_cases hj : j∈s
    · simp [hj]
    · simp [hj]
      rfl
  · intro r hr X hx
    obtain ⟨hshape,hrow⟩ := h r hr r (r+1) (Or.inr ⟨rfl,rfl⟩) X hx
    refine ⟨hshape,?_⟩
    intro l hl s hs
    have hI := (rank_ok s).1
    rw [hs] at hI
    change (fun x : Fin V => (((route ((r,r+1),X)).val.look l (Tape.empty _)).look
      (rank s) (Tape.empty _)).look x.val 0) = _
    rw [hrow l hl (rank s) hI,rankedRow]
    simp_rw [ascending_rank s _ hs]
    have hSum : (∑ j ∈ s, Q j • read (V := V) X l (s.erase j)) =
        ∑ j, if j∈s then Q j • read (V := V) X l (s.erase j) else 0 := by
      rw [←sum_filter,show univ.filter (fun j => j∈s) = s by ext j; simp]
    rw [hSum]
    apply sum_congr rfl
    intro j _
    by_cases hj : j∈s
    · simp [hj]
      rfl
    · simp [hj]

theorem read_add {k W V : ℕ} (c : ℂ) (U D : Data) (l : ℕ)
    (s : Finset (Fin k)) (hl : l<W) (hu : Rectangular W (k.choose s.card) V U) :
    read (V := V) (addBank c U D) l s = read (V := V) U l s + c • read (V := V) D l s := by
  funext i
  exact MiddleGradeInjectionRAM.addBank_at c U D W (k.choose s.card) V hu l (rank s) i.val
    hl (rank_ok s).1 i.isLt

section
variable {t W V : ℕ}
variable (Q : Fin (2*t) → Query V) (comm : ∀ i j, Commute (Q i) (Q j))
variable (route : Handler (PortB .left)) (hroute : Adjacent route t W V Q)
variable (X : Data) (hx : Rectangular W ((2*t).choose t) V X)

include hroute hx in
theorem down_spec (i : ℕ) (hi : i≤t) :
    Rectangular W ((2*t).choose (t-i)) V (down .left route t X i) ∧
      ∀ l<W, ∀ s : Finset (Fin (2*t)), s.card=t-i →
        read (V := V) (down .left route t X i) l s =
          MiddleLayer.rawDescend Q comm t (read (V := V) X l) s := by
  induction i with
  | zero =>
    refine ⟨hx, ?_⟩
    intro l _ s hs
    exact (MiddleLayer.rawDescend_top Q comm t (read (V := V) X l) s (by simpa using hs)).symm
  | succ i ih =>
    let r := t-(i+1)
    have he : r+1=t-i := by dsimp [r]; omega
    obtain ⟨hshape,hval⟩ := ih (by omega)
    have hstep := hroute.down r (by dsimp [r]; omega) (down .left route t X i) (by rwa [he])
    have hb : down .left route t X (i+1) = (route ((r+1,r),down .left route t X i)).val := by
      rw [he]
      rfl
    rw [hb]
    refine ⟨hstep.1, ?_⟩
    intro l hl s hs
    have hcard : s.card<t := by
      change s.card=t-(i+1) at hs
      omega
    rw [hstep.2 l hl s hs,MiddleLayer.rawDescend_step Q comm t (read (V := V) X l) s hcard]
    apply sum_congr rfl
    intro j hj
    rw [hval l hl]
    rw [card_insert_of_notMem (mem_compl.mp hj),hs]
    exact he

theorem injection_eq (l : ℕ) (s : Finset (Fin (2*t))) :
    MiddleLayer.integerInjection Q comm t (read (V := V) X l) s =
      coefficient t s.card • MiddleLayer.rawDescend Q comm t (read (V := V) X l) s := by
  funext i
  simp [MiddleLayer.integerInjection, coefficient, zsmul_eq_mul, nsmul_eq_mul, mul_assoc]

include hroute hx in
theorem up_spec (r : ℕ) (hr : r≤t) :
    Rectangular W ((2*t).choose r) V (up .left route t X r) ∧
      ∀ l<W, ∀ s : Finset (Fin (2*t)), s.card=r →
        read (V := V) (up .left route t X r) l s =
          MiddleLayer.propagate Q comm (MiddleLayer.integerInjection Q comm t (read (V := V) X l)) s := by
  induction r with
  | zero =>
    obtain ⟨hs,h0⟩ := down_spec Q comm route hroute X hx t le_rfl
    refine ⟨by simpa [up] using hs, ?_⟩
    intro l hl s hs
    have hEmpty : s=∅ := card_eq_zero.mp hs
    subst s
    rw [up,h0 l hl ∅ (by simp),MiddleLayer.propagate_step,injection_eq]
    simp [coefficient]
  | succ r ih =>
    obtain ⟨hshape,hval⟩ := ih (by omega)
    have hstep := hroute.up r (by omega) (up .left route t X r) hshape
    have hIndex : t-(t-(r+1))=r+1 := by omega
    obtain ⟨_,hSaved⟩ := down_spec Q comm route hroute X hx (t-(r+1)) (by omega)
    rw [hIndex] at hSaved
    refine ⟨GradeBoundaryLinkRAM.add_shape _ _ _ _ _ _ hstep.1, ?_⟩
    intro l hl s hs
    have hu : Rectangular W ((2*t).choose s.card) V (route ((r,r+1),up .left route t X r)).val :=
      hs.symm ▸ hstep.1
    rw [up,read_add _ _ _ _ _ hl hu,hstep.2 l hl s hs,
      hSaved l hl s hs,MiddleLayer.propagate_step,injection_eq,hs,add_comm]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [hval l hl]
    rw [card_erase_of_mem hj,hs,Nat.add_sub_cancel]

include hroute hx in
/-- The actual upward tape at the middle grade contains precisely the
product applied to the complementary input row, times the integer
factorial square used by the existing gauge normalizer. -/
theorem middle_value (invol : ∀ j, Q j*Q j=1) (l : ℕ) (hl : l<W)
    (s : Finset (Fin (2*t))) (hs : s.card=t) :
    read (V := V) (up .left route t X t) l s =
      t.factorial^2 • (MiddleLayer.word Q comm univ • read (V := V) X l sᶜ) := by
  rw [(up_spec Q comm route hroute X hx t le_rfl).2 l hl s hs]
  exact MiddleLayer.middle_layer_integer Q comm invol t (Fintype.card_fin _) (read (V := V) X l) s hs

end

def signAt (G : Tape (ℕ×ℕ)) (i : ℕ) : ℂ := if (G.look i (0,0)).2=0 then 1 else -1

/-- Gauge application allocates the displayed number of label, grade and
physical-coordinate entries, with the input supplying the label length. -/
theorem gauge_shape (mode : ℕ) (c : ℂ) (P : Tape ℕ) (G : Tape (ℕ×ℕ)) (X : Data)
    (W R V : ℕ) (hW : X.len=W) (hR : P.len=R) (hV : G.len=V) :
    Rectangular W R V (MiddleGaugeReadoutRAM.image mode c P G X) := by
  refine ⟨hW, fun l hl => ?_⟩
  have h := hW.symm ▸ hl
  simp only [MiddleGaugeReadoutRAM.image,Tape.look_tab,if_pos h,Tape.len_tab,hR,true_and]
  intro i hi
  rw [if_pos (hR.symm ▸ hi)]
  exact hV

theorem ingress_at {t W V : ℕ} (P : Tape ℕ) (G : Tape (ℕ×ℕ)) (X : Data)
    (hW : X.len=W) (hP : P.len=(2*t).choose t) (hG : G.len=V)
    (l : ℕ) (hl : l<W) (s : Finset (Fin (2*t))) (hs : s.card=t) :
    read (V := V) (MiddleGaugeReadoutRAM.image 0 1 P G X) l s =
      fun i => signAt G i.val * read (V := V) X l s i := by
  funext i
  have hL := hW.symm ▸ hl
  have hR : rank s<P.len := by rw [hP]; simpa only [hs] using (rank_ok s).1
  have hX : i.val<G.len := hG.symm ▸ i.isLt
  simp only [read,MiddleGaugeReadoutRAM.image,Tape.look_tab,if_pos hL,if_pos hR,
    if_pos hX,MiddleGaugeReadoutRAM.value,ite_true,one_mul]
  unfold signAt
  split <;> simp

theorem output_at {t W V : ℕ} (G : Tape (ℕ×ℕ)) (X : Data) (c : ℂ)
    (hW : X.len=W) (hG : G.len=V) (hA : ∀ i<V, (G.look i (0,0)).1<V)
    (l : ℕ) (hl : l<W) (s : Finset (Fin (2*t))) (hs : s.card=t) (i : Fin V) :
    let P := MiddleGaugeReadoutRAM.complementTable (2^(2*t)) (grade (2*t) t)
    read (V := V) (MiddleGaugeReadoutRAM.image 1 c P G X) l s i =
      c * (signAt G i.val * read (V := V) X l sᶜ ⟨(G.look i.val (0,0)).1,hA i.val i.isLt⟩) := by
  intro P
  have hL := hW.symm ▸ hl
  have hR : rank s<P.len := by
    change rank s < (grade (2*t) t).len
    rw [SparseMiddleGradesRAM.grade_len]
    simpa only [hs] using (rank_ok s).1
  have hX : i.val<G.len := hG.symm ▸ i.isLt
  have hP : P.look (rank s) 0 = rank sᶜ := complement_rank t s hs
  simp only [read,MiddleGaugeReadoutRAM.image,Tape.look_tab,if_pos hL,if_pos hR,
    if_pos hX,MiddleGaugeReadoutRAM.value,one_ne_zero,ite_false,hP]
  unfold signAt
  split <;> simp

/-- The concrete complement, signs and normalizing division reduce the
entire traversal to the product on the original row. The remaining
physical identity is that this gauged product is the Walsh transform. -/
theorem gauged_word {t W V : ℕ} (Q : Fin (2*t) → Query V)
    (comm : ∀ j k, Commute (Q j) (Q k)) (invol : ∀ j, Q j*Q j=1)
    (route : Handler (PortB .left)) (hroute : Adjacent route t W V Q)
    (e : ℕ) (G : Tape (ℕ×ℕ)) (hG : G.len=V) (hA : ∀ i<V, (G.look i (0,0)).1<V)
    (U : Data) (hU : U.len=W) (l : ℕ) (hl : l<W) (s : Finset (Fin (2*t))) (hs : s.card=t)
    (i : Fin V) :
    let P := MiddleGaugeReadoutRAM.complementTable (2^(2*t)) (grade (2*t) t)
    let X := MiddleGaugeReadoutRAM.image 0 1 P G U
    let Y := up .left route t X t
    let y := (MiddleLayer.word Q comm univ) • (fun j => signAt G j.val * read (V := V) U l s j)
    read (V := V) (MiddleGaugeReadoutRAM.image 1 ((2:ℂ)^e/(t.factorial:ℂ)^2) P G Y) l s i =
      (2:ℂ)^e * (signAt G i.val * y ⟨(G.look i.val (0,0)).1,hA i.val i.isLt⟩) := by
  intro P X Y y
  have hP : P.len=(2*t).choose t := SparseMiddleGradesRAM.grade_len _ _
  have hX := gauge_shape 0 1 P G U W ((2*t).choose t) V hU hP hG
  have hY : Y.len=W := (up_spec Q comm route hroute X hX t le_rfl).1.1
  have hsc : (sᶜ : Finset (Fin (2*t))).card=t := by
    rw [card_compl,Fintype.card_fin,hs]
    omega
  have hm := middle_value Q comm route hroute X hX invol l hl sᶜ hsc
  rw [compl_compl,ingress_at P G U hU hP hG l hl s hs] at hm
  have hF : (t.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
  rw [output_at G Y _ hY hG hA l hl s hs i,hm]
  simp only [Pi.smul_apply,nsmul_eq_mul,Nat.cast_pow]
  change _ = (2:ℂ)^e * (signAt G i.val * y _)
  field_simp
  rfl

end
end AdaptiveDFT.PackedMiddleSemantics


